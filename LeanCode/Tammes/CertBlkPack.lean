import Lean
import Tammes.CertBlkK

/-! # The tables in blocks are computed at compile time (worker F)

`blk_table n s t rows drows` (`n = m + 1` nodes per row, blocks of `s` levels and of `t` values of `i`) declares `L : List Blk.Bk` and its numerals. Not trusted: the kernel checks them. -/

namespace Tammes.CertK.Blk
open Lean Meta Elab Command

private partial def natVal (e : Expr) : MetaM Nat := do
  match (← whnf e) with
  | .lit (.natVal n) => return n
  | e => match (← Meta.evalNat e) with
    | some n => return n
    | none => throwError "not a numeral {e}"
private partial def readL (e : Expr) (a : Array Nat) : MetaM (Array Nat) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``List.cons, #[_, x, l]) => readL l (a.push (← natVal x))
  | _ => return a
private def decl (nm : Name) (t v : Expr) : CommandElabM Unit := do
  let nm := (← getCurrNamespace) ++ nm
  liftCoreM <| addDecl (.defnDecl { name := nm, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe })
  modifyEnv fun env => addNoncomputable env nm
private partial def join (a : Array Nat) (i j : Nat) : Nat :=
  if j ≤ i then 0 else if j = i + 1 then a[i]! else let k := (i + j) / 2; join a i k + (join a k j) <<< (36 * (k - i))
/-- the entries of a row as integers -/
private def ent (n r : Nat) : Array Int := ((List.range (1 + 21 * n)).map fun j => (((r >>> (40 * j)) % 1099511627776 : Nat) : Int) - 274877906944).toArray

elab "blk_table " n:num s:num t:num rows:term:max drows:term : command => do
  let n := n.getNat; let s := s.getNat; let t := t.getNat
  let nat := mkConst ``Nat
  let R ← liftTermElabM do readL (← Term.elabTerm rows (some (mkApp (mkConst ``List [.zero]) nat))) #[]
  let D ← liftTermElabM do readL (← Term.elabTerm drows (some (mkApp (mkConst ``List [.zero]) nat))) #[]
  let ns ← getCurrNamespace
  let off : Int := 262144
  let U (d : Array Int) (i : Nat) : Int := min 4095 (max 0 (d[1 + 21 * i + 7]! / 64))
  let Lo (d : Array Int) (i : Nat) : Int := min 3072 (max 0 (-((-d[1 + 21 * i + 8]!) / 64)))
  let R := R.map (ent n); let D := D.map (ent n)
  -- the functions of (level, place): AU AL XU XL NU QU QL R
  let f (c k i : Nat) : Nat := (match c with
    | 0 => off + R[k]![1 + 21 * i + 5]! | 1 => off - R[k]![1 + 21 * i + 6]! | 2 => off + R[k]![1 + 21 * i + 7]! | 3 => off - R[k]![1 + 21 * i + 8]!
    | 4 => off + R[k]![1 + 21 * i + 9]! | 5 => off + R[k]![1 + 21 * i + 11]! | 6 => off - R[k]![1 + 21 * i + 12]!
    | _ => U D[k]! i + 262144 * (4095 - Lo D[k]! i)).toNat
  let F : Array (Array (Array Nat)) := ((List.range 8).map fun c => ((List.range R.size).map fun k => ((List.range n).map fun i => f c k i).toArray).toArray).toArray
  let mut cs : Array Name := #[]
  let mut tot := 0
  for k0 in [0:(R.size + s - 1) / s] do
    for i0 in [0:(n + t - 1) / t] do
      let mut node : Array (Nat × Nat × Nat) := #[]
      for k in [s * k0:min R.size (s * k0 + s)] do
        for i in [t * i0:min n (t * i0 + t)] do
          for j in [0:n - i] do node := node.push (k, i, j)
      let id := cs.size
      let mut sd : Array Expr := #[]
      for v in [0, 1, 2] do
        let mut es : Array Expr := #[]
        for c in [0:8] do
          let nm := .mkSimple s!"t{id}_{v}_{c}"
          decl nm nat (mkRawNatLit (join (node.map fun (k, i, j) => F[c]![k]![if v = 0 then i else if v = 1 then j else n - 1 - i - j]!) 0 node.size))
          es := es.push (mkConst (ns ++ nm))
        let nm := .mkSimple s!"s{id}_{v}"; decl nm (mkConst ``Sd) (mkAppN (mkConst ``Sd.mk) es); sd := sd.push (mkConst (ns ++ nm))
      let o := join (node.map fun _ => 1) 0 node.size
      decl (.mkSimple s!"o{id}") nat (mkRawNatLit o); decl (.mkSimple s!"h{id}") nat (mkRawNatLit (34359738368 * o)); decl (.mkSimple s!"u{id}") nat (mkRawNatLit (34359869440 * o))
      decl (.mkSimple s!"k{id}") (mkConst ``Bk) (mkAppN (mkConst ``Bk.mk) (sd ++ #[mkConst (ns ++ .mkSimple s!"o{id}"), mkConst (ns ++ .mkSimple s!"h{id}"), mkConst (ns ++ .mkSimple s!"u{id}")]))
      cs := cs.push (ns ++ .mkSimple s!"k{id}"); tot := tot + node.size
  let ty := mkConst ``Bk
  decl `L (mkApp (mkConst ``List [.zero]) ty) (cs.toList.foldr (fun a l => mkApp3 (mkConst ``List.cons [.zero]) ty (mkConst a) l) (mkApp (mkConst ``List.nil [.zero]) ty))
  logInfo m!"{cs.size} blocks, {tot} lanes"
end Tammes.CertK.Blk
