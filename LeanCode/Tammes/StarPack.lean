import Lean
import Tammes.StarK

/-! # Tables and rows for the bounds of the stars, computed at compile time (worker E)

`star_table n s rows` (`n = m + 1` nodes per row, blocks of `s` levels) declares `L : List StarK.Bk` and its numerals in lanes of 42 bits. `star_rows R "..."` declares a list of
rows (`Sg`, `Pr` or `Rw`) from text, one row per line, the numbers in the order of the fields. Nothing here is trusted: the kernel checks tables and rows. -/

namespace Tammes.StarK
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
  if j ≤ i then 0 else if j = i + 1 then a[i]! else let k := (i + j) / 2; join a i k + (join a k j) <<< (42 * (k - i))
private def ent (n r : Nat) : Array Int := ((List.range (1 + 21 * n)).map fun j => (((r >>> (40 * j)) % 1099511627776 : Nat) : Int) - 274877906944).toArray

elab "star_table " n:num s:num rows:term : command => do
  let n := n.getNat; let s := s.getNat
  let nat := mkConst ``Nat
  let R ← liftTermElabM do readL (← Term.elabTerm rows (some (mkApp (mkConst ``List [.zero]) nat))) #[]
  let ns ← getCurrNamespace
  let off : Int := 262144
  let R := R.map (ent n)
  -- the functions of (level, place): A X Y N Q
  let f (c k i : Nat) : Nat := (match c with
    | 0 => off - R[k]![1 + 21 * i + 6]! | 1 => off + R[k]![1 + 21 * i + 7]! | 2 => off - R[k]![1 + 21 * i + 8]!
    | 3 => off + R[k]![1 + 21 * i + 9]! | _ => off + R[k]![1 + 21 * i + 11]!).toNat
  let F : Array (Array (Array Nat)) := ((List.range 5).map fun c => ((List.range R.size).map fun k => ((List.range n).map fun i => f c k i).toArray).toArray).toArray
  let mut cs : Array Name := #[]
  for k0 in [0:(R.size + s - 1) / s] do
    let mut node : Array (Nat × Nat × Nat) := #[]
    for k in [s * k0:min R.size (s * k0 + s)] do
      for i in [0:n] do
        for j in [0:n - i] do node := node.push (k, i, j)
    let id := cs.size
    let mut sd : Array Expr := #[]
    for v in [0, 1, 2] do
      let mut es : Array Expr := #[]
      for c in [0:5] do
        let nm := .mkSimple s!"t{id}_{v}_{c}"
        decl nm nat (mkRawNatLit (join (node.map fun (k, i, j) => F[c]![k]![if v = 0 then i else if v = 1 then j else n - 1 - i - j]!) 0 node.size))
        es := es.push (mkConst (ns ++ nm))
      let nm := .mkSimple s!"s{id}_{v}"; decl nm (mkConst ``Sb) (mkAppN (mkConst ``Sb.mk) es); sd := sd.push (mkConst (ns ++ nm))
    let o := join (node.map fun _ => 1) 0 node.size
    decl (.mkSimple s!"o{id}") nat (mkRawNatLit o); decl (.mkSimple s!"h{id}") nat (mkRawNatLit (2199023255552 * o))
    decl (.mkSimple s!"k{id}") (mkConst ``Bk) (mkAppN (mkConst ``Bk.mk) (sd ++ #[mkConst (ns ++ .mkSimple s!"o{id}"), mkConst (ns ++ .mkSimple s!"h{id}")]))
    cs := cs.push (ns ++ .mkSimple s!"k{id}")
  let ty := mkConst ``Bk
  decl `L (mkApp (mkConst ``List [.zero]) ty) (cs.toList.foldr (fun a l => mkApp3 (mkConst ``List.cons [.zero]) ty (mkConst a) l) (mkApp (mkConst ``List.nil [.zero]) ty))

private def lst (t : Expr) (l : List Expr) : Expr := l.foldr (fun a l => mkApp3 (mkConst ``List.cons [.zero]) t a l) (mkApp (mkConst ``List.nil [.zero]) t)
/-- a reader of numbers -/
private structure Rd where
  (a : Array Nat) (i : Nat)
private abbrev RM := StateM Rd
private def nx : RM Nat := modifyGet fun s => (s.a[s.i]!, { s with i := s.i + 1 })
private def nxs (n : Nat) : RM (List Nat) := (List.range n).mapM fun _ => nx
private def nat := mkConst ``Nat
private def one : RM Expr := return mkRawNatLit (← nx)
private def many (n : Nat) : RM Expr := return lst nat ((← nxs n).map mkRawNatLit)
private def sgR : RM Expr := do return mkAppN (mkConst ``Sg.mk) #[← one, ← one, ← one, ← one, ← one]
private def prR : RM Expr := do
  let n ← nx; let k ← nx
  return mkAppN (mkConst ``Pr.mk) #[mkRawNatLit n, mkRawNatLit k, ← one, ← one, ← one, ← many (n + 3), ← many (k + 3), ← one, ← one, ← many (n + 2), ← many (k + 2), ← one]
private def rwR : RM Expr := do
  let d ← nx; let w ← nxs d
  let ls := mkApp (mkConst ``List [.zero]) nat
  let m0 ← one; let m ← many d; let W ← many d; let Z ← many d
  let U ← w.mapM fun n => many (n + 1)
  let MC ← many d; let MO ← many d
  let MF ← w.mapM many
  return mkAppN (mkConst ``Rw.mk) #[lst nat (w.map mkRawNatLit), m0, m, W, Z, lst ls U, MC, MO, lst ls MF, ← one]

elab "star_rows " nm:ident s:str : command => do
  let ls := (s.getString.splitOn "\n").filter (· ≠ "")
  let mut es : List Expr := []
  let mut ty := mkConst ``Rw
  for l in ls do
    let t := l.splitOn " "
    let a := (t.drop 1).toArray.map String.toNat!
    let (f, y) := match t.head! with
      | "S" => (sgR, mkConst ``Sg)
      | "P" => (prR, mkConst ``Pr)
      | _ => (rwR, mkConst ``Rw)
    let (e, s) := f.run ⟨a, 0⟩
    unless s.i = a.size do throwError "row {l}"
    es := e :: es; ty := y
  decl nm.getId (mkApp (mkConst ``List [.zero]) ty) (lst ty es.reverse)
end Tammes.StarK
