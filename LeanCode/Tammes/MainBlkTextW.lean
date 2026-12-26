module

public meta import Tammes.MainBlkText
public import Tammes.MainBlkText
public import Tammes.CertBlkMapW

/-! # Steps of the box checker as compressed data, for up to 96 edges (worker D)

`blk_steps96 "…"` and `blk_map96 N "…"` read the same texts as `blk_steps`, `blk_map` of `Tammes/MainBlkText.lean` (worker E) and write the numerals with the places of `Tammes/CertBlkMapW.lean`:
the edge `64 + i` stands above the lowest 64 bits of the place `i`. `mp : P = W.mkMp N F EL`.

This program only writes numerals. It is not trusted: the kernel checks every theorem about them. -/

public meta section
open Lean Elab Command

namespace Tammes.CertK.Blk.Text
open Tammes.Text (num inflate declare listE)

elab "blk_steps96 " t:str : command => do
  let B := raw t.getString
  let g (i : Nat) : Nat := (B.get! i).toNat
  let N := g 0; let E := g 1; let H := g 2; let R := num B 3 5; let S := num B 5 7
  let ed := ((List.range E).map fun e => (g (7 + 2 * e), g (8 + 2 * e))).toArray
  unless E ≤ 96 do throwError "{E} edges, at most 96"
  let ls := 7 + 2 * E
  let p := ls + 6 * S
  let pw := p + 5 * R
  let col (o c pl r c' : Nat) : Nat := Id.run do
    let mut v := 0
    for i in [0:pl] do v := v ||| g (o + (i * c + c') * R + r) <<< (8 * i)
    return v
  let p0 := pw + 2 * N * R; let pn := p0 + 3 * E * R; let pq := pn + 2 * E * R; let pb := pq + 2 * E * R; let pm := pb + 2 * E * R; let pk := pm + 5 * H * R
  unless B.size == pk + H * R do throwError "{B.size} bytes, expected {pk + H * R}"
  let row (r : Nat) : CommandElabM Expr := do
    let w := ((List.range N).map fun v => unzig (col pw N 2 r v)).toArray
    let mut W := 0
    for v in [0:N] do W := W ||| (← fits (w[v]! + 16384).toNat 15 "w") <<< (15 * v)
    let mut es : Array Nat := .replicate 64 0
    for e in [0:E] do
      let (u, v) := ed[e]!
      let A := w[u]! + w[v]! + unzig (col p0 E 3 r e); let n := col pn E 2 r e; let q := unzig (col pq E 2 r e); let b := unzig (col pb E 2 r e)
      let bit (c : Bool) (i : Nat) := if c then 1 <<< i else 0
      es := es.modify (e % 64) (· ||| ((← fits A.natAbs 17 "W") ||| (← fits b.natAbs 14 "b") <<< 17 ||| bit (0 ≤ A) 31 ||| bit (0 ≤ b) 32 ||| bit (0 ≤ q) 33 ||| (← fits n 14 "n") <<< 34 ||| (← fits q.natAbs 14 "q") <<< 48) <<< (64 * (e / 64)))
    let mut M := 0
    for f in [0:H] do M := M ||| (((← fits (g (pk + f * R + r)) 3 "grid") ||| (← fits (col pm H 5 r f) 35 "m") <<< 3)) <<< (38 * f)
    return mk "Ct" #[nat W, (quad "L3" (quad "L2" (quad "L1" (es.map nat))))[0]!, nat M]
  let mut r := 0
  for i in [0:S] do
    let o := ls + 6 * i
    let id := num B (o + 1) (o + 4); let n := num B (o + 4) (o + 6)
    if g o == 1 then
      declare (mkConst (bs ++ `Ct)) s!"f{id}" (← row r); r := r + 1
    else
      let mut a : Array Expr := #[]
      for _ in [0:n] do
        a := a.push (mk "St" #[nat (g (p + r) % 2), nat (g (p + R + r)), nat (g (p + 2 * R + r)), nat (g (p + r) / 2 % 2), nat (g (p + 3 * R + r) + 256 * g (p + 4 * R + r)), ← row r]); r := r + 1
      let ty := mkConst (bs ++ `St)
      declare (mkApp (mkConst ``List [0]) ty) s!"l{id}" (listE ty a)
  unless r == R do throwError "{r} rows used of {R}"

/-- the place of the edge `e` in the tree -/
def path96 (e : Nat) : Expr :=
  let c (i : Nat) := Name.mkSimple (["a", "b", "c", "d"][i % 4]!)
  let x := mkApp (mkConst (bs ++ `L1 ++ c e)) (mkApp (mkConst (bs ++ `L2 ++ c (e / 4))) (mkApp (mkConst (bs ++ `L3 ++ c (e / 16))) (.bvar 0)))
  let y := if e < 32 then mkApp2 (mkConst ``Nat.land) x (nat (2 ^ 64 - 1)) else if e < 64 then x else mkApp2 (mkConst ``Nat.shiftRight) x (nat 64)
  .lam `t (mkConst (bs ++ `L3)) y .default

elab "blk_map96 " n:num t:str : command => do
  let B := raw t.getString
  let N := n.getNat
  let F := ((List.range (2 * N - 4)).map fun f => ((B.get! (3 * f)).toNat, (B.get! (3 * f + 1)).toNat, (B.get! (3 * f + 2)).toNat)).toArray
  let ix (u v : Nat) := if u < v then v * (v - 1) / 2 + u else u * (u - 1) / 2 + v
  let mut ed : Array (Nat × Nat) := #[]
  for u in [0:N] do
    for v in [u + 1:N] do
      if F.any fun (x, y, z) => [(x, y), (y, z), (z, x), (y, x), (z, y), (x, z)].contains (u, v) then ed := ed.push (u, v)
  let id (u v : Nat) := (ed.idxOf? (min u v, max u v)).getD 0
  let G := F.map fun (x, y, z) =>
    let S := #[(x, y), (y, z), (z, x)]
    mk "Fc" (S.map (fun (u, v) => path96 (id u v)) ++ S.map (fun (u, v) => nat (24 * ix u v)) ++ S.map (fun (u, v) => nat (if u < v then 1 else 0)))
  let H := ed.mapIdx fun e (u, v) => mk "Ec" #[path96 e, nat (15 * u), nat (15 * v), nat (24 * ix u v)]
  let natE := mkConst ``Nat
  let pr := mkApp2 (mkConst ``Prod [0, 0]) natE natE
  declare (mkApp (mkConst ``List [0]) pr) "EL" (listE pr (ed.map fun (u, v) => mkApp4 (mkConst ``Prod.mk [0, 0]) natE natE (nat u) (nat v)))
  let ty := mkConst (bs ++ `Mp)
  declare ty "P" (mk "Mp" #[listE (mkConst (bs ++ `Fc)) G, listE (mkConst (bs ++ `Ec)) H])
  let ns ← getCurrNamespace
  let P := mkConst (ns ++ `P)
  let tp := mkApp3 (mkConst ``Eq [1]) ty P (mkApp3 (mkConst (bs ++ `W ++ `mkMp)) (nat N) (mkConst (ns ++ `F)) (mkConst (ns ++ `EL)))
  liftCoreM <| addDecl <| .thmDecl { name := ns ++ `mp, levelParams := [], type := tp, value := mkApp2 (mkConst ``Eq.refl [1]) ty P }

end Tammes.CertK.Blk.Text
