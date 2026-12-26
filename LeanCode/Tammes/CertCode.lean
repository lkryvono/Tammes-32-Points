module

public meta import Tammes.CertText

/-! # Compact text of the certificates of single triangulations with 15 bits for each triangle (worker F)

`code_block P H "…"` is the command `cert_block` of `Tammes/CertText.lean` for a block `H` of codes (`CertK.codeAt`), also for 32 vertices.
This program only writes numerals. It is not trusted: the kernel checks every theorem about them. -/

public meta section

open Lean Elab Command

namespace Tammes.CertText
open Tammes.Text (inflate num natE listE)

elab "code_block " t:ident h:ident s:str : command => do
  let P := t.getId
  let ns ← getCurrNamespace
  let H ← numeral (← liftCoreM <| realizeGlobalConstNoOverload h)
  let mut T : Array Nat := #[]
  for i in [0:16] do T := T.push (← numeral (P ++ Name.mkSimple s!"p{i}"))
  let sides : Array Side := #[⟨T[0]!, T[1]!, T[2]!, T[3]!, T[4]!⟩, ⟨T[5]!, T[6]!, T[7]!, T[8]!, T[9]!⟩, ⟨T[10]!, T[11]!, T[12]!, T[13]!, T[14]!⟩]
  let one := T[15]!
  let full := 2147483648 * one
  let b := inflate s.getString.toUTF8 {} ByteArray.empty
  let g (i : Nat) : Nat := (b.get! i).toNat
  let N := g 0
  let c := num b 1 3
  let fc := 2 * N - 4
  let ne := 3 * N - 6
  let p0 := 3 + 2 * c
  let p1 := p0 + c * N
  let p2 := p1 + (c * N + 1) / 2
  let mut x := p2 + 3 * c * ne
  let mut L : Array Expr := #[]
  for j in [0:c] do
    let k := num b (3 + 2 * j) (5 + 2 * j)
    let F := (H >>> (15 * fc * k)) % 2 ^ (15 * fc)
    let lab (i : Nat) : Nat := (F >>> (5 * i)) % 32
    let mut seen : Array Bool := Array.replicate (N * (N - 1) / 2) false
    let mut fs : Array (Nat × Nat × Nat) := #[]
    for i in [0:fc] do
      let (u, v, w) := (lab (3 * i), lab (3 * i + 1), lab (3 * i + 2))
      fs := fs.push (u, v, w)
      for (u, v) in [(u, v), (v, w), (w, u)] do
        if u < v then seen := seen.set! (v * (v - 1) / 2 + u) true
    let mut a : Array Nat := #[]
    for u in [0:N] do
      let i := j * N + u
      let mut z := g (p0 + i)
      if z == 255 then
        z := num b x (x + 2)
        x := x + 2
      a := a.push (16 * z + (g (p1 + i / 2) >>> (4 * (i % 2))) % 16)
    -- fields of the edges
    let mut E : Array (Nat × Nat × Int) := Array.replicate (N * (N - 1) / 2) (0, 0, 0)
    let mut X : Array Nat := Array.replicate (N * (N - 1) / 2) 0
    let mut r := 0
    for i in [0:N * (N - 1) / 2] do
      if seen[i]! then
        let mut v : Array Nat := #[]
        for m in [0:3] do
          let mut z := g (p2 + c * ne * m + j * ne + r)
          if z == 255 then
            z := num b x (x + 2)
            x := x + 2
          v := v.push z
        E := E.set! i (v[0]!, v[1]!, if v[2]! % 2 == 0 then ((v[2]! / 2 : Nat) : Int) else - (((v[2]! + 1) / 2 : Nat) : Int))
        X := X.set! i (v[0]! + 1024 * v[1]! + 1048576 * ((v[2]! + 1) / 2) + (if v[2]! % 2 == 0 then 1073741824 else 0))
        r := r + 1
    unless r == ne do throwError "map {k}: {r} edges"
    let mut M : Array Nat := #[]
    for (u, v, w) in fs do
      let mut S := 0
      for (t, u, v) in [(sides[0]!, u, v), (sides[1]!, v, w), (sides[2]!, w, u)] do
        let (n, q, d) := E[if u < v then v * (v - 1) / 2 + u else u * (u - 1) / 2 + v]!
        S := S + (a[u]! + a[v]!) * t.AL + n * t.NU + q * t.QU + d.natAbs * (if decide (0 ≤ d) == decide (u < v) then t.XU else t.XL)
      M := M.push (top one full S)
    let e := joinN X 31 0 X.size
    let C := joinN a 10 0 N ||| (joinN M 32 0 fc ||| e <<< (32 * fc)) <<< (10 * N)
    declare natE s!"c{k}" (mkRawNatLit C)
    L := L.push (mkApp4 (mkConst ``Prod.mk [0, 0]) natE natE (mkRawNatLit k) (mkConst (ns ++ Name.mkSimple s!"c{k}")))
  let ty := mkApp2 (mkConst ``Prod [0, 0]) natE natE
  declare (mkApp (mkConst ``List [0]) ty) "L" (listE ty L)

end Tammes.CertText
