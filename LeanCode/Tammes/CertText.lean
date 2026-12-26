module

public meta import Tammes.GenText
public meta import Lean.Compiler.NoncomputableAttr

/-! # Compact text of the certificates of single triangulations (worker F)

`cert_block P H "…"`: `P` is the namespace with the packed tables `p0, …, p15` (`CertKernel.Tb`), `H` the numeral of a block of maps (`Gen.hullAt`). The string has six bits for a character and holds a deflate
stream as in `Tammes/GenText.lean`. The unpacked bytes: `N`; the number `c` of certificates (2 bytes); `c` numbers of maps in the block (2 bytes each); then, each for all certificates one after the other,
the weights `a = -w` divided by 16 (one byte for a vertex), their remainders (4 bits), and for the edges `n`, `q` and `b` (one byte each; `2 b` for `b ≥ 0`, `-2 b - 1` for `b < 0`, for the dart from the smaller to the larger label).
The edges of a map are in the order of the fields `v (v - 1) / 2 + u`, `u < v`. A byte 255 says that the value is in the 2 bytes that come next at the end of the data.
The bounds of the faces are not stored: they are the largest lanes of the packed sums and are computed here.

The command declares the certificates `c‹k›` in the form of `CertKernel.one` and the list `L : List (Nat × Nat)` of the pairs `(k, c‹k›)`.
`nat_block "…"` is the command `packed` for records `N`, with the mark `noncomputable` for every numeral.

This program only writes numerals. It is not trusted: the kernel checks every theorem about them. -/

public meta section

open Lean Elab Command

namespace Tammes.CertText
open Tammes.Text (inflate num natE listE)

def declare (ty : Expr) (x : String) (v : Expr) : CommandElabM Unit := do
  let n := (← getCurrNamespace) ++ Name.mkSimple x
  liftCoreM <| addDecl <| .defnDecl { name := n, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }
  modifyEnv fun env => addNoncomputable env n

/-- the numeral that is the value of the constant `n` -/
def numeral (n : Name) : CommandElabM Nat := do
  match (← getEnv).find? n with
  | some (.defnInfo v) => match v.value with
    | .lit (.natVal x) => return x
    | _ => throwError "{n} is not a numeral"
  | _ => throwError "no definition {n}"

/-- the largest lane (32 bits) of `S`; every lane is below `2 ^ 31`, `one` has 1 in every lane, `full = 2 ^ 31 * one` -/
def top (one full S : Nat) : Nat := Id.run do
  let mut lo := 0
  let mut bit := 1073741824
  for _ in [0:31] do
    if (((2147483648 + (lo + bit - 1)) * one - S) &&& full) != full then lo := lo + bit
    bit := bit / 2
  return lo

/-- the tables of one side -/
structure Side where
  (AL XU XL NU QU : Nat)
  deriving Inhabited

partial def joinN (a : Array Nat) (w i j : Nat) : Nat :=
  if j ≤ i then 0 else if j = i + 1 then a[i]! else let k := (i + j) / 2; joinN a w i k ||| (joinN a w k j) <<< (w * (k - i))

elab "cert_block " t:ident h:ident s:str : command => do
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
    let F := (H >>> (24 * fc * k)) % 2 ^ (24 * fc)
    let lab (i : Nat) : Nat := (F >>> (8 * i)) % 256 / 8 - 1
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

partial def nats (b : ByteArray) (p : Nat) : CommandElabM Unit := do
  if p ≥ b.size then return
  unless b.get! p == 78 do throwError "unknown record at byte {p}"
  let l := (b.get! (p + 1)).toNat
  let q := p + 2 + l
  let n := num b q (q + 4)
  declare natE (String.fromUTF8! (b.extract (p + 2) q)) (mkRawNatLit (num b (q + 4) (q + 4 + n)))
  nats b (q + 4 + n)

elab "nat_block " s:str : command => nats (inflate s.getString.toUTF8 {} ByteArray.empty) 0

end Tammes.CertText
