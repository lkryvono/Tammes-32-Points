module

public meta import Tammes.GenText

/-! # Compressed data of the weighted searches

`packedW "…"` is the command `packed` of `Tammes/GenText.lean` with these records (names, numbers, tokens as there):

* `W`, name, 2 bytes `n`, `n` bytes, 8 bytes, 1 byte `m`, `m` times (1 byte `l`, `l` bytes): a pending state, the numbers `w‹name›`, `b‹name›` and the list `h‹name›`;
* `X`, name, 1 byte `v`, 2 bytes `p`, 2 bytes `e`, `e` states (2 bytes, 2 bytes), 4 bytes `f`, 4 bytes `t`, `t` tokens, `f` finished states: a unit, as the record `U`.

A finished state is a byte `m` and, for `m < 2`, 2 bytes `k` and `v` bytes as in the record `U`; for `m = 2` it has `2 v` bits, the colours of the labels `1, …, v`, lowest first, and the data are
one number with a byte for each label. Not trusted: the kernel checks every theorem about the numerals. -/

public meta section
open Lean Elab Command
namespace Tammes.WideText
open Tammes.Text

def endN : Name := `Tammes.Wide.End
def finE (l : Array Nat) : Expr := mkApp (mkConst (endN ++ `fin)) (natsE l)

def finishedW (b : ByteArray) (v p : Nat) : Nat × Expr := Id.run do
  let g (i : Nat) : Nat := (b.get! i).toNat
  if g p == 2 then
    let mut c := 0
    for x in [0:v] do c := c ||| (g (p + 1 + x / 4) >>> (2 * (x % 4)) &&& 3) <<< (8 * (x + 1))
    return (p + 1 + (v + 3) / 4, finE #[c])
  let mut P := 0
  let mut Q := 0
  for x in [1:v + 1] do
    let y := g (p + 2 + x)
    if y != 0 then
      P := P ||| (8 * y) <<< (8 * x)
      Q := Q ||| (8 * x) <<< (8 * y)
  return (p + 3 + v, finE #[g p, P, Q, num b (p + 1) (p + 3)])

partial def recordsW (b : ByteArray) (p : Nat) : CommandElabM Unit := do
  if p ≥ b.size then return
  let l := (b.get! (p + 1)).toNat
  let nm := String.fromUTF8! (b.extract (p + 2) (p + 2 + l))
  let q := p + 2 + l
  let ns ← getCurrNamespace
  match (b.get! p).toNat with
  | 87 =>
    let n := num b q (q + 2)
    let r := q + 2 + n
    declare natE ("w" ++ nm) (mkRawNatLit (num b (q + 2) r))
    declare natE ("b" ++ nm) (mkRawNatLit (num b r (r + 8)))
    let mut hs := #[]
    let mut r := r + 9
    for _ in [0:(b.get! (r - 1)).toNat] do
      let k := (b.get! r).toNat
      hs := hs.push (num b (r + 1) (r + 1 + k))
      r := r + 1 + k
    declare (mkApp (mkConst ``List [0]) natE) ("h" ++ nm) (natsE hs)
    recordsW b r
  | 88 =>
    let v := (b.get! q).toNat
    let q := q + 1
    let per := num b q (q + 2)
    let e := num b (q + 2) (q + 4)
    let mut E := #[]
    let mut r := q + 4
    for _ in [0:e] do
      let m := s!"{num b r (r + 2)}_{num b (r + 2) (r + 4)}"
      let c (x : String) := mkConst (ns ++ Name.mkSimple (x ++ m))
      E := E.push (mkApp3 (mkConst (endN ++ `st)) (c "w") (c "b") (c "h"))
      r := r + 4
    let f := num b r (r + 4)
    let t := num b (r + 4) (r + 8)
    let (r', S) := tokens b per t (r + 8) e 0 0 0 #[]
    r := r'
    for _ in [0:f] do
      let (r', x) := finishedW b v r
      E := E.push x
      r := r'
    declare (mkApp (mkConst ``List [0]) natE) ("s" ++ nm) (natsE S)
    declare (mkApp (mkConst ``List [0]) (mkConst endN)) ("E" ++ nm) (listE (mkConst endN) E)
    recordsW b r
  | _ => throwError "packedW: unknown record at byte {p}"

syntax (name := packedWCmd) "packedW " str : command

@[command_elab packedWCmd] def elabPackedW : CommandElab := fun stx => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  recordsW (inflate s.toUTF8 {} ByteArray.empty) 0

end Tammes.WideText
