module

public meta import Tammes.BigText

/-! # Compressed data of the searches with up to 32 labels

`packedG "…"` declares states and units as `packedB` of Tammes/BigText.lean does, for the engine of Tammes/BiggKernel.lean. Differences: the bytes of a state and of its holes are those of the
new layout, the tokens of a split and of the bank hold the label minus 1, and a finished state is
* `3`, `(v + 3) / 4` bytes with the colours, the difference of the faces to the finished state before: the data `[c, F]` with 10 bits `32 (y - 1) + x - 1` for a face
  (written so that the lowest 64 bits differ from map to map: this halves the price of the test), or
* 1 byte `m`, 2 bytes `k`, `v` bytes: the map number `k` of the list, byte `a` = the label of the state for the vertex `a` of the map: the data `[m, P, Q, k]` of Tammes/BiggEndK.lean.
Not trusted: every theorem about the numerals is checked by the kernel. -/

public meta section
open Lean Elab Command
namespace Tammes.BigText
open Tammes.Text Tammes.WideText

/-- the end with the data `d` -/
def finG (d : Array Nat) : Expr := mkApp (mkConst (endB ++ `fin)) (natsE d)

def finishedG (b : ByteArray) (v p : Nat) (old : Array Nat) : Nat × Expr × Array Nat := Id.run do
  let g (i : Nat) : Nat := (b.get! i).toNat
  if g p != 3 then
    let mut P := 0
    let mut Q := 0
    for a in [0:v] do
      let x := g (p + 3 + a)
      P := P ||| (8 * x) <<< (16 * a)
      Q := Q ||| a <<< (8 * x)
    return (p + 3 + v, finG #[g p, P, Q, g (p + 1) + 256 * g (p + 2)], old)
  let mut c := 0
  for x in [0:v] do c := c ||| (g (p + 1 + x / 4) >>> (2 * (x % 4)) &&& 3) <<< (8 * (x + 1))
  let q := p + 1 + (v + 3) / 4
  let new := old.mapIdx fun i a => a ^^^ g (q + i)
  let mut F := 0
  for y in [2:v + 1] do
    for x in [1:y] do
      let k := (y - 1) * (y - 2) / 2 + (x - 1)
      if new[k / 8]! >>> (k % 8) &&& 1 == 1 then F := F <<< 10 ||| (32 * (y - 1) + (x - 1))
  -- the kernel finds a stored number by its lowest 64 bits: different for every map (unused bits of the colours; 64 bits below the faces, shifted away by the kernel)
  let e := F % 18446744073709551557
  c := c ||| e % 251 ||| (e % 61) <<< 10 ||| (e % 59) <<< 18
  let F' := mkApp2 (mkConst ``Nat.shiftRight) (mkRawNatLit (F <<< 64 ||| e)) (mkRawNatLit 64)
  let cons (x y : Expr) := mkApp3 (mkConst ``List.cons [0]) natE x y
  return (q + old.size, mkApp (mkConst (endB ++ `fin)) (cons (mkRawNatLit c) (cons F' (mkApp (mkConst ``List.nil [0]) natE))), new)

partial def recordsG (b : ByteArray) (p : Nat) : CommandElabM Unit := do
  if p ≥ b.size then return
  let l := (b.get! (p + 1)).toNat
  let nm := String.fromUTF8! (b.extract (p + 2) (p + 2 + l))
  let q := p + 2 + l
  let ns ← getCurrNamespace
  match (b.get! p).toNat with
  | 87 =>
    let n := num b q (q + 2)
    let r := q + 2 + n
    store natE ("w" ++ nm) (mkRawNatLit (num b (q + 2) r))
    store natE ("b" ++ nm) (mkRawNatLit (num b r (r + 8)))
    let mut hs := #[]
    let mut r := r + 9
    for _ in [0:(b.get! (r - 1)).toNat] do
      let k := (b.get! r).toNat
      hs := hs.push (num b (r + 1) (r + 1 + k))
      r := r + 1 + k
    store (mkApp (mkConst ``List [0]) natE) ("h" ++ nm) (natsE hs)
    recordsG b r
  | 90 =>
    let v := (b.get! q).toNat
    let q := q + 1
    let per := num b q (q + 2)
    let e := num b (q + 2) (q + 4)
    let mut E := #[]
    let mut r := q + 4
    for _ in [0:e] do
      let m := s!"{num b r (r + 2)}_{num b (r + 2) (r + 4)}"
      let c (x : String) := mkConst (ns ++ Name.mkSimple (x ++ m))
      E := E.push (mkApp3 (mkConst (endB ++ `st)) (c "w") (c "b") (c "h"))
      r := r + 4
    let c := num b r (r + 2)
    let f := num b (r + 2) (r + 6)
    let t := num b (r + 6) (r + 10)
    let (r', S) := tokensB b per t (r + 10) (e + c) e 0 0 0 #[]
    r := r'
    let mut g := Array.replicate ((v * (v - 1) / 2 + 7) / 8) 0
    let mut F := #[]
    for _ in [0:f] do
      let (r', x, g') := finishedG b v r g
      F := F.push x
      r := r'
      g := g'
    for _ in [0:c] do
      let k := (b.get! r).toNat
      r := r + 1
      let mut d := #[]
      for _ in [0:k] do
        let l := num b r (r + 2)
        d := d.push (num b (r + 2) (r + 2 + l))
        r := r + 2 + l
      E := E.push (mkApp (mkConst (endB ++ `cut)) (natsE d))
    store (mkApp (mkConst ``List [0]) natE) ("s" ++ nm) (natsE S)
    store (mkApp (mkConst ``List [0]) (mkConst endB)) ("E" ++ nm) (listE (mkConst endB) (E ++ F))
    recordsG b r
  | _ => throwError "packedG: unknown record at byte {p}"

syntax (name := packedGCmd) "packedG " str : command

@[command_elab packedGCmd] def elabPackedG : CommandElab := fun stx => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  recordsG (inflate s.toUTF8 {} ByteArray.empty) 0

end Tammes.BigText
