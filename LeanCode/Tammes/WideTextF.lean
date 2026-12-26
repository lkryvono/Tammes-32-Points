module

public meta import Tammes.WideTextW
public meta import Tammes.WideTableW

/-! # Compressed data for searches with stored star prices and stored faces of the finished maps

`packedF "…"`: the records `W` of `packedW` (pending states) and `Y`, a unit. `Y` is the record `X` of `packedW` with another form of the finished states: a byte 3, `2 v` bits with the colours
of the labels `1, …, v`, lowest first, and `v (v - 1) / 2` bits, one for each pair `x < y` of labels, number `(y - 1) (y - 2) / 2 + x - 1`: whether there is a face with the dart from `x` to `y`
whose least label is `x`; the bits are stored as the difference to the finished state before in the same unit. The data for the test `colG` are `[c, F]` (`Tammes/WideColFK.lean`).
A byte 0 or 1 starts a map of the list, as in `packedW`.

`star_tableF C X "…" m rd n4 n5 n6 n7 B`: as `star_tableW`, but the entries of the plain table `X` are stored: 2 bytes for each word in base 4, for the degrees 4, 5, 6, 7.

Not trusted: the kernel checks every theorem about the numerals. -/

public meta section
open Lean Elab Command
namespace Tammes.WideText
open Tammes.Text

def finishedF (b : ByteArray) (v p : Nat) (old : Array Nat) : Nat × Expr × Array Nat := Id.run do
  let g (i : Nat) : Nat := (b.get! i).toNat
  if g p != 3 then
    let (q, e) := finishedW b v p
    return (q, e, old)
  let mut c := 0
  for x in [0:v] do c := c ||| (g (p + 1 + x / 4) >>> (2 * (x % 4)) &&& 3) <<< (8 * (x + 1))
  let q := p + 1 + (v + 3) / 4
  let new := old.mapIdx fun i a => a ^^^ g (q + i)
  let mut F := 0
  for y in [2:v + 1] do
    for x in [1:y] do
      let k := (y - 1) * (y - 2) / 2 + (x - 1)
      if new[k / 8]! >>> (k % 8) &&& 1 == 1 then F := F <<< 10 ||| (32 * y + (x - 1))
  return (q + old.size, finE #[c, F], new)

partial def recordsF (b : ByteArray) (p : Nat) : CommandElabM Unit := do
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
    recordsF b r
  | 89 =>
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
    let mut g := Array.replicate ((v * (v - 1) / 2 + 7) / 8) 0
    for _ in [0:f] do
      let (r', x, g') := finishedF b v r g
      E := E.push x
      r := r'
      g := g'
    declare (mkApp (mkConst ``List [0]) natE) ("s" ++ nm) (natsE S)
    declare (mkApp (mkConst ``List [0]) (mkConst endN)) ("E" ++ nm) (listE (mkConst endN) E)
    recordsF b r
  | _ => throwError "packedF: unknown record at byte {p}"

syntax (name := packedFCmd) "packedF " str : command

@[command_elab packedFCmd] def elabPackedF : CommandElab := fun stx => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  recordsF (inflate s.toUTF8 {} ByteArray.empty) 0

/-- the plain entries of the degree `h` from the stored table; index: digits `1 .. 4` in base 5 -/
def entriesF (P : ByteArray) (h : Nat) : Array Nat := Id.run do
  let mut a : Array Nat := Array.replicate (5 ^ h) 65535
  let off := (4 ^ h - 256) / 3
  for z in [0:4 ^ h] do
    let mut y := z
    let mut i := 0
    let mut p := 1
    for _ in [0:h] do
      i := i + (y % 4 + 1) * p
      y := y / 4
      p := 5 * p
    a := a.set! i ((P.get! (2 * (off + z))).toNat + 256 * (P.get! (2 * (off + z) + 1)).toNat)
  return a

syntax (name := starTableF) "star_tableF " ident ident str num num num num num num num : command
@[command_elab starTableF] def elabStarTableF : CommandElab := fun stx => do
  let nC := stx[1].getId.toString
  let nX := stx[2].getId.toString
  let g (i : Nat) : Nat := stx[i].isNatLit?.getD 0
  let (m, rd, B) := (g 4, g 5, g 10)
  let n := #[g 6, g 7, g 8, g 9]
  let some s := stx[3].isStrLit? | throwUnsupportedSyntax
  let P := inflate s.toUTF8 {} ByteArray.empty
  if P.size != 43520 then throwError "star_tableF: wrong length"
  let ns ← getCurrNamespace
  let xs := (Array.range 4).map fun d => if n[d]! == 0 then #[] else entriesF P (d + 4)
  let rows (h : Nat) := max 1 (5 ^ (h - 5))
  let zero := mkRawNatLit 0
  -- the plain table: 16 bits for each entry, the same row for each status
  let mut st : Seen × Nat := ({}, 0)
  let mut leaf : Std.HashMap Nat Expr := {}
  let mut ks := #[]
  for h in [4:8] do
    for hi in [0:rows h] do
      let mut e := zero
      if n[h - 4]! != 0 then
        let a := xs[h - 4]!
        let mut b := ByteArray.empty
        for i in [3125 * hi:min (3125 * hi + 3125) (5 ^ h)] do
          b := (b.push a[i]!.toUInt8).push (a[i]! >>> 8).toUInt8
        let (e', st') ← rowE nX st b
        e := e'
        st := st'
      for s in [0:4] do
        let q := h % 4 + 4 * s + 16 * hi
        leaf := leaf.insert q e
        ks := ks.push q
  declare (mkConst `Tammes.Wide.Cls) nX (mkApp3 (mkConst `Tammes.Wide.Cls.mk) (mkRawNatLit m) (mkRawNatLit B) (tree leaf (ks.qsort (· < ·)) 0))
  -- the three tables with two lanes
  st := ({}, 0)
  let mut T : Array Expr := #[]
  for t in [0:3] do
    leaf := {}
    for h in [4:8] do
      let no := n[h - 4]! == 0 || (t == 0 && h != rd)
      let x := xs[h - 4]!
      let y := if no then #[] else weigh x B n[rd - 4]! rd t h
      for s in [0:4] do
        let x' := if no then #[] else unknown h s x
        let y' := if no then #[] else unknown h s y
        for hi in [0:rows h] do
          let mut e := zero
          if !no then
            let mut b := ByteArray.empty
            for i in [3125 * hi:min (3125 * hi + 3125) (5 ^ h)] do
              b := ((b.push y'[i]!.toUInt8).push (y'[i]! >>> 8).toUInt8).push 0 |>.push 0
              b := ((b.push x'[i]!.toUInt8).push (x'[i]! >>> 8).toUInt8).push 0 |>.push 0
            let (e', st') ← rowE nC st b
            e := e'
            st := st'
          leaf := leaf.insert (h % 4 + 4 * s + 16 * hi) e
    T := T.push (tree leaf (ks.qsort (· < ·)) 0)
  let c := 2147483647 - B
  declare (mkConst `Tammes.WideW.Cls) nC (mkAppN (mkConst `Tammes.WideW.Cls.mk) #[mkRawNatLit m, mkRawNatLit rd, mkRawNatLit (c + c <<< 32), T[0]!, T[1]!, T[2]!])

end Tammes.WideText
