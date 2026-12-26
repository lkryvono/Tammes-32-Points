module

public meta import Tammes.GenText

/-! # The star table of a class as numerals

`star_table C0 m F P den B` declares the constant `C0 : Cls`, with the rows `C0r0, C0r1, …`. `F`, `P`: the fees and the degrees that occur, as in `Tammes/WidePriceK.lean`. An entry is the
payment of the star divided by `den` (rounded down, at most `B + 1`); a word with unknown letters gets the least entry of the words that it can become. Like `packed` this program only
writes numerals and is not trusted: the kernel checks the table (`tabChk`, `starChk`). -/

public meta section
open Lean Elab Command
namespace Tammes.WideText
open Tammes.Text

/-- all entries of the degree `h` for the status `st` (bit 0: vertices of degree 4 are left, bit 1: of degree 7) -/
def entries (F P den B h : Nat) : Array Nat := Id.run do
  let fee (i j : Nat) : Nat := F >>> (32 * (16 * (h - 4) + 4 * i + j)) &&& 4294967295
  let W := (Array.range 16).map fun k => fee (k / 4) (k % 4)
  let mut a : Array Nat := Array.replicate (5 ^ h) 65535
  let p5 := (Array.range (h + 1)).map fun j => 5 ^ j
  -- words without unknown letters: `z` in base 4
  for z in [0:4 ^ h] do
    let mut y := z
    let mut i := 0
    let mut ok := true
    let mut s := 0
    let l0 := z % 4
    let mut l := l0
    for j in [0:h] do
      let d := y % 4
      y := y / 4
      i := i + (d + 1) * p5[j]!
      if P >>> d &&& 1 == 0 then ok := false
      if j > 0 then s := s + W[4 * l + d]!
      l := d
    s := s + W[4 * l + l0]!
    a := a.set! i (if ok then min (s / den) (B + 1) else B + 1)
  return a
def unknown (h st : Nat) (a0 : Array Nat) : Array Nat := Id.run do
  let mut a := a0
  for j in [0:h] do
    let p := 5 ^ j
    for u in [0:5 ^ (h - 1 - j)] do
      for v in [0:p] do
        let i := 5 * p * u + v
        let mut m := min a[i + 2 * p]! a[i + 3 * p]!
        if st &&& 1 != 0 then m := min m a[i + p]!
        if st &&& 2 != 0 then m := min m a[i + 4 * p]!
        a := a.set! i m
  return a

partial def tree (leaf : Std.HashMap Nat Expr) (ks : Array Nat) (sh : Nat) : Expr :=
  let r := leaf.get! ks[0]!
  if ks.all fun k => leaf.get! k == r then mkApp (mkConst `Tammes.Wide.Tr.row) r else
    let a := ks.filter fun k => k >>> sh &&& 1 == 0
    let b := ks.filter fun k => k >>> sh &&& 1 == 1
    let a' := if a.isEmpty then b else a
    let b' := if b.isEmpty then a else b
    mkApp2 (mkConst `Tammes.Wide.Tr.node) (tree leaf a' (sh + 1)) (tree leaf b' (sh + 1))

syntax (name := starTable) "star_table " ident num num num num num : command
@[command_elab starTable] def elabStarTable : CommandElab := fun stx => do
  let nm := stx[1].getId.toString
  let g (i : Nat) : Nat := stx[i].isNatLit?.getD 0
  let (m, F, P, den, B) := (g 2, g 3, g 4, g 5, g 6)
  let ns ← getCurrNamespace
  let mut seen : Std.HashMap (Nat × UInt64) (Array (ByteArray × Expr)) := {}
  let mut leaf : Std.HashMap Nat Expr := {}
  let mut ks := #[]
  let mut k := 0
  for h in [4:8] do
    if P >>> (h - 4) &&& 1 == 0 then
      -- no vertex of this degree: the entries are never used
      for st in [0:4] do for hi in [0:max 1 (5 ^ (h - 5))] do ks := ks.push (h % 4 + 4 * st + 16 * hi)
      continue
    let a0 := entries F P den B h
    for st in [0:4] do
      let a := unknown h st a0
      for hi in [0:max 1 (5 ^ (h - 5))] do
        let mut b := ByteArray.empty
        for i in [3125 * hi:min (3125 * hi + 3125) (5 ^ h)] do
          let x := a[i]!
          b := (b.push x.toUInt8).push (x >>> 8).toUInt8
        let key := (b.size, hash b)
        let old := seen.getD key #[]
        let e ← match old.find? fun x => x.1.toList == b.toList with
          | some x => pure x.2
          | none =>
            let n := s!"{nm}r{k}"
            declare natE n (mkRawNatLit (num b 0 b.size))
            k := k + 1
            let e := mkConst (ns ++ Name.mkSimple n)
            seen := seen.insert key (old.push (b, e))
            pure e
        let q := h % 4 + 4 * st + 16 * hi
        leaf := leaf.insert q e
        ks := ks.push q
  -- zeros for the degrees that do not occur
  for q in ks do if !leaf.contains q then leaf := leaf.insert q (mkRawNatLit 0)
  declare (mkConst `Tammes.Wide.Cls) nm (mkApp3 (mkConst `Tammes.Wide.Cls.mk) (mkRawNatLit m) (mkRawNatLit B) (tree leaf (ks.qsort (· < ·)) 0))

end Tammes.WideText
