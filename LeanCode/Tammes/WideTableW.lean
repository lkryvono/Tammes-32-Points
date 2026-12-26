module

public meta import Tammes.WideTable

/-! # The star tables of a class for the weighted search as numerals

`star_tableW C X F m rd n4 n5 n6 n7 B den K4 K5 K6 K7` declares the plain table `X : Tammes.Wide.Cls` and the tables `C : Tammes.WideW.Cls`, with the rows `Xr0, …, Cr0, …`.
`F`: a constant, 1024 fields of 32 bits as in `Tammes/FaceStarK.lean`; `K4, …`: the constants `cst` of the degrees. An entry of `X` is `(∑ g - K) / den`, rounded down, at most `B + 1`; `B + 1` for a
word that does not fit into the class. Only the entries for words without unknown letters are stored in `X`. The tables of `C` are made from them by the rule of `derOK` in
`Tammes/WideWKernel.lean`; a word with unknown letters gets the least entry of the words that it can become. Not trusted: the kernel checks the tables (`starOK4`, `derOK`, `tabChk2`). -/

public meta section
open Lean Elab Command
namespace Tammes.WideText
open Tammes.Text

/-- the plain entries of the degree `h`; index: digits `1 .. 4` in base 5, words with other digits get `B + 1` -/
def entriesW (F : Array Nat) (n : Array Nat) (K : Array Nat) (B den h : Nat) : Array Nat := Id.run do
  let mut a : Array Nat := Array.replicate (5 ^ h) (B + 1)
  let D := h - 4
  for z in [0:4 ^ h] do
    let mut c := n.set! D (n[D]! - 1)
    let mut ok := decide (n[D]! > 0)
    let mut l : Array Nat := #[]
    let mut y := z
    let mut i := 0
    let mut p := 1
    for _ in [0:h] do
      let d := y % 4
      y := y / 4
      l := l.push d
      i := i + (d + 1) * p
      p := 5 * p
      if c[d]! == 0 then ok := false
      c := c.set! d (c[d]! - 1)
    if ok then
      let mut s := 0
      for j in [0:h] do
        s := s + F[256 * D + 64 * l[j]! + 16 * l[(j + 1) % h]! + 4 * l[(j + 2) % h]! + l[(j + 3) % h]!]!
      a := a.set! i (min ((s - K[D]!) / den) (B + 1))
  return a

/-- lane 0 of the table `t` for the degree `h` from the plain entries -/
def weigh (x : Array Nat) (B b rd t h : Nat) : Array Nat := Id.run do
  let mut a := x
  let cap (z : Nat) : Nat := min z 65535
  for i in [0:x.size] do
    let v := x[i]!
    let mut k := 0
    let mut y := i
    for _ in [0:h] do
      if y % 5 == rd - 3 then k := k + 1
      y := y / 5
    let e := if v > B then 65535 else if t == 0 then cap (b * v) else if h == rd then 0 else
      if t == 1 then (if k == 0 then 65535 else cap (b * v / k)) else if k == 0 then v else 0
    a := a.set! i e
  return a

/-- the rows of the tables that are declared already -/
abbrev Seen := Std.HashMap (Nat × UInt64) (Array (ByteArray × Expr))

def rowE (nm : String) (st : Seen × Nat) (b : ByteArray) : CommandElabM (Expr × (Seen × Nat)) := do
  let (seen, k) := st
  let key := (b.size, hash b)
  let old := seen.getD key #[]
  match old.find? fun x => x.1.toList == b.toList with
  | some x => return (x.2, st)
  | none =>
    let n := s!"{nm}r{k}"
    declare natE n (mkRawNatLit (num b 0 b.size))
    let e := mkConst ((← getCurrNamespace) ++ Name.mkSimple n)
    return (e, (seen.insert key (old.push (b, e)), k + 1))

syntax (name := starTableW) "star_tableW " ident ident ident num num num num num num num num num num num num : command
@[command_elab starTableW] def elabStarTableW : CommandElab := fun stx => do
  let nC := stx[1].getId.toString
  let nX := stx[2].getId.toString
  let g (i : Nat) : Nat := stx[i].isNatLit?.getD 0
  let (m, rd, B, den) := (g 4, g 5, g 10, g 11)
  let n := #[g 6, g 7, g 8, g 9]
  let K := #[g 12, g 13, g 14, g 15]
  let some (.lit (.natVal F)) := ((← getEnv).find? ((← getCurrNamespace) ++ stx[3].getId)).bind (·.value?) | throwError "star_tableW: no numeral"
  let Fa := (Array.range 1024).map fun i => F >>> (32 * i) &&& 4294967295
  let ns ← getCurrNamespace
  let xs := (Array.range 4).map fun d => if n[d]! == 0 then #[] else entriesW Fa n K B den (d + 4)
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
