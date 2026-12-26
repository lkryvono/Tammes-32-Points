module

public meta import Tammes.WideTextF
public meta import Lean.Compiler.NoncomputableAttr

/-! # Compressed data of the searches with up to 31 labels

`packedB "…"` declares states and units, in the form of `packedW` (Tammes/WideTextW.lean; characters, bits and tokens as in Tammes/GenText.lean):

* `W`, name, 2 bytes `n`, `n` bytes, 8 bytes, 1 byte `m`, `m` times (1 byte `l`, `l` bytes): a pending state, the numbers `w‹name›`, `b‹name›` and the list `h‹name›`;
* `Z`, name, 1 byte `v`, 2 bytes `p`, 2 bytes `e`, `e` states (2 bytes, 2 bytes), 2 bytes `c`, 4 bytes `f`, 4 bytes `t`, `t` tokens, `f` finished states, `c` cuts: a unit, the list
  `s‹name›` of the tokens, `p` in each number, and the list `E‹name›` of its ends: the states, the cuts, the finished states.

The token 36 stands for the next cut. A cut is a byte `k` and `k` numbers with 2 bytes for the length. A finished state is stored as in Tammes/WideTextF.lean.

`star_table4 C "…" m rd n4 n5 n6 n7 B1 B2 B3`: the tables `C : Tammes.Big.Cls` of a class with four conditions. The string holds three plain tables, 2 bytes for each word in base 4, for the
degrees 4, 5, 6, 7. Lane 0: the first table with the weights of the chosen root of degree `rd`; lanes 1, 2, 3: the three tables. A word whose price is above the budget in one table counts as
impossible in all lanes. Not trusted: the kernel checks the tables (`tabChk4`, `der4`) and every theorem about the numerals. -/

public meta section
open Lean Elab Command
namespace Tammes.BigText
open Tammes.Text Tammes.WideText

def endB : Name := `Tammes.Big.End

def store (ty : Expr) (x : String) (v : Expr) : CommandElabM Unit := do
  declare ty x v
  let n := (← getCurrNamespace) ++ Name.mkSimple x
  modifyEnv fun env => addNoncomputable env n

/-- the tokens; `f`, `c`, `e`: numbers of the next finished state, the next cut and the next state that ends elsewhere -/
partial def tokensB (b : ByteArray) (per : Nat) (k p f c e i : Nat) (acc : Nat) (out : Array Nat) : Nat × Array Nat :=
  if k == 0 then (p, if i == 0 then out else out.push acc) else
    let x := (b.get! p).toNat
    let (t, p, f, c, e) :=
      if x < 32 then (8 * x + 1, p + 1, f, c, e)
      else if 128 ≤ x then (2 + 8 * (x - 128) + 256 * (b.get! (p + 1)).toNat, p + 2, f, c, e)
      else if 64 ≤ x then (8 * ((x - 64) / 16) + 256 * (x % 16), p + 1, f, c, e)
      else if x == 32 then (8187, p + 1, f, c, e)
      else if x == 33 then (3 + 8 * f, p + 1, f + 1, c, e)
      else if x == 34 then (3 + 8 * e, p + 1, f, c, e + 1)
      else if x == 36 then (3 + 8 * c, p + 1, f, c + 1, e)
      else (num b (p + 1) (p + 3), p + 3, f, c, e)
    let acc := acc ||| t <<< (13 * i)
    if i + 1 == per then tokensB b per (k - 1) p f c e 0 0 (out.push acc) else tokensB b per (k - 1) p f c e (i + 1) acc out

/-- the end of the other engine as an end of this one -/
def conv (e : Expr) : Expr := mkApp (mkConst (endB ++ `fin)) e.appArg!

partial def recordsB (b : ByteArray) (p : Nat) : CommandElabM Unit := do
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
    recordsB b r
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
      let (r', x, g') := finishedF b v r g
      F := F.push (conv x)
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
    recordsB b r
  | _ => throwError "packedB: unknown record at byte {p}"

syntax (name := packedBCmd) "packedB " str : command

@[command_elab packedBCmd] def elabPackedB : CommandElab := fun stx => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  recordsB (inflate s.toUTF8 {} ByteArray.empty) 0

/-- the lanes of the table `t` for the degree `h`; `xs`: the three plain tables -/
def weigh4 (xs : Array (Array Nat)) (B : Array Nat) (b rd t h : Nat) : Array (Array Nat) := Id.run do
  let n := 5 ^ h
  let mut a : Array (Array Nat) := Array.replicate 4 (Array.replicate n 32767)
  for i in [0:n] do
    let x := xs.map (·[i]!)
    if x[0]! > B[0]! || x[1]! > B[1]! || x[2]! > B[2]! then continue
    let mut k := 0
    let mut y := i
    for _ in [0:h] do
      if y % 5 == rd - 3 then k := k + 1
      y := y / 5
    let z := if t == 0 then b * x[0]! else if h == rd then 0 else if t == 1 then (if k == 0 then 32767 else b * x[0]! / k) else if k == 0 then x[0]! else 0
    a := a.modify 0 (·.set! i (min z 32767))
    for j in [0:3] do a := a.modify (j + 1) (·.set! i x[j]!)
  return a

syntax (name := starTable4) "star_table4 " ident str num num num num num num num num num : command
@[command_elab starTable4] def elabStarTable4 : CommandElab := fun stx => do
  let nC := stx[1].getId.toString
  let some s := stx[2].isStrLit? | throwUnsupportedSyntax
  let g (i : Nat) : Nat := stx[i].isNatLit?.getD 0
  let (m, rd) := (g 3, g 4)
  let n := #[g 5, g 6, g 7, g 8]
  let B := #[g 9, g 10, g 11]
  let P := inflate s.toUTF8 {} ByteArray.empty
  if P.size != 3 * 43520 then throwError "star_table4: wrong length"
  let Ps := (Array.range 3).map fun j => P.extract (43520 * j) (43520 * (j + 1))
  let rows (h : Nat) := max 1 (5 ^ (h - 5))
  let mut st : Seen × Nat := ({}, 0)
  let mut T : Array Expr := #[]
  for t in [0:3] do
    let mut leaf : Std.HashMap Nat Expr := {}
    let mut ks := #[]
    for h in [4:8] do
      let no := n[h - 4]! == 0 || (t == 0 && h != rd)
      let ys := if no then #[] else weigh4 (Ps.map fun P => entriesF P h) B n[rd - 4]! rd t h
      for s in [0:4] do
        let zs := ys.map (unknown h s ·)
        for hi in [0:rows h] do
          let mut e := mkRawNatLit 0
          if !no then
            let mut b := ByteArray.empty
            for i in [3125 * hi:min (3125 * hi + 3125) (5 ^ h)] do
              for j in [0:4] do
                let x := min (zs[j]![i]!) 32767
                b := (b.push x.toUInt8).push (x >>> 8).toUInt8
            let (e', st') ← rowE nC st b
            e := e'
            st := st'
          let q := h % 4 + 4 * s + 16 * hi
          leaf := leaf.insert q e
          ks := ks.push q
    T := T.push (tree leaf (ks.qsort (· < ·)) 0)
  let c := (32767 - B[0]!) + (32767 - B[0]!) <<< 16 + (32767 - B[1]!) <<< 32 + (32767 - B[2]!) <<< 48
  store (mkConst `Tammes.Big.Cls) nC (mkAppN (mkConst `Tammes.Big.Cls.mk) #[mkRawNatLit m, mkRawNatLit rd, mkRawNatLit c, T[0]!, T[1]!, T[2]!])

end Tammes.BigText
