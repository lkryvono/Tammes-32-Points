module
public import Tammes.WideCheck

/-! # Checks of the star table of a class against the prices of the tiles (`Init` only)

`F` has for every degree `h` 16 fields of 32 bits: the field `16 (h - 4) + 4 (i - 4) + (j - 4)` is the fee `R h i j` that a vertex of degree `h` pays for a tile
whose other vertices have the degrees `i, j`, times 6. `P` has the bit `d - 4` if there are vertices of degree `d`. A star with the word `d₀ … dₕ₋₁` pays
`R h d₀ d₁ + R h d₁ d₂ + … + R h dₕ₋₁ d₀`, and its entry in the table, times `den`, must not be larger. -/

@[expose] public noncomputable section
namespace Tammes.Wide
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight

/-- fee, with the codes `0 .. 3` of the degrees -/
def fee (F h i j : Nat) : Nat := Nat.land (F >>' (32 *' (16 *' h +' (4 *' i +' j)))) 4294967295
def pres (P d : Nat) : Bool := Nat.beq (Nat.land (P >>' d) 1) 1
/-- entry for a word without unknown letters -/
def ent0 (t : Tr) (h i : Nat) : Nat := Nat.land (t.get (Nat.land h 3 +' 12 +' 16 *' Nat.div i 3125) >>' (16 *' Nat.mod i 3125)) 65535
/-- all words with `n` more letters: `a` the last letter, `s` the fees so far, `b` the number of the word; `f` the first letter -/
def walk (t : Tr) (den h F P f : Nat) (n : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool) (fun a s b => Nat.ble (den *' ent0 t h b) (s +' fee F (Nat.sub h 4) a f))
    (fun _ ih a s b =>
      let go := fun d => Bool.rec (motive := fun _ => Bool) true (force (s +' fee F (Nat.sub h 4) a d) fun s => force (5 *' b +' (d +' 1)) fun b => ih d s b) (pres P d)
      and (go 0) (and (go 1) (and (go 2) (go 3)))) n
def walks (t : Tr) (den h F P : Nat) : Bool :=
  let go := fun f => Bool.rec (motive := fun _ => Bool) true (walk t den h F P f (Nat.sub h 1) f 0 (f +' 1)) (pres P f)
  and (go 0) (and (go 1) (and (go 2) (go 3)))
def starChk (t : Tr) (den F P : Nat) : Bool :=
  let go := fun h => Bool.rec (motive := fun _ => Bool) true (walks t den (h +' 4) F P) (pres P h)
  and (go 0) (and (go 1) (and (go 2) (go 3)))

/-- the numbers `t d` for the degrees `4 .. 7` -/
def lt (t : List Int) (d : Nat) : Int := t.getD (d - 4) 0
def four (f : Nat → Bool) : Bool := and (f 4) (and (f 5) (and (f 6) (f 7)))
def has (N : List Nat) (d : Nat) : Bool := Nat.blt 0 (N.getD (d - 4) 0)
/-- the fees of the three vertices of a tile are at most `6 (t i + t j + t k - M i j k)` -/
def feeChk (M : Nat → Nat → Nat → Int) (t : List Int) (F P : Nat) (N : List Nat) : Bool :=
  and (four fun d => has N d == pres P (d - 4))
    (four fun i => four fun j => four fun k => or (! (has N i && has N j && has N k)) (and (Nat.beq (fee F (i - 4) (j - 4) (k - 4)) (fee F (i - 4) (k - 4) (j - 4)))
      (decide (((fee F (i - 4) (j - 4) (k - 4) + fee F (j - 4) (k - 4) (i - 4) + fee F (k - 4) (i - 4) (j - 4) : Nat) : Int) ≤ 6 * (lt t i + lt t j + lt t k - M i j k)))))
/-- the budget: `Σ v, (d t d - V d)` -/
def bud (V : Nat → Int) (t : List Int) (N : List Nat) : Int :=
  N.getD 0 0 * (4 * lt t 4 - V 4) + N.getD 1 0 * (5 * lt t 5 - V 5) + N.getD 2 0 * (6 * lt t 6 - V 6) + N.getD 3 0 * (7 * lt t 7 - V 7)

end Tammes.Wide
