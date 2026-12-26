module
public import Tammes.WideColK

/-! # The test of a finished map with stored colours and a stored list of its faces (`Init` only)

The same test as `colT` in `Tammes/WideColK.lean`, three times cheaper: the faces are not searched. `F` has 10 bits for each face, `32 Y + X - 1` for the dart from the
label `X` to the label `Y`, where `X` is the least corner, the largest number lowest. A face counts if `X < Y`, if its number is below the number before (so no face counts twice)
and if `X` is less than the third corner; the list ends with zeros. The state `w` stays an unevaluated term: the kernel finds large numbers by their lowest 64 bits only, and these are
equal for many states. Loops are iterated compositions, because every recursor costs as much as ten operations. -/

@[expose] public noncomputable section
namespace Tammes.Wide
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight
local notation "by(" w ", " p ")" => Nat.land (Nat.shiftRight w p) 255

abbrev KF := Nat → Nat → Nat → Nat
local notation "cl(" c ", " x ")" => Nat.land (Nat.shiftRight c x) 3
/-- `tileQ`, written out: a call of a definition costs more than an operation -/
def tileI (Q c w x y z : Nat) : Nat :=
  Nat.land (Q >>' (32 *' (16 *' (16 *' (4 *' cl(c, x) +' cl(c, by(w, 32 *' y +' z))) +' (4 *' cl(c, y) +' cl(c, by(w, 32 *' z +' x)))) +'
    (4 *' cl(c, z) +' cl(c, by(w, 32 *' x +' y)))))) 4294967295
/-- the tile `x y z` if `x` is less than `z` -/
def tileF (Q c w x y z : Nat) : Nat := Bool.rec (motive := fun _ => Nat) 0 (tileI Q c w x y z) (Nat.blt x z)
def faceF2 (Q c w : Nat) (k : KF) (F m s x y p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) s (Bool.rec (motive := fun _ => Nat) s (k F p (s +' tileF Q c w x y by(w, p))) (Nat.blt p m)) (Nat.blt x y)
def faceF1 (Q c w : Nat) (k : KF) (F m s x y : Nat) : Nat := faceF2 Q c w k F m s x y (32 *' y +' x)
/-- the next face of the list; `m`: the number of the face before, `s`: the sum so far -/
def faceF (Q c w : Nat) (k : KF) (F m s : Nat) : Nat := faceF1 Q c w k (F >>' 10) m s (8 *' (Nat.land F 31 +' 1)) (Nat.land (F >>' 2) 248)
def dblF (f : KF → KF) (k : KF) : KF := f (f k)
/-- at most 64 faces; the numbers are below `m = 256 (n + 1)` -/
def facesF (Q c w F m : Nat) : Nat := dblF (dblF (dblF (dblF (dblF (dblF (faceF Q c w)))))) (fun _ _ s => s) F m 0
/-- the vertices from `x` to `M = 8 n`; at the end the sum is compared with `r` -/
def vertF (VN c M r : Nat) (k : Nat → Nat → Bool) (x s : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Nat.blt s r) (k (x +' 8) (s +' Nat.land (VN >>' (32 *' cl(c, x))) 4294967295)) (Nat.ble x M)
def dblV (f : (Nat → Nat → Bool) → Nat → Nat → Bool) (k : Nat → Nat → Bool) : Nat → Nat → Bool := f (f k)
def colF (n Q VN c F w : Nat) : Bool :=
  dblV (dblV (dblV (dblV (dblV (vertF VN c (8 *' n) (facesF Q c w F (256 *' (n +' 1)))))))) (fun _ _ => false) 8 0
/-- data `[c, F]`: the test with the colours `c` and the faces `F`; other data: the test with the list of maps -/
def colG (n Q VN HH nH : Nat) (d : List Nat) (w : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun c t _ => List.rec (motive := fun _ => Bool) false
    (fun F t' _ => List.rec (motive := fun _ => Bool) (colF n Q VN c F w) (fun _ _ _ => hullJ n HH nH d w) t') t) d

end Tammes.Wide
