module
public import Tammes.WideCheck

/-! # The test of a finished map with stored colours (`Init` only)

`Q` has 4096 fields of 32 bits: the field with the six digits `a a' b b' c c'` (base 4, first digit highest) is `- M` for a tile whose corners have the colours
`a, b, c` and whose three neighbour tiles have the colours `a', b', c'` at the vertices opposite to these corners. `VN` has 4 fields of 32 bits, `- V` of the colours. The
colour of the label `x` is the byte `x` of `c`. A finished state `w` is excluded if the sum of `- M` over its tiles is above the sum of `- V` over its vertices.
All labels are multiplied by 8, as in `Tammes/WideKernel.lean`; every tile is counted at its least label. -/

@[expose] public noncomputable section
namespace Tammes.Wide
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight
local notation "by(" w ", " p ")" => Nat.land (Nat.shiftRight w p) 255

/-- `f e`, after `e` is computed -/
def fN (e : Nat) (f : Nat → Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun n _ => f n) (Nat.add e 1)
def qf (Q i : Nat) : Nat := Nat.land (Q >>' (32 *' i)) 4294967295
def col (c x : Nat) : Nat := Nat.land (c >>' x) 3
def key (a a' b b' c c' : Nat) : Nat := 16 *' (16 *' (4 *' a +' a') +' (4 *' b +' b')) +' (4 *' c +' c')
/-- the tile `x y z` -/
def tileQ (Q c w x y z : Nat) : Nat :=
  qf Q (key (col c x) (col c by(w, 32 *' y +' z)) (col c y) (col c by(w, 32 *' z +' x)) (col c z) (col c by(w, 32 *' x +' y)))
def term (Q c w x y : Nat) : Nat := fN by(w, 32 *' y +' x) fun z => Bool.rec (motive := fun _ => Nat) 0 (tileQ Q c w x y z) (Nat.blt x z)
/-- the tiles `x y' z` with least label `x`, for `n` labels `y'` from `y` on -/
def row1 (Q c w x : Nat) (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ ih y => term Q c w x y +' fN (y +' 8) ih) n
/-- the tiles whose least label is one of the last `n` labels, which start at `x` -/
def rows1 (Q c w : Nat) (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun m ih x => row1 Q c w x m (x +' 8) +' fN (x +' 8) ih) n
def vsum (VN c : Nat) (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ ih x => qf VN (col c x) +' fN (x +' 8) ih) n
def colT (n Q VN c w : Nat) : Bool := force w fun w => Nat.blt (vsum VN c n 8) (rows1 Q c w n 8)
/-- data `[c]`: the test with the colours `c`; other data: the test with the list of maps -/
def colJ (n Q VN HH nH : Nat) (d : List Nat) (w : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun c t _ => List.rec (motive := fun _ => Bool) (colT n Q VN c w) (fun _ _ _ => hullJ n HH nH d w) t) d

/-- `f i` for all `i < n` -/
def al (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) true (fun n ih => and (f n) ih) n
/-- the fields of `Q` do not change if the corners are turned or if two corners are exchanged; `p, q, r < 16` -/
def symQ (Q : Nat) : Bool :=
  al 16 fun p => al 16 fun q => al 16 fun r => force (qf Q (16 *' (16 *' p +' q) +' r)) fun x =>
    and (Nat.beq (qf Q (16 *' (16 *' q +' r) +' p)) x) (Nat.beq (qf Q (16 *' (16 *' q +' p) +' r)) x)

end Tammes.Wide
