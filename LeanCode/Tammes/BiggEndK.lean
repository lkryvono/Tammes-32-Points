module
public import Tammes.BiggKernel
public import Tammes.BigCheck
public import Tammes.WideColFK
public import Tammes.CodeBlocksK

/-! # The tests for the finished states of the search with up to 32 labels (`Init` only)

`JC`: data `[c, F]`: the colours `c` and the faces `F` exclude the map (as `colF` in Tammes/WideColFK.lean; here `F` has the 10 bits `32 (Y - 1) + X - 1` for the dart from the label
`X` to the label `Y`, `X` the least corner, the largest number lowest). Data `[m, P, Q, k]`: the state is the map with the number `k` of a list in blocks of 128 maps with 15 bits for a
triangle (Tammes/CodeBlocksK.lean), or its mirror image (`m = 1`). `P` has the field `8 x` of 16 bits at `16 a` if the label `a = 0..` of the map is the label `x = 1..` of the state,
`Q` has the byte `a` at the address `8 x`. -/

@[expose] public noncomputable section
namespace Tammes.Bigg
open Tammes.Wide (KF dblF dblV vertF lab1 fc)
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight
local infixl:75 " <<' " => Nat.shiftLeft
local notation "by(" w ", " p ")" => Nat.land (Nat.shiftRight w p) 2040
local notation "cl(" c ", " x ")" => Nat.land (Nat.shiftRight c x) 3

/-! ## Colours -/

def tileI (Q c w x y z : Nat) : Nat :=
  Nat.land (Q >>' (32 *' (16 *' (16 *' (4 *' cl(c, x) +' cl(c, by(w, 32 *' y +' z))) +' (4 *' cl(c, y) +' cl(c, by(w, 32 *' z +' x)))) +'
    (4 *' cl(c, z) +' cl(c, by(w, 32 *' x +' y)))))) 4294967295
/-- the tile `x y z` if `x` is less than `z` -/
def tileF (Q c w x y z : Nat) : Nat := Bool.rec (motive := fun _ => Nat) 0 (tileI Q c w x y z) (Nat.blt x z)
def faceF2 (Q c w : Nat) (k : KF) (F m s x y p : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) s (Bool.rec (motive := fun _ => Nat) s (k F p (s +' tileF Q c w x y by(w, p))) (Nat.blt p m)) (Nat.blt x y)
def faceF1 (Q c w : Nat) (k : KF) (F m s x y : Nat) : Nat := faceF2 Q c w k F m s x y (32 *' y +' x)
/-- the next face of the list; `m`: the place of the face before, `s`: the sum so far -/
def faceF (Q c w : Nat) (k : KF) (F m s : Nat) : Nat := faceF1 Q c w k (F >>' 10) m s (8 *' (Nat.land F 31 +' 1)) (Nat.land (F >>' 2) 248 +' 8)
/-- at most 64 faces; the places are below `m = 256 (n + 1)` -/
def facesF (Q c w F m : Nat) : Nat := dblF (dblF (dblF (dblF (dblF (dblF (faceF Q c w)))))) (fun _ _ s => s) F m 0
def colF (n Q VN c F w : Nat) : Bool :=
  dblV (dblV (dblV (dblV (dblV (vertF VN c (8 *' n) (facesF Q c w F (256 *' (n +' 1)))))))) (vertF VN c (8 *' n) (facesF Q c w F (256 *' (n +' 1))) fun _ _ => false) 8 0

/-! ## A map of the list -/

def face1 (w A B C : Nat) : Bool := Nat.beq by(w, 32 *' B +' A) C
local notation "pt(" P ", " a ")" => Nat.land (Nat.shiftRight P a) 65535
/-- the next `n` triangles of `F` are faces of the state -/
def facesC (w P : Nat) (n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih F => and (face1 w pt(P, Nat.land (F <<' 4) 496) pt(P, Nat.land (F >>' 1) 496) pt(P, Nat.land (F >>' 6) 496)) (ih (F >>' 15))) n
/-- the same with the mirror images of the triangles -/
def facesCM (w P : Nat) (n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih F => and (face1 w pt(P, Nat.land (F >>' 1) 496) pt(P, Nat.land (F <<' 4) 496) pt(P, Nat.land (F >>' 6) 496)) (ih (F >>' 15))) n
def perm1 (M Q a p : Nat) : Bool := and (lab1 M p) (Nat.beq (Nat.land (Q >>' p) 255) a)
def permC (M P Q : Nat) (n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun _ ih a => and (perm1 M Q a pt(P, 16 *' a)) (ih (a +' 1))) n
def codJ (n : Nat) (HC : Nat → Nat) (nH : Nat) : List Nat → Nat → Bool
  | [m, P, Q, k], w => and (Nat.blt k nH) (and (permC (8 *' n) P Q n 0)
      (Bool.rec (motive := fun _ => Bool) (facesCM w P (fc n) (CertK.codeB n HC k)) (facesC w P (fc n) (CertK.codeB n HC k)) (Nat.beq m 0)))
  | _, _ => false
def JC (n Q VN : Nat) (HC : Nat → Nat) (nH : Nat) (d : List Nat) (w : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun c t _ => List.rec (motive := fun _ => Bool) false
    (fun F t' _ => List.rec (motive := fun _ => Bool) (colF n Q VN c F w) (fun _ _ _ => codJ n HC nH d w) t') t) d

/-! ## The list: the darts of every map are different, and its labels are below `n` -/

def dartC (a b : Nat) (k : Nat → Bool) (M : Nat) : Bool :=
  and (Nat.beq (Nat.land (M >>' (32 *' a +' b)) 1) 0) (k (Nat.lor M (1 <<' (32 *' a +' b))))
def dartsC (N : Nat) (n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) (fun _ ih F M =>
    and (Nat.blt (Nat.land F 31) N) (and (Nat.blt (Nat.land (F >>' 5) 31) N) (and (Nat.blt (Nat.land (F >>' 10) 31) N)
      (dartC (Nat.land F 31) (Nat.land (F >>' 5) 31) (dartC (Nat.land (F >>' 5) 31) (Nat.land (F >>' 10) 31) (dartC (Nat.land (F >>' 10) 31) (Nat.land F 31)
        (ih (F >>' 15)))) M)))) n
/-- the next `i` maps from the number `k` of the block `H` on are good -/
def goodC (N H : Nat) (i : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun _ ih k => and (dartsC N (fc N) (CertK.codeAt (15 *' Gen.fc N) H k) 0) (ih (k +' 1))) i

end Tammes.Bigg
