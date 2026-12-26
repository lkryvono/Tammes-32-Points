import Tammes.BigCheck
import Tammes.WideColFK
import Tammes.GenBlocksK

/-! # The test for the finished states of the search with up to 31 labels (kernel part)

`JB`: data `[c, F]`: the colours `c` and the faces `F` exclude the map (`colF`, Tammes/WideColFK.lean); data `[m, P, Q, k]`: the state is the map with the number `k` of a list in blocks of
128 maps (Tammes/GenBlocksK.lean) or its mirror image, after the renaming `P` of the labels; `Q` is the inverse of `P`. The darts have the same places in the states of both engines. -/

noncomputable section
namespace Tammes.Big
open Tammes.Wide

def hullJB (n : Nat) (HB : Nat → Nat) (nH : Nat) : List Nat → Nat → Bool
  | [m, P, Q, k], w => and (Nat.blt k nH) (and (perms (Nat.mul 8 n) P Q n 8)
      (Bool.rec (motive := fun _ => Bool) (facesM w P (Wide.fc n) (Tammes.Gen.hullB n HB k)) (faces w P (Wide.fc n) (Tammes.Gen.hullB n HB k)) (Nat.beq m 0)))
  | _, _ => false
def JB (n Q VN : Nat) (HB : Nat → Nat) (nH : Nat) (d : List Nat) (w : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun c t _ => List.rec (motive := fun _ => Bool) false
    (fun F t' _ => List.rec (motive := fun _ => Bool) (colF n Q VN c F w) (fun _ _ _ => hullJB n HB nH d w) t') t) d

end Tammes.Big
