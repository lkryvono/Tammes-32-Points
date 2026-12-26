module
public import Tammes.BigKernel

/-! # The ends of the units of the search with up to 31 labels

A unit ends at first states of other units, at finished states, which a test `J d w` closes with data `d` (as in `Tammes/WideCheck.lean`), or at states with holes that a
test `K d w` closes: no completion of the known part satisfies the inequalities of the configuration (a cut, `Tammes/BigCut*.lean`). -/

@[expose] public noncomputable section
namespace Tammes.Big
open Tammes.Wide
set_option linter.unusedVariables false

inductive End where
  | st (w b : Nat) (hs : List Nat)
  | fin (d : List Nat)
  | cut (d : List Nat)

def isEnd (J K : List Nat → Nat → Bool) (w b : Nat) (hs : List Nat) : End → Bool
  | .st w' b' hs' => and (Nat.beq w w') (and (Nat.beq b b') (eqs hs hs'))
  | .fin d => and (isNil hs) (J d w)
  | .cut d => K d w
def hook (J K : List Nat → Nat → Bool) (E : List End) (i w b : Nat) (hs : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun e _ _ => isEnd J K w b hs e) (List.drop i E)

end Tammes.Big
