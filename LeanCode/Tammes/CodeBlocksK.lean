module

public import Tammes.CertKernel
public import Tammes.GenCheck

/-! # A long list of triangulations in blocks of 128, 15 bits for each triangle (worker F), Init only

For 32 vertices the bytes `8 (a + 1)` of `Gen.hullAt` do not suffice. Here a triangulation is stored as the code of `CertKernel` (5 bits for a label, labels from 0).
`HC b` holds the triangulations `128 b, …, 128 b + 127`. `allC`: every pair (number in the block, certificate) of the list is accepted. -/

@[expose] public noncomputable section
namespace Tammes.CertK
open FaceK (force and2)
set_option linter.unusedVariables false

/-- the code with the number `i` in the block `H`, `bt = 15 (2 N - 4)` bits each -/
def codeAt (bt H i : Nat) : Nat := Nat.land (Nat.shiftRight H (Nat.mul bt i)) (Nat.sub (Nat.shiftLeft 1 bt) 1)
/-- the code with the number `k` of the list -/
def codeB (N : Nat) (HC : Nat → Nat) (k : Nat) : Nat := codeAt (Nat.mul 15 (Gen.fc N)) (HC (Nat.shiftRight k 7)) (Nat.land k 127)
def allC (T : Tb) (N H : Nat) (l : List (Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => and2 (one T N (codeAt (Nat.mul 15 (Gen.fc N)) H x.1) x.2) ih) l

end Tammes.CertK
