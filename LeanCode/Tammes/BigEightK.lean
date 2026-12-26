import Tammes.BigKernel

/-! # The search from a vertex of degree 8, up to 31 labels: the zero tables (kernel part, `Init` only)

The degree of the root is stored as 7. There is no slack condition: all tables are zero, and the streams have no bank step. -/

noncomputable section
namespace Tammes.Big
def cls8 (nv : Nat) : Cls := ⟨Nat.mul 8 nv, 7, 9223231297218904063, .row 0, .row 0, .row 0⟩
/-- no cuts -/
def K8 (_ : List Nat) (_ : Nat) : Bool := false
end Tammes.Big
