import Tammes.MainTree

/-! # A subtree of a tree of boxes with its own copy of the triangulation (worker F) -/

namespace Tammes.CertK

/-- the theorem of a subtree, used in the tree: the codes of the triangulation and the first boxes are equal -/
theorem Into.sub {c0 : ℝ} {N : ℕ} [NeZero N] {F F' X X' : ℕ} {Xs : List ℕ} (hF : F = F') (hX : X = X') (i : Into c0 (triples N F') X' Xs) : Into c0 (triples N F) X Xs := by
  subst hF hX; exact i

end Tammes.CertK
#print axioms Tammes.CertK.Into.sub
