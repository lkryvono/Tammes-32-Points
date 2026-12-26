import N32.LrB0

/-! # 32 points: the 40 boxes at the ends of the tree of the reference lie in its neighbourhood (worker D, written by work/d/ends3.py)

The boxes are those of work/F/n32/zero/0.json, in the labels of `faces`. -/

noncomputable section
namespace N32
open Tammes Tammes.Loc.K N32.Lr

/-- the boxes -/
def ends : List ℕ := ends0

theorem ends_near : ∀ B ∈ ends, Good B :=
  all0

/-- **`near` from the tree of boxes**: `into0` is the theorem about the tree, its boxes at the end have to be among `ends`. -/
theorem near_of {B : ℕ} {Xs : List ℕ} (root : CertK.rootOK 32 B = true) (into0 : CertK.Into c0 faces B Xs) (h : ∀ X ∈ Xs, X ∈ ends) :
    ∀ c : ℝ, c ≤ 793616614871352 / 10 ^ 15 → SNear c0 c edges faces prod (11953 / 1000000) := fun c hc =>
  have cc : c ≤ chi := hc.trans (by unfold chi; norm_num)
  near_of_into' (by unfold c0; norm_num) (CertK.Same.refl _) root into0 (c_le_c0 hc) fun B hB Y σ s r => ends_near B (h B hB) Y σ (s.mono cc) r

end N32
end
#print axioms N32.near_of
