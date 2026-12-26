import Tammes.Main

/-! # The search with a vertex of degree 8 (worker E)

`SSearch8`: the search from a vertex of degree 8 (part C). `SSearchD.with8`: if every hull has the degrees 4 to 7, or one vertex of degree 8 and the others 4 to 7, both searches together
are the whole search. -/

namespace Tammes
open Hull27
variable {N : ℕ}

/-- the search from a vertex of degree 8; all other vertices have the degrees 4 to 7 -/
def SSearch8 (c0 : ℝ) (L : List (List (Triple N))) : Prop := ∀ (Y : Fin N → V) (T : Atlas N) (R g : Fin N → Fin N → ℝ),
  Sep c0 Y → IsHull T c0 Y R g → Clique T → ∀ h, (T.nbr h).card = 8 → (∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → ∃ l ∈ L, ∃ σ, Shows T σ l ∨ Shows T.flip σ l

/-- **Both searches together** -/
theorem SSearchD.with8 {c0 : ℝ} {L L8 : List (List (Triple N))} (a : SSearchD c0 4 7 L) (b : SSearch8 c0 L8)
    (deg : ∀ {T : Atlas N} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}, IsHull T c0 Y R g → Sep c0 Y → (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) ∨
      ∃ h, (T.nbr h).card = 8 ∧ ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7)
    (cl : ∀ {T : Atlas N} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}, IsHull T c0 Y R g → Sep c0 Y → Clique T) : SSearch c0 (L ++ L8) := fun Y T R g s H => by
  rcases deg H s with d | ⟨h, h8, d⟩
  · obtain ⟨l, hl, e⟩ := a Y T R g s H d (cl H s)
    exact ⟨l, List.mem_append_left _ hl, e⟩
  · obtain ⟨l, hl, e⟩ := b Y T R g s H (cl H s) h h8 d
    exact ⟨l, List.mem_append_right _ hl, e⟩

end Tammes
