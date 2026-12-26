import Tammes.MainCase

/-! # Optimality when several triangulations lead to the reference

23 points: the hull of an optimal configuration has several possible triangulations (the free point can be moved, and some facets are almost coplanar). So the
search leaves a list `Ms` of triangulations, and for each of them `SEnd` has to be proved: the triangulation leads to the conclusion `G`. An excluded triangulation
(`SOut`) and a triangulation with a neighbourhood (`SNears` and local uniqueness) are the two ways to prove `SEnd`. -/

namespace Tammes
open Hull27
open scoped RealInnerProductSpace

variable {N : ℕ} {c0 c : ℝ} {M : List (Triple N)} {G : (Fin N → V) → Prop}

/-- every configuration with inner products at most `c` whose triangulation is `M` has the property `G` -/
def SEnd (c0 c : ℝ) (M : List (Triple N)) (G : (Fin N → V) → Prop) : Prop :=
  ∀ (Y : Fin N → V) (T : Atlas N) (R g : Fin N → Fin N → ℝ) (σ : Equiv.Perm (Fin N)), Sep c Y → T.Regular → Metric T c0 Y R g → Shows T σ M → G Y

theorem SOut.toEnd (h : SOut c0 M) (hc : c ≤ c0) : SEnd c0 c M G := fun Y T R g σ s r m sh => absurd sh (h Y T R g σ (s.mono hc) r m)

theorem SNears.toEnd {E : List (Fin N × Fin N)} {ps : List (Fin N → Fin N → ℝ)} {del : ℝ} (h : SNears c0 c E M ps del)
    (u : ∀ p ∈ ps, ∀ Y : Fin N → V, Sep c Y → Near E M p del Y → G Y) (comp : ∀ (Y : Fin N → V) (τ : Equiv.Perm (Fin N)), G (Y ∘ τ) → G Y) :
    SEnd c0 c M G := fun Y T R g σ s r m sh => by
  obtain ⟨τ, p, hp, n⟩ := h Y T R g σ s r m sh
  exact comp Y τ (u p hp _ (s.comp τ) n)

/-- **Optimality.** `Ms`: all triangulations that the search leaves. The search (`SSearch`) speaks about all hull triangulations, without assumptions about
degrees or 3-cycles. -/
theorem end_of_cases {Ms : List (List (Triple N))} (none : SNone (N + 1) c0) (hull : SHull N c0) (search : SSearch c0 Ms)
    (fin : ∀ M ∈ Ms, SEnd c0 c M G) (hc : c ≤ c0) {Y : Fin N → V} (hY : Sep c Y) : G Y := by
  have h0 := hY.mono hc
  obtain ⟨T, R, g, m⟩ := hull Y h0 (sat_of_no_more none h0)
  obtain ⟨l, hl, σ, s | s⟩ := search Y T R g h0 m
  · exact fin l hl Y T R g σ hY m.sphere.toRegular m.toMetric s
  · exact fin l hl Y _ _ _ σ hY m.sphere.toRegular.flip (m.toMetric.flip m.sphere.toRegular) s

end Tammes
#print axioms Tammes.end_of_cases
