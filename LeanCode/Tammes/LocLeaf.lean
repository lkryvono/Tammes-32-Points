import Tammes.LocFrame7
import Tammes.MainCases
import Tammes.LocWithin

/-! # Leaves in several parts, and the end of a triangulation from its boxes (worker D) -/

noncomputable section
namespace Tammes.Loc.K
open Real
open scoped RealInnerProductSpace

/-- two parts of the passes, evaluated separately -/
theorem Frame.Goes.trans {F : Frame} {s1 s2 : List Iv} {fin : List Iv → Bool} (a : F.Goes s1 (within s2)) (b : F.Goes s2 fin) : F.Goes s1 fin := by
  intro X Y hX hT hY E hE M hM s hs n2 r
  obtain ⟨st, h, r'⟩ := a hX hT hY hE hM hs n2 r
  exact b hX hT hY hE hM hs n2 (subs_sound h r')

/-- **The end of a triangulation from its boxes**: `last`: every configuration in one of the boxes that are left satisfies `G`. -/
theorem send_of_into {N : ℕ} {c0 c : ℝ} {t M : List (Triple N)} {G : (Fin N → V) → Prop} {B : ℕ} {Xs : List ℕ} (h1 : c0 < 1)
    (same : CertK.Same M t) (h : CertK.rootOK N B = true) (i : CertK.Into c0 t B Xs) (cc : c ≤ c0)
    (last : ∀ B' ∈ Xs, ∀ (Y : Fin N → V) (σ : Equiv.Perm (Fin N)), Sep c Y → CertK.Rz c0 t B' Y σ → G Y) : SEnd c0 c M G := fun Y _ _ _ _ s r m S => by
  obtain ⟨σ', k⟩ := same.start h1 h (s.mono cc) r m S
  obtain ⟨B', hB, σ'', k⟩ := i Y σ' (s.mono cc) k
  exact last B' hB Y σ'' s k

end Tammes.Loc.K
#print axioms Tammes.Loc.K.send_of_into
#print axioms Tammes.Loc.K.Frame.Goes.trans
