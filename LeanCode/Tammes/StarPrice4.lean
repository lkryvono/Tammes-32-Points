import Tammes.WideFaceStar
import Tammes.WideColF

/-! # Prices of stars from prices of tiles, as a statement for a table (worker B)

`starsP_of4`: the checks of `Tammes/FaceStarK.lean` for one class give `StarsP`, the form in which the search takes the prices of the stars. `scale4`: the prices of the tiles times a natural
number (a table that divides a price into three equal parts needs multiples of 3). -/

namespace Tammes.Wide
open Tammes.CertK Hull27 Hull27.Atlas
variable {nv : ℕ}

theorem starsP_of4 {P : Atlas nv → Prop} {X : Cls} {F Q den n0 n1 n2 n3 : ℕ} {V p2 : List ℤ} {W : ℕ → ℤ} (hP : ∀ T, P T → Prices4 T W (gM4 Q)) (hW : ∀ i < 4, V.getD i 0 = W (4 + i))
    (sy : Star4.symOK4 F = true) (fc : Star4.faceOK4 F Q n0 n1 n2 n3 = true) (sc : Star4.starOK4 (ent0 X.t) den F V p2 n0 n1 n2 n3 = true)
    (hb : Star4.bud4 p2 n0 n1 n2 n3 < den * (X.B + 1)) : StarsP P X [n0, n1, n2, n3] := fun T r reg n p => by
  have pr : Prices4 T (fun d => V.getD (d - 4) 0) (gM4 Q) := fun c hc => by
    have e v : V.getD (c v - 4) 0 = W (c v) := by have := hc v; rw [hW _ (by omega)]; congr 1; omega
    simp only [e]; exact hP T p c hc
  obtain ⟨s, h1, h2, h3⟩ := Star4.slack4 r reg n pr sy fc sc hb
  exact ⟨s, h1, fun v u e => ⟨h2 v u e, h3 v u e⟩⟩

theorem scale4 {T : Atlas nv} {W W' : ℕ → ℤ} {Q Q' : ℕ} (k : ℕ) (h : Prices4 T W (gM4 Q)) (hW : ∀ i < 4, W' (4 + i) = k * W (4 + i))
    (hQ : ∀ i < 4096, Q' >>> (32 * i) % 4294967296 = k * (Q >>> (32 * i) % 4294967296)) : Prices4 T W' (gM4 Q') := fun c hc => by
  have e v : W' (c v) = k * W (c v) := by
    have := hc v
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (hc v).1
    rw [hi]; exact hW i (by omega)
  have m (a a' b b' d d' : ℕ) : gM4 Q' a a' b b' d d' = k * gM4 Q a a' b b' d d' := by
    unfold gM4 colP
    have := hQ (4 * 4 * (4 * 4 * (4 * (a % 4) + a' % 4) + (4 * (b % 4) + b' % 4)) + (4 * (d % 4) + d' % 4)) (by omega)
    rw [show cFee 4 Q' (4 * (a % 4) + a' % 4) (4 * (b % 4) + b' % 4) (4 * (d % 4) + d' % 4) = k * cFee 4 Q (4 * (a % 4) + a' % 4) (4 * (b % 4) + b' % 4) (4 * (d % 4) + d' % 4) from this]
    push_cast; ring
  have a := h c hc
  simp only [e, m, ← Finset.mul_sum]
  nlinarith [Int.natCast_nonneg k]

end Tammes.Wide
