import Tammes.WideCol
import Tammes.WideFound

/-! # The result of one class with prices for four colours

`Found4 nv HH nH V M N` is `Found` with the hypothesis `Prices4 T V M`. The test of the search is `colJ`: a finished map is excluded by stored colours, or it is a map of the list. -/

noncomputable section
open Finset
namespace Tammes.Wide
open Hull27 Hull27.Atlas CertK

section
variable {nv : ℕ} {T : Atlas nv} {Q VN HH nH : ℕ} {V : ℕ → ℤ}

/-- a sum over the darts does not change if the darts are reversed -/
theorem sum_rev {A : Type*} [AddCommMonoid A] (r : T.Regular) (f : Fin nv → Fin nv → A) : ∑ x, ∑ u ∈ T.nbr x, f u x = ∑ x, ∑ u ∈ T.nbr x, f x u :=
  sum_comm' fun x y => by simp only [mem_univ, true_and, and_true, mem_nbr]; exact ⟨r.rev, r.rev⟩

/-- the prices hold for the mirror image -/
theorem prices_flip (r : T.Regular) (sy : symQ Q = true) (pr : Prices4 T V (gM4 Q)) : Prices4 (flip T) V (gM4 Q) := by
  intro c hc
  refine (pr c hc).trans (le_of_eq ?_)
  rw [← sum_rev r]
  refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
  show gM4 Q (c u) (c (T.turn (T.turn u x) x)) (c x) (c (T.turn u (T.turn u x))) (c (T.turn u x)) (c (T.turn x u)) =
    gM4 Q (c x) (c (T.turn u (T.turn u x))) (c u) (c (T.turn (T.turn u x) x)) (c (T.turn u x)) (c (T.turn x u))
  have g : ∀ v, ∃ k < 4, c v = 4 + k := fun v => ⟨c v - 4, by have := hc v; omega, by have := hc v; omega⟩
  obtain ⟨a1, h1, e1⟩ := g u
  obtain ⟨a2, h2, e2⟩ := g (T.turn (T.turn u x) x)
  obtain ⟨a3, h3, e3⟩ := g x
  obtain ⟨a4, h4, e4⟩ := g (T.turn u (T.turn u x))
  obtain ⟨a5, h5, e5⟩ := g (T.turn u x)
  obtain ⟨a6, h6, e6⟩ := g (T.turn x u)
  rw [e1, e2, e3, e4, e5, e6, gM4_eq Q ⟨h1, h2, h3, h4, h5, h6⟩, gM4_eq Q ⟨h3, h4, h1, h2, h5, h6⟩, (symQ_ok sy ⟨h1, h2, h3, h4, h5, h6⟩).2]

theorem colJ_ok (r : T.Regular) (sy : symQ Q = true) (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (pr : Prices4 T V (gM4 Q)) (no : Never (hullJ nv HH nH) T) :
    Never (colJ nv Q VN HH nH) T := by
  intro d w φ h F
  match d, h with
  | [c], h => have h : colT nv Q VN c w = true := h; rw [colT_ok pr r sy hV F] at h; exact absurd h (by simp)
  | a :: b :: t, h => exact no (a :: b :: t) w φ h F
end

variable {nv : ℕ} [NeZero nv] {HH nH Q VN : ℕ} {V : ℕ → ℤ} {N : List ℕ} {C : Cls}

def Found4 (nv : ℕ) [NeZero nv] (HH nH : ℕ) (V : ℕ → ℤ) (Q : ℕ) (N : List ℕ) : Prop := ∀ T : Atlas nv, T.Sphere → Linked (relation T) (support (relation T)) →
  (∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) → (∑ v, (T.nbr v).card) + 12 = 6 * nv →
  (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → Counts T N → Prices4 T V (gM4 Q) → ∃ l ∈ mapsFrom nv HH 0 nH, ∃ σ, Shows T σ l ∨ Shows T.flip σ l

/-- **A searched class** -/
theorem found4_of (good : goodHulls nv HH nH 0 = true) (sy : symQ Q = true) (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (m : C.m = 8 * nv) (n28 : nv ≤ 28) (n4 : 4 ≤ nv)
    (h : Search nv (colJ nv Q VN HH nH) C N)
    (sl : ∀ T : Atlas nv, T.Regular → (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → Counts T N → Prices4 T V (gM4 Q) → ∃ s : Fin nv → ℕ, ∑ v, s v ≤ C.B ∧
      ∀ v u, T.edge v u → C.sl (T.nbr v).card (T.word v u) ≤ s v ∧ C.sl (T.nbr v).card (T.word v u).reverse ≤ s v) : Found4 nv HH nH V Q N := by
  intro T sph conn cl deg reg n pr
  have r := sph.toRegular
  obtain ⟨s, hs, sv⟩ := sl T r reg n pr
  have I : Input T s C N := ⟨sph, r.pure, conn, reg, n, hs, cl, m, n28, fun v u e => (sv v u e).1, fun v u e => (sv v u e).2⟩
  have rf : (flip T).Regular := flip_regular r r.pure
  obtain ⟨k, hk, h⟩ := list_ok good I.ctx fun a b => h T s I (colJ_ok r sy hV pr a) (colJ_ok rf sy hV (prices_flip r sy pr) b)
  refine ⟨mapOf nv (hullAt (24 * fc nv) HH k), mem_mapsFrom.mpr ⟨k, hk, by rw [Nat.zero_add]⟩, ?_⟩
  have lb := goodHulls_labs good k hk
  have dt := goodHulls_ok good k (Nat.zero_le _) (by omega)
  rcases h with h | h
  · obtain ⟨σ, h⟩ := shows_of r deg n4 lb dt h
    exact ⟨σ, Or.inl h⟩
  · obtain ⟨σ, h⟩ := shows_of rf deg n4 lb dt h
    exact ⟨σ, Or.inr (by rwa [← flip_eq r])⟩

/-- **A class with negative budget** -/
theorem found4_empty (h : ∀ T : Atlas nv, T.Regular → (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → Counts T N → Prices4 T V (gM4 Q) → False) : Found4 nv HH nH V Q N :=
  fun T sph _ _ _ reg n pr => (h T sph.toRegular reg n pr).elim

/-- all classes together: `L` is the list of the classes -/
theorem found4_all {L : List (List ℕ)} (all : ∀ N ∈ L, Found4 nv HH nH V Q N) (cov : ∀ a b c d, a + b + c + d = nv → 2 * a + b = 12 + d → [a, b, c, d] ∈ L)
    (T : Atlas nv) (sph : T.Sphere) (conn : Linked (relation T) (support (relation T)))
    (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv)
    (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (pr : Prices4 T V (gM4 Q)) : ∃ l ∈ mapsFrom nv HH 0 nH, ∃ σ, Shows T σ l ∨ Shows T.flip σ l := by
  obtain ⟨a, b, c, d, e, h1, h2⟩ := cnts_eq deg reg
  exact all _ (e ▸ cov a b c d h1 h2) T sph conn cl deg reg (cnts_ok T) pr

end Tammes.Wide
