import Tammes.WideShow
import Tammes.WidePrice
import Tammes.WideRoot
import Tammes.WideUnit

/-! # The result of one class

`Found nv HH nH V M N`: every triangulation of the sphere with degrees `4 .. 7`, in which every 3-cycle is a tile, with the numbers `N` of vertices of degree `4, 5, 6, 7` and with
valid prices is a map of the list, or its mirror image is. -/

noncomputable section
open Finset
namespace Tammes.Wide
open Hull27 Hull27.Atlas

def Found (nv : ℕ) [NeZero nv] (HH nH : ℕ) (V : ℕ → ℤ) (M : ℕ → ℕ → ℕ → ℤ) (N : List ℕ) : Prop := ∀ T : Atlas nv, T.Sphere → Linked (relation T) (support (relation T)) →
  (∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) → (∑ v, (T.nbr v).card) + 12 = 6 * nv →
  (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → Counts T N → Prices T V M → ∃ l ∈ mapsFrom nv HH 0 nH, ∃ σ, Shows T σ l ∨ Shows T.flip σ l

theorem flip_eq {nv : ℕ} {T : Atlas nv} (r : T.Regular) : flip T = T.flip := by
  show (⟨T.edge, fun x y => T.turn y x⟩ : Atlas nv) = ⟨fun x u => T.edge u x, fun x u => T.turn u x⟩
  congr 1; funext x u; exact propext ⟨r.rev, r.rev⟩

variable {nv : ℕ} [NeZero nv] {HH nH : ℕ} {V : ℕ → ℤ} {M : ℕ → ℕ → ℕ → ℤ} {N : List ℕ} {C : Cls} {ts : List ℤ} {den F P : ℕ}

theorem found_of (good : goodHulls nv HH nH 0 = true) (h : Search nv (hullJ nv HH nH) C N) (fc : feeChk M ts F P N = true) (sc : starChk C.t den F P = true)
    (hb : 6 * bud V ts N < den * (C.B + 1)) (m : C.m = 8 * nv) (n28 : nv ≤ 28) (n4 : 4 ≤ nv) : Found nv HH nH V M N :=
  fun T sph conn cl deg reg n pr => by
    have := (h.hulls good).shows good n4 (input_of reg n fc sph conn cl pr sc hb m n28) deg
    rwa [flip_eq sph.toRegular] at this

theorem found_empty (fc : feeChk M ts F P N = true) (hb : bud V ts N < 0) : Found nv HH nH V M N :=
  fun _ sph _ _ _ reg n pr => (no_budget reg n fc sph.toRegular pr hb).elim

/-- the numbers of the vertices of degree `4 .. 7` -/
def cnts (T : Atlas nv) : List ℕ := [4, 5, 6, 7].map fun k => (univ.filter fun v => (T.nbr v).card = k).card
omit [NeZero nv] in
theorem cnts_ok (T : Atlas nv) : Counts T (cnts T) := fun k h4 h7 => by
  obtain rfl | rfl | rfl | rfl : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  all_goals rfl
omit [NeZero nv] in
/-- Euler: the four numbers in terms of two of them -/
theorem cnts_eq {T : Atlas nv} (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) :
    ∃ a b c d, cnts T = [a, b, c, d] ∧ a + b + c + d = nv ∧ 2 * a + b = 12 + d := by
  have h1 : ∑ v : Fin nv, (1 : ℤ) = ((cnts T).getD 0 0 : ℕ) * 1 + ((cnts T).getD 1 0 : ℕ) * 1 + ((cnts T).getD 2 0 : ℕ) * 1 + ((cnts T).getD 3 0 : ℕ) * 1 :=
    (cnts_ok T).sum reg fun _ => 1
  have h2 : ∑ v, ((T.nbr v).card : ℤ) = ((cnts T).getD 0 0 : ℕ) * 4 + ((cnts T).getD 1 0 : ℕ) * 5 + ((cnts T).getD 2 0 : ℕ) * 6 + ((cnts T).getD 3 0 : ℕ) * 7 :=
    (cnts_ok T).sum reg fun k => k
  refine ⟨(cnts T).getD 0 0, (cnts T).getD 1 0, (cnts T).getD 2 0, (cnts T).getD 3 0, rfl, ?_⟩
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  have deg : ∑ v, ((T.nbr v).card : ℤ) + 12 = 6 * nv := by exact_mod_cast deg
  omega

/-- all classes together: `L` is the list of the classes -/
theorem found_all {L : List (List ℕ)} (all : ∀ N ∈ L, Found nv HH nH V M N) (cov : ∀ a b c d, a + b + c + d = nv → 2 * a + b = 12 + d → [a, b, c, d] ∈ L)
    (T : Atlas nv) (sph : T.Sphere) (conn : Linked (relation T) (support (relation T)))
    (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv)
    (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (pr : Prices T V M) : ∃ l ∈ mapsFrom nv HH 0 nH, ∃ σ, Shows T σ l ∨ Shows T.flip σ l := by
  obtain ⟨a, b, c, d, e, h1, h2⟩ := cnts_eq deg reg
  exact all _ (e ▸ cov a b c d h1 h2) T sph conn cl deg reg (cnts_ok T) pr

end Tammes.Wide
