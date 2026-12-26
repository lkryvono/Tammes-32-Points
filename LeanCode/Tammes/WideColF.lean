import Tammes.WideColFK
import Tammes.WideFoundW

/-! # Soundness of the colour test with a list of faces

`colF_colT`: if the test with the list says `true`, then also `colT`, the test that goes through all pairs of labels: the faces of the list are different, so their sum is at most the
sum of all faces. `FoundP` is the result of one class for an arbitrary hypothesis `P` on the triangulation, for example one from which the prices of the stars follow. -/

noncomputable section
open Finset
namespace Tammes.Wide
open Hull27 Hull27.Atlas CertK

section arith
variable {Q VN c w n : ℕ}

theorem land31 (a : ℕ) : Nat.land a 31 = a % 32 := Nat.and_two_pow_sub_one_eq_mod a 5
theorem fld248 (F : ℕ) : Nat.land (Nat.shiftRight F 2) 248 = 8 * (F / 32 % 32) := by
  have h : ∀ a : ℕ, Nat.land a 248 = 8 * (a / 8 % 32) := by
    intro a
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show Nat.land a 248 = a &&& 248 from rfl, Nat.testBit_and, show (248 : ℕ) = 2 ^ 3 * 31 by norm_num, show 8 * (a / 8 % 32) = 2 ^ 3 * (a / 2 ^ 3 % 2 ^ 5) by norm_num,
      Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, show (31 : ℕ) = 2 ^ 5 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
    by_cases h3 : 3 ≤ i
    · simp [h3, Nat.sub_add_cancel h3, Bool.and_comm]
    · simp [h3]
  rw [h, show Nat.shiftRight F 2 = F / 2 ^ 2 from Nat.shiftRight_eq_div_pow F 2, Nat.div_div_eq_div_mul, show 2 ^ 2 * 8 = 32 by norm_num]

theorem tileF_eq (x y : ℕ) : tileF Q c w x y (Nat.land (Nat.shiftRight w (Nat.add (Nat.mul 32 y) x)) 255) = term Q c w x y := rfl

/-- the pairs `(x, y)` of labels with `x < y`, whose number is below `m` -/
def prs (n m : ℕ) : Finset (ℕ × ℕ) := (Icc 1 n ×ˢ Icc 1 n).filter fun p => p.1 < p.2 ∧ 256 * p.2 + 8 * p.1 < m
def tot (Q c w n m : ℕ) : ℕ := ∑ p ∈ prs n m, term Q c w (8 * p.1) (8 * p.2)

theorem tot_step {x y m : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hy : y ≤ n) (hm : 256 * y + 8 * x < m) :
    tot Q c w n (256 * y + 8 * x) + term Q c w (8 * x) (8 * y) ≤ tot Q c w n m := by
  unfold tot
  have a : (x, y) ∉ prs n (256 * y + 8 * x) := by simp [prs]
  have b := sum_insert (f := fun p : ℕ × ℕ => term Q c w (8 * p.1) (8 * p.2)) a
  rw [Nat.add_comm]
  refine (le_of_eq b.symm).trans ?_
  refine sum_le_sum_of_subset fun p hp => ?_
  rcases mem_insert.mp hp with rfl | hp
  · simp only [prs, mem_filter, mem_product, mem_Icc]; exact ⟨⟨⟨hx, by omega⟩, by omega, hy⟩, hxy, hm⟩
  · simp only [prs, mem_filter, mem_product, mem_Icc] at hp ⊢; exact ⟨hp.1, hp.2.1, by omega⟩

/-- the loop adds at most the terms of different pairs below `m` -/
def LeF (Q c w n : ℕ) (k : KF) : Prop := ∀ F m s, m ≤ 256 * (n + 1) → k F m s ≤ s + tot Q c w n m

theorem faceF_ok (n28 : n ≤ 31) {k : KF} (h : LeF Q c w n k) : LeF Q c w n (faceF Q c w k) := by
  intro F m s hm
  unfold faceF faceF1 faceF2
  rw [land31, fld248]
  set X := F % 32 + 1 with hX
  set Y := F / 32 % 32 with hY
  have hx1 : 1 ≤ X := by omega
  rw [show Nat.mul 8 (Nat.add (F % 32) 1) = 8 * X from rfl, bsel]
  split_ifs with h1
  swap; · omega
  rw [bsel]
  split_ifs with h2
  swap; · omega
  have h1 : X < Y := by have := Nat.ble_eq.mp (show Nat.ble (8 * X + 1) (8 * Y) = true from h1); omega
  have e : Nat.add (Nat.mul 32 (8 * Y)) (8 * X) = 256 * Y + 8 * X := by show 32 * (8 * Y) + 8 * X = _; ring
  have h2 : 256 * Y + 8 * X < m := by rw [e] at h2; exact Nat.ble_eq.mp (show Nat.ble (256 * Y + 8 * X + 1) m = true from h2)
  rw [tileF_eq, e]
  have h5 : Y ≤ n := by omega
  have h4 : 256 * Y + 8 * X ≤ 256 * (n + 1) := by omega
  refine (h _ _ _ h4).trans ?_
  have := tot_step (Q := Q) (c := c) (w := w) hx1 h1 h5 h2
  show s + term Q c w (8 * X) (8 * Y) + _ ≤ _
  omega

theorem dblF_ok {f : KF → KF} (h : ∀ k, LeF Q c w n k → LeF Q c w n (f k)) : ∀ k, LeF Q c w n k → LeF Q c w n (dblF f k) := fun k hk => h _ (h k hk)

theorem facesF_le (n28 : n ≤ 31) (F : ℕ) : facesF Q c w F (256 * (n + 1)) ≤ tot Q c w n (256 * (n + 1)) := by
  have b : LeF Q c w n fun _ _ s => s := fun _ _ s _ => Nat.le_add_right _ _
  have h := dblF_ok (dblF_ok (dblF_ok (dblF_ok (dblF_ok (dblF_ok fun k => faceF_ok (Q := Q) (c := c) (w := w) n28))))) _ b F (256 * (n + 1)) 0 le_rfl
  rwa [Nat.zero_add] at h

theorem tot_eq (n28 : n ≤ 31) : tot Q c w n (256 * (n + 1)) ≤ rows1 Q c w n (8 * 1) := by
  rw [rows1_eq]
  have a : ∀ f : ℕ → ℕ, ∑ x ∈ Icc 1 n, f x = ∑ i ∈ range n, f (1 + i) := fun f => by
    rw [show Icc 1 n = Ico 1 (n + 1) from by ext; simp, sum_Ico_eq_sum_range]; rfl
  unfold tot
  have e : prs n (256 * (n + 1)) = (Icc 1 n ×ˢ Icc 1 n).filter fun p => p.1 < p.2 := by
    ext p; simp only [prs, mem_filter, mem_product, mem_Icc]; constructor
    · rintro ⟨h, h1, _⟩; exact ⟨h, h1⟩
    · rintro ⟨h, h1⟩; exact ⟨h, h1, by omega⟩
  rw [e, sum_filter, sum_product, a]
  refine le_of_eq (sum_congr rfl fun i hi => ?_)
  have hi := mem_range.mp hi
  rw [← sum_filter]
  show ∑ y ∈ (Icc 1 n).filter (1 + i < ·), term Q c w (8 * (1 + i)) (8 * y) = _
  rw [show (Icc 1 n).filter (1 + i < ·) = Ico (1 + i + 1) (n + 1) by ext y; simp only [mem_filter, mem_Icc, mem_Ico]; omega, sum_Ico_eq_sum_range]
  rw [show n + 1 - (1 + i + 1) = n - 1 - i by omega]

/-- if the loop over the vertices says `true`, the sum of the weights is below `r` -/
def LtV (VN c n r : ℕ) (k : ℕ → ℕ → Bool) : Prop := ∀ x s, k (8 * x) s = true → s + ∑ i ∈ range (n + 1 - x), qf VN (col c (8 * (x + i))) < r

theorem vertF_ok {r : ℕ} {k : ℕ → ℕ → Bool} (h : LtV VN c n r k) : LtV VN c n r (vertF VN c (8 * n) r k) := by
  intro x s hs
  unfold vertF at hs
  cases b : Nat.ble (8 * x) (8 * n) with
  | false =>
    rw [b] at hs
    have b : ¬8 * x ≤ 8 * n := fun h => by rw [Nat.ble_eq.mpr h] at b; exact absurd b (by simp)
    rw [show n + 1 - x = 0 by omega]
    exact Nat.ble_eq.mp (show Nat.ble (s + 1) r = true from hs)
  | true =>
    rw [b] at hs
    have b := Nat.ble_eq.mp b
    have := h (x + 1) (s + qf VN (col c (8 * x))) (by rw [show 8 * (x + 1) = 8 * x + 8 by ring]; exact hs)
    rw [show n + 1 - x = (n + 1 - (x + 1)) + 1 by omega, sum_range_succ']
    simp only [Nat.add_zero]
    rw [sum_congr rfl fun i _ => by rw [show x + (i + 1) = x + 1 + i by ring]]
    omega

theorem dblV_ok {r : ℕ} {f : (ℕ → ℕ → Bool) → ℕ → ℕ → Bool} (h : ∀ k, LtV VN c n r k → LtV VN c n r (f k)) : ∀ k, LtV VN c n r k → LtV VN c n r (dblV f k) :=
  fun k hk => h _ (h k hk)

theorem colF_colT (n28 : n ≤ 31) {F : ℕ} (h : colF n Q VN c F w = true) : colT n Q VN c w = true := by
  have b : ∀ r, LtV VN c n r fun _ _ => false := fun _ _ _ h => absurd h (by simp)
  have h := dblV_ok (dblV_ok (dblV_ok (dblV_ok (dblV_ok fun k => vertF_ok)))) _ (b (facesF Q c w F (256 * (n + 1)))) 1 0 h
  rw [Nat.zero_add, show n + 1 - 1 = n by omega, ← vsum_eq] at h
  have h := lt_of_lt_of_le h ((facesF_le n28 F).trans (tot_eq n28))
  unfold colT
  rw [force_eq]
  exact Nat.ble_eq.mpr h
end arith

variable {nv : ℕ} {T : Atlas nv} {Q VN HH nH : ℕ} {V : ℕ → ℤ}

theorem colG_ok (n28 : nv ≤ 28) (r : T.Regular) (sy : symQ Q = true) (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (pr : Prices4 T V (gM4 Q)) (no : Never (hullJ nv HH nH) T) :
    Never (colG nv Q VN HH nH) T := by
  intro d w φ h F
  match d, h with
  | [c, L], h => have h := colF_colT (by omega) (show colF nv Q VN c L w = true from h); rw [colT_ok pr r sy hV F] at h; exact absurd h (by simp)
  | a :: b :: e :: t, h => exact no (a :: b :: e :: t) w φ h F

variable [NeZero nv] {N : List ℕ} {C : Cls}

/-- the check of the stored maps in two parts -/
theorem goodHulls_add {n HH i j : ℕ} : ∀ {k : ℕ}, goodHulls n HH i k = true → goodHulls n HH j (k + i) = true → goodHulls n HH (i + j) k = true := by
  induction i with
  | zero => intro k _ h; rw [Nat.zero_add]; exact h
  | succ i ih =>
    intro k h g
    rw [show i + 1 + j = (i + j) + 1 by omega]
    obtain ⟨h3, h4⟩ := and_iff.mp h
    exact and_iff.mpr ⟨h3, ih h4 (by rw [show k + 1 + i = k + (i + 1) by omega]; exact g)⟩

/-- the result of the search for one class of degrees, for triangulations with the property `P` -/
def FoundP (nv : ℕ) [NeZero nv] (HH nH : ℕ) (P : Atlas nv → Prop) (N : List ℕ) : Prop := ∀ T : Atlas nv, T.Sphere → Linked (relation T) (support (relation T)) →
  (∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) → (∑ v, (T.nbr v).card) + 12 = 6 * nv →
  (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → Counts T N → P T → ∃ l ∈ mapsFrom nv HH 0 nH, ∃ σ, Shows T σ l ∨ Shows T.flip σ l

/-- the prices of the stars that the table `C` states, for triangulations with the property `P` -/
def StarsP (P : Atlas nv → Prop) (C : Cls) (N : List ℕ) : Prop := ∀ T : Atlas nv, T.Regular → (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → Counts T N → P T →
  ∃ s : Fin nv → ℕ, ∑ v, s v ≤ C.B ∧ ∀ v u, T.edge v u → C.sl (T.nbr v).card (T.word v u) ≤ s v ∧ C.sl (T.nbr v).card (T.word v u).reverse ≤ s v

/-- **A searched class** -/
theorem foundP_of {P : Atlas nv → Prop} (hP : ∀ T, P T → Prices4 T V (gM4 Q)) (good : goodHulls nv HH nH 0 = true) (sy : symQ Q = true) (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ))
    (m : C.m = 8 * nv) (n28 : nv ≤ 28) (n4 : 4 ≤ nv) (h : Search nv (colG nv Q VN HH nH) C N) (sl : StarsP P C N) : FoundP nv HH nH P N := by
  intro T sph conn cl deg reg n pp
  have pr := hP T pp
  have r := sph.toRegular
  obtain ⟨s, hs, sv⟩ := sl T r reg n pp
  have I : Input T s C N := ⟨sph, r.pure, conn, reg, n, hs, cl, m, n28, fun v u e => (sv v u e).1, fun v u e => (sv v u e).2⟩
  have rf : (flip T).Regular := flip_regular r r.pure
  obtain ⟨k, hk, h⟩ := list_ok good I.ctx fun a b => h T s I (colG_ok n28 r sy hV pr a) (colG_ok n28 rf sy hV (prices_flip r sy pr) b)
  refine ⟨mapOf nv (hullAt (24 * fc nv) HH k), mem_mapsFrom.mpr ⟨k, hk, by rw [Nat.zero_add]⟩, ?_⟩
  have lb := goodHulls_labs good k hk
  have dt := goodHulls_ok good k (Nat.zero_le _) (by omega)
  rcases h with h | h
  · obtain ⟨σ, h⟩ := shows_of r deg n4 lb dt h
    exact ⟨σ, Or.inl h⟩
  · obtain ⟨σ, h⟩ := shows_of rf deg n4 lb dt h
    exact ⟨σ, Or.inr (by rwa [← flip_eq r])⟩

/-- **A class that the prices exclude without a search** -/
theorem foundP_empty {P : Atlas nv → Prop} (h : ∀ T : Atlas nv, T.Regular → (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → Counts T N → P T → False) : FoundP nv HH nH P N :=
  fun T sph _ _ _ reg n pr => (h T sph.toRegular reg n pr).elim

/-- all classes together: `L` is the list of the classes -/
theorem foundP_all {P : Atlas nv → Prop} {L : List (List ℕ)} (all : ∀ N ∈ L, FoundP nv HH nH P N) (cov : ∀ a b c d, a + b + c + d = nv → 2 * a + b = 12 + d → [a, b, c, d] ∈ L)
    (T : Atlas nv) (sph : T.Sphere) (conn : Linked (relation T) (support (relation T)))
    (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv)
    (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (pr : P T) : ∃ l ∈ mapsFrom nv HH 0 nH, ∃ σ, Shows T σ l ∨ Shows T.flip σ l := by
  obtain ⟨a, b, c, d, e, h1, h2⟩ := cnts_eq deg reg
  exact all _ (e ▸ cov a b c d h1 h2) T sph conn cl deg reg (cnts_ok T) pr

end Tammes.Wide
