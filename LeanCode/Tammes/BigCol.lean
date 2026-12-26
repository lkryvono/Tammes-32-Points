import Tammes.WideColF
import Tammes.BiggEndK

/-! # The colour test with a list of faces, for every way to read a state

`Map3 T rd φ`: the triangulation `T` is stored in a number whose field at the place `p` is `rd p`; the labels are multiplied by 8. `no_col`: the test `faceG`/`vertF` with the
reader `rd` never says `true`. It is used for the search with up to 31 labels (`rd p` is the byte at `p`) and with up to 32 labels (`rd p` is a field of 11 bits, the lowest three 0). -/

noncomputable section
open Finset
namespace Tammes.FinCol
open Hull27 Hull27.Atlas CertK Tammes.Wide

/-- the tile at the dart from the label `x` to the label `y`, if `x` is less than the third corner -/
def tm (rd : ℕ → ℕ) (Q c x y : ℕ) : ℕ :=
  if x < rd (32 * y + x) then qf Q (key (col c x) (col c (rd (32 * y + rd (32 * y + x)))) (col c y) (col c (rd (32 * rd (32 * y + x) + x))) (col c (rd (32 * y + x))) (col c (rd (32 * x + y)))) else 0

/-- one step through the list `F` of faces: `fx F`, `fy F` are the two labels -/
def faceG (rd fx fy : ℕ → ℕ) (Q c : ℕ) (k : KF) (F m s : ℕ) : ℕ :=
  if fx F < fy F then if 32 * fy F + fx F < m then k (F >>> 10) (32 * fy F + fx F) (s + tm rd Q c (fx F) (fy F)) else s else s

section arith
variable {rd fx fy : ℕ → ℕ} {Q VN c n : ℕ}

/-- the pairs `(x, y)` of labels with `x < y`, whose place is below `m` -/
def tot (rd : ℕ → ℕ) (Q c n m : ℕ) : ℕ := ∑ p ∈ prs n m, tm rd Q c (8 * p.1) (8 * p.2)

theorem tot_step {x y m : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hy : y ≤ n) (hm : 256 * y + 8 * x < m) :
    tot rd Q c n (256 * y + 8 * x) + tm rd Q c (8 * x) (8 * y) ≤ tot rd Q c n m := by
  unfold tot
  have a : (x, y) ∉ prs n (256 * y + 8 * x) := by simp [prs]
  have b := sum_insert (f := fun p : ℕ × ℕ => tm rd Q c (8 * p.1) (8 * p.2)) a
  rw [Nat.add_comm]
  refine (le_of_eq b.symm).trans ?_
  refine sum_le_sum_of_subset fun p hp => ?_
  rcases mem_insert.mp hp with rfl | hp
  · simp only [prs, mem_filter, mem_product, mem_Icc]; exact ⟨⟨⟨hx, by omega⟩, by omega, hy⟩, hxy, hm⟩
  · simp only [prs, mem_filter, mem_product, mem_Icc] at hp ⊢; exact ⟨hp.1, hp.2.1, by omega⟩

def LeF (rd : ℕ → ℕ) (Q c n : ℕ) (k : KF) : Prop := ∀ F m s, m ≤ 256 * (n + 1) → k F m s ≤ s + tot rd Q c n m

theorem faceG_ok (hx : ∀ F, ∃ x, 1 ≤ x ∧ fx F = 8 * x) (hy : ∀ F, ∃ y, fy F = 8 * y) {k : KF} (h : LeF rd Q c n k) : LeF rd Q c n (faceG rd fx fy Q c k) := by
  intro F m s hm
  obtain ⟨X, hx1, ex⟩ := hx F
  obtain ⟨Y, ey⟩ := hy F
  unfold faceG
  rw [ex, ey]
  split_ifs with h1 h2
  · have e : 32 * (8 * Y) + 8 * X = 256 * Y + 8 * X := by ring
    rw [e] at h2 ⊢
    refine (h _ _ _ (by omega)).trans ?_
    have := tot_step (rd := rd) (Q := Q) (c := c) hx1 (by omega : X < Y) (by omega : Y ≤ n) h2
    omega
  · omega
  · omega

theorem dblF_ok {f : KF → KF} (h : ∀ k, LeF rd Q c n k → LeF rd Q c n (f k)) : ∀ k, LeF rd Q c n k → LeF rd Q c n (dblF f k) := fun k hk => h _ (h k hk)

theorem facesG_le (hx : ∀ F, ∃ x, 1 ≤ x ∧ fx F = 8 * x) (hy : ∀ F, ∃ y, fy F = 8 * y) (F : ℕ) :
    dblF (dblF (dblF (dblF (dblF (dblF (faceG rd fx fy Q c)))))) (fun _ _ s => s) F (256 * (n + 1)) 0 ≤ tot rd Q c n (256 * (n + 1)) := by
  have b : LeF rd Q c n fun _ _ s => s := fun _ _ s _ => Nat.le_add_right _ _
  have h := dblF_ok (dblF_ok (dblF_ok (dblF_ok (dblF_ok (dblF_ok fun k => faceG_ok (rd := rd) (Q := Q) (c := c) hx hy))))) _ b F (256 * (n + 1)) 0 le_rfl
  rwa [Nat.zero_add] at h

theorem tot_eq (n28 : n ≤ 32) : tot rd Q c n (256 * (n + 1)) = ∑ x ∈ Icc 1 n, ∑ y ∈ (Icc 1 n).filter (x < ·), tm rd Q c (8 * x) (8 * y) := by
  unfold tot
  have e : prs n (256 * (n + 1)) = (Icc 1 n ×ˢ Icc 1 n).filter fun p => p.1 < p.2 := by
    ext p; simp only [prs, mem_filter, mem_product, mem_Icc]; constructor
    · rintro ⟨h, h1, _⟩; exact ⟨h, h1⟩
    · rintro ⟨h, h1⟩; exact ⟨h, h1, by omega⟩
  rw [e, sum_filter, sum_product]
  exact sum_congr rfl fun x _ => (sum_filter _ _).symm

/-- if the loop over the vertices says `true`, the sum of the weights is below `r` -/
theorem vert_lt {r : ℕ} {k : ℕ → ℕ → Bool} (hk : LtV VN c n r k) (h : dblV (dblV (dblV (dblV (dblV (vertF VN c (8 * n) r))))) k 8 0 = true) :
    ∑ x ∈ Icc 1 n, qf VN (col c (8 * x)) < r := by
  have h := dblV_ok (dblV_ok (dblV_ok (dblV_ok (dblV_ok fun k => vertF_ok)))) _ hk 1 0 h
  rwa [Nat.zero_add, ← sum_Ico_eq_sum_range (fun x => qf VN (col c (8 * x))) 1 (n + 1), show Ico 1 (n + 1) = Icc 1 n from by ext; simp [Nat.lt_succ_iff]] at h
theorem ltV_false {r : ℕ} : LtV VN c n r fun _ _ => false := fun _ _ h => absurd h (by simp)
end arith

variable {nv : ℕ} {T : Atlas nv} {rd fx fy : ℕ → ℕ} {Q VN c : ℕ} {φ : ℕ → Fin nv}

/-- the triangulation `T` is stored in the fields `rd` -/
structure Map3 (T : Atlas nv) (rd : ℕ → ℕ) (φ : ℕ → Fin nv) : Prop where
  inj : ∀ x y, lb nv x → lb nv y → φ x = φ y → x = y
  onto : ∀ v, ∃ x, lb nv x ∧ φ x = v
  edge : ∀ x y, lb nv x → lb nv y → (T.edge (φ x) (φ y) ↔ rd (32 * (8 * y) + 8 * x) ≠ 0)
  tri : ∀ x y, lb nv x → lb nv y → rd (32 * (8 * y) + 8 * x) ≠ 0 → ∃ z, lb nv z ∧ rd (32 * (8 * y) + 8 * x) = 8 * z ∧ T.Tri (φ x) (φ y) (φ z)

theorem Map3.sum {M : Type*} [AddCommMonoid M] (F : Map3 T rd φ) (f : Fin nv → M) : ∑ v, f v = ∑ x ∈ Icc 1 nv, f (φ x) := by
  symm
  refine sum_nbij φ (fun _ _ => mem_univ _) (fun x hx y hy e => F.inj x y (mem_Icc.mp hx) (mem_Icc.mp hy) e) (fun v _ => ?_) fun _ _ => rfl
  obtain ⟨x, hx, e⟩ := F.onto v
  exact ⟨x, mem_Icc.mpr hx, e⟩

theorem Map3.labels (F : Map3 T rd φ) : ∃ L : Fin nv → ℕ, (∀ v, lb nv (L v) ∧ φ (L v) = v) ∧ ∀ x, lb nv x → L (φ x) = x := by
  choose L hL using F.onto
  exact ⟨L, hL, fun x hx => F.inj _ _ (hL _).1 hx (hL _).2⟩

open scoped Classical in
/-- **The prices bound the sum over the tiles.** -/
theorem Map3.price {V : ℕ → ℤ} (F : Map3 T rd φ) (pr : Prices4 T V (gM4 Q)) (r : T.Regular) (sy : symQ Q = true) (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) :
    ∑ x ∈ Icc 1 nv, ∑ y ∈ (Icc 1 nv).filter (x < ·), tm rd Q c (8 * x) (8 * y) ≤ ∑ x ∈ Icc 1 nv, qf VN (col c (8 * x)) := by
  obtain ⟨L, hL, Lφ⟩ := F.labels
  have inj : Function.Injective L := fun a b h => by rw [← (hL a).2, h, (hL b).2]
  set κ : Fin nv → ℕ := fun v => col c (8 * L v) with hκ
  have k4 : ∀ v, κ v < 4 := fun v => col_lt _ _
  -- the fields of the state
  have third : ∀ x y, lb nv x → lb nv y → T.edge (φ x) (φ y) → rd (32 * (8 * y) + 8 * x) = 8 * L (T.turn (φ x) (φ y)) := by
    intro x y hx hy e
    obtain ⟨z, hz, e1, t⟩ := F.tri x y hx hy ((F.edge x y hx hy).mp e)
    rw [e1, t.a.next, Lφ z hz]
  have val : ∀ x y, lb nv x → lb nv y → tm rd Q c (8 * x) (8 * y) = if T.edge (φ x) (φ y) ∧ x < L (T.turn (φ x) (φ y)) then dartQ T Q κ (φ x) (φ y) else 0 := by
    intro x y hx hy
    unfold tm
    by_cases e : T.edge (φ x) (φ y)
    swap
    · rw [if_neg (by tauto : ¬(T.edge (φ x) (φ y) ∧ _)), not_not.mp fun h => e ((F.edge x y hx hy).mpr h), if_neg (by omega)]
    have k := r.corner e
    obtain ⟨hz, ez⟩ := hL (T.turn (φ x) (φ y))
    set z := L (T.turn (φ x) (φ y)) with hz'
    rw [third x y hx hy e, ← hz']
    have b : (8 * x < 8 * z) = (x < z) := propext ⟨fun h => by omega, fun h => by omega⟩
    simp only [b, e, true_and]
    split_ifs with lt
    swap; · rfl
    unfold dartQ
    have e1 : T.edge (φ z) (φ y) := by rw [ez]; exact r.rev k.b.edge
    have e2 : T.edge (φ x) (φ z) := by rw [ez]; exact r.rev k.c.edge
    rw [third z y hz hy e1, third x z hx hz e2, third y x hy hx (r.rev e), ez]
    rw [hκ]; simp only [Lφ x hx, Lφ y hy]; rfl
  -- the sum over the tiles
  have s1 : ∑ x ∈ Icc 1 nv, ∑ y ∈ (Icc 1 nv).filter (x < ·), tm rd Q c (8 * x) (8 * y) =
      ∑ v, ∑ u ∈ T.nbr v, if L v < L u ∧ L v < L (T.turn v u) then dartQ T Q κ v u else 0 := by
    rw [F.sum]
    refine sum_congr rfl fun x hx => ?_
    have hx : lb nv x := mem_Icc.mp hx
    rw [show T.nbr (φ x) = univ.filter (T.edge (φ x)) by ext; simp [mem_nbr], sum_filter, sum_filter, F.sum]
    refine sum_congr rfl fun y hy => ?_
    have hy : lb nv y := mem_Icc.mp hy
    rw [val _ y hx hy, Lφ _ hx, Lφ y hy]
    by_cases e : T.edge (φ x) (φ y) <;> by_cases l : x < y <;> simp [e, l]
  have s2 : ∑ x ∈ Icc 1 nv, qf VN (col c (8 * x)) = ∑ v, qf VN (κ v) := by
    rw [F.sum]
    refine sum_congr rfl fun x hx => ?_
    rw [hκ]; simp only [Lφ x (mem_Icc.mp hx)]
  -- the prices
  have P := pr (fun v => 4 + κ v) fun v => ⟨by omega, by have := k4 v; show 4 + κ v ≤ 7; omega⟩
  have g : ∀ v u, gM4 Q (4 + κ v) (4 + κ (T.turn (T.turn v u) u)) (4 + κ u) (4 + κ (T.turn v (T.turn v u))) (4 + κ (T.turn v u)) (4 + κ (T.turn u v)) = -(dartQ T Q κ v u : ℤ) :=
    fun v u => gM4_eq Q ⟨k4 _, k4 _, k4 _, k4 _, k4 _, k4 _⟩
  simp only [g, hV _ (k4 _), sum_neg_distrib] at P
  have l := least sy k4 r L inj
  rw [← s1] at l
  have P : (3 * ∑ v, (qf VN (κ v) : ℤ)) ≥ ∑ v, ∑ u ∈ T.nbr v, (dartQ T Q κ v u : ℤ) := by linarith
  have P : ∑ v, ∑ u ∈ T.nbr v, dartQ T Q κ v u ≤ 3 * ∑ v, qf VN (κ v) := by exact_mod_cast P
  rw [l, ← s2] at P
  omega

/-- **The colours exclude a finished map.** -/
theorem no_col {V : ℕ → ℤ} (n28 : nv ≤ 32) (F : Map3 T rd φ) (pr : Prices4 T V (gM4 Q)) (r : T.Regular) (sy : symQ Q = true) (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ))
    (hx : ∀ F, ∃ x, 1 ≤ x ∧ fx F = 8 * x) (hy : ∀ F, ∃ y, fy F = 8 * y) {G : ℕ} {k : ℕ → ℕ → Bool}
    (hk : LtV VN c nv (dblF (dblF (dblF (dblF (dblF (dblF (faceG rd fx fy Q c)))))) (fun _ _ s => s) G (256 * (nv + 1)) 0) k)
    (h : dblV (dblV (dblV (dblV (dblV (vertF VN c (8 * nv) (dblF (dblF (dblF (dblF (dblF (dblF (faceG rd fx fy Q c)))))) (fun _ _ s => s) G (256 * (nv + 1)) 0)))))) k 8 0 = true) :
    False := by
  have h := vert_lt hk h
  have a := facesG_le (rd := rd) (Q := Q) (c := c) (n := nv) hx hy G
  rw [tot_eq n28] at a
  have b := F.price (c := c) pr r sy hV
  omega

end Tammes.FinCol
