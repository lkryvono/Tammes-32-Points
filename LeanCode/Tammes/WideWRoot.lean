import Tammes.WideWUnit
import Tammes.WideRoot

/-! # A searched class: the choice of the root, and the tables of the checker from the plain table of the class

`X` is a table with one entry for every word, with the slack function `s`. For a vertex `v0` of the degree `d` of the root let `sW` be the weighted slack: `b` times
the slack of `v0`; for a neighbour `v` of `v0` of another degree the part `b / k` of its slack, if it has `k` neighbours of degree `d`; the slack of the vertices of other
degrees that have no neighbour of degree `d`. The mean of the weighted sums over the `b` vertices of degree `d` is at most the sum of all slacks, so some `v0` has a
weighted sum within the budget (`pick`). The search starts there. -/

noncomputable section
namespace Tammes.WideW
open Tammes.Wide Tammes.Packed
variable {nv : ℕ}
open Finset Hull27 Hull27.Atlas
open scoped Classical

variable {T : Atlas nv} {N : List ℕ} {X : Wide.Cls} {C : Cls} {d : ℕ}

/-! ## The choice of the root -/

/-- number of neighbours of degree `d` -/
def kd (T : Atlas nv) (d : ℕ) (v : Fin nv) : ℕ := ((T.nbr v).filter fun u => deg T u = d).card
def sW (T : Atlas nv) (d : ℕ) (s : Fin nv → ℕ) (b : ℕ) (v0 v : Fin nv) : ℕ :=
  if v = v0 then b * s v else if deg T v = d then 0 else if T.edge v v0 then b * s v / kd T d v else if kd T d v = 0 then s v else 0

theorem pick (s : Fin nv → ℕ) {b : ℕ} (hb : num T d = b) (b0 : 0 < b) : ∃ v0, deg T v0 = d ∧ ∑ v, sW T d s b v0 v ≤ ∑ v, s v := by
  set S := univ.filter (deg T · = d) with hS
  have cS : S.card = b := by rw [← hb, num]
  have one : ∀ v, ∑ v0 ∈ S, sW T d s b v0 v ≤ b * s v := by
    intro v
    by_cases e : deg T v = d
    · have : ∀ v0 ∈ S, sW T d s b v0 v = if v = v0 then b * s v else 0 := fun v0 _ => by unfold sW; rw [if_pos e]
      rw [sum_congr rfl this, sum_ite_eq, if_pos (by simp [hS, e])]
    have ne : ∀ v0 ∈ S, v ≠ v0 := fun v0 h f => e (by rw [f]; exact (mem_filter.mp h).2)
    by_cases k : kd T d v = 0
    · have : ∀ v0 ∈ S, sW T d s b v0 v = s v := fun v0 h => by
        have : ¬T.edge v v0 := fun e => by
          have := card_eq_zero.mp k
          exact notMem_empty v0 (this ▸ mem_filter.mpr ⟨mem_nbr.mpr e, (mem_filter.mp h).2⟩)
        unfold sW; rw [if_neg (ne v0 h), if_neg e, if_neg this, if_pos k]
      rw [sum_congr rfl this, sum_const, cS, smul_eq_mul]
    · have : ∀ v0 ∈ S, sW T d s b v0 v = if T.edge v v0 then b * s v / kd T d v else 0 := fun v0 h => by
        unfold sW; rw [if_neg (ne v0 h), if_neg e, if_neg k]
      rw [sum_congr rfl this, ← sum_filter, sum_const, smul_eq_mul]
      have : S.filter (T.edge v) = (T.nbr v).filter fun u => deg T u = d := by
        ext u; simp only [hS, mem_filter, mem_univ, true_and, mem_nbr]; exact and_comm
      rw [this]; exact Nat.mul_div_le _ _
  have all : ∑ v0 ∈ S, ∑ v, sW T d s b v0 v ≤ ∑ _v0 ∈ S, ∑ v, s v := by
    rw [sum_comm, sum_const, cS, smul_eq_mul, mul_sum]
    exact sum_le_sum fun v _ => one v
  obtain ⟨v0, h, le⟩ := exists_le_of_sum_le (card_pos.mp (by omega)) all
  exact ⟨v0, (mem_filter.mp h).2, le⟩

/-- the number of the letters `d` in the word of a star -/
theorem word_count (cap : Wide.Cap T) (r : T.Regular) {v u : Fin nv} (e : T.edge v u) : (T.word v u).count d = kd T d v := by
  have im : ((T.nbr v).filter fun x => deg T x = d) = ((range (T.nbr v).card).filter fun i => deg T (T.ringAt v u i) = d).image (T.ringAt v u) := by
    conv_lhs => rw [← Atlas.ringAt_image r e]
    rw [filter_image]
  rw [kd, im, card_image_of_injOn ((Atlas.ringAt_injOn r e).mono (by intro x hx; exact mem_coe.mpr (mem_filter.mp hx).1)), card_filter, ← count_sum]
  have len := word_length cap v u
  refine sum_congr (by rw [len, cap.deg]) fun i hi => ?_
  have hi : i < (T.word v u).length := by rw [len, cap.deg]; exact mem_range.mp hi
  rw [List.getD_eq_getElem _ _ hi]
  simp only [Atlas.word, List.getElem_map, List.getElem_range, cap.deg]

/-! ## The entries for known words -/

/-- weighted value and plain value -/
def vec (x a : ℕ) : ℕ → ℕ := fun j => if j = 0 then x else a

theorem lane_pk {f : ℕ → ℕ} (hf : ∀ j < 2, f j < 65536) {j : ℕ} (hj : j < 2) : lane (pk f) (2 * j) = f j := by
  have h := slot_packSum 32 2 f (fun j hj => (hf j hj).trans (by norm_num)) j hj
  rw [slot_eq] at h
  have m : pk f / 2 ^ (32 * j) % 2 ^ 32 % 65536 = f j % 65536 := congrArg (· % 65536) h
  rw [Nat.mod_mod_of_dvd _ (by norm_num), Nat.mod_eq_of_lt (hf j hj)] at m
  rw [lane, show 16 * (2 * j) = 32 * j by ring]; exact m

theorem pk_vec (x a : ℕ) : Nat.add x (Nat.shiftLeft a 32) = pk (vec x a) := by
  rw [show ∀ x k, Nat.shiftLeft x k = x * 2 ^ k from fun x k => Nat.shiftLeft_eq x k]
  simp only [pk, packSum, sum_range_succ, range_zero, sum_empty, vec]
  norm_num

theorem leq2_ok {ε : ℕ → ℕ} {x a : ℕ} (hε : ∀ j < 2, ε j < 65536) (hx : x < 65536) (ha : a < 65536)
    (h : leq2 (pk ε) x (Nat.shiftLeft a 32) = true) : ∀ j < 2, ε j ≤ vec x a j := by
  intro j hj
  unfold leq2 at h
  rw [pk_vec, M2_eq, G2_eq] at h
  have := half_ok h hj
  rwa [lane_pk hε hj, lane_pk (fun j _ => by unfold vec; split_ifs <;> assumption) hj] at this

theorem ent2_eq (t : Tr) {h : ℕ} (h4 : 4 ≤ h) (h7 : h ≤ 7) (i : ℕ) : ent2 t (192 + 8 * h) (8 * i) = pk fun j => tabVal2 t 3 h i j := by
  have eh : Nat.land (Nat.shiftRight (192 + 8 * h) 3) 3 = h % 4 := by interval_cases h <;> rfl
  unfold ent2
  rw [eh, land_M2]
  refine packSum_congr _ _ fun j _ => ?_
  unfold tabVal2
  show Nat.shiftRight (t.get (h % 4 + 12 + 16 * (8 * i / 25000))) (8 * (8 * i % 25000)) / _ % _ = _
  rw [show 8 * i / 25000 = i / 3125 by omega, show 8 * (8 * i % 25000) = 64 * (i % 3125) by omega,
    show ∀ a k, Nat.shiftRight a k = a / 2 ^ k from fun a k => Nat.shiftRight_eq_div_pow a k, Nat.div_div_eq_div_mul, ← pow_add]
theorem ent3_eq (t : Tr) {h : ℕ} (h4 : 4 ≤ h) (h7 : h ≤ 7) (i : ℕ) : ent3 t (192 + 8 * h) (8 * i) = tabVal t 3 h i := by
  have eh : Nat.land (Nat.shiftRight (192 + 8 * h) 3) 3 = h % 4 := by interval_cases h <;> rfl
  unfold ent3 tabVal
  rw [eh]
  show Nat.land (Nat.shiftRight (t.get (h % 4 + 12 + 16 * (8 * i / 25000))) (2 * (8 * i % 25000))) 65535 = _
  rw [show 8 * i / 25000 = i / 3125 by omega, show 2 * (8 * i % 25000) = 8 * (2 * (i % 3125)) by omega, shr]
  exact Nat.and_two_pow_sub_one_eq_mod _ 16
theorem tabVal2_lt (t : Tr) (st h i j : ℕ) : tabVal2 t st h i j < 65536 := Nat.mod_lt _ (by norm_num)
theorem tabVal_lt (t : Tr) (st h i : ℕ) : tabVal t st h i < 65536 := Nat.mod_lt _ (by norm_num)

theorem inc_eq (r j : ℕ) : inc r j = if r = j then 1 else 0 := by
  unfold inc
  rw [show ∀ (b : Bool) (t e : ℕ), Bool.rec (motive := fun _ => ℕ) e t b = if b = true then t else e from fun b t e => by cases b <;> rfl, nbeq]
  simp only [decide_eq_true_eq]

theorem walk_ok {f : ℕ → ℕ → Bool} (d4 : 4 ≤ d) : ∀ (l : List ℕ) (Q k : ℕ), (∀ p ∈ l, 4 ≤ p ∧ p ≤ 7) → walk (d - 3) f l.length Q k = true →
    f (l.foldl (fun a p => p - 3 + 5 * a) Q) (k + l.count d) = true
  | [], Q, k, _, h => h
  | p :: l, Q, k, hl, h => by
    have h : and (walk (d - 3) f l.length (5 * Q + 1) (k + inc (d - 3) 1)) (and (walk (d - 3) f l.length (5 * Q + 2) (k + inc (d - 3) 2))
      (and (walk (d - 3) f l.length (5 * Q + 3) (k + inc (d - 3) 3)) (walk (d - 3) f l.length (5 * Q + 4) (k + inc (d - 3) 4)))) = true := h
    obtain ⟨h1, h⟩ := and_iff.mp h
    obtain ⟨h2, h⟩ := and_iff.mp h
    obtain ⟨h3, h4⟩ := and_iff.mp h
    have hr : ∀ x ∈ l, 4 ≤ x ∧ x ≤ 7 := fun x hx => hl x (by simp [hx])
    have p47 := hl p (by simp)
    have key : walk (d - 3) f l.length (5 * Q + (p - 3)) (k + inc (d - 3) (p - 3)) = true := by
      obtain rfl | rfl | rfl | rfl : p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
      exacts [h1, h2, h3, h4]
    have := walk_ok d4 l _ _ hr key
    rw [List.foldl_cons, Nat.add_comm (p - 3), List.count_cons]
    rw [inc_eq] at this
    rw [show k + (l.count d + if (p == d) = true then 1 else 0) = k + (if d - 3 = p - 3 then 1 else 0) + l.count d by
      simp only [beq_iff_eq]; split_ifs <;> omega]
    exact this

theorem cap16_lt (z : ℕ) : cap16 z < 65536 := by
  unfold cap16
  rw [show ∀ (b : Bool) (t e : ℕ), Bool.rec (motive := fun _ => ℕ) e t b = if b = true then t else e from fun b t e => by cases b <;> rfl, nble]
  split_ifs with h
  · have := of_decide_eq_true h; omega
  · norm_num
theorem cap16_le (z : ℕ) : cap16 z ≤ z := by
  unfold cap16
  rw [show ∀ (b : Bool) (t e : ℕ), Bool.rec (motive := fun _ => ℕ) e t b = if b = true then t else e from fun b t e => by cases b <;> rfl, nble]
  split_ifs with h
  · exact le_rfl
  · have : ¬z ≤ 65535 := fun k => h (decide_eq_true k)
    omega

/-- What the kernel check says about a word `l` with the value `x` in the plain table. `b`: number of vertices of the degree `C.rd` -/
def Entry (C : Cls) (b : ℕ) (X : Wide.Cls) (l : List ℕ) : Prop :=
  let x := tabVal X.t 3 l.length (wnum l)
  let e := fun t j => tabVal2 t 3 l.length (wnum l) j
  X.B < x ∨
    ((l.length = C.rd → ∀ j < 2, e C.t0 j ≤ vec (b * x) x j) ∧
      (∀ j < 2, 0 < l.count C.rd → e C.t1 j ≤ vec (if l.length = C.rd then 0 else b * x / l.count C.rd) x j) ∧
      ∀ j < 2, e C.t2 j ≤ vec (if l.length = C.rd ∨ l.count C.rd ≠ 0 then 0 else x) x j)

theorem vec_mono {x x' a j n : ℕ} (h : n ≤ vec x a j) (le : x ≤ x') : n ≤ vec x' a j := by
  unfold vec at h ⊢; split_ifs at h ⊢ <;> omega

theorem word1_ok {b : ℕ} {l : List ℕ} (h4 : 4 ≤ l.length) (h7 : l.length ≤ 7)
    (h : word1 C b X (192 + 8 * C.rd) (192 + 8 * l.length) (wnum l) (l.count C.rd) = true) : Entry C b X l := by
  unfold word1 at h
  simp only [force_eq] at h
  rw [show Nat.mul 8 (wnum l) = 8 * wnum l from rfl, ent3_eq _ h4 h7] at h
  unfold Entry
  set x := tabVal X.t 3 l.length (wnum l) with hx
  have x6 : x < 65536 := tabVal_lt _ _ _ _
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl (Nat.ble_eq.mp h)
  right
  have lt : ∀ t, ∀ j < 2, tabVal2 t 3 l.length (wnum l) j < 65536 := fun t j _ => tabVal2_lt _ _ _ _ _
  by_cases c : l.length = C.rd
  · have e : Nat.beq (192 + 8 * l.length) (192 + 8 * C.rd) = true := by rw [c]; exact Nat.beq_refl _
    rw [e] at h
    have h : wordR C b x (Nat.shiftLeft x 32) (192 + 8 * l.length) (8 * wnum l) = true := h
    obtain ⟨h0, h⟩ := and_iff.mp h
    obtain ⟨h1, h2⟩ := and_iff.mp h
    rw [ent2_eq _ h4 h7] at h0 h1 h2
    refine ⟨fun _ j hj => ?_, fun j hj _ => ?_, fun j hj => ?_⟩
    · exact vec_mono (leq2_ok (lt _) (cap16_lt _) x6 h0 j hj) (cap16_le _)
    · rw [if_pos c]; exact leq2_ok (lt _) (by norm_num) x6 h1 j hj
    · rw [if_pos (Or.inl c)]; exact leq2_ok (lt _) (by norm_num) x6 h2 j hj
  · have e : Nat.beq (192 + 8 * l.length) (192 + 8 * C.rd) = false := by rw [nbeq, decide_eq_false_iff_not]; omega
    rw [e] at h
    have h : wordS C b x (Nat.shiftLeft x 32) (192 + 8 * l.length) (8 * wnum l) (l.count C.rd) = true := h
    obtain ⟨h1, h2⟩ := and_iff.mp h
    rw [ent2_eq _ h4 h7] at h1 h2
    refine ⟨fun k => absurd k c, fun j hj k => ?_, fun j hj => ?_⟩
    · rw [if_neg c]
      have e : Nat.beq (l.count C.rd) 0 = false := by rw [nbeq, decide_eq_false_iff_not]; omega
      unfold wring at h1; rw [e] at h1
      exact vec_mono (leq2_ok (lt _) (cap16_lt _) x6 h1 j hj) (cap16_le _)
    · by_cases k : l.count C.rd = 0
      · have e : Nat.beq (l.count C.rd) 0 = true := by rw [k]; rfl
        unfold woth at h2; rw [e] at h2
        rw [if_neg (by simp [c, k])]; exact leq2_ok (lt _) x6 x6 h2 j hj
      · have e : Nat.beq (l.count C.rd) 0 = false := by rw [nbeq, decide_eq_false_iff_not]; omega
        unfold woth at h2; rw [e] at h2
        rw [if_pos (Or.inr k)]; exact leq2_ok (lt _) (by norm_num) x6 h2 j hj

theorem der_ok {b : ℕ} (r4 : 4 ≤ C.rd) (h : derOK C b X = true) : (C.c = pk fun _ => 2147483647 - X.B) ∧ X.B ≤ 2147483647 ∧
    ∀ l : List ℕ, 4 ≤ l.length → l.length ≤ 7 → (∀ p ∈ l, 4 ≤ p ∧ p ≤ 7) → Entry C b X l := by
  unfold derOK at h
  simp only [force_eq] at h
  obtain ⟨hB, h⟩ := and_iff.mp h
  have hB := Nat.le_of_ble_eq_true hB
  obtain ⟨hc, h⟩ := and_iff.mp h
  obtain ⟨w4, h⟩ := and_iff.mp h
  obtain ⟨w5, h⟩ := and_iff.mp h
  obtain ⟨w6, w7⟩ := and_iff.mp h
  refine ⟨?_, hB, fun l h4 h7 hl => word1_ok h4 h7 ?_⟩
  · rw [Nat.eq_of_beq_eq_true hc]
    refine (pk_vec (budg X.B) (budg X.B)).trans (packSum_congr _ _ fun j _ => ?_)
    unfold vec budg; split_ifs <;> rfl
  · have key : ∀ h, l.length = h → walk (C.rd - 3) (word1 C b X (192 + 8 * C.rd) (192 + 8 * h)) h 0 0 = true →
        word1 C b X (192 + 8 * C.rd) (192 + 8 * l.length) (wnum l) (l.count C.rd) = true := by
      rintro h rfl k
      have := walk_ok r4 l 0 0 hl k
      rwa [zero_add] at this
    obtain e | e | e | e : l.length = 4 ∨ l.length = 5 ∨ l.length = 6 ∨ l.length = 7 := by omega
    exacts [key 4 e w4, key 5 e w5, key 6 e w6, key 7 e w7]

/-! ## The slacks of the checker -/

theorem vec_le {x a x' a' j n : ℕ} (h : n ≤ vec x a j) (h0 : x ≤ x') (h1 : a ≤ a') : n ≤ vec x' a' j := by
  unfold vec at h ⊢; split_ifs at h ⊢ <;> omega

theorem slk_of {b : ℕ} {v0 : Fin nv} {s : Fin nv → ℕ} (I : Ctx T z0 (free0 nv)) (cap : Wide.Cap T) (m : C.m = 8 * nv) (r4 : 4 ≤ C.rd) (r7 : C.rd ≤ 7)
    (d0 : deg T v0 = C.rd) (tab : tabChk2 C = true) (der : derOK C b X = true) (hX : Both T s X.sl) (sumX : ∑ v, s v ≤ X.B)
    (sumW : ∑ v, sW T C.rd s b v0 v ≤ X.B) : Slk T (fun j v => vec (sW T C.rd s b v0 v) (s v) j) v0 C := by
  obtain ⟨t0, t1, t2⟩ := tabChk2_ok r4 r7 tab
  obtain ⟨hc, hB, en⟩ := der_ok r4 der
  have r := I.ht.toRegular
  have one : ∀ v, s v ≤ X.B := fun v => (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)).trans sumX
  have key : ∀ v u, T.edge v u →
      (deg T v = C.rd → ∀ j < 2, tabVal2 C.t0 3 (deg T v) (wnum (T.word v u)) j ≤ vec (b * s v) (s v) j) ∧
      (∀ j < 2, 0 < kd T C.rd v → tabVal2 C.t1 3 (deg T v) (wnum (T.word v u)) j ≤ vec (if deg T v = C.rd then 0 else b * s v / kd T C.rd v) (s v) j) ∧
      ∀ j < 2, tabVal2 C.t2 3 (deg T v) (wnum (T.word v u)) j ≤ vec (if deg T v = C.rd ∨ kd T C.rd v ≠ 0 then 0 else s v) (s v) j := by
    intro v u e
    have fX : tabVal X.t 3 (deg T v) (wnum (T.word v u)) ≤ s v := by rw [cap.deg]; exact hX.fw v u e
    have E := en (T.word v u) (by rw [word_length cap]; exact (I.reg v).1) (by rw [word_length cap]; exact (I.reg v).2) (word_deg I cap v u)
    unfold Entry at E
    rw [word_length cap, word_count cap r e] at E
    dsimp only at E
    have := one v
    rcases E with E | ⟨E0, E1, E2⟩
    · omega
    refine ⟨fun d j hj => vec_le (E0 d j hj) (Nat.mul_le_mul_left _ fX) fX, fun j hj k => vec_le (E1 j hj k) ?_ fX, fun j hj => vec_le (E2 j hj) ?_ fX⟩
    · split_ifs
      · exact le_rfl
      · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ fX)
    · split_ifs
      · exact le_rfl
      · exact fX
  refine ⟨m, r4, r7, d0, t0, t1, t2, ⟨fun _ => X.B, hc, fun _ _ => hB, fun j hj => ?_⟩, fun j hj u e => ?_, fun j hj v u e0 e => ?_, fun j hj v u e => ?_⟩
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    exacts [sumW, sumX]
  · have := (key v0 u e).1 d0 j hj
    rw [d0] at this
    have w := letters_word cap v0 u
    rw [d0] at w
    rw [w]
    refine vec_le this ?_ le_rfl
    unfold sW; rw [if_pos rfl]
  · have pos : 0 < kd T C.rd v := card_pos.mpr ⟨v0, mem_filter.mpr ⟨mem_nbr.mpr e0, d0⟩⟩
    rw [letters_word cap]
    refine vec_le ((key v u e).2.1 j hj pos) ?_ le_rfl
    unfold sW
    split_ifs
    all_goals first | exact Nat.zero_le _ | exact le_rfl | exact Nat.div_le_self _ _
  · rw [letters_word cap]
    refine vec_le ((key v u e).2.2 j hj) ?_ le_rfl
    by_cases c : deg T v = C.rd ∨ kd T C.rd v ≠ 0
    · rw [if_pos c]; exact Nat.zero_le _
    · rw [if_neg c]
      rw [not_or, not_not] at c
      have ne : v ≠ v0 := fun h => c.1 (h ▸ d0)
      have ed : ¬T.edge v v0 := fun e0 => (card_pos.mpr ⟨v0, mem_filter.mpr ⟨mem_nbr.mpr e0, d0⟩⟩ : 0 < kd T C.rd v).ne' c.2
      unfold sW; rw [if_neg ne, if_neg c.1, if_neg ed, if_pos c.2]

/-! ## The roots -/

theorem coverW_ok {s : ℕ → Fin nv → ℕ} {v0 u : Fin nv} {R : List (List ℕ)} (ok : coverW C N R = true) (I : Ctx T z0 (free0 nv)) (cap : Wide.Cap T) (K : Slk T s v0 C)
    (e : T.edge v0 u) (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k) : ∃ r ∈ R, T.word v0 u ∈ imgs r := by
  set l := T.word v0 u with hl
  have len : l.length = C.rd := (word_length cap v0 u).trans K.d0
  have hd := word_deg I cap v0 u
  unfold coverW at ok
  simp only [force_eq] at ok
  have r4 := K.r4
  obtain ⟨h, hh⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ C.rd by omega)
  obtain ⟨g, m⟩ := and_iff.mp ok
  have gr (r) (hr : r ∈ R) : r.length = h + 1 ∧ ∀ p ∈ r, 4 ≤ p ∧ p ≤ 7 := by
    obtain ⟨g1, g2⟩ := and_iff.mp (List.all_eq_true.mp g r hr)
    refine ⟨(Nat.eq_of_beq_eq_true g1).trans hh, fun p hp => ?_⟩
    have := and_iff.mp (List.all_eq_true.mp g2 p hp)
    exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2⟩
  have m : marks (h + 1) (4 ^ h) R 0 (fun M => allw (fun l' a b => or (Nat.beq (Nat.land (Nat.shiftRight M a) 1) 1)
    (or (not (Nat.beq (Nat.land (Nat.add (ent2 C.t0 (192 + 8 * C.rd) (Nat.mul 8 b)) C.c) H2) 0)) (excess N l'))) (h + 1) [] 0 0) = true := by
    rw [hh] at m; rw [hh]; exact m
  obtain ⟨M, H, hM⟩ := marks_sound (h := h) (P := fun i => ∃ r ∈ R, ∃ x ∈ imgs r, nm4 x = i) m
    (fun r hr => ⟨(gr r hr).1, (gr r hr).2, fun x hx => ⟨r, hr, x, hx, rfl⟩⟩) (by simp)
  have k := allw_sound l [] 0 0 (by rw [len, hh]; exact H) hd
  rw [List.append_nil, excess_reverse, Bool.or_eq_true, Bool.or_eq_true] at k
  rcases k with k | k | k
  · have b : M.testBit (nm4 l) = true := by
      have := Nat.eq_of_beq_eq_true k
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod]; exact this
    obtain ⟨r, hr, x, hx, e⟩ := hM _ b
    obtain ⟨x1, x2⟩ := mem_imgs hx
    have xl : ∀ p ∈ x, 4 ≤ p ∧ p ≤ 7 := fun p hp => (gr r hr).2 p (x2 p hp)
    obtain ⟨-, e⟩ := nm4_inj x l 0 0 (by rw [x1, len, hh]; exact (gr r hr).1) xl hd e
    exact ⟨r, hr, e ▸ hx⟩
  · exfalso
    obtain ⟨B, hc, hB, sum⟩ := K.bud
    have w := letters_word cap v0 u
    rw [K.d0] at w
    have z := lanes_ok (β := fun j => tabVal2 C.t0 3 C.rd (wnum l) j) (fun j hj => by
      have := K.le0 j hj u e
      rw [w] at this
      exact this.trans ((single_le_sum (f := s j) (fun _ _ => Nat.zero_le _) (mem_univ v0)).trans (sum j hj))) hB hc
    rw [← ent2_eq C.t0 r4 K.r7] at z
    have k : (!Nat.beq (Nat.land (Nat.add (ent2 C.t0 (192 + 8 * C.rd) (8 * wnum l)) C.c) H2) 0) = true := k
    rw [z] at k; exact absurd k (by decide)
  · have : excess N l = false := by
      rw [Bool.eq_false_iff]
      intro k
      exact absurd (not_excess I cap hN ⟨v0, u, e, rfl⟩) (by rw [← hl, k]; simp)
    rw [this] at k; exact absurd k (by simp)

/-- **The search of a class from a vertex of the degree `C.rd`** -/
theorem roots_ok {J : List ℕ → ℕ → Bool} {R : List (List ℕ)} (r4 : 4 ≤ C.rd) (r7 : C.rd ≤ 7) (tab : tabChk2 C = true) (der : derOK C (cn N C.rd) X = true)
    (m : C.m = 8 * nv) (cl : Shuts nv C J N R) (cm : coverW C N R = true) (n0 : 0 < cn N C.rd) : Search nv J X N := by
  intro T s I no no2
  have cap := I.cap
  have I0 : Ctx T z0 (free0 nv) := ⟨I.sphere, I.pure, I.clique, I.conn, I.ctx.reg, by simp [z0], rfl, I.n28⟩
  obtain ⟨v0, d0, sumW⟩ := pick (T := T) s (I.cnt C.rd r4 r7) n0
  have K := slk_of I0 cap m r4 r7 d0 tab der I.both I.sum (sumW.trans I.sum)
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (T.nbr v0).card by rw [← cap.deg]; omega)
  have e : T.edge v0 u := mem_nbr.mp hu
  obtain ⟨r, hr, h⟩ := coverW_ok cm I0 cap K e I.cnt
  rcases Has.imgs I0 h ⟨u, e, rfl⟩ with h | h
  · exact cl r hr T _ v0 I0 cap K I.cnt no h
  · have K2 := slk_of (T := Wide.flip T) I0.flip I.flip.cap m r4 r7 d0 tab der (Both.flip I.ctx I.both) I.sum
      (show ∑ v, sW T C.rd s (cn N C.rd) v0 v ≤ X.B from sumW.trans I.sum)
    exact cl r hr (Wide.flip T) _ v0 I0.flip I.flip.cap K2 I.flip.cnt no2 h

end Tammes.WideW
