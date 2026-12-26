import Tammes.BigUnit
import Tammes.WideWRoot

/-! # The choice of the root, and the tables of the checker from the plain tables -/

noncomputable section
namespace Tammes.Big.W
open Tammes.Wide Tammes.Packed
open Hull27 Hull27.Atlas Finset
open scoped Classical


variable {nv : ℕ}
variable {T : Atlas nv} {N : List ℕ} {X Y Z : Wide.Cls} {C : Cls} {d : ℕ}

/-! ## The choice of the root -/

/-- the four lanes -/
def vec (x a c d : ℕ) : ℕ → ℕ := fun j => if j = 0 then x else if j = 1 then a else if j = 2 then c else d

theorem ln_pk {f : ℕ → ℕ} (hf : ∀ j < 4, f j < 32768) {j : ℕ} (hj : j < 4) : ln (pk f) j = f j := by
  have h := slot_packSum 16 4 f (fun j hj => (hf j hj).trans (by norm_num)) j hj
  rw [slot_eq] at h
  have m : pk f / 2 ^ (16 * j) % 2 ^ 16 % 32768 = f j % 32768 := congrArg (· % 32768) h
  rwa [Nat.mod_mod_of_dvd _ (by norm_num), Nat.mod_eq_of_lt (hf j hj)] at m

theorem pk_vec (x a c d : ℕ) : Nat.add x (Nat.add (Nat.shiftLeft a 16) (Nat.add (Nat.shiftLeft c 32) (Nat.shiftLeft d 48))) = pk (vec x a c d) := by
  simp only [show ∀ x k, Nat.shiftLeft x k = x * 2 ^ k from fun x k => Nat.shiftLeft_eq x k]
  show x + (a * 2 ^ 16 + (c * 2 ^ 32 + d * 2 ^ 48)) = _
  simp only [pk, packSum, sum_range_succ, range_zero, sum_empty, vec]
  norm_num
  ring

theorem vec_lt {x a c d : ℕ} (hx : x < 32768) (ha : a < 32768) (hc : c < 32768) (hd : d < 32768) : ∀ j < 4, vec x a c d j < 32768 := by
  intro j _; unfold vec; split_ifs <;> assumption

theorem leq4_ok {ε : ℕ → ℕ} {x a c d : ℕ} (hε : ∀ j < 4, ε j < 32768) (hx : x < 32768) (ha : a < 32768) (hc : c < 32768) (hd : d < 32768)
    (h : leq4 (pk ε) x (Nat.add (Nat.shiftLeft a 16) (Nat.add (Nat.shiftLeft c 32) (Nat.shiftLeft d 48))) = true) : ∀ j < 4, ε j ≤ vec x a c d j := by
  intro j hj
  unfold leq4 at h
  rw [pk_vec, M4_eq, H4_eq] at h
  have := half4_ok h hj
  rwa [ln_pk hε hj, ln_pk (vec_lt hx ha hc hd) hj] at this

theorem ent4_eq (t : Tr) {h : ℕ} (h4 : 4 ≤ h) (h7 : h ≤ 7) (i : ℕ) : ent4 t (192 + 8 * h) (8 * i) = pk fun j => tabVal4 t 3 h i j := by
  have eh : Nat.land (Nat.shiftRight (192 + 8 * h) 3) 3 = h % 4 := by interval_cases h <;> rfl
  unfold ent4
  rw [eh, land_M4]
  refine packSum_congr _ _ fun j _ => ?_
  unfold tabVal4
  show Nat.shiftRight (t.get (h % 4 + 12 + 16 * (8 * i / 25000))) (8 * (8 * i % 25000)) / _ % _ = _
  rw [show 8 * i / 25000 = i / 3125 by omega, show 8 * (8 * i % 25000) = 64 * (i % 3125) by omega,
    show ∀ a k, Nat.shiftRight a k = a / 2 ^ k from fun a k => Nat.shiftRight_eq_div_pow a k, Nat.div_div_eq_div_mul, ← pow_add]
theorem tabVal4_lt (t : Tr) (st h i j : ℕ) : tabVal4 t st h i j < 32768 := Nat.mod_lt _ (by norm_num)

theorem brec (b : Bool) (t e : ℕ) : Bool.rec (motive := fun _ => ℕ) e t b = if b = true then t else e := by cases b <;> rfl
theorem cap15_lt (z : ℕ) : cap15 z < 32768 := by
  unfold cap15
  rw [brec, nble]
  split_ifs with h
  · have := of_decide_eq_true h; omega
  · norm_num
theorem cap15_le (z : ℕ) : cap15 z ≤ z := by
  unfold cap15
  rw [brec, nble]
  split_ifs with h
  · exact le_rfl
  · have : ¬z ≤ 32767 := fun k => h (decide_eq_true k)
    omega
theorem over_ok {B x : ℕ} {k : Bool} (h : «over» B x k = true) : B < x ∨ k = true := by
  unfold «over» at h
  cases e : Nat.blt B x with
  | true => exact Or.inl (Nat.ble_eq.mp e)
  | false => rw [e] at h; exact Or.inr h

/-- What the kernel check says about a word `l` with the values `x`, `y`, `z` in the plain tables. `b`: number of vertices of the degree `C.rd` -/
def Entry (C : Cls) (b : ℕ) (X Y Z : Wide.Cls) (l : List ℕ) : Prop :=
  let x := tabVal X.t 3 l.length (wnum l)
  let y := tabVal Y.t 3 l.length (wnum l)
  let z := tabVal Z.t 3 l.length (wnum l)
  let e := fun t j => tabVal4 t 3 l.length (wnum l) j
  X.B < x ∨ Y.B < y ∨ Z.B < z ∨
    ((l.length = C.rd → ∀ j < 4, e C.t0 j ≤ vec (b * x) x y z j) ∧
      (∀ j < 4, 0 < l.count C.rd → e C.t1 j ≤ vec (if l.length = C.rd then 0 else b * x / l.count C.rd) x y z j) ∧
      ∀ j < 4, e C.t2 j ≤ vec (if l.length = C.rd ∨ l.count C.rd ≠ 0 then 0 else x) x y z j)

theorem vec_le {x a c d x' a' c' d' j n : ℕ} (h : n ≤ vec x a c d j) (h0 : x ≤ x') (h1 : a ≤ a') (h2 : c ≤ c') (h3 : d ≤ d') : n ≤ vec x' a' c' d' j := by
  unfold vec at h ⊢; split_ifs at h ⊢ <;> omega

theorem word4_ok {b : ℕ} {l : List ℕ} (h4 : 4 ≤ l.length) (h7 : l.length ≤ 7) (hX : X.B ≤ 32767) (hY : Y.B ≤ 32767) (hZ : Z.B ≤ 32767)
    (h : word4 C b X Y Z (192 + 8 * C.rd) (192 + 8 * l.length) (wnum l) (l.count C.rd) = true) : Entry C b X Y Z l := by
  unfold word4 at h
  simp only [force_eq] at h
  rw [show Nat.mul 8 (wnum l) = 8 * wnum l from rfl, WideW.ent3_eq _ h4 h7, WideW.ent3_eq _ h4 h7, WideW.ent3_eq _ h4 h7] at h
  unfold Entry
  set x := tabVal X.t 3 l.length (wnum l) with hx
  set y := tabVal Y.t 3 l.length (wnum l) with hy
  set z := tabVal Z.t 3 l.length (wnum l) with hz
  rcases over_ok h with h | h
  · exact Or.inl h
  rcases over_ok h with h | h
  · exact Or.inr (Or.inl h)
  rcases over_ok h with h' | h'
  · exact Or.inr (Or.inr (Or.inl h'))
  by_cases cx : X.B < x
  · exact Or.inl cx
  by_cases cy : Y.B < y
  · exact Or.inr (Or.inl cy)
  by_cases cz : Z.B < z
  · exact Or.inr (Or.inr (Or.inl cz))
  have x6 : x < 32768 := by omega
  have y6 : y < 32768 := by omega
  have z6 : z < 32768 := by omega
  have h := h'
  refine Or.inr (Or.inr (Or.inr ?_))
  have lt : ∀ t, ∀ j < 4, tabVal4 t 3 l.length (wnum l) j < 32768 := fun t j _ => tabVal4_lt _ _ _ _ _
  by_cases c : l.length = C.rd
  · have e : Nat.beq (192 + 8 * l.length) (192 + 8 * C.rd) = true := by rw [c]; exact Nat.beq_refl _
    rw [e] at h
    have h : wordR4 C b x _ (192 + 8 * l.length) (8 * wnum l) = true := h
    obtain ⟨h0, h⟩ := and_iff.mp h
    obtain ⟨h1, h2⟩ := and_iff.mp h
    rw [ent4_eq _ h4 h7] at h0 h1 h2
    refine ⟨fun _ j hj => ?_, fun j hj _ => ?_, fun j hj => ?_⟩
    · exact vec_le (leq4_ok (lt _) (cap15_lt _) x6 y6 z6 h0 j hj) (cap15_le _) le_rfl le_rfl le_rfl
    · rw [if_pos c]; exact leq4_ok (lt _) (by norm_num) x6 y6 z6 h1 j hj
    · rw [if_pos (Or.inl c)]; exact leq4_ok (lt _) (by norm_num) x6 y6 z6 h2 j hj
  · have e : Nat.beq (192 + 8 * l.length) (192 + 8 * C.rd) = false := by rw [nbeq, decide_eq_false_iff_not]; omega
    rw [e] at h
    have h : wordS4 C b x _ (192 + 8 * l.length) (8 * wnum l) (l.count C.rd) = true := h
    obtain ⟨h1, h2⟩ := and_iff.mp h
    rw [ent4_eq _ h4 h7] at h1 h2
    refine ⟨fun k => absurd k c, fun j hj k => ?_, fun j hj => ?_⟩
    · rw [if_neg c]
      have e : Nat.beq (l.count C.rd) 0 = false := by rw [nbeq, decide_eq_false_iff_not]; omega
      unfold wring4 at h1; rw [e] at h1
      exact vec_le (leq4_ok (lt _) (cap15_lt _) x6 y6 z6 h1 j hj) (cap15_le _) le_rfl le_rfl le_rfl
    · by_cases k : l.count C.rd = 0
      · have e : Nat.beq (l.count C.rd) 0 = true := by rw [k]; rfl
        unfold WideW.woth at h2; rw [e] at h2
        rw [if_neg (by simp [c, k])]; exact leq4_ok (lt _) x6 x6 y6 z6 h2 j hj
      · have e : Nat.beq (l.count C.rd) 0 = false := by rw [nbeq, decide_eq_false_iff_not]; omega
        unfold WideW.woth at h2; rw [e] at h2
        rw [if_pos (Or.inr k)]; exact leq4_ok (lt _) (by norm_num) x6 y6 z6 h2 j hj

theorem der_ok {b : ℕ} (r4 : 4 ≤ C.rd) (h : der4 C b X Y Z = true) : (C.c = pk fun j => 32767 - vec X.B X.B Y.B Z.B j) ∧ (X.B ≤ 32767 ∧ Y.B ≤ 32767 ∧ Z.B ≤ 32767) ∧
    ∀ l : List ℕ, 4 ≤ l.length → l.length ≤ 7 → (∀ p ∈ l, 4 ≤ p ∧ p ≤ 7) → Entry C b X Y Z l := by
  unfold der4 at h
  simp only [force_eq] at h
  obtain ⟨hB, h⟩ := and_iff.mp h
  obtain ⟨hX, hB⟩ := and_iff.mp hB
  obtain ⟨hY, hZ⟩ := and_iff.mp hB
  have hX := Nat.le_of_ble_eq_true hX
  have hY := Nat.le_of_ble_eq_true hY
  have hZ := Nat.le_of_ble_eq_true hZ
  obtain ⟨hc, h⟩ := and_iff.mp h
  obtain ⟨w4, h⟩ := and_iff.mp h
  obtain ⟨w5, h⟩ := and_iff.mp h
  obtain ⟨w6, w7⟩ := and_iff.mp h
  refine ⟨?_, ⟨hX, hY, hZ⟩, fun l h4 h7 hl => word4_ok h4 h7 hX hY hZ ?_⟩
  · rw [Nat.eq_of_beq_eq_true hc]
    refine (pk_vec _ _ _ _).trans (packSum_congr _ _ fun j _ => ?_)
    unfold vec; split_ifs <;> rfl
  · have key : ∀ h, l.length = h → WideW.walk (C.rd - 3) (word4 C b X Y Z (192 + 8 * C.rd) (192 + 8 * h)) h 0 0 = true →
        word4 C b X Y Z (192 + 8 * C.rd) (192 + 8 * l.length) (wnum l) (l.count C.rd) = true := by
      rintro h rfl k
      have := WideW.walk_ok r4 l 0 0 hl k
      rwa [zero_add] at this
    obtain e | e | e | e : l.length = 4 ∨ l.length = 5 ∨ l.length = 6 ∨ l.length = 7 := by omega
    exacts [key 4 e w4, key 5 e w5, key 6 e w6, key 7 e w7]

/-! ## The slacks of the checker -/

theorem slk_of {b : ℕ} {v0 : Fin nv} {s sy sz : Fin nv → ℕ} (I : Ctx T z0 (free0 nv)) (cap : Wide.Cap T) (m : C.m = 8 * nv) (r4 : 4 ≤ C.rd) (r7 : C.rd ≤ 7)
    (d0 : deg T v0 = C.rd) (tab : tabChk4 C = true) (der : der4 C b X Y Z = true) (hX : Both T s X.sl) (sumX : ∑ v, s v ≤ X.B)
    (hY : Both T sy Y.sl) (sumY : ∑ v, sy v ≤ Y.B) (hZ : Both T sz Z.sl) (sumZ : ∑ v, sz v ≤ Z.B)
    (sumW : ∑ v, WideW.sW T C.rd s b v0 v ≤ X.B) : Slk T (fun j v => vec (WideW.sW T C.rd s b v0 v) (s v) (sy v) (sz v) j) v0 C := by
  obtain ⟨t0, t1, t2⟩ := tabChk4_ok r4 r7 tab
  obtain ⟨hc, ⟨hBX, hBY, hBZ⟩, en⟩ := der_ok r4 der
  have r := I.ht.toRegular
  have one : ∀ v, s v ≤ X.B := fun v => (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)).trans sumX
  have oneY : ∀ v, sy v ≤ Y.B := fun v => (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)).trans sumY
  have oneZ : ∀ v, sz v ≤ Z.B := fun v => (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)).trans sumZ
  have key : ∀ v u, T.edge v u →
      (deg T v = C.rd → ∀ j < 4, tabVal4 C.t0 3 (deg T v) (wnum (T.word v u)) j ≤ vec (b * s v) (s v) (sy v) (sz v) j) ∧
      (∀ j < 4, 0 < WideW.kd T C.rd v → tabVal4 C.t1 3 (deg T v) (wnum (T.word v u)) j ≤ vec (if deg T v = C.rd then 0 else b * s v / WideW.kd T C.rd v) (s v) (sy v) (sz v) j) ∧
      ∀ j < 4, tabVal4 C.t2 3 (deg T v) (wnum (T.word v u)) j ≤ vec (if deg T v = C.rd ∨ WideW.kd T C.rd v ≠ 0 then 0 else s v) (s v) (sy v) (sz v) j := by
    intro v u e
    have fX : tabVal X.t 3 (deg T v) (wnum (T.word v u)) ≤ s v := by rw [cap.deg]; exact hX.fw v u e
    have fY : tabVal Y.t 3 (deg T v) (wnum (T.word v u)) ≤ sy v := by rw [cap.deg]; exact hY.fw v u e
    have fZ : tabVal Z.t 3 (deg T v) (wnum (T.word v u)) ≤ sz v := by rw [cap.deg]; exact hZ.fw v u e
    have E := en (T.word v u) (by rw [word_length cap]; exact (I.reg v).1) (by rw [word_length cap]; exact (I.reg v).2) (word_deg I cap v u)
    unfold Entry at E
    rw [word_length cap, WideW.word_count cap r e] at E
    dsimp only at E
    have := one v
    have := oneY v
    have := oneZ v
    rcases E with E | E | E | ⟨E0, E1, E2⟩
    · omega
    · omega
    · omega
    refine ⟨fun d j hj => vec_le (E0 d j hj) (Nat.mul_le_mul_left _ fX) fX fY fZ, fun j hj k => vec_le (E1 j hj k) ?_ fX fY fZ, fun j hj => vec_le (E2 j hj) ?_ fX fY fZ⟩
    · split_ifs
      · exact le_rfl
      · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ fX)
    · split_ifs
      · exact le_rfl
      · exact fX
  refine ⟨m, r4, r7, d0, t0, t1, t2, ⟨vec X.B X.B Y.B Z.B, hc, fun j _ => ?_, fun j hj => ?_⟩, fun j hj u e => ?_, fun j hj v u e0 e => ?_, fun j hj v u e => ?_⟩
  · unfold vec; split_ifs <;> assumption
  · unfold vec
    by_cases h0 : j = 0
    · simp only [h0, if_true]; exact sumW
    by_cases h1 : j = 1
    · simp only [h1, if_true, one_ne_zero, if_false]; exact sumX
    by_cases h2 : j = 2
    · subst h2; simpa using sumY
    · simp only [h0, h1, h2, if_false]; exact sumZ
  · have := (key v0 u e).1 d0 j hj
    rw [d0] at this
    have w := letters_word cap v0 u
    rw [d0] at w
    rw [w]
    refine vec_le this ?_ le_rfl le_rfl le_rfl
    unfold WideW.sW; rw [if_pos rfl]
  · have pos : 0 < WideW.kd T C.rd v := card_pos.mpr ⟨v0, mem_filter.mpr ⟨mem_nbr.mpr e0, d0⟩⟩
    rw [letters_word cap]
    refine vec_le ((key v u e).2.1 j hj pos) ?_ le_rfl le_rfl le_rfl
    unfold WideW.sW
    split_ifs
    all_goals first | exact Nat.zero_le _ | exact le_rfl | exact Nat.div_le_self _ _
  · rw [letters_word cap]
    refine vec_le ((key v u e).2.2 j hj) ?_ le_rfl le_rfl le_rfl
    by_cases c : deg T v = C.rd ∨ WideW.kd T C.rd v ≠ 0
    · rw [if_pos c]; exact Nat.zero_le _
    · rw [if_neg c]
      rw [not_or, not_not] at c
      have ne : v ≠ v0 := fun h => c.1 (h ▸ d0)
      have ed : ¬T.edge v v0 := fun e0 => (card_pos.mpr ⟨v0, mem_filter.mpr ⟨mem_nbr.mpr e0, d0⟩⟩ : 0 < WideW.kd T C.rd v).ne' c.2
      unfold WideW.sW; rw [if_neg ne, if_neg c.1, if_neg ed, if_pos c.2]

/-! ## The roots -/

theorem cover4_ok {s : ℕ → Fin nv → ℕ} {v0 u : Fin nv} {R : List (List ℕ)} (ok : cover4 C N R = true) (I : Ctx T z0 (free0 nv)) (cap : Wide.Cap T) (K : Slk T s v0 C)
    (e : T.edge v0 u) (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k) : ∃ r ∈ R, T.word v0 u ∈ imgs r := by
  set l := T.word v0 u with hl
  have len : l.length = C.rd := (word_length cap v0 u).trans K.d0
  have hd := word_deg I cap v0 u
  unfold cover4 at ok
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
    (or (not (Nat.beq (Nat.land (Nat.add (ent4 C.t0 (192 + 8 * C.rd) (Nat.mul 8 b)) C.c) H4) 0)) (excess N l'))) (h + 1) [] 0 0) = true := by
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
    have z := lanes_ok (β := fun j => tabVal4 C.t0 3 C.rd (wnum l) j) (fun j hj => by
      have := K.le0 j hj u e
      rw [w] at this
      exact this.trans ((single_le_sum (f := s j) (fun _ _ => Nat.zero_le _) (mem_univ v0)).trans (sum j hj))) hB hc
    rw [← ent4_eq C.t0 r4 K.r7] at z
    have k : (!Nat.beq (Nat.land (Nat.add (ent4 C.t0 (192 + 8 * C.rd) (8 * wnum l)) C.c) H4) 0) = true := k
    rw [z] at k; exact absurd k (by decide)
  · have : excess N l = false := by
      rw [Bool.eq_false_iff]
      intro k
      exact absurd (not_excess I cap hN ⟨v0, u, e, rfl⟩) (by rw [← hl, k]; simp)
    rw [this] at k; exact absurd k (by simp)

/-- **The search of a class.** `X`, `Y`, `Z`: three systems of prices for the stars, each with its own budget. -/
def Search (nv : ℕ) (J K : List ℕ → ℕ → Bool) (X Y Z : Wide.Cls) (N : List ℕ) : Prop :=
  ∀ (T : Atlas nv) (s sy sz : Fin nv → ℕ), Input T s X N → Both T sy Y.sl → ∑ v, sy v ≤ Y.B → Both T sz Z.sl → ∑ v, sz v ≤ Z.B →
    Never J T → Never J (Wide.flip T) → NoCut K T → NoCut K (Wide.flip T) → False

/-- **The search of a class from a vertex of the degree `C.rd`** -/
theorem roots_ok {J K : List ℕ → ℕ → Bool} {R : List (List ℕ)} (r4 : 4 ≤ C.rd) (r7 : C.rd ≤ 7) (tab : tabChk4 C = true) (der : der4 C (cn N C.rd) X Y Z = true)
    (m : C.m = 8 * nv) (cl : Shuts nv C J K N R) (cm : cover4 C N R = true) (n0 : 0 < cn N C.rd) : Search nv J K X Y Z N := by
  intro T s sy sz I hY sumY hZ sumZ no no2 nc nc2
  have cap := I.cap
  have I0 : Ctx T z0 (free0 nv) := ⟨I.sphere, I.pure, I.clique, I.conn, I.ctx.reg, by simp [z0], rfl, I.n28⟩
  obtain ⟨v0, d0, sumW⟩ := WideW.pick (T := T) s (I.cnt C.rd r4 r7) n0
  have S := slk_of I0 cap m r4 r7 d0 tab der I.both I.sum hY sumY hZ sumZ (sumW.trans I.sum)
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (T.nbr v0).card by rw [← cap.deg]; omega)
  have e : T.edge v0 u := mem_nbr.mp hu
  obtain ⟨r, hr, h⟩ := cover4_ok cm I0 cap S e I.cnt
  rcases Has.imgs I0 h ⟨u, e, rfl⟩ with h | h
  · exact cl r hr T _ v0 I0 cap S I.cnt no nc h
  · have I1 : Ctx T sy ⟨8 * nv, Y.B, Y.t⟩ := ⟨I.sphere, I.pure, I.clique, I.conn, I.ctx.reg, sumY, rfl, I.n28⟩
    have I2 : Ctx T sz ⟨8 * nv, Z.B, Z.t⟩ := ⟨I.sphere, I.pure, I.clique, I.conn, I.ctx.reg, sumZ, rfl, I.n28⟩
    have S2 := slk_of (T := Wide.flip T) I0.flip I.flip.cap m r4 r7 d0 tab der (Big.Both.flip I.ctx I.both) I.sum (Big.Both.flip I1 hY) sumY (Big.Both.flip I2 hZ) sumZ
      (show ∑ v, WideW.sW T C.rd s (cn N C.rd) v0 v ≤ X.B from sumW.trans I.sum)
    exact cl r hr (Wide.flip T) _ v0 I0.flip I.flip.cap S2 I.flip.cnt no2 nc2 h

end Tammes.Big.W
