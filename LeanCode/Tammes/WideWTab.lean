import Tammes.WideWRun

/-! # The check of a table with 2 lanes is sound: `tabChk2 C = true` gives `TabOk` for its three tables

As in `Tammes/WideTab.lean`; an entry has 64 bits. -/

namespace Tammes.WideW
open Tammes.Wide Packed Finset

/-- entry with 64 bits -/
def cell (A i : ℕ) : ℕ := A / 2 ^ (64 * i) % 2 ^ 64

theorem lane_cell (A i j : ℕ) (hj : j < 2) : lane A (2 * (2 * i + j)) = lane (cell A i) (2 * j) := by
  unfold lane cell
  obtain ⟨c, hc⟩ : ∃ c, 64 = 32 * j + (16 + c) := ⟨64 - 32 * j - 16, by omega⟩
  rw [show 16 * (2 * j) = 32 * j by ring, show 16 * (2 * (2 * i + j)) = 64 * i + 32 * j by ring]
  conv_rhs => rw [hc]
  rw [pow_add 2 (32 * j) (16 + c), pow_add 2 16 c, Nat.mod_mul_right_div_self, show (2 : ℕ) ^ 16 = 65536 by norm_num, Nat.mod_mul_right_mod,
    Nat.div_div_eq_div_mul, ← hc, ← pow_add]

theorem msk2_succ (S : ℕ → ℕ) (n : ℕ) : msk2 S (n + 1) = packSum (64 * 5 ^ n) 5 fun d => msk2 S n * (S n / 2 ^ d % 2) := by
  show msk2 S n * spread (S n) (64 * 5 ^ n) = _
  rw [spread_eq, packSum_mul]
theorem msk2_lt (S : ℕ → ℕ) : ∀ n, msk2 S n < 2 ^ (64 * 5 ^ n)
  | 0 => by show (0xffffffffffffffff : ℕ) < _; norm_num
  | n + 1 => by
    rw [msk2_succ, show 64 * 5 ^ (n + 1) = 64 * 5 ^ n * 5 by ring]
    refine packSum_lt _ _ _ fun d _ => lt_of_le_of_lt (Nat.mul_le_mul_left _ (show _ ≤ 1 by omega)) ?_
    rw [mul_one]; exact msk2_lt S n

theorem cell_msk {S : ℕ → ℕ} : ∀ {l : List ℕ}, Adm S l → cell (msk2 S l.length) (wnum l) = 0xffffffffffffffff
  | [], _ => by show (0xffffffffffffffff : ℕ) / 2 ^ (64 * 0) % 2 ^ 64 = _; norm_num
  | p :: l, h => by
    have ih := cell_msk h.2.2
    have lt := wnum_lt h.2.2.le
    have bd := msk2_lt S l.length
    have sm : ∀ d < 5, msk2 S l.length * (S l.length / 2 ^ d % 2) < 2 ^ (64 * 5 ^ l.length) := fun d _ =>
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (show _ ≤ 1 by omega)) (by rw [mul_one]; exact bd)
    have hs := slot_packSum (64 * 5 ^ l.length) 5 _ sm (p - 3) (by have := h.1; omega)
    rw [h.2.1, mul_one, slot_eq] at hs
    rw [List.length_cons, msk2_succ, wnum_cons]
    generalize packSum _ _ _ = Z at hs ⊢
    rw [← ih, cell, cell, ← hs]
    obtain ⟨g, hg⟩ : ∃ g, 5 ^ l.length = wnum l + 1 + g := ⟨5 ^ l.length - wnum l - 1, by omega⟩
    rw [show 64 * 5 ^ l.length = 64 * wnum l + (64 + 64 * g) by rw [hg]; ring, pow_add 2 (64 * wnum l) (64 + 64 * g),
      Nat.mod_mul_right_div_self, pow_add 2 64, Nat.mod_mul_right_mod, Nat.div_div_eq_div_mul, ← pow_add]
    congr 3
    generalize p - 3 = q
    rw [show 64 * wnum l + (64 + 64 * g) = 64 * 5 ^ l.length by rw [hg]; ring]; ring

/-- the lanes of the mask are full -/
theorem lane_msk2 {S : ℕ → ℕ} {l : List ℕ} (h : Adm S l) {j : ℕ} (hj : j < 2) : lane (msk2 S l.length) (2 * (2 * wnum l + j)) = 65535 := by
  rw [lane_cell _ _ _ hj, cell_msk h]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals norm_num [lane]

theorem cat2_eq (g : ℕ → ℕ) (k n : ℕ) : cat2 g k n = packSum 200000 n fun j => g (k + 16 * j) % 2 ^ 200000 := by
  induction n with
  | zero => simp [cat2]
  | succ n ih =>
    have e : cat2 g k (n + 1) = cat2 g k n + Nat.shiftLeft (Nat.land (g (k + 16 * n)) (Nat.shiftLeft 1 200000 - 1)) (200000 * n) := rfl
    rw [e, ih, land_low, show ∀ x k, Nat.shiftLeft x k = x * 2 ^ k from fun x k => Nat.shiftLeft_eq x k]
    simp only [packSum, sum_range_succ]

theorem lane_cat2 {g : ℕ → ℕ} {k n i j : ℕ} (hj : j < 2) (hi : i < 3125 * n) :
    lane (cat2 g k n) (2 * (2 * i + j)) = g (k + 16 * (i / 3125)) / 2 ^ (64 * (i % 3125) + 32 * j) % 65536 := by
  have hs := slot_packSum 200000 n (fun j => g (k + 16 * j) % 2 ^ 200000) (fun _ _ => Nat.mod_lt _ (by positivity)) (i / 3125) (by omega)
  rw [← cat2_eq, slot_eq] at hs
  have hs : _ = g (k + 16 * (i / 3125)) % 2 ^ 200000 := hs
  generalize g (k + 16 * (i / 3125)) = G at hs ⊢
  generalize cat2 g k n = Z at hs ⊢
  have m := Nat.mod_lt i (show 0 < 3125 by norm_num)
  have d := Nat.div_add_mod i 3125
  generalize i / 3125 = a at *
  generalize i % 3125 = b at *
  subst d
  obtain ⟨c, hc⟩ : ∃ c, 200000 = (64 * b + 32 * j) + (16 + c) := ⟨200000 - (64 * b + 32 * j) - 16, by omega⟩
  have cut : ∀ U : ℕ, U % 2 ^ 200000 / 2 ^ (64 * b + 32 * j) % 65536 = U / 2 ^ (64 * b + 32 * j) % 65536 := fun U => by
    rw [show (2 : ℕ) ^ 200000 = 2 ^ (64 * b + 32 * j) * (2 ^ 16 * 2 ^ c) by rw [← pow_add, ← pow_add, ← hc], Nat.mod_mul_right_div_self,
      show (2 : ℕ) ^ 16 = 65536 by norm_num, Nat.mod_mul_right_mod]
  rw [← cut G, ← hs, cut, lane, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; ring

theorem places2_get {E H A h st : ℕ} : ∀ {n j}, places2 E H A h st n = true → j < n → cmps2 E H A (msk2 (zer j) h) j st = true
  | 0, _, _, h => absurd h (by omega)
  | n + 1, j, h, hj => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · exact places2_get h2 h
    · exact h1

variable {m h st i : ℕ} {t : Tr}

theorem cmpd2_ok {A d j : ℕ} {pre ps : List ℕ} (hi : i < 2)
    (h : cmpd2 (packSum 32 m fun _ => 65535) (packSum 32 m fun _ => 65536) A (msk2 (zer j) (pre ++ 0 :: ps).length) j d = true)
    (hpre : ∀ p ∈ pre, p ≤ 7) (hps : ∀ p ∈ ps, p ≤ 7) (e : ps.length = j) (hm : 2 * 5 ^ (pre ++ 0 :: ps).length ≤ m) :
    lane A (2 * (2 * wnum (pre ++ 0 :: ps) + i)) ≤ lane A (2 * (2 * wnum (pre ++ (d + 3) :: ps) + i)) := by
  have a := adm_zer hpre hps e
  have M := lane_msk2 a hi
  have lt := wnum_lt a.le
  have := half_ok h (j := 2 * wnum (pre ++ 0 :: ps) + i) (by omega)
  rw [lane_land M, lane_land M, show Nat.mul 64 (Nat.mul d (Nat.pow 5 j)) = 16 * (4 * (d * 5 ^ j)) by show 64 * (d * 5 ^ j) = _; ring, lane_shift] at this
  refine this.trans_eq (congrArg _ ?_)
  rw [wnum_append, wnum_append, wnum_cons, wnum_cons, List.length_cons, List.length_cons, e, Nat.add_sub_cancel]; ring

theorem fill_word4 {A : ℕ} {f : ℕ → ℕ} (hi : i < 2) (hf : ∀ n, f n = lane A (2 * (2 * n + i))) (h2m : 2 * 5 ^ h ≤ m)
    (hc : places2 (packSum 32 m fun _ => 65535) (packSum 32 m fun _ => 65536) A h st h = true) {ps ds : List ℕ} (F : List.Forall₂ (Lets st) ps ds) :
    ∀ pre : List ℕ, (∀ p ∈ pre, p ≤ 7) → (pre ++ ps).length = h → f (wnum (pre ++ ps)) ≤ f (wnum (pre ++ ds)) := by
  induction F with
  | nil => intro pre _ _; exact le_rfl
  | @cons p d ps ds hp F ih =>
    intro pre hpre len
    obtain ⟨d4, d7, hp⟩ := hp
    have hps := (lets_le F).1
    have rest := ih (pre ++ [d]) (by intro q hq; rcases List.mem_append.mp hq with h | h; exacts [hpre q h, by simp at h; omega])
      (by simpa using len)
    simp only [List.append_assoc, List.singleton_append] at rest
    refine le_trans ?_ rest
    rcases hp with rfl | ⟨rfl, s4, s7⟩
    · exact le_rfl
    · rw [hf, hf]
      have j := places2_get hc (j := ps.length) (by simp at len; omega)
      rw [← len] at j
      obtain ⟨c5, j⟩ := (Bool.and_eq_true _ _).mp j
      obtain ⟨c6, j⟩ := (Bool.and_eq_true _ _).mp j
      obtain ⟨c4, c7⟩ := (Bool.and_eq_true _ _).mp j
      have lm : 2 * 5 ^ (pre ++ 0 :: ps).length ≤ m := by rw [len]; exact h2m
      obtain rfl | rfl | rfl | rfl : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
      · refine cmpd2_ok hi (d := 1) (((Bool.or_eq_true _ _).mp c4).resolve_left fun k => ?_) hpre hps rfl lm
        have k := Nat.eq_of_beq_eq_true k
        rcases s4 rfl with rfl | rfl <;> exact absurd k (by decide)
      · exact cmpd2_ok hi (d := 2) c5 hpre hps rfl lm
      · exact cmpd2_ok hi (d := 3) c6 hpre hps rfl lm
      · refine cmpd2_ok hi (d := 4) (((Bool.or_eq_true _ _).mp c7).resolve_left fun k => ?_) hpre hps rfl lm
        have k := Nat.ble_eq.mp k
        have := s7 rfl; omega

theorem tabH2_ok {n : ℕ} (hn : 5 ^ h ≤ 3125 * n) (hm : 2 * 5 ^ h ≤ m) (ok : tabH2 t h n m = true) : TabOk t h := by
  intro i hi st hst ps ds len F
  have ok : tabH21 t h n (packSum 32 m fun _ => 1) = true := by
    unfold tabH2 at ok; rwa [force_eq, ones_div'] at ok
  unfold tabH21 at ok
  have mul1 : ∀ c, Nat.mul (packSum 32 m fun _ => 1) c = packSum 32 m fun _ => c := fun c => by
    show _ * c = _; rw [packSum_const 32 m c, mul_comm]
  rw [force_eq, force_eq, force_eq, force_eq, mul1, mul1] at ok
  have dl := (lets_le F).2
  have val : ∀ st k, k < 5 ^ h → tabVal2 t st h k i = lane (cat2 t.get (h % 4 + 4 * st) n) (2 * (2 * k + i)) := fun st k hk => by
    rw [lane_cat2 hi (hk.trans_le hn)]; rfl
  have s : tabSt2 t h n st (packSum 32 m fun _ => 65535) (packSum 32 m fun _ => 65536) (msk2 (fun _ => 30) h) (cat2 t.get (h % 4 + 4 * 3) n) = true := by
    obtain ⟨h0, ok⟩ := (Bool.and_eq_true _ _).mp ok
    obtain ⟨h1, ok⟩ := (Bool.and_eq_true _ _).mp ok
    obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp ok
    obtain rfl | rfl | rfl | rfl : st = 0 ∨ st = 1 ∨ st = 2 ∨ st = 3 := by omega
    exacts [h0, h1, h2, h3]
  obtain ⟨s1, s2⟩ := (Bool.and_eq_true _ _).mp s
  have pl : ∀ l : List ℕ, (∀ p ∈ l, p ≤ 7) → l.length = h → wnum l < 5 ^ h := fun l h1 h2 => by rw [← h2]; exact wnum_lt h1
  have hps := (lets_le F).1
  have ld := pl ds (fun p hp => (dl p hp).2) len
  rw [val _ _ (pl ps hps (F.length_eq.trans len)), val _ _ ld]
  refine (fill_word4 (f := fun k => lane (cat2 t.get (h % 4 + 4 * st) n) (2 * (2 * k + i))) hi (fun _ => rfl) hm s2 F [] (by simp)
    (by rw [List.nil_append, F.length_eq, len])).trans ?_
  have ad : ∀ l : List ℕ, (∀ d ∈ l, 4 ≤ d ∧ d ≤ 7) → Adm (fun _ => 30) l := by
    intro l; induction l with
    | nil => intro _; trivial
    | cons p l ih =>
      intro h
      obtain ⟨h4, h7⟩ := h p (by simp)
      refine ⟨h7, ?_, ih fun q hq => h q (by simp [hq])⟩
      show 30 / 2 ^ (p - 3) % 2 = 1
      interval_cases p <;> rfl
  have M := lane_msk2 (ad ds dl) hi
  rw [len] at M
  have := half_ok s1 (j := 2 * wnum ds + i) (by omega)
  rw [lane_land M, lane_land M] at this
  exact this

theorem tabHs_ok {t : Tr} {h : ℕ} (h4 : 4 ≤ h) (h7 : h ≤ 7) (ok : tabHs t h = true) : TabOk t h := by
  obtain rfl | rfl | rfl | rfl : h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 := by omega
  exacts [tabH2_ok (n := 1) (by norm_num) (by norm_num) ok, tabH2_ok (n := 1) (by norm_num) (by norm_num) ok,
    tabH2_ok (n := 5) (by norm_num) (by norm_num) ok, tabH2_ok (n := 25) (by norm_num) (by norm_num) ok]

theorem tabChk2_ok {C : Cls} (r4 : 4 ≤ C.rd) (r7 : C.rd ≤ 7) (ok : tabChk2 C = true) :
    TabOk C.t0 C.rd ∧ (∀ h, 4 ≤ h → h ≤ 7 → TabOk C.t1 h) ∧ ∀ h, 4 ≤ h → h ≤ 7 → TabOk C.t2 h := by
  obtain ⟨a, ok⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨hb, hc⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨b4, hb⟩ := (Bool.and_eq_true _ _).mp hb
  obtain ⟨b5, hb⟩ := (Bool.and_eq_true _ _).mp hb
  obtain ⟨b6, b7⟩ := (Bool.and_eq_true _ _).mp hb
  obtain ⟨c4, hc⟩ := (Bool.and_eq_true _ _).mp hc
  obtain ⟨c5, hc⟩ := (Bool.and_eq_true _ _).mp hc
  obtain ⟨c6, c7⟩ := (Bool.and_eq_true _ _).mp hc
  refine ⟨tabHs_ok r4 r7 a, fun h h4 h7 => tabHs_ok h4 h7 ?_, fun h h4 h7 => tabHs_ok h4 h7 ?_⟩
  all_goals obtain rfl | rfl | rfl | rfl : h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 := by omega
  exacts [b4, b5, b6, b7, c4, c5, c6, c7]

end Tammes.WideW
