import Tammes.BigRun
import Tammes.BigTabK
import Tammes.WideWTab

/-! # The check of the tables -/

noncomputable section
namespace Tammes.Big.W
open Tammes.Wide Tammes.Packed
open Hull27 Hull27.Atlas Finset
open scoped Classical


/-- value with 15 bits in a lane of 16 bits -/
def ln (A i : ℕ) : ℕ := A / 2 ^ (16 * i) % 32768
theorem ln_lt (A i : ℕ) : ln A i < 32768 := Nat.mod_lt _ (by norm_num)
theorem ln_lane (A i : ℕ) : ln A i = lane A i % 32768 := (Nat.mod_mod_of_dvd _ (by norm_num)).symm
theorem ln_land {A M i : ℕ} (h : lane M i = 65535) : ln (Nat.land A M) i = ln A i := by rw [ln_lane, lane_land h, ln_lane]
theorem ln_shift (A k i : ℕ) : ln (Nat.shiftRight A (16 * k)) i = ln A (i + k) := by rw [ln_lane, lane_shift, ln_lane]

theorem half4_ok {m X Y : ℕ} (h : half (packSum 16 m fun _ => 32767) (packSum 16 m fun _ => 32768) X Y = true) {j : ℕ} (hj : j < m) : ln X j ≤ ln Y j := by
  have key : ∀ Z, Nat.land Z (packSum 16 m fun _ => 32767) = packSum 16 m fun j => ln Z j := fun Z => by
    have lt : Nat.land Z (packSum 16 m fun _ => 32767) < 2 ^ (16 * m) :=
      lt_of_le_of_lt Nat.and_le_right (packSum_lt 16 m _ fun _ _ => by norm_num)
    rw [← packSum_slot 16 m _ lt]
    refine packSum_congr _ _ fun j hj => ?_
    rw [slot_land, slot_packSum 16 m _ (fun _ _ => by norm_num) j hj, land32767, slot_eq, ln]
    exact Nat.mod_mod_of_dvd _ (by norm_num)
  have h := Nat.eq_of_beq_eq_true h
  rw [key, key] at h
  have e1 : Nat.sub (Nat.add (packSum 16 m fun j => ln Y j) (packSum 16 m fun _ => 32768)) (packSum 16 m fun j => ln X j) =
      packSum 16 m fun j => ln Y j + 32768 - ln X j := by
    show packSum _ _ _ + packSum _ _ _ - _ = _
    rw [← packSum_add, packSum_sub]
    intro j _; have := ln_lt X j; omega
  have small : ∀ j < m, ln Y j + 32768 - ln X j < 2 ^ 16 := fun j _ => by have := ln_lt Y j; omega
  rw [e1] at h
  have h : (packSum 16 m fun j => ln Y j + 32768 - ln X j) &&& (packSum 16 m fun _ => 32768) = _ := h
  rw [packSum_and 16 m _ _ small (fun _ _ => by norm_num)] at h
  have := packSum_injective 16 m _ _ (fun j hj => lt_of_le_of_lt Nat.and_le_left (small j hj)) (fun _ _ => by norm_num) h j hj
  have le : (ln Y j + 32768 - ln X j) &&& 32768 ≤ ln Y j + 32768 - ln X j := Nat.and_le_left
  have := ln_lt X j
  omega

/-- the lanes of the mask are full -/
theorem lane_msk4 {S : ℕ → ℕ} {l : List ℕ} (h : Adm S l) {j : ℕ} (hj : j < 4) : lane (WideW.msk2 S l.length) (4 * wnum l + j) = 65535 := by
  have c := WideW.cell_msk h
  unfold WideW.cell at c
  unfold lane
  have e : WideW.msk2 S l.length / 2 ^ (16 * (4 * wnum l + j)) % 65536 = WideW.msk2 S l.length / 2 ^ (64 * wnum l) % 2 ^ 64 / 2 ^ (16 * j) % 65536 := by
    obtain ⟨c, hc⟩ : ∃ c, 64 = 16 * j + (16 + c) := ⟨64 - 16 * j - 16, by omega⟩
    rw [show 16 * (4 * wnum l + j) = 64 * wnum l + 16 * j by ring]
    conv_rhs => rw [show (2 : ℕ) ^ 64 = 2 ^ (16 * j + (16 + c)) by rw [← hc]]
    rw [pow_add 2 (16 * j) (16 + c), pow_add 2 16 c, Nat.mod_mul_right_div_self, show (2 : ℕ) ^ 16 = 65536 by norm_num, Nat.mod_mul_right_mod,
      Nat.div_div_eq_div_mul, ← pow_add]
  rw [e, c]
  interval_cases j <;> norm_num

theorem ln_cat2 {g : ℕ → ℕ} {k n i j : ℕ} (hj : j < 4) (hi : i < 3125 * n) :
    ln (WideW.cat2 g k n) (4 * i + j) = g (k + 16 * (i / 3125)) / 2 ^ (64 * (i % 3125) + 16 * j) % 32768 := by
  have hs := slot_packSum 200000 n (fun j => g (k + 16 * j) % 2 ^ 200000) (fun _ _ => Nat.mod_lt _ (by positivity)) (i / 3125) (by omega)
  rw [← WideW.cat2_eq, slot_eq] at hs
  have hs : _ = g (k + 16 * (i / 3125)) % 2 ^ 200000 := hs
  generalize g (k + 16 * (i / 3125)) = G at hs ⊢
  generalize WideW.cat2 g k n = Z at hs ⊢
  have m := Nat.mod_lt i (show 0 < 3125 by norm_num)
  have d := Nat.div_add_mod i 3125
  generalize i / 3125 = a at *
  generalize i % 3125 = b at *
  subst d
  obtain ⟨c, hc⟩ : ∃ c, 200000 = (64 * b + 16 * j) + (15 + c) := ⟨200000 - (64 * b + 16 * j) - 15, by omega⟩
  have cut : ∀ U : ℕ, U % 2 ^ 200000 / 2 ^ (64 * b + 16 * j) % 32768 = U / 2 ^ (64 * b + 16 * j) % 32768 := fun U => by
    rw [show (2 : ℕ) ^ 200000 = 2 ^ (64 * b + 16 * j) * (2 ^ 15 * 2 ^ c) by rw [← pow_add, ← pow_add, ← hc], Nat.mod_mul_right_div_self,
      show (2 : ℕ) ^ 15 = 32768 by norm_num, Nat.mod_mul_right_mod]
  rw [← cut G, ← hs, cut, ln, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; ring

variable {m h st i : ℕ} {t : Tr}

theorem cmpd4_ok {A d j : ℕ} {pre ps : List ℕ} (hi : i < 4)
    (h : WideW.cmpd2 (packSum 16 m fun _ => 32767) (packSum 16 m fun _ => 32768) A (WideW.msk2 (zer j) (pre ++ 0 :: ps).length) j d = true)
    (hpre : ∀ p ∈ pre, p ≤ 7) (hps : ∀ p ∈ ps, p ≤ 7) (e : ps.length = j) (hm : 4 * 5 ^ (pre ++ 0 :: ps).length ≤ m) :
    ln A (4 * wnum (pre ++ 0 :: ps) + i) ≤ ln A (4 * wnum (pre ++ (d + 3) :: ps) + i) := by
  have a := adm_zer hpre hps e
  have M := lane_msk4 a hi
  have lt := wnum_lt a.le
  have := half4_ok h (j := 4 * wnum (pre ++ 0 :: ps) + i) (by omega)
  rw [ln_land M, ln_land M, show Nat.mul 64 (Nat.mul d (Nat.pow 5 j)) = 16 * (4 * (d * 5 ^ j)) by show 64 * (d * 5 ^ j) = _; ring, ln_shift] at this
  refine this.trans_eq (congrArg _ ?_)
  rw [wnum_append, wnum_append, wnum_cons, wnum_cons, List.length_cons, List.length_cons, e, Nat.add_sub_cancel]; ring

theorem fill_word4 {A : ℕ} {f : ℕ → ℕ} (hi : i < 4) (hf : ∀ n, f n = ln A (4 * n + i)) (h2m : 4 * 5 ^ h ≤ m)
    (hc : WideW.places2 (packSum 16 m fun _ => 32767) (packSum 16 m fun _ => 32768) A h st h = true) {ps ds : List ℕ} (F : List.Forall₂ (Lets st) ps ds) :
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
      have j := WideW.places2_get hc (j := ps.length) (by simp at len; omega)
      rw [← len] at j
      obtain ⟨c5, j⟩ := (Bool.and_eq_true _ _).mp j
      obtain ⟨c6, j⟩ := (Bool.and_eq_true _ _).mp j
      obtain ⟨c4, c7⟩ := (Bool.and_eq_true _ _).mp j
      have lm : 4 * 5 ^ (pre ++ 0 :: ps).length ≤ m := by rw [len]; exact h2m
      obtain rfl | rfl | rfl | rfl : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
      · refine cmpd4_ok hi (d := 1) (((Bool.or_eq_true _ _).mp c4).resolve_left fun k => ?_) hpre hps rfl lm
        have k := Nat.eq_of_beq_eq_true k
        rcases s4 rfl with rfl | rfl <;> exact absurd k (by decide)
      · exact cmpd4_ok hi (d := 2) c5 hpre hps rfl lm
      · exact cmpd4_ok hi (d := 3) c6 hpre hps rfl lm
      · refine cmpd4_ok hi (d := 4) (((Bool.or_eq_true _ _).mp c7).resolve_left fun k => ?_) hpre hps rfl lm
        have k := Nat.ble_eq.mp k
        have := s7 rfl; omega

theorem ones_div4 (m : ℕ) : Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 m)) 1) 65535 = packSum 16 m fun _ => 1 := by
  rw [← ones_eq 16 m (by norm_num)]
  show (1 <<< (16 * m) - 1) / 65535 = (1 <<< (16 * m) - 1) / mask 16
  rw [mask_eq]; norm_num

theorem tabH4_ok {n : ℕ} (hn : 5 ^ h ≤ 3125 * n) (hm : 4 * 5 ^ h ≤ m) (ok : tabH4 t h n m = true) : TabOk t h := by
  intro i hi st hst ps ds len F
  have ok : tabH41 t h n (packSum 16 m fun _ => 1) = true := by
    unfold tabH4 at ok; rwa [force_eq, ones_div4] at ok
  unfold tabH41 at ok
  have mul1 : ∀ c, Nat.mul (packSum 16 m fun _ => 1) c = packSum 16 m fun _ => c := fun c => by
    show _ * c = _; rw [packSum_const 16 m c, mul_comm]
  rw [force_eq, force_eq, force_eq, force_eq, mul1, mul1] at ok
  have dl := (lets_le F).2
  have val : ∀ st k, k < 5 ^ h → tabVal4 t st h k i = ln (WideW.cat2 t.get (h % 4 + 4 * st) n) (4 * k + i) := fun st k hk => by
    rw [ln_cat2 hi (hk.trans_le hn)]; rfl
  have s : WideW.tabSt2 t h n st (packSum 16 m fun _ => 32767) (packSum 16 m fun _ => 32768) (WideW.msk2 (fun _ => 30) h) (WideW.cat2 t.get (h % 4 + 4 * 3) n) = true := by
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
  refine (fill_word4 (f := fun k => ln (WideW.cat2 t.get (h % 4 + 4 * st) n) (4 * k + i)) hi (fun _ => rfl) hm s2 F [] (by simp)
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
  have M := lane_msk4 (ad ds dl) hi
  rw [len] at M
  have := half4_ok s1 (j := 4 * wnum ds + i) (by omega)
  rw [ln_land M, ln_land M] at this
  exact this

theorem tabHs4_ok {t : Tr} {h : ℕ} (h4 : 4 ≤ h) (h7 : h ≤ 7) (ok : tabHs4 t h = true) : TabOk t h := by
  obtain rfl | rfl | rfl | rfl : h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 := by omega
  exacts [tabH4_ok (n := 1) (by norm_num) (by norm_num) ok, tabH4_ok (n := 1) (by norm_num) (by norm_num) ok,
    tabH4_ok (n := 5) (by norm_num) (by norm_num) ok, tabH4_ok (n := 25) (by norm_num) (by norm_num) ok]

theorem tabChk4_ok {C : Cls} (r4 : 4 ≤ C.rd) (r7 : C.rd ≤ 7) (ok : tabChk4 C = true) :
    TabOk C.t0 C.rd ∧ (∀ h, 4 ≤ h → h ≤ 7 → TabOk C.t1 h) ∧ ∀ h, 4 ≤ h → h ≤ 7 → TabOk C.t2 h := by
  obtain ⟨a, ok⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨hb, hc⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨b4, hb⟩ := (Bool.and_eq_true _ _).mp hb
  obtain ⟨b5, hb⟩ := (Bool.and_eq_true _ _).mp hb
  obtain ⟨b6, b7⟩ := (Bool.and_eq_true _ _).mp hb
  obtain ⟨c4, hc⟩ := (Bool.and_eq_true _ _).mp hc
  obtain ⟨c5, hc⟩ := (Bool.and_eq_true _ _).mp hc
  obtain ⟨c6, c7⟩ := (Bool.and_eq_true _ _).mp hc
  refine ⟨tabHs4_ok r4 r7 a, fun h h4 h7 => tabHs4_ok h4 h7 ?_, fun h h4 h7 => tabHs4_ok h4 h7 ?_⟩
  all_goals obtain rfl | rfl | rfl | rfl : h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 := by omega
  exacts [b4, b5, b6, b7, c4, c5, c6, c7]

end Tammes.Big.W
