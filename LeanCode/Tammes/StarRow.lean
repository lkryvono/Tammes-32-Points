import Tammes.StarTab
import Tammes.StarPatch

/-! # An accepted row gives a lower bound for a star (worker E)

`sg_ok`: one star, `pr_ok`: two adjacent stars, `ring_ok`: a star with its second ring. The kernel tests are in `Tammes/StarK.lean`, the mathematics in `Tammes/StarPatch.lean`. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
open FaceK (force and2)
open CertK (and2_iff fast_force all_iff)

variable {c0 : ℝ} {m : ℕ} {l : List ℕ} {P : Pm}

/-! ### Edges -/
theorem fE_eq (E i : ℕ) : fE E i = E / 2 ^ i % 65536 := by
  show (E >>> i) &&& (2 ^ 16 - 1) = _
  rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
theorem rv_eq (E : ℕ) : rv E = E % 4294967296 + (E / 281474976710656 % 65536 * 4294967296 + E / 4294967296 % 65536 * 281474976710656) := by
  have a : rv E = (E &&& (2 ^ 32 - 1)) + ((fE E 48) <<< 32 + (fE E 32) <<< 48) := rfl
  rw [a, fE_eq, fE_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod]
  norm_num
theorem ed_rv (E : ℕ) : ed (rv E) = Ed.rev (ed E) := by
  have h0 : fE (rv E) 0 = fE E 0 := by rw [fE_eq, fE_eq, rv_eq]; norm_num; omega
  have h1 : fE (rv E) 16 = fE E 16 := by rw [fE_eq, fE_eq, rv_eq]; norm_num; omega
  have h2 : fE (rv E) 32 = fE E 48 := by rw [fE_eq, fE_eq, rv_eq]; norm_num; omega
  have h3 : fE (rv E) 48 = fE E 32 := by
    rw [fE_eq, fE_eq, rv_eq, show (2 : ℕ) ^ 48 = 281474976710656 by norm_num, show (2 : ℕ) ^ 32 = 4294967296 by norm_num]
    have := Nat.mod_lt E (show 0 < 4294967296 by norm_num)
    have := Nat.mod_lt (E / 281474976710656) (show 0 < 65536 by norm_num)
    have := Nat.mod_lt (E / 4294967296) (show 0 < 65536 by norm_num)
    generalize E % 4294967296 = a at *
    generalize E / 281474976710656 % 65536 = b at *
    generalize E / 4294967296 % 65536 = c at *
    omega
  unfold ed Ed.rev
  rw [h0, h1, h2, h3]
  simp only [neg_sub]
theorem ed0 (E : ℕ) : 0 ≤ (ed E).1 ∧ 0 ≤ (ed E).2.1 := ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩
theorem ed_bd (h : P.q < 65536) : ed P.bd = (0, (P.q : ℤ), 0) := by
  have b : P.bd = 65536 * P.q := rfl
  have h0 : fE P.bd 0 = 0 := by rw [fE_eq, b]; norm_num
  have h1 : fE P.bd 16 = P.q := by rw [fE_eq, b]; norm_num; omega
  have h2 : fE P.bd 32 = 0 := by rw [fE_eq, b]; norm_num; omega
  have h3 : fE P.bd 48 = 0 := by rw [fE_eq, b]; norm_num; omega
  unfold ed; rw [h0, h1, h2, h3]; rfl

/-! ### Faces with free corners -/
theorem side_add {a z : ℕ} (h : z ≤ a) (n q b : ℤ) (R g : ℝ) : side c0 (-((a - z : ℕ) : ℤ)) n q b R g = side c0 (-(a : ℤ)) n q b R g + z * om R g := by
  unfold side; rw [Nat.cast_sub h]; push_cast; ring

theorem fc_le (G : Good c0 m l P.L) {a0 E0 a1 E1 a2 E2 M : ℕ} (h : fc P.L a0 E0 a1 E1 a2 E2 M = true) {R g0 g1 g2 : ℝ} (t : Tile c0 c0 R g0 g1 g2) :
    2 ^ 16 * (side c0 (-(a0 : ℤ)) (ed E0).1 (ed E0).2.1 (ed E0).2.2 R g0 + side c0 (-(a1 : ℤ)) (ed E1).1 (ed E1).2.1 (ed E1).2.2 R g1
      + side c0 (-(a2 : ℤ)) (ed E2).1 (ed E2).2.1 (ed E2).2.2 R g2) ≤ (M : ℝ) - 1099511627776 := by
  have := fc_ok G h _ _ _ _ t
  rw [le_div_iff₀ (by norm_num)] at this
  push_cast at this
  linarith

theorem fk_le (G : Good c0 m l P.L) {a0 E0 a1 E1 a2 E2 M k k0 k1 k2 : ℕ} (h : fk P a0 E0 a1 E1 a2 E2 M k k0 k1 k2 = true) {R g0 g1 g2 : ℝ} (t : Tile c0 c0 R g0 g1 g2) :
    2 ^ 16 * (side c0 (-(a0 : ℤ)) (ed E0).1 (ed E0).2.1 (ed E0).2.2 R g0 + side c0 (-(a1 : ℤ)) (ed E1).1 (ed E1).2.1 (ed E1).2.2 R g1
      + side c0 (-(a2 : ℤ)) (ed E2).1 (ed E2).2.1 (ed E2).2.2 R g2) + P.e * (2 ^ 16 * (k0 * om R g0 + k1 * om R g1 + k2 * om R g2) - P.an * k) ≤ (M : ℝ) - 1099511627776 := by
  unfold fk at h
  simp only [fast_force, and2_iff] at h
  obtain ⟨⟨h0, h1, h2⟩, h⟩ := h
  have h0 : P.e * k0 ≤ a0 := Nat.le_of_ble_eq_true h0
  have h1 : P.e * k1 ≤ a1 := Nat.le_of_ble_eq_true h1
  have h2 : P.e * k2 ≤ a2 := Nat.le_of_ble_eq_true h2
  have h : fc P.L (a0 - P.e * k0) E0 (a1 - P.e * k1) E1 (a2 - P.e * k2) E2 (M + P.e * P.an * k) = true := h
  have := fc_le G h t
  rw [side_add h0, side_add h1, side_add h2] at this
  push_cast at this
  linarith

theorem ife_or {f : Bool} (h : ife P f = true) : (P.e : ℝ) = 0 ∨ f = true := by
  unfold ife at h
  rcases e : P.e with _ | n
  · left; simp
  · right; rw [e] at h; exact h

theorem f0_ok (G : Good c0 m l P.L) {a0 E0 a1 E1 a2 E2 M : ℕ} (h : fc P.L a0 E0 a1 E1 a2 E2 M = true) :
    FB c0 P.e P.an (-(a0 : ℤ), ed E0) (-(a1 : ℤ), ed E1) (-(a2 : ℤ), ed E2) false false false ((M : ℤ) - 1099511627776) := by
  intro R g0 g1 g2 t
  have k0 := fc_le G h t
  simp only [if_false, Bool.false_eq_true]
  push_cast at k0 ⊢
  linarith

theorem f1_ok (G : Good c0 m l P.L) {a0 E0 a1 E1 a2 E2 M : ℕ} (h : f1 P a0 E0 a1 E1 a2 E2 M = true) :
    FB c0 P.e P.an (-(a0 : ℤ), ed E0) (-(a1 : ℤ), ed E1) (-(a2 : ℤ), ed E2) false true false ((M : ℤ) - 1099511627776) := by
  intro R g0 g1 g2 t
  unfold f1 at h
  obtain ⟨h0, h1⟩ := and2_iff.mp h
  have k0 := fc_le G h0 t
  simp only [if_true, if_false, Bool.false_eq_true, Int.cast_natCast]
  push_cast
  rcases ife_or h1 with e | h1
  · rw [e]; linarith
  · have k1 := fk_le G h1 t
    push_cast at k1
    rcases le_total 0 (2 ^ 16 * (om R g0 + om R g1) - (P.an : ℝ)) with s | s
    · rw [max_eq_right s]; linarith
    · rw [max_eq_left s]; linarith

theorem f2_ok (G : Good c0 m l P.L) {a0 E0 a1 E1 a2 E2 M : ℕ} (h : f2 P a0 E0 a1 E1 a2 E2 M = true) :
    FB c0 P.e P.an (-(a0 : ℤ), ed E0) (-(a1 : ℤ), ed E1) (-(a2 : ℤ), ed E2) false false true ((M : ℤ) - 1099511627776) := by
  intro R g0 g1 g2 t
  unfold f2 at h
  obtain ⟨h0, h1⟩ := and2_iff.mp h
  have k0 := fc_le G h0 t
  simp only [if_true, if_false, Bool.false_eq_true, Int.cast_natCast]
  push_cast
  rcases ife_or h1 with e | h1
  · rw [e]; linarith
  · have k1 := fk_le G h1 t
    push_cast at k1
    rcases le_total 0 (2 ^ 16 * (om R g1 + om R g2) - (P.an : ℝ)) with s | s
    · rw [max_eq_right s]; linarith
    · rw [max_eq_left s]; linarith

theorem f4_ok (G : Good c0 m l P.L) {a0 E0 a1 E1 a2 E2 M : ℕ} (h : f4 P a0 E0 a1 E1 a2 E2 M = true) :
    FB c0 P.e P.an (-(a0 : ℤ), ed E0) (-(a1 : ℤ), ed E1) (-(a2 : ℤ), ed E2) false true true ((M : ℤ) - 1099511627776) := by
  intro R g0 g1 g2 t
  unfold f4 at h
  obtain ⟨h0, h1⟩ := and2_iff.mp h
  have k0 := fc_le G h0 t
  simp only [if_true, if_false, Bool.false_eq_true, Int.cast_natCast]
  push_cast
  rcases ife_or h1 with e | h1
  · rw [e]; linarith
  · simp only [and2_iff] at h1
    have k1 := fk_le G h1.1 t
    have k2 := fk_le G h1.2.1 t
    have k3 := fk_le G h1.2.2 t
    push_cast at k1 k2 k3
    rcases le_total 0 (2 ^ 16 * (om R g0 + om R g1) - (P.an : ℝ)) with s | s <;> rcases le_total 0 (2 ^ 16 * (om R g1 + om R g2) - (P.an : ℝ)) with s' | s' <;>
      simp only [max_eq_right s, max_eq_right s', max_eq_left s, max_eq_left s'] <;> linarith

theorem f8_ok (G : Good c0 m l P.L) {a E M : ℕ} (h : f8 P a E M = true) :
    FB c0 P.e P.an (-(a : ℤ), ed E) (-(a : ℤ), ed E) (-(a : ℤ), ed E) true true true ((M : ℤ) - 1099511627776) := by
  intro R g0 g1 g2 t
  unfold f8 at h
  obtain ⟨h0, h1⟩ := and2_iff.mp h
  have k0 := fc_le G h0 t
  simp only [if_true, Int.cast_natCast]
  push_cast
  rcases ife_or h1 with e | h1
  · rw [e]; linarith
  · simp only [and2_iff] at h1
    obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, d⟩ := h1
    have a1 := fk_le G a1 t
    have a2 := fk_le G a2 t
    have a3 := fk_le G a3 t
    have b1 := fk_le G b1 t
    have b2 := fk_le G b2 t
    have b3 := fk_le G b3 t
    have d := fk_le G d t
    push_cast at a1 a2 a3 b1 b2 b3 d
    rcases le_total 0 (2 ^ 16 * (om R g2 + om R g0) - (P.an : ℝ)) with s | s <;> rcases le_total 0 (2 ^ 16 * (om R g0 + om R g1) - (P.an : ℝ)) with s' | s' <;>
      rcases le_total 0 (2 ^ 16 * (om R g1 + om R g2) - (P.an : ℝ)) with s'' | s'' <;>
      simp only [max_eq_right s, max_eq_right s', max_eq_right s'', max_eq_left s, max_eq_left s', max_eq_left s''] <;> linarith

/-! ### Weights and scores -/
theorem wt_ok {x y : ℕ} {f : ℕ → Bool} (h : wt P false x y f = true) : ∃ a : ℕ, f a = true ∧ -(a : ℤ) = ((x : ℤ) - 1048576) + ((y : ℤ) - 1048576) - 2 * (P.S : ℤ) := by
  unfold wt at h
  simp only [fast_force] at h
  cases e : Nat.ble (Nat.add x y) (Nat.add (Nat.mul 2 P.S) 2097152) with
  | false => rw [e] at h; exact absurd h (by simp)
  | true =>
    rw [e] at h
    have e : x + y ≤ 2 * P.S + 2097152 := Nat.le_of_ble_eq_true e
    exact ⟨2 * P.S + 2097152 - (x + y), h, by omega⟩

theorem leI_iff' {a b : ℤ} : FaceK.leI a b = true ↔ a ≤ b := by
  unfold FaceK.leI
  constructor
  · intro h
    have : 0 ≤ b - a := by
      cases e : b - a with
      | ofNat n => exact Int.natCast_nonneg n
      | negSucc n => rw [show Int.sub b a = b - a from rfl, e] at h; exact absurd h (by simp)
    omega
  · intro h
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h)
    rw [show Int.sub b a = b - a from rfl, hn]; rfl

theorem score_ok {s mu k Ms nf lo ld : ℕ} (h : score P s mu k Ms nf lo ld = true) :
    (s : ℝ) ≤ ((mu : ℝ) - 1048576 * k - P.e * lo) * (2 * (2 ^ 16 * Real.pi)) - nf * P.b - Ms + 1099511627776 * nf + P.e * P.an * ld := by
  unfold score at h
  simp only [and2_iff, leI_iff'] at h
  obtain ⟨h1, h2⟩ := h
  have h1 : (1000000000000000 : ℤ) * (((s + nf * P.b + Ms : ℕ) : ℤ) - ((1099511627776 * nf : ℕ) : ℤ) - ((P.e * P.an * ld : ℕ) : ℤ))
      ≤ ((mu : ℤ) - ((1048576 * k + P.e * lo : ℕ) : ℤ)) * 411774832291321348096 := h1
  have h2 : (1000000000000000 : ℤ) * (((s + nf * P.b + Ms : ℕ) : ℤ) - ((1099511627776 * nf : ℕ) : ℤ) - ((P.e * P.an * ld : ℕ) : ℤ))
      ≤ ((mu : ℤ) - ((1048576 * k + P.e * lo : ℕ) : ℤ)) * 411774832291321479168 := h2
  have h1 : (1000000000000000 : ℝ) * (((s : ℝ) + nf * P.b + Ms) - 1099511627776 * nf - P.e * P.an * ld) ≤ ((mu : ℝ) - (1048576 * k + P.e * lo)) * 411774832291321348096 := by exact_mod_cast h1
  have h2 : (1000000000000000 : ℝ) * (((s : ℝ) + nf * P.b + Ms) - 1099511627776 * nf - P.e * P.an * ld) ≤ ((mu : ℝ) - (1048576 * k + P.e * lo)) * 411774832291321479168 := by exact_mod_cast h2
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  rw [show (mu : ℝ) - 1048576 * k - P.e * lo = (mu : ℝ) - (1048576 * k + P.e * lo) by ring]
  generalize (mu : ℝ) - (1048576 * k + P.e * lo) = c at *
  rcases le_total 0 c with n | n
  · have := mul_le_mul_of_nonneg_left (show (411774832291321348096 : ℝ) ≤ 1000000000000000 * (2 * (2 ^ 16 * Real.pi)) by linarith) n
    linarith
  · have := mul_le_mul_of_nonpos_left (show 1000000000000000 * (2 * (2 ^ 16 * Real.pi)) ≤ (411774832291321479168 : ℝ) by linarith) n
    linarith

/-! ### Lists -/
theorem nth_eq : ∀ (l : List ℕ) (i : ℕ), nth l i = l.getD i 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => nth_eq l i
theorem len_eq : ∀ l : List ℕ, lng l = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_eq l)
theorem sumL_eq (l : List ℕ) : sumL l = ∑ i ∈ range (lng l), nth l i := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 : sumL (a :: l) = a + sumL l := rfl
    have h2 : lng (a :: l) = lng l + 1 := rfl
    rw [h1, h2, sum_range_succ', ih]
    exact Nat.add_comm _ _
theorem cnt_eq (f : ℕ → ℕ) (l : List ℕ) : cnt f l = ∑ i ∈ range (lng l), f (nth l i) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 : cnt f (a :: l) = f a + cnt f l := rfl
    have h2 : lng (a :: l) = lng l + 1 := rfl
    rw [h1, h2, sum_range_succ', ih]
    exact Nat.add_comm _ _
theorem sumLL_eq (l : List (List ℕ)) : sumLL l = ∑ i ∈ range l.length, sumL (nthL l i) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 : sumLL (a :: l) = sumL a + sumLL l := rfl
    rw [h1, List.length_cons, sum_range_succ', ih]
    exact Nat.add_comm _ _
theorem lenLL (l : List (List ℕ)) : (List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) l : ℕ) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih

/-! ### The rows -/
/-- the mark of a vertex of low degree -/
def mark (T : Atlas nv) (v : Fin nv) : ℝ := if (T.nbr v).card ≤ 5 then 1 else 0
/-- the cost with the parameters `P` -/
def pc (T : Atlas nv) (c0 : ℝ) (R g : Fin nv → Fin nv → ℝ) (P : Pm) : Fin nv → Fin nv → ℝ := cost T c0 R g P.S P.q P.b P.e P.an (mark T)

theorem low_eq (n : ℕ) : (low n : ℝ) = if n + 4 ≤ 5 then 1 else 0 := by
  unfold low
  cases e : Nat.ble n 1 with
  | true => have := Nat.le_of_ble_eq_true e
            rw [if_pos (by omega)]; exact Nat.cast_one
  | false => have : ¬ n ≤ 1 := fun h => by rw [Nat.ble_eq_true_of_le h] at e; exact absurd e (by simp)
             rw [if_neg (by omega)]; exact Nat.cast_zero
theorem lowd_eq (n : ℕ) : (lowd n : ℝ) = (if n + 4 ≤ 5 then 1 else 0) * ((n : ℝ) + 4) := by
  unfold lowd
  cases e : Nat.ble n 1 with
  | true => have := Nat.le_of_ble_eq_true e
            rw [if_pos (by omega), one_mul]; exact Nat.cast_add n 4
  | false => have : ¬ n ≤ 1 := fun h => by rw [Nat.ble_eq_true_of_le h] at e; exact absurd e (by simp)
             rw [if_neg (by omega), zero_mul]; exact Nat.cast_zero
theorem lw_eq' (n : ℕ) : lw P.e P.an (if n + 4 ≤ 5 then 1 else 0) (n + 4) = P.e * low n * (2 * (2 ^ 16 * Real.pi)) - P.e * P.an * lowd n := by
  unfold lw; rw [low_eq, lowd_eq]; push_cast; split_ifs <;> ring

variable {nv : ℕ} {T : Atlas nv} {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → V}
theorem base_q (h : base P = true) : P.q < 65536 := by
  unfold base at h; simp only [and2_iff] at h; exact Nat.le_of_ble_eq_true h.2.1
theorem pos_ok (G : Good c0 m l P.L) (B : base P = true) (H : Hyp T c0 Y R g P.q P.e (mark T)) : Cost T (pc T c0 R g P) := by
  have q := base_q B
  unfold base at B
  simp only [and2_iff] at B
  have h := f8_ok G B.2.2
  have b : P.b ≤ 1099511627776 := Nat.le_of_ble_eq_true B.1
  rw [ed_bd q] at h
  refine H.pos ?_
  have e : (((Nat.sub 1099511627776 P.b : ℕ) : ℤ) - 1099511627776) = -(P.b : ℤ) := by
    have : Nat.sub 1099511627776 P.b + P.b = 1099511627776 := Nat.sub_add_cancel b
    omega
  rw [e] at h
  exact h

theorem z0_eq : ((z0 : ℕ) : ℤ) - 1048576 = 0 := by norm_num [z0]
theorem sd_eq {a : ℕ} {w : ℤ} {S : ℤ} {E : ℕ} (h : -(a : ℤ) = w - 2 * S) : (-(a : ℤ), ed E) = sd (w - 2 * S) (ed E) := by rw [h]; rfl

/-- **One star** -/
theorem sg_ok (G : Good c0 m l P.L) (B : base P = true) (H : Hyp T c0 Y R g P.q P.e (mark T)) {r : Sg} (h : sgOK P r = true) {v : Fin nv} (hv : (T.nbr v).card = r.n + 4) :
    (r.s : ℝ) ≤ st T (pc T c0 R g P) v := by
  unfold sgOK at h
  obtain ⟨h, k⟩ := and2_iff.mp h
  obtain ⟨a, h, ea⟩ := wt_ok h
  obtain ⟨o, h, eo⟩ := wt_ok h
  simp only [fast_force] at h
  rw [z0_eq, add_zero] at ea
  rw [z0_eq, zero_add] at eo
  have f := f4_ok G h
  rw [sd_eq ea, sd_eq eo, sd_eq ea, ed_rv, ed_bd (base_q B)] at f
  have := H.L_ge (b := P.b) v (ed0 _).1 (ed0 _).2 f
  have k := score_ok k
  rw [hv] at this
  have hm : mark T v = if r.n + 4 ≤ 5 then 1 else 0 := by unfold mark; rw [hv]
  rw [hm, lw_eq'] at this
  refine le_trans ?_ this
  refine k.trans (le_of_eq ?_)
  have e1 : ((Nat.mul (Nat.add r.n 4) r.M : ℕ) : ℝ) = (r.n + 4) * r.M := by show (((r.n + 4) * r.M : ℕ) : ℝ) = _; push_cast; ring
  have e2 : ((Nat.add r.n 4 : ℕ) : ℝ) = r.n + 4 := by show ((r.n + 4 : ℕ) : ℝ) = _; push_cast; ring
  rw [e1, e2]; push_cast; ring

/-- **Two adjacent stars** -/
theorem pr_ok (G : Good c0 m l P.L) (B : base P = true) (H : Hyp T c0 Y R g P.q P.e (mark T)) {r : Pr} (h : prOK P r = true) {v x : Fin nv} (e : T.edge v x)
    (hv : (T.nbr v).card = r.n + 4) (hx : (T.nbr x).card = r.k + 4) : (r.s : ℝ) ≤ Ds T (pc T c0 R g P) v x := by
  unfold prOK at h
  obtain ⟨a, h, ea⟩ := wt_ok h
  obtain ⟨c, h, ec⟩ := wt_ok h
  obtain ⟨y, h, ey⟩ := wt_ok h
  obtain ⟨o, h, eo⟩ := wt_ok h
  simp only [fast_force, and2_iff, all_iff] at h
  obtain ⟨h0, h1, h2, h3, ⟨l1, l2⟩, k⟩ := h
  rw [z0_eq, add_zero] at ea ec
  rw [z0_eq, zero_add] at eo
  have h0 := f1_ok G h0
  have h1 := f1_ok G h1
  rw [sd_eq ec, sd_eq ea, sd_eq ey, ed_rv] at h0
  rw [sd_eq ea, sd_eq ec, sd_eq ey, ed_rv, ed_rv] at h1
  have l1 : lng r.MV = r.n + 2 := Nat.eq_of_beq_eq_true l1
  have l2 : lng r.MU = r.k + 2 := Nat.eq_of_beq_eq_true l2
  have := H.D_ge (b := P.b) (an := P.an) e (n := r.n + 2) (k := r.k + 2) hv hx (m0 := (r.m0 : ℤ) - 1048576) (m1 := (r.m1 : ℤ) - 1048576) (E := ed r.E)
    (V := fun i => ed (nth r.V (i - 1))) (U := fun i => ed (nth r.U (i - 1))) (M0 := (r.M0 : ℤ) - 1099511627776) (M1 := (r.M1 : ℤ) - 1099511627776)
    (MV := fun i => (nth r.MV (i - 1) : ℤ) - 1099511627776) (MU := fun i => (nth r.MU (i - 1) : ℤ) - 1099511627776)
    (ed0 _) (fun _ _ _ => ed0 _) (fun _ _ _ => ed0 _) h0 h1
    (fun i i1 i2 => by
      have f := f4_ok G (h2 (i - 1) (by show i - 1 < r.n + 2; omega))
      rw [sd_eq ea, sd_eq eo, sd_eq ea, ed_rv, ed_bd (base_q B), show Nat.add (i - 1) 1 = i + 1 - 1 by show i - 1 + 1 = _; omega] at f
      exact f)
    (fun i i1 i2 => by
      have f := f4_ok G (h3 (i - 1) (by show i - 1 < r.k + 2; omega))
      rw [sd_eq ec, sd_eq eo, sd_eq ec, ed_rv, ed_bd (base_q B), show Nat.add (i - 1) 1 = i + 1 - 1 by show i - 1 + 1 = _; omega] at f
      exact f)
  have k := score_ok k
  have hm : mark T v = if r.n + 4 ≤ 5 then 1 else 0 := by unfold mark; rw [hv]
  have hn : mark T x = if r.k + 4 ≤ 5 then 1 else 0 := by unfold mark; rw [hx]
  rw [hm, hn, show r.n + 2 + 2 = r.n + 4 by ring, show r.k + 2 + 2 = r.k + 4 by ring, lw_eq', lw_eq'] at this
  refine le_trans (k.trans (le_of_eq ?_)) this
  have s1 : (((sumL r.MV : ℕ)) : ℝ) = ∑ i ∈ range (r.n + 2), (nth r.MV i : ℝ) := by rw [sumL_eq, l1]; push_cast; rfl
  have s2 : (((sumL r.MU : ℕ)) : ℝ) = ∑ i ∈ range (r.k + 2), (nth r.MU i : ℝ) := by rw [sumL_eq, l2]; push_cast; rfl
  have e1 : ((Nat.add (Nat.add r.M0 r.M1) (Nat.add (sumL r.MV) (sumL r.MU)) : ℕ) : ℝ) = r.M0 + r.M1 + (sumL r.MV + sumL r.MU) := by
    show ((r.M0 + r.M1 + (sumL r.MV + sumL r.MU) : ℕ) : ℝ) = _; push_cast; ring
  have e2 : ((Nat.add (Nat.add r.n r.k) 6 : ℕ) : ℝ) = r.n + r.k + 6 := by show ((r.n + r.k + 6 : ℕ) : ℝ) = _; push_cast; ring
  have e3 : ((Nat.add r.m0 r.m1 : ℕ) : ℝ) = r.m0 + r.m1 := by show ((r.m0 + r.m1 : ℕ) : ℝ) = _; push_cast; ring
  have e4 : ((Nat.add (low r.n) (low r.k) : ℕ) : ℝ) = low r.n + low r.k := by show ((low r.n + low r.k : ℕ) : ℝ) = _; push_cast; ring
  have e5 : ((Nat.add (lowd r.n) (lowd r.k) : ℕ) : ℝ) = lowd r.n + lowd r.k := by show ((lowd r.n + lowd r.k : ℕ) : ℝ) = _; push_cast; ring
  rw [e1, e2, e3, e4, e5, s1, s2]
  push_cast
  simp only [Nat.add_sub_cancel_left, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  push_cast; ring

/-- the numbers of the degrees round `v` from `u` on are the list `w` -/
def Word (T : Atlas nv) (v u : Fin nv) (w : List ℕ) : Prop := (T.nbr v).card = w.length ∧ ∀ i < w.length, (T.nbr (lk T v u i)).card = w.getD i 0 + 4

theorem lk_mod (r : T.Regular) {v u : Fin nv} (e : T.edge v u) (i : ℕ) : lk T v u i = lk T v u (i % (T.nbr v).card) := by
  conv_lhs => rw [← Nat.mod_add_div i (T.nbr v).card]
  generalize i % (T.nbr v).card = a
  generalize i / (T.nbr v).card = b
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.mul_succ, ← Nat.add_assoc, lk_card r e, ih]

/-- **A star with its second ring** -/
theorem ring_ok (G : Good c0 m l P.L) (B : base P = true) (H : Hyp T c0 Y R g P.q P.e (mark T)) {r : Rw} (h : ringOK P r = true) {v u : Fin nv} (e : T.edge v u)
    (hw : Word T v u r.w) : (r.s : ℝ) ≤ Rs T (pc T c0 R g P) v := by
  obtain ⟨hd, hw⟩ := hw
  unfold ringOK at h
  simp only [fast_force, and2_iff, all_iff, lenLL] at h
  rw [len_eq r.w, ← hd] at h
  set d := (T.nbr v).card with hdd
  obtain ⟨⟨d4, l1, l2, l3, l4⟩, hF, k⟩ := h
  have d4 : 4 ≤ d := Nat.le_of_ble_eq_true d4
  have l1 : lng r.m = d := Nat.eq_of_beq_eq_true l1
  have l2 : lng r.MC = d := Nat.eq_of_beq_eq_true l2
  have l3 : lng r.MO = d := Nat.eq_of_beq_eq_true l3
  have l4 : r.MF.length = d := Nat.eq_of_beq_eq_true l4
  have lw' : lng r.w = d := by rw [len_eq, hd]
  have hn (i : ℕ) : (T.nbr (lk T v u i)).card = nth r.w (i % d) + 4 := by
    rw [lk_mod H.r e i, nth_eq]; exact hw _ (by rw [← hd]; exact Nat.mod_lt _ (by omega))
  have F (i : ℕ) (hi : i < d) := hF i hi
  have md (i : ℕ) (hi : i < d) : i % d = i := Nat.mod_eq_of_lt hi
  have key : ∀ i < d, FB c0 P.e P.an (sd (((r.m0 : ℤ) - 1048576) + ((nth r.m (i % d) : ℤ) - 1048576) - 2 * P.S) (ed (nth r.W (i % d))))
        (sd (((nth r.m (i % d) : ℤ) - 1048576) + ((nth r.m ((i + 1) % d) : ℤ) - 1048576) - 2 * P.S) (ed (nth r.Z (i % d))))
        (sd (((r.m0 : ℤ) - 1048576) + ((nth r.m ((i + 1) % d) : ℤ) - 1048576) - 2 * P.S) (Ed.rev (ed (nth r.W ((i + 1) % d))))) false false false ((nth r.MC (i % d) : ℤ) - 1099511627776)
      ∧ FB c0 P.e P.an (sd (((nth r.m (i % d) : ℤ) - 1048576) + ((nth r.m ((i + 1) % d) : ℤ) - 1048576) - 2 * P.S) (Ed.rev (ed (nth r.Z (i % d)))))
        (sd (((nth r.m (i % d) : ℤ) - 1048576) - 2 * P.S) (ed (nth (nthL r.U (i % d)) (nth r.w (i % d)))))
        (sd (((nth r.m ((i + 1) % d) : ℤ) - 1048576) - 2 * P.S) (Ed.rev (ed (nth (nthL r.U ((i + 1) % d)) 0)))) false false true ((nth r.MO (i % d) : ℤ) - 1099511627776)
      ∧ lng (nthL r.MF (i % d)) = nth r.w (i % d)
      ∧ ∀ j < nth r.w (i % d), FB c0 P.e P.an (sd (((nth r.m (i % d) : ℤ) - 1048576) - 2 * P.S) (ed (nth (nthL r.U (i % d)) j))) (sd (0 - 2 * P.S) (0, (P.q : ℤ), 0))
        (sd (((nth r.m (i % d) : ℤ) - 1048576) - 2 * P.S) (Ed.rev (ed (nth (nthL r.U (i % d)) (j + 1))))) false true true ((nth (nthL r.MF (i % d)) j : ℤ) - 1099511627776) := by
    intro i hi
    have h := F i hi
    unfold ringFace at h
    simp only [fast_force] at h
    rw [show Nat.mod (Nat.add i 1) d = (i + 1) % d from rfl] at h
    obtain ⟨a0, h, e0⟩ := wt_ok h
    obtain ⟨a1, h, e1⟩ := wt_ok h
    obtain ⟨a2, h, e2⟩ := wt_ok h
    obtain ⟨ax, h, ex⟩ := wt_ok h
    obtain ⟨ay, h, ey⟩ := wt_ok h
    obtain ⟨o, h, eo⟩ := wt_ok h
    simp only [and2_iff, all_iff] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [z0_eq, add_zero] at ex ey
    rw [z0_eq, zero_add] at eo
    rw [md i hi]
    refine ⟨?_, ?_, Nat.eq_of_beq_eq_true h3, fun j hj => ?_⟩
    · have f := f0_ok G h1
      rw [sd_eq e0, sd_eq e1, sd_eq e2, ed_rv] at f
      exact f
    · have f := f2_ok G h2
      rw [sd_eq e1, sd_eq ex, sd_eq ey, ed_rv, ed_rv] at f
      exact f
    · have f := f4_ok G (h4 j hj)
      rw [sd_eq ex, sd_eq eo, sd_eq ex, ed_rv, ed_bd (base_q B)] at f
      exact f
  have := H.R_ge (b := P.b) (an := P.an) e hdd.symm (n := fun i => nth r.w (i % d)) hn (m0 := (r.m0 : ℤ) - 1048576) (m := fun i => (nth r.m (i % d) : ℤ) - 1048576)
    (W := fun i => ed (nth r.W (i % d))) (Z := fun i => ed (nth r.Z (i % d))) (U := fun i j => ed (nth (nthL r.U (i % d)) j))
    (MC := fun i => (nth r.MC (i % d) : ℤ) - 1099511627776) (MO := fun i => (nth r.MO (i % d) : ℤ) - 1099511627776)
    (MF := fun i j => (nth (nthL r.MF (i % d)) j : ℤ) - 1099511627776)
    (by simp only [Nat.mod_self, Nat.zero_mod]) (by simp only [Nat.mod_self, Nat.zero_mod]) (by simp only [Nat.mod_self, Nat.zero_mod])
    (fun _ _ => ed0 _) (fun _ _ => ed0 _) (fun _ _ _ _ => ed0 _) (fun i hi => (key i hi).1) (fun i hi => (key i hi).2.1) (fun i hi => (key i hi).2.2.2)
  refine le_trans ?_ this
  have k := score_ok k
  refine k.trans (le_of_eq ?_)
  have hm : mark T v = if (d - 4) + 4 ≤ 5 then 1 else 0 := by unfold mark; rw [← hdd, Nat.sub_add_cancel d4]
  have hm' (i : ℕ) : mark T (lk T v u i) = if nth r.w (i % d) + 4 ≤ 5 then 1 else 0 := by unfold mark; rw [hn i]
  have a1 : lw P.e P.an (mark T v) d = P.e * low (d - 4) * (2 * (2 ^ 16 * Real.pi)) - P.e * P.an * lowd (d - 4) := by
    have := lw_eq' (P := P) (d - 4)
    rw [Nat.sub_add_cancel d4] at this
    rw [hm, Nat.sub_add_cancel d4]; exact this
  have a2 : ∑ i ∈ range d, lw P.e P.an (mark T (lk T v u i)) (nth r.w (i % d) + 4) = P.e * (cnt low r.w : ℕ) * (2 * (2 ^ 16 * Real.pi)) - P.e * P.an * (cnt lowd r.w : ℕ) := by
    rw [cnt_eq, cnt_eq, lw']
    push_cast
    rw [mul_sum, mul_sum, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [hm', lw_eq', md i (mem_range.mp hi)]
  have a3 : ∑ i ∈ range d, (((nth r.m (i % d) : ℤ) - 1048576 : ℤ) : ℝ) = (sumL r.m : ℕ) - 1048576 * d := by
    rw [sumL_eq, l1]; push_cast
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_congr rfl fun i hi => by rw [md i (mem_range.mp hi)]]; ring
  have a4 : ∑ i ∈ range d, (((P.b : ℤ) : ℝ) + ((nth r.MC (i % d) : ℤ) - 1099511627776 : ℤ) + (((P.b : ℤ) : ℝ) + ((nth r.MO (i % d) : ℤ) - 1099511627776 : ℤ))
      + ∑ j ∈ range (nth r.w (i % d)), (((P.b : ℤ) : ℝ) + ((nth (nthL r.MF (i % d)) j : ℤ) - 1099511627776 : ℤ)))
      = (2 * d + (sumL r.w : ℕ)) * (P.b - 1099511627776) + (sumL r.MC : ℕ) + (sumL r.MO : ℕ) + (sumLL r.MF : ℕ) := by
    rw [sumLL_eq, l4, sumL_eq r.w, lw', sumL_eq r.MC, l2, sumL_eq r.MO, l3]
    push_cast
    have t : ∀ i ∈ range d, ((P.b : ℝ) + ((nth r.MC (i % d) : ℝ) - 1099511627776) + ((P.b : ℝ) + ((nth r.MO (i % d) : ℝ) - 1099511627776))
        + ∑ j ∈ range (nth r.w (i % d)), ((P.b : ℝ) + ((nth (nthL r.MF (i % d)) j : ℝ) - 1099511627776)))
        = 2 * (P.b - 1099511627776) + nth r.w i * (P.b - 1099511627776) + nth r.MC i + nth r.MO i + (sumL (nthL r.MF i) : ℕ) := fun i hi => by
      have hi := mem_range.mp hi
      have := (key i hi).2.2.1
      rw [md i hi] at this ⊢
      rw [sumL_eq, this]
      push_cast
      rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]; ring
    rw [sum_congr rfl t]
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul]; ring
  rw [a1, a2, a3, a4]
  have e1 : ((Nat.add r.m0 (sumL r.m) : ℕ) : ℝ) = r.m0 + (sumL r.m : ℕ) := by show ((r.m0 + sumL r.m : ℕ) : ℝ) = _; push_cast; ring
  have e2 : ((Nat.add d 1 : ℕ) : ℝ) = d + 1 := by show ((d + 1 : ℕ) : ℝ) = _; push_cast; ring
  have e3 : ((Nat.add (Nat.add (sumL r.MC) (sumL r.MO)) (sumLL r.MF) : ℕ) : ℝ) = (sumL r.MC : ℕ) + (sumL r.MO : ℕ) + (sumLL r.MF : ℕ) := by
    show ((sumL r.MC + sumL r.MO + sumLL r.MF : ℕ) : ℝ) = _; push_cast; ring
  have e4 : ((Nat.add (Nat.mul 2 d) (sumL r.w) : ℕ) : ℝ) = 2 * d + (sumL r.w : ℕ) := by show ((2 * d + sumL r.w : ℕ) : ℝ) = _; push_cast; ring
  have e5 : ((Nat.add (low (Nat.sub d 4)) (cnt low r.w) : ℕ) : ℝ) = low (d - 4) + (cnt low r.w : ℕ) := by show ((low (d - 4) + cnt low r.w : ℕ) : ℝ) = _; push_cast; ring
  have e6 : ((Nat.add (lowd (Nat.sub d 4)) (cnt lowd r.w) : ℕ) : ℝ) = lowd (d - 4) + (cnt lowd r.w : ℕ) := by show ((lowd (d - 4) + cnt lowd r.w : ℕ) : ℝ) = _; push_cast; ring
  rw [e1, e2, e3, e4, e5, e6]
  push_cast; ring

end Tammes.Star
