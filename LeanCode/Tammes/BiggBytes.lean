import Tammes.BigBytes
import Tammes.BiggKernel

/-! # The packed form of a state with up to 32 labels

The number of a state is a multiple of 8, and a field is 8 times a byte of its eighth part (`Tammes/BiggKernel.lean`). -/

namespace Tammes.Bigg
open Tammes.Wide hiding Enc wrd low wrd_zero cnt cnt_or dig_eq

/-! ### Fields -/
section

/-- the field at the place `k`: 8 times a byte -/
def fld (w k : ℕ) : ℕ := 8 * byt (w / 8) k

theorem land2040 (x : ℕ) : Nat.land x 2040 = 8 * (x / 8 % 256) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show Nat.land x 2040 = x &&& 2040 from rfl, Nat.testBit_and, show (2040 : ℕ) = 2 ^ 3 * 255 by norm_num, show 8 * (x / 8 % 256) = 2 ^ 3 * (x / 2 ^ 3 % 2 ^ 8) by norm_num,
    Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, show (255 : ℕ) = 2 ^ 8 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
  by_cases h3 : 3 ≤ i
  · simp [h3, Nat.sub_add_cancel h3, Bool.and_comm]
  · simp [h3]
theorem fl_eq (w k : ℕ) : Nat.land (Nat.shiftRight w (8 * k)) 2040 = fld w k := by
  rw [land2040, shr, fld, byt, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm (256 ^ k)]
theorem fl_zero (w : ℕ) : Nat.land w 2040 = fld w 0 := fl_eq w 0
theorem fld_lt (w k : ℕ) : fld w k ≤ 2040 := by have := byt_lt (w / 8) k; unfold fld; omega

theorem fld_add {w z k : ℕ} (h : fld w k + z < 2048) (hz : 8 ∣ z := by omega) (j : ℕ) : fld (w + z * 256 ^ k) j = fld w j + if j = k then z else 0 := by
  obtain ⟨y, rfl⟩ := hz
  unfold fld at h ⊢
  rw [show w + 8 * y * 256 ^ k = w + 8 * (y * 256 ^ k) by ring, Nat.add_mul_div_left _ _ (by norm_num), byt_add (by omega)]
  split_ifs <;> ring
theorem fld_sub {w z k : ℕ} (h : z ≤ fld w k) (hz : 8 ∣ z := by omega) (j : ℕ) : fld (w - z * 256 ^ k) j = fld w j - if j = k then z else 0 := by
  obtain ⟨y, rfl⟩ := hz
  unfold fld at h ⊢
  rw [show w - 8 * y * 256 ^ k = w - 8 * (y * 256 ^ k) by ring_nf, Nat.sub_mul_div, byt_sub (by omega)]
  split_ifs <;> omega
/-- three additions at different places -/
theorem fld_add3 {w x y z i j k : ℕ} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (hi : fld w i + x < 2048) (hj : fld w j + y < 2048)
    (hk : fld w k + z < 2048) (hx : 8 ∣ x := by omega) (hy : 8 ∣ y := by omega) (hz : 8 ∣ z := by omega) (n : ℕ) :
    fld (w + x * 256 ^ i + y * 256 ^ j + z * 256 ^ k) n = fld w n + (if n = i then x else 0) + (if n = j then y else 0) + (if n = k then z else 0) := by
  have h1 := fld_add hi hx
  have h2 := fld_add (w := w + x * 256 ^ i) (z := y) (k := j) (by rw [h1, if_neg ij.symm]; exact hj) hy
  rw [fld_add (by rw [h2, h1, if_neg ik.symm, if_neg jk.symm]; exact hk) hz, h2, h1]

/-! ## The state -/

/-- the byte that counts the vertices of degree `h` -/
def cnt (h : ℕ) : ℕ := 1181 + h
theorem cnt_or {h : ℕ} (h4 : 4 ≤ h) (h7 : h ≤ 7) : h = 4 ∧ cnt h = 1185 ∨ 5 ≤ h ∧ cnt h = 1181 + h := by unfold cnt; omega

structure Enc (w : ℕ) (V : View) : Prop where
  n : fld w 0 = 8 * V.n
  n28 : V.n ≤ 32
  n1 : 1 ≤ V.n
  blank : V.Blank
  lab7 : ∀ x, 1 ≤ x → x ≤ 32 → V.lab x = 0 ∨ 4 ≤ V.lab x ∧ V.lab x ≤ 7
  lab : ∀ x, 1 ≤ x → x ≤ 32 → fld w x = code (V.lab x)
  q : ∀ h, 4 ≤ h → h ≤ 7 → fld w (cnt h) = 504 - 8 * V.q h
  q28 : ∀ h, V.q h ≤ 32
  third : ∀ x y, 1 ≤ x → x ≤ 32 → 1 ≤ y → y ≤ 32 → fld w (32 * y + x) = 8 * V.τ x y
  kn : ∀ x, 1 ≤ x → x ≤ 32 → fld w (1056 + x) = if x ≤ V.n then 192 + 8 * V.kn x else 0
  rm : ∀ x, 1 ≤ x → x ≤ 32 → fld w (1088 + x) = if x ≤ V.n then 248 - 8 * V.rm x else 0
  rm7 : ∀ x, 1 ≤ x → x ≤ V.n → V.rm x ≤ 7
  mark : ∀ x, 1 ≤ x → x ≤ 32 → fld w (1120 + x) = 8 * V.mark x
  occ : ∀ x, 1 ≤ x → x ≤ 32 → fld w (1152 + x) = if x ≤ V.n then 8 * V.occ x else 0

variable {w : ℕ} {V : View} {a b c x y h e1 e2 o r : ℕ}

theorem Enc.one_mark (E : Enc w V) (x1 : 1 ≤ x) (x28 : x ≤ V.n) (h : V.mark x = 0) :
    Enc (w + 8 * 256 ^ (1120 + x)) { V with mark := Function.update V.mark x 1 } := by
  have n28 := E.n28
  have k := fld_add (w := w) (z := 8) (k := 1120 + x) (by rw [E.mark x x1 (by omega), h]; norm_num)
  constructor
  · rw [k, if_neg (by omega), add_zero]; exact E.n
  · exact E.n28
  · exact E.n1
  · intro y hy; change V.n < y at hy; obtain ⟨h1, h2, h3⟩ := E.blank y hy
    exact ⟨h1, h2, by simp only [Function.update_of_ne (show y ≠ x by omega)]; exact h3⟩
  · exact E.lab7
  · intro y h1 h2; rw [k, if_neg (by omega), add_zero]; exact E.lab y h1 h2
  · intro y h1 h2; have cy := cnt_or h1 h2; rw [k, if_neg (by omega), add_zero]; exact E.q y h1 h2
  · exact E.q28
  · intro y z h0 h1 h2 h3; rw [k, if_neg (by omega), add_zero]; exact E.third y z h0 h1 h2 h3
  · intro y h1 h2; rw [k, if_neg (by omega), add_zero]; exact E.kn y h1 h2
  · intro y h1 h2; rw [k, if_neg (by omega), add_zero]; exact E.rm y h1 h2
  · exact E.rm7
  · intro y h1 h2; rw [k, E.mark y h1 h2]
    by_cases e : y = x
    · subst e; simp [h]
    · rw [if_neg (show 1120 + y ≠ 1120 + x by omega), add_zero]; simp [e]
  · intro y h1 h2; rw [k, if_neg (by omega), add_zero]; exact E.occ y h1 h2

theorem Enc.one_occ (E : Enc w V) (x1 : 1 ≤ x) (x28 : x ≤ V.n) (h : 1 ≤ V.occ x) :
    Enc (w - 8 * 256 ^ (1152 + x)) { V with occ := Function.update V.occ x (V.occ x - 1) } := by
  have n28 := E.n28
  have k := fld_sub (w := w) (z := 8) (k := 1152 + x) (by rw [E.occ x x1 (by omega), if_pos x28]; omega)
  constructor
  · rw [k, if_neg (by omega), tsub_zero]; exact E.n
  · exact E.n28
  · exact E.n1
  · exact E.blank
  · exact E.lab7
  · intro y h1 h2; rw [k, if_neg (by omega), tsub_zero]; exact E.lab y h1 h2
  · intro y h1 h2; have cy := cnt_or h1 h2; rw [k, if_neg (by omega), tsub_zero]; exact E.q y h1 h2
  · exact E.q28
  · intro y z h0 h1 h2 h3; rw [k, if_neg (by omega), tsub_zero]; exact E.third y z h0 h1 h2 h3
  · intro y h1 h2; rw [k, if_neg (by omega), tsub_zero]; exact E.kn y h1 h2
  · intro y h1 h2; rw [k, if_neg (by omega), tsub_zero]; exact E.rm y h1 h2
  · exact E.rm7
  · intro y h1 h2; rw [k, if_neg (by omega), tsub_zero]; exact E.mark y h1 h2
  · intro y h1 h2; rw [k, E.occ y h1 h2]
    by_cases e : y = x
    · subst e; simp [x28]; omega
    · rw [if_neg (show 1152 + y ≠ 1152 + x by omega), tsub_zero]; simp [e]

/-- `x` gets the final degree `h`, and its room becomes `r`, which is not larger than before. -/
theorem Enc.label (E : Enc w V) (x1 : 1 ≤ x) (x28 : x ≤ V.n) (h0 : V.lab x = 0) (h4 : 4 ≤ h) (h7 : h ≤ 7) (q1 : 1 ≤ V.q h)
    (hr : r ≤ V.rm x) : Enc (w + (192 + 8 * h) * 256 ^ x + 8 * 256 ^ cnt h + (8 * (V.rm x - r)) * 256 ^ (1088 + x))
      { V with lab := Function.update V.lab x h, q := Function.update V.q h (V.q h - 1), rm := Function.update V.rm x r } := by
  have n28 := E.n28
  have r7 := E.rm7 x x1 x28
  have q28 := E.q28 h
  have ch := cnt_or h4 h7
  have k := fld_add3 (w := w) (x := 192 + 8 * h) (y := 8) (z := 8 * (V.rm x - r)) (i := x) (j := cnt h) (k := 1088 + x)
    (by omega) (by omega) (by omega) (by rw [E.lab x x1 (by omega), h0]; simp [code]; omega) (by rw [E.q h h4 h7]; omega)
    (by rw [E.rm x x1 (by omega), if_pos x28]; omega)
  constructor
  · rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.n
  · exact E.n28
  · exact E.n1
  · intro y hy; change V.n < y at hy; obtain ⟨h1, h2, h3⟩ := E.blank y hy
    exact ⟨by simp only [Function.update_of_ne (show y ≠ x by omega)]; exact h1, h2, h3⟩
  · intro y h1 h2
    by_cases e : y = x
    · subst e; simp only [Function.update_self]; exact Or.inr ⟨h4, h7⟩
    · simp only [Function.update_of_ne e]; exact E.lab7 y h1 h2
  · intro y h1 h2; rw [k, E.lab y h1 h2, if_neg (show y ≠ cnt h by omega), if_neg (show y ≠ 1088 + x by omega)]
    by_cases e : y = x
    · subst e; simp [h0, code]; omega
    · simp [e]
  · intro g h1 h2; have cg := cnt_or h1 h2; rw [k, E.q g h1 h2, if_neg (show cnt g ≠ x by omega), if_neg (show cnt g ≠ 1088 + x by omega)]
    by_cases e : g = h
    · subst e; simp; omega
    · rw [if_neg (by omega)]; simp [e]
  · intro g
    by_cases e : g = h
    · subst e; simp only [Function.update_self]; omega
    · simp only [Function.update_of_ne e]; exact E.q28 g
  · intro y z h0 h1 h2 h3; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.third y z h0 h1 h2 h3
  · intro y h1 h2; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.kn y h1 h2
  · intro y h1 h2; rw [k, E.rm y h1 h2, if_neg (show 1088 + y ≠ x by omega), if_neg (show 1088 + y ≠ cnt h by omega)]
    by_cases e : y = x
    · subst e; simp [x28]; omega
    · rw [if_neg (show 1088 + y ≠ 1088 + x by omega)]; simp [e]
  · intro y h1 h2
    by_cases e : y = x
    · subst e; simp only [Function.update_self]; omega
    · simp only [Function.update_of_ne e]; exact E.rm7 y h1 h2
  · intro y h1 h2; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.mark y h1 h2
  · intro y h1 h2; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.occ y h1 h2

/-- a new label with room for `r` neighbours -/
theorem Enc.new (E : Enc w V) (n27 : V.n < 32) (hr : r ≤ 7) :
    Enc (w + 8 * 256 ^ 0 + 192 * 256 ^ (1056 + (V.n + 1)) + (248 - 8 * r) * 256 ^ (1088 + (V.n + 1)))
      { V.new r with occ := Function.update V.occ (V.n + 1) 0 } := by
  have hn := E.n
  have k := fld_add3 (w := w) (x := 8) (y := 192) (z := 248 - 8 * r) (i := 0) (j := 1056 + (V.n + 1)) (k := 1088 + (V.n + 1))
    (by omega) (by omega) (by omega) (by rw [E.n]; omega) (by rw [E.kn _ (by omega) (by omega), if_neg (by omega)]; omega)
    (by rw [E.rm _ (by omega) (by omega), if_neg (by omega)]; omega)
  obtain ⟨b1, b2, b3⟩ := E.blank (V.n + 1) (by omega)
  constructor
  · rw [k, if_pos rfl, if_neg (by omega), if_neg (by omega), hn]; simp only [View.new]; omega
  · simp only [View.new]; omega
  · simp only [View.new]; omega
  · intro y hy; simp only [View.new] at hy; exact E.blank y (by omega)
  · exact E.lab7
  · intro y h1 h2; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.lab y h1 h2
  · intro y h1 h2; have cy := cnt_or h1 h2; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.q y h1 h2
  · exact E.q28
  · intro y z h0 h1 h2 h3; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.third y z h0 h1 h2 h3
  · intro y h1 h2; show _ = if y ≤ V.n + 1 then 192 + 8 * V.kn y else 0
    rw [k, E.kn y h1 h2, if_neg (show 1056 + y ≠ 0 by omega), if_neg (show 1056 + y ≠ 1088 + (V.n + 1) by omega)]
    by_cases e : y = V.n + 1
    · subst e; simp [b2]
    · rw [if_neg (show 1056 + y ≠ 1056 + (V.n + 1) by omega)]
      by_cases l : y ≤ V.n
      · rw [if_pos l, if_pos (by omega)]; rfl
      · rw [if_neg l, if_neg (by omega)]
  · intro y h1 h2; show _ = if y ≤ V.n + 1 then 248 - 8 * Function.update V.rm (V.n + 1) r y else 0
    rw [k, E.rm y h1 h2, if_neg (show 1088 + y ≠ 0 by omega), if_neg (show 1088 + y ≠ 1056 + (V.n + 1) by omega)]
    by_cases e : y = V.n + 1
    · subst e; simp
    · rw [if_neg (show 1088 + y ≠ 1088 + (V.n + 1) by omega), Function.update_of_ne e]
      by_cases l : y ≤ V.n
      · rw [if_pos l, if_pos (by omega)]; rfl
      · rw [if_neg l, if_neg (by omega)]
  · intro y h1 h2
    simp only [View.new] at h2 ⊢
    by_cases e : y = V.n + 1
    · subst e; simp only [Function.update_self]; omega
    · simp only [Function.update_of_ne e]; exact E.rm7 y h1 (by omega)
  · intro y h1 h2; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.mark y h1 h2
  · intro y h1 h2; show _ = if y ≤ V.n + 1 then 8 * Function.update V.occ (V.n + 1) 0 y else 0
    rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega), E.occ y h1 h2]
    by_cases e : y = V.n + 1
    · subst e; simp
    · rw [Function.update_of_ne e]
      by_cases l : y ≤ V.n
      · rw [if_pos l, if_pos (by omega)]; rfl
      · rw [if_neg l, if_neg (by omega)]

/-- One more face -/
theorem Enc.face (E : Enc w V) (ia : V.id a) (ib : V.id b) (ic : V.id c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (t1 : V.τ a b = 0) (t2 : V.τ b c = 0) (t3 : V.τ c a = 0) (hk : ∀ x, V.id x → V.kn x + inc a b c e1 e2 x ≤ 7)
    (hr : ∀ x, V.id x → inc a b c e1 e2 x ≤ V.rm x) (ho : V.occ c + o < 256) :
    Enc (w + (8 * c) * 256 ^ (32 * b + a) + (8 * a) * 256 ^ (32 * c + b) + (8 * b) * 256 ^ (32 * a + c)
        + (8 * e2) * 256 ^ (1056 + a) + (8 * e1) * 256 ^ (1056 + b) + (8 * (e1 + e2)) * 256 ^ (1056 + c)
        + (8 * e2) * 256 ^ (1088 + a) + (8 * e1) * 256 ^ (1088 + b) + (8 * (e1 + e2)) * 256 ^ (1088 + c)
        + 8 * o * 256 ^ (1152 + c)) (V.face a b c e1 e2 (Function.update V.occ c (V.occ c + o))) := by
  have n28 := E.n28
  obtain ⟨a1, a2⟩ := ia
  obtain ⟨b1, b2⟩ := ib
  obtain ⟨c1, c2⟩ := ic
  have ka := hk a ⟨a1, a2⟩; have kb := hk b ⟨b1, b2⟩; have kc := hk c ⟨c1, c2⟩
  have ra := hr a ⟨a1, a2⟩; have rb := hr b ⟨b1, b2⟩; have rc := hr c ⟨c1, c2⟩
  have za := E.rm7 a a1 a2; have zb := E.rm7 b b1 b2; have zc := E.rm7 c c1 c2
  simp only [inc, if_true, ab, ab.symm, ac, ac.symm, bc, bc.symm, if_false, zero_add, add_zero] at ka kb kc ra rb rc
  have k1 := fld_add3 (w := w) (x := 8 * c) (y := 8 * a) (z := 8 * b) (i := 32 * b + a) (j := 32 * c + b) (k := 32 * a + c)
    (by omega) (by omega) (by omega) (by rw [E.third a b (by omega) (by omega) b1 (by omega), t1]; omega)
    (by rw [E.third b c (by omega) (by omega) c1 (by omega), t2]; omega) (by rw [E.third c a (by omega) (by omega) a1 (by omega), t3]; omega)
  set w1 := w + (8 * c) * 256 ^ (32 * b + a) + (8 * a) * 256 ^ (32 * c + b) + (8 * b) * 256 ^ (32 * a + c)
  have l1 : ∀ j, j = 0 ∨ 1057 ≤ j → fld w1 j = fld w j := fun j hj => by
    rw [k1, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  have k2 := fld_add3 (w := w1) (x := 8 * e2) (y := 8 * e1) (z := 8 * (e1 + e2)) (i := 1056 + a) (j := 1056 + b) (k := 1056 + c)
    (by omega) (by omega) (by omega) (by rw [l1 _ (by omega), E.kn a a1 (by omega), if_pos a2]; omega)
    (by rw [l1 _ (by omega), E.kn b b1 (by omega), if_pos b2]; omega) (by rw [l1 _ (by omega), E.kn c c1 (by omega), if_pos c2]; omega)
  set w2 := w1 + (8 * e2) * 256 ^ (1056 + a) + (8 * e1) * 256 ^ (1056 + b) + (8 * (e1 + e2)) * 256 ^ (1056 + c)
  have l2 : ∀ j, j = 0 ∨ 1089 ≤ j → fld w2 j = fld w j := fun j hj => by
    rw [k2, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact l1 j (by omega)
  have k3 := fld_add3 (w := w2) (x := 8 * e2) (y := 8 * e1) (z := 8 * (e1 + e2)) (i := 1088 + a) (j := 1088 + b) (k := 1088 + c)
    (by omega) (by omega) (by omega) (by rw [l2 _ (by omega), E.rm a a1 (by omega), if_pos a2]; omega)
    (by rw [l2 _ (by omega), E.rm b b1 (by omega), if_pos b2]; omega) (by rw [l2 _ (by omega), E.rm c c1 (by omega), if_pos c2]; omega)
  set w3 := w2 + (8 * e2) * 256 ^ (1088 + a) + (8 * e1) * 256 ^ (1088 + b) + (8 * (e1 + e2)) * 256 ^ (1088 + c)
  have l3 : ∀ j, j = 0 ∨ 1121 ≤ j → fld w3 j = fld w j := fun j hj => by
    rw [k3, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact l2 j (by omega)
  have k4 := fld_add (w := w3) (z := 8 * o) (k := 1152 + c) (by rw [l3 _ (by omega), E.occ c c1 (by omega), if_pos c2]; omega)
  have low : ∀ j, j < 1057 → fld (w3 + 8 * o * 256 ^ (1152 + c)) j = fld w1 j := fun j hj => by
    rw [k4, if_neg (by omega), k3, if_neg (by omega), if_neg (by omega), if_neg (by omega), k2, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  have low32 : ∀ j, j ≤ 32 → fld (w3 + 8 * o * 256 ^ (1152 + c)) j = fld w j := fun j hj => by
    rw [low j (by omega), k1, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  constructor
  · rw [k4, if_neg (by omega), k3, if_neg (by omega), if_neg (by omega), if_neg (by omega), k2, if_neg (by omega), if_neg (by omega), if_neg (by omega), l1 _ (by omega)]; exact E.n
  · exact E.n28
  · exact E.n1
  · intro y hy
    obtain ⟨h1, h2, h3⟩ := E.blank y hy
    replace hy : V.n < y := hy
    refine ⟨h1, ?_, h3⟩
    simp only [View.face, inc, h2, if_neg (show y ≠ a by omega), if_neg (show y ≠ b by omega), if_neg (show y ≠ c by omega)]
  · exact E.lab7
  · intro y h1 h2; rw [low32 _ (by omega)]; exact E.lab y h1 h2
  · intro y h1 h2; have cy := cnt_or h1 h2
    rw [k4, if_neg (by omega), k3, if_neg (by omega), if_neg (by omega), if_neg (by omega), k2, if_neg (by omega), if_neg (by omega), if_neg (by omega), l1 _ (by omega)]
    exact E.q y h1 h2
  · exact E.q28
  · intro x y h0 h1 h2 h3
    rw [low _ (by omega), k1, E.third x y h0 h1 h2 h3]
    simp only [View.face, tri]
    by_cases p1 : x = a ∧ y = b
    · obtain ⟨rfl, rfl⟩ := p1
      rw [if_pos rfl, if_neg (by omega), if_neg (by omega), t1]; simp
    by_cases p2 : x = b ∧ y = c
    · obtain ⟨rfl, rfl⟩ := p2
      rw [if_neg (by omega), if_pos rfl, if_neg (by omega), t2, if_neg p1]; simp
    by_cases p3 : x = c ∧ y = a
    · obtain ⟨rfl, rfl⟩ := p3
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl, t3, if_neg p1, if_neg p2]; simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg p1, if_neg p2, if_neg p3]; rfl
  · intro y h1 h2
    show _ = if y ≤ V.n then 192 + 8 * (V.kn y + ((if y = a then e2 else 0) + (if y = b then e1 else 0) + (if y = c then e1 + e2 else 0))) else 0
    rw [k4, if_neg (by omega), k3, if_neg (by omega), if_neg (by omega), if_neg (by omega), k2, l1 _ (by omega), E.kn y h1 h2]
    simp only [Nat.add_left_cancel_iff]
    by_cases l : y ≤ V.n
    · simp only [if_pos l]; split_ifs <;> omega
    · rw [if_neg l, if_neg l, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro y h1 h2
    show _ = if y ≤ V.n then 248 - 8 * (V.rm y - ((if y = a then e2 else 0) + (if y = b then e1 else 0) + (if y = c then e1 + e2 else 0))) else 0
    rw [k4, if_neg (by omega), k3, l2 _ (by omega), E.rm y h1 h2]
    simp only [Nat.add_left_cancel_iff]
    by_cases l : y ≤ V.n
    · have k := hr y ⟨h1, l⟩
      have := E.rm7 y h1 l
      simp only [inc] at k
      simp only [if_pos l]
      by_cases e : y = a
      · subst e; simp only [if_true, if_neg ab, if_neg ac]; omega
      by_cases e : y = b
      · subst e; simp only [if_true, if_neg ab.symm, if_neg bc]; omega
      by_cases e : y = c
      · subst e; simp only [if_true, if_neg ac.symm, if_neg bc.symm]; omega
      · simp only [if_neg ‹y ≠ a›, if_neg ‹y ≠ b›, if_neg e]; rfl
    · rw [if_neg l, if_neg l, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro y h1 h2
    have := E.rm7 y h1 h2
    simp only [View.face]; omega
  · intro y h1 h2; rw [k4, if_neg (by omega), l3 _ (by omega)]; exact E.mark y h1 h2
  · intro y h1 h2
    show _ = if y ≤ V.n then 8 * Function.update V.occ c (V.occ c + o) y else 0
    rw [k4, l3 _ (by omega), E.occ y h1 h2]
    by_cases e : y = c
    · subst e; simp [c2]; ring
    · rw [if_neg (show 1152 + y ≠ 1152 + c by omega), Function.update_of_ne e]; rfl

end

/-! ### Pack -/
section

variable {l m : List ℕ} {x k : ℕ}

/-! ## The word of a star -/

variable {w : ℕ} {V : View}

theorem Enc.walk_le (E : Enc w V) (ht : ∀ a b, V.τ a b ≤ 32) (v : ℕ) : ∀ n y, y ≤ 32 → V.walk v n y ≤ 32
  | 0, _, h => h
  | n + 1, y, _ => E.walk_le ht v n _ (ht y v)

theorem low_bit (i : ℕ) : low.testBit i = decide (11 ≤ i ∧ i < 272) := by
  rw [show low = 2 ^ 11 * (2 ^ 261 - 1) by decide +kernel, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  by_cases h : 11 ≤ i
  · simp [h]; omega
  · simp [h]
theorem fld_bit (w k i : ℕ) : (fld w k).testBit i = (w.testBit (8 * k + i) && decide (3 ≤ i ∧ i < 11)) := by
  rw [← fl_eq, show Nat.land (Nat.shiftRight w (8 * k)) 2040 = (w >>> (8 * k)) &&& 2040 from rfl, Nat.testBit_and, Nat.testBit_shiftRight,
    show (2040 : ℕ) = 2 ^ 3 * (2 ^ 8 - 1) by norm_num, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  by_cases h : 3 ≤ i
  · simp [h]; congr 1; simp; omega
  · simp [h]
/-- a row without its lowest field -/
theorem fld_low (z : ℕ) {j : ℕ} (h : j ≤ 32) : fld (Nat.land z low) j = if j = 0 then 0 else fld z j := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [fld_bit, show Nat.land z low = z &&& low from rfl, Nat.testBit_and, low_bit]
  by_cases j0 : j = 0
  · rw [if_pos j0]; subst j0
    by_cases h1 : 11 ≤ i
    · simp; omega
    · simp [h1]
  · rw [if_neg j0, fld_bit]
    by_cases h1 : 3 ≤ i ∧ i < 11
    · rw [show decide (11 ≤ 8 * j + i ∧ 8 * j + i < 272) = true by rw [decide_eq_true_iff]; omega, Bool.and_true]
    · rw [show decide (3 ≤ i ∧ i < 11) = false by rw [decide_eq_false_iff_not]; exact h1, Bool.and_false, Bool.and_false]
theorem fld_div (w i j : ℕ) : fld (w / 256 ^ i) j = fld w (i + j) := by
  rw [fld, fld, ← byt_div, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm (256 ^ i)]
theorem dig_eq {L x h : ℕ} (hb : fld L x = code h) (h7 : h = 0 ∨ 4 ≤ h ∧ h ≤ 7) : dig L (8 * x) = 8 * (h - 3) := by
  have e : Nat.land (Nat.shiftRight L (8 * x)) 56 = Nat.land (fld L x) 56 := by
    rw [← fl_eq]
    show _ &&& 56 = _ &&& 2040 &&& 56
    rw [Nat.and_assoc]; rfl
  show Nat.land (Nat.shiftRight L (8 * x)) 56 - 24 = _
  rw [e, hb]
  rcases h7 with rfl | ⟨h4, h7⟩
  · rfl
  · interval_cases h <;> rfl

theorem Enc.row_eq (E : Enc w V) (t0 : ∀ b, V.τ 0 b = 0) {v : ℕ} (v1 : 1 ≤ v) (v28 : v ≤ 32) {y : ℕ} (hy : y ≤ 32) :
    Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * v))) low) (8 * y)) 2040 = 8 * V.τ y v := by
  rw [fl_eq, fld_low _ hy]
  split_ifs with y0
  · rw [y0, t0]
  · rw [show Nat.mul 32 (8 * v) = 8 * (32 * v) by show 32 * (8 * v) = _; ring, shr, fld_div]
    exact E.third y v (by omega) hy v1 v28

/-- A walk that has ended -/
theorem wrd_zero (E : Enc w V) (t0 : ∀ b, V.τ 0 b = 0) {v : ℕ} (v1 : 1 ≤ v) (v28 : v ≤ 32) (K : ℕ → ℕ) (n : ℕ) : ∀ a,
    wrd (Nat.land w low) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * v))) low) K n 0 a = 0 := by
  induction n with
  | zero => intro a; rfl
  | succ n ih =>
    intro a
    show wrd _ _ K n (Nat.land (Nat.shiftRight _ (8 * 0)) 2040) _ = 0
    rw [E.row_eq t0 v1 v28 (by omega), t0]; exact ih _

theorem Enc.word_val (E : Enc w V) (ht : ∀ a b, V.τ a b ≤ 32) (t0 : ∀ b, V.τ 0 b = 0) {v : ℕ} (v1 : 1 ≤ v) (v28 : v ≤ 32) (K : ℕ → ℕ) (n : ℕ) :
    ∀ y a, y ≤ 32 → wrd (Nat.land w low) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * v))) low) K n (8 * y) (8 * a) =
      if V.walk v n y = 0 then 0 else K (8 * (V.word v (n + 1) y).foldl (fun a p => p - 3 + 5 * a) a) := by
  have row := fun (y : ℕ) (hy : y ≤ 32) => E.row_eq t0 v1 v28 (y := y) (by omega)
  have dg : ∀ y, 1 ≤ y → y ≤ 32 → dig (Nat.land w low) (8 * y) = 8 * (V.lab y - 3) := fun y h1 h2 =>
    dig_eq (by rw [fld_low _ h2, if_neg (by omega)]; exact E.lab y h1 h2) (E.lab7 y h1 h2)
  have w0 : ∀ n, V.walk v n 0 = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [View.walk, t0, ih]
  induction n with
  | zero =>
    intro y a hy
    show @Bool.rec (fun _ => ℕ) (K (dig (Nat.land w low) (8 * y) + 5 * (8 * a))) 0 (Nat.beq (8 * y) 0) = _
    by_cases y0 : y = 0
    · subst y0; rfl
    · have : Nat.beq (8 * y) 0 = false := by rw [nbeq, decide_eq_false_iff_not]; omega
      rw [this, View.walk, if_neg y0]
      show K (dig (Nat.land w low) (8 * y) + 5 * (8 * a)) = _
      rw [dg y (by omega) hy]
      simp only [View.word, List.foldl_cons, List.foldl_nil]
      congr 1; ring
  | succ n ih =>
    intro y a hy
    show wrd _ _ K n (Nat.land (Nat.shiftRight _ (8 * y)) 2040) (dig _ (8 * y) + 5 * (8 * a)) = _
    rw [row y hy, View.walk]
    by_cases y0 : y = 0
    · subst y0
      rw [t0, w0, if_pos rfl]
      exact wrd_zero E t0 v1 v28 K n _
    · rw [dg y (by omega) hy, show 8 * (V.lab y - 3) + 5 * (8 * a) = 8 * (V.lab y - 3 + 5 * a) by ring, ih _ _ (ht y v)]
      simp only [View.word, List.foldl_cons]

end

end Tammes.Bigg
