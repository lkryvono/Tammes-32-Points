import Tammes.BiggBytes
import Tammes.WideLoop

/-! # Holes as numbers with fields of 16 bits (up to 32 labels) -/

namespace Tammes.Bigg
open Tammes.Wide hiding enc hole enc_append enc_lt enc_div enc_mod hole_mod hole_div rot_eq holeM1 holeM2 holeN

/-- the fields `8 x` of the entries -/
def enc : List ℕ → ℕ
  | [] => 0
  | x :: l => 8 * x + 65536 * enc l
def hole (l : List ℕ) : ℕ := 16 * l.length + 65536 * enc l

theorem pow16 (k : ℕ) : 2 ^ (16 * k) = 65536 ^ k := by rw [pow_mul]; norm_num
theorem land16 (x : ℕ) : Nat.land x 65535 = x % 65536 := Nat.and_two_pow_sub_one_eq_mod x 16
theorem shr16 (w k : ℕ) : Nat.shiftRight w (16 * k) = w / 65536 ^ k := by rw [← pow16]; exact Nat.shiftRight_eq_div_pow w (16 * k)
theorem shl16 (z k : ℕ) : Nat.shiftLeft z (16 * k) = z * 65536 ^ k := by rw [← pow16]; exact Nat.shiftLeft_eq z (16 * k)

variable {l m : List ℕ} {x k a v c d : ℕ}

theorem enc_append (l m : List ℕ) : enc (l ++ m) = enc l + 65536 ^ l.length * enc m := by
  induction l with
  | nil => simp [enc]
  | cons x l ih => simp only [List.cons_append, enc, ih, List.length_cons, pow_succ]; ring
theorem enc_lt (h : ∀ x ∈ l, x < 33) : enc l < 65536 ^ l.length := by
  induction l with
  | nil => simp [enc]
  | cons x l ih =>
    have := ih fun y hy => h y (by simp [hy])
    have := h x (by simp)
    simp only [enc, List.length_cons, pow_succ]; omega
theorem enc_div (h : ∀ x ∈ l, x < 33) : enc (l ++ m) / 65536 ^ l.length = enc m := by
  rw [enc_append, Nat.add_mul_div_left _ _ (pow_pos (by norm_num) _), Nat.div_eq_of_lt (enc_lt h), zero_add]
theorem enc_mod (h : ∀ x ∈ l, x < 33) : enc (l ++ m) % 65536 ^ l.length = enc l := by
  rw [enc_append, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (enc_lt h)]
/-- an entry of a hole -/
theorem enc_at (h : ∀ y ∈ l, y < 33) (hx : x < 33) : Nat.land (Nat.shiftRight (enc (l ++ x :: m)) (16 * l.length)) 65535 = 8 * x := by
  rw [shr16, enc_div h, land16, enc]; omega
theorem enc_hd (hx : x < 33) : Nat.land (enc (x :: m)) 65535 = 8 * x := by rw [land16, enc]; omega
theorem hole_mod (h : l.length < 4096) : hole l % 65536 = 16 * l.length := by rw [hole]; omega
theorem hole_div (h : l.length < 4096) : hole l / 65536 = enc l := by rw [hole]; omega

/-- Turning a hole -/
theorem rot_eq (h : ∀ x ∈ l, x < 33) (j : ℕ) : rot (16 * j) (enc l) (16 * l.length) = enc (l.drop j ++ l.take j) := by
  have ht : ∀ x ∈ l.take j, x < 33 := fun x hx => h x (List.mem_of_mem_take hx)
  unfold rot
  show Nat.shiftRight _ _ + Nat.shiftLeft (enc l % Nat.shiftLeft 1 (16 * j)) (16 * l.length - 16 * j) = _
  rw [shl16, one_mul, shr16, ← Nat.mul_sub, shl16]
  rcases le_total j l.length with le | le
  · have len : (l.take j).length = j := by simp [le]
    have e1 : enc l / 65536 ^ j = enc (l.drop j) := by
      conv_lhs => rw [← List.take_append_drop j l]
      have := enc_div (m := l.drop j) ht; rwa [len] at this
    have e2 : enc l % 65536 ^ j = enc (l.take j) := by
      conv_lhs => rw [← List.take_append_drop j l]
      have := enc_mod (m := l.drop j) ht; rwa [len] at this
    rw [e1, e2, enc_append, List.length_drop, mul_comm]
  · have lt : enc l < 65536 ^ j := (enc_lt h).trans_le (Nat.pow_le_pow_right (by norm_num) le)
    rw [Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, List.drop_eq_nil_of_le le, List.take_of_length_le le, Nat.sub_eq_zero_of_le le]
    simp

theorem holeM1 {m1 m2 : List ℕ} (ha : a < 33) (hv : v < 33) (hc : c < 33) (hm : ∀ x ∈ m1, x < 33) :
    Nat.add (Nat.shiftLeft (Nat.mod (Nat.shiftRight (enc (a :: v :: (m1 ++ c :: m2))) 16) (Nat.shiftLeft 1 (16 * (m1.length + 2)))) 16) (16 * (m1.length + 2)) =
      hole (v :: (m1 ++ [c])) := by
  have d1 := enc_div (l := [a]) (m := v :: (m1 ++ c :: m2)) (by simp; omega)
  have d3 := enc_mod (l := v :: (m1 ++ [c])) (m := m2) (by simp; exact ⟨by omega, fun x hx => hx.elim (hm x) (fun e => by omega)⟩)
  have l3 : (v :: (m1 ++ [c])).length = m1.length + 2 := by simp
  have e1 : Nat.shiftRight (enc (a :: v :: (m1 ++ c :: m2))) 16 = enc (v :: (m1 ++ c :: m2)) := (shr16 _ 1).trans d1
  have e2 : Nat.mod (enc (v :: (m1 ++ c :: m2))) (65536 ^ (m1.length + 2)) = enc (v :: (m1 ++ [c])) := by
    rw [← l3, ← d3]; simp; rfl
  rw [e1, shl16, one_mul, e2, show Nat.shiftLeft (enc (v :: (m1 ++ [c]))) 16 = enc (v :: (m1 ++ [c])) * 65536 from shl16 _ 1, hole, l3]
  show enc (v :: (m1 ++ [c])) * 65536 + 16 * (m1.length + 2) = _
  ring

theorem holeM2 {m1 m2 : List ℕ} (ha : a < 33) (hv : v < 33) (hm : ∀ x ∈ m1, x < 33) :
    Nat.add (Nat.add (Nat.shiftLeft (Nat.shiftRight (enc (a :: v :: (m1 ++ c :: m2))) (16 * (m1.length + 2))) 32) (Nat.shiftLeft (8 * a) 16))
      (Nat.sub (Nat.add (16 * (m1.length + m2.length + 3)) 16) (16 * (m1.length + 2))) = hole (a :: c :: m2) := by
  have d2 := enc_div (l := a :: v :: m1) (m := c :: m2) (by simp; exact ⟨by omega, by omega, hm⟩)
  have e1 : Nat.shiftRight (enc (a :: v :: (m1 ++ c :: m2))) (16 * (m1.length + 2)) = enc (c :: m2) := (shr16 _ _).trans d2
  rw [e1, show Nat.shiftLeft (enc (c :: m2)) 32 = enc (c :: m2) * 65536 ^ 2 from shl16 _ 2, show Nat.shiftLeft (8 * a) 16 = 8 * a * 65536 from shl16 _ 1]
  show enc (c :: m2) * 65536 ^ 2 + 8 * a * 65536 + (16 * (m1.length + m2.length + 3) + 16 - 16 * (m1.length + 2)) = _
  simp only [hole, enc, List.length_cons]
  omega

theorem holeN (ha : a < 33) : Nat.add (Nat.add (Nat.add (Nat.shiftLeft (Nat.shiftRight (enc (a :: d :: m)) 16) 48) (Nat.shiftLeft (8 * c) 32))
    (Nat.shiftLeft (8 * a) 16)) (Nat.add (16 * (m.length + 2)) 16) = hole (a :: c :: d :: m) := by
  have d1 := enc_div (l := [a]) (m := d :: m) (by simp; omega)
  have e1 : Nat.shiftRight (enc (a :: d :: m)) 16 = enc (d :: m) := (shr16 _ 1).trans d1
  rw [e1, show Nat.shiftLeft (enc (d :: m)) 48 = enc (d :: m) * 65536 ^ 3 from shl16 _ 3, show Nat.shiftLeft (8 * c) 32 = 8 * c * 65536 ^ 2 from shl16 _ 2,
    show Nat.shiftLeft (8 * a) 16 = 8 * a * 65536 from shl16 _ 1]
  show enc (d :: m) * 65536 ^ 3 + 8 * c * 65536 ^ 2 + 8 * a * 65536 + (16 * (m.length + 2) + 16) = _
  simp only [hole, enc, List.length_cons]
  omega

end Tammes.Bigg
