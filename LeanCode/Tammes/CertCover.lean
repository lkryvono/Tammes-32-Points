import Tammes.Lib

/-! # Every number of the list is treated: a check with bit sets (worker F)

`k ∈ hard ∨ k ∈ L₀ ∨ ...` for all `k < n` by comparison of lists is quadratic (20 s for 742 numbers). With one bit for each number it is linear. -/

namespace Tammes.CertK
/-- the set of the numbers of a list, as a number -/
def bits (L : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun k _ m => Nat.lor (Nat.shiftLeft 1 k) m) L

theorem mem_of_bits {k : ℕ} : ∀ {L : List ℕ}, (bits L).testBit k = true → k ∈ L
  | [], h => by simp [bits] at h
  | a :: L, h => by
    have h : ((1 <<< a) ||| bits L).testBit k = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      have h1 : k ≥ a := of_decide_eq_true h1
      have h2 : k - a = 0 := by
        by_contra c
        rw [Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow c)] at h2; exact absurd h2 (by decide)
      rw [show k = a by omega]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_bits h)

/-- the numbers `1, …, n` are in the list -/
theorem cover {L : List ℕ} {n : ℕ} (h : Nat.beq (bits L) (Nat.shiftLeft (Nat.sub (Nat.pow 2 n) 1) 1) = true) {k : ℕ} (h0 : 0 < k) (h1 : k < n + 1) : k ∈ L := by
  apply mem_of_bits
  rw [Nat.eq_of_beq_eq_true h]
  show ((2 ^ n - 1) <<< 1).testBit k = true
  rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  simp; omega
end Tammes.CertK
#print axioms Tammes.CertK.cover
