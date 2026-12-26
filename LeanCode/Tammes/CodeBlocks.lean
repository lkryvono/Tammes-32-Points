import Tammes.CodeBlocksK
import Tammes.GenBlocks

/-! # A long list of triangulations in blocks of 128, 15 bits for each triangle (worker F)

As `Tammes/GenBlocks.lean`, for the code `triples N F`. -/

namespace Tammes.CertK
open Gen

theorem codeB_eq (nv : ℕ) (HC : ℕ → ℕ) (k : ℕ) : codeB nv HC k = codeAt (15 * fc nv) (HC (k / 128)) (k % 128) := by
  show codeAt (15 * fc nv) (HC (k >>> 7)) (k &&& 127) = _
  rw [Nat.shiftRight_eq_div_pow, show 127 = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- the triangulations `k, …, k + n - 1` of the list -/
def codesB (nv : ℕ) [NeZero nv] (HC : ℕ → ℕ) (k n : ℕ) : List (List (Triple nv)) := (List.range n).map fun i => triples nv (codeB nv HC (k + i))

variable {nv : ℕ} [NeZero nv] {HC : ℕ → ℕ}

theorem mem_codesB {k n : ℕ} {l : List (Triple nv)} : l ∈ codesB nv HC k n ↔ ∃ i < n, l = triples nv (codeB nv HC (k + i)) := by simp [codesB, eq_comm]

/-- the first triangulation apart from the others -/
theorem codesB_cons {n : ℕ} {l : List (Triple nv)} (h : triples nv (codeB nv HC 0) = l) : codesB nv HC 0 (n + 1) = l :: codesB nv HC 1 n := by
  rw [← h]; unfold codesB
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg _ (List.map_congr_left fun i _ => ?_)
  show triples nv (codeB nv HC (0 + (i + 1))) = _
  rw [show 0 + (i + 1) = 1 + i by omega]

/-- **Accepted certificates exclude triangulations of the block.** -/
theorem allC_sound {c0 : ℝ} (h1 : c0 < 1) {n : ℕ} {l : List ℕ} {A : Tb} (g : Grid c0 n l) (h : Small n l) (t : TbOk n l A) {H : ℕ}
    {L : List (ℕ × ℕ)} (hc : allC A nv H L = true) : ∀ p ∈ L, SOut c0 (triples nv (codeAt (15 * fc nv) H p.1)) := by
  induction L with
  | nil => intro p hp; simp at hp
  | cons a L ih =>
    have hc' : FaceK.and2 (one A nv (codeAt (15 * fc nv) H a.1) a.2) (allC A nv H L) = true := hc
    obtain ⟨c1, c2⟩ := and2_iff.mp hc'
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact one_sound h1 g h t c1
    · exact ih c2 p hp

/-- **One block**: certificates on two tables; `ex`: the numbers without a certificate. -/
theorem code_out {c0 : ℝ} (h1 : c0 < 1) {n n' : ℕ} {l l' : List ℕ} {A A' : Tb} (g : Grid c0 n l) (s : Small n l) (t : TbOk n l A) (g' : Grid c0 n' l') (s' : Small n' l')
    (t' : TbOk n' l' A') {H : ℕ} {L L' : List (ℕ × ℕ)} {ex : List ℕ} (a : allC A nv H L = true) (a' : allC A' nv H L' = true)
    (c : Nat.beq (bits (ex ++ (L.map Prod.fst ++ L'.map Prod.fst))) (Nat.sub (Nat.pow 2 128) 1) = true) :
    ∀ i < 128, i ∉ ex → SOut c0 (triples nv (codeAt (15 * fc nv) H i)) := fun i hi hx => by
  have m := cover128 c hi
  rw [List.mem_append, List.mem_append] at m
  rcases m.resolve_left hx with m | m
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m; exact allC_sound h1 g s t a p hp
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m; exact allC_sound h1 g' s' t' a' p hp

/-- all triangulations of the block `b` with a number from `m` to `n - 1` are excluded -/
def OutC (c0 : ℝ) (nv : ℕ) [NeZero nv] (HC : ℕ → ℕ) (m n b : ℕ) : Prop :=
  ∀ i < 128, m ≤ 128 * b + i → 128 * b + i < n → SOut c0 (triples nv (codeAt (15 * fc nv) (HC b) i))

/-- the numbers without a certificate one by one -/
theorem OutC.of {c0 : ℝ} {m n b H : ℕ} {ex : List ℕ} (e : HC b = H) (h : ∀ i < 128, i ∉ ex → SOut c0 (triples nv (codeAt (15 * fc nv) H i)))
    (x : ∀ i ∈ ex, m ≤ 128 * b + i → 128 * b + i < n → SOut c0 (triples nv (codeAt (15 * fc nv) H i))) : OutC c0 nv HC m n b := fun i hi a b => by
  rw [e]
  by_cases q : i ∈ ex
  · exact x i q a b
  · exact h i hi q

/-- **All triangulations of the list from the number `m` on are excluded.** `m = 1` if number 0 is the reference. -/
theorem outC {c0 : ℝ} {m n B : ℕ} (hB : n ≤ 128 * B) (h : ∀ b < B, OutC c0 nv HC m n b) : ∀ l ∈ codesB nv HC m (n - m), SOut c0 l := fun l hl => by
  obtain ⟨i, hi, rfl⟩ := mem_codesB.mp hl
  rw [codeB_eq]
  exact h _ (by omega) _ (Nat.mod_lt _ (by norm_num)) (by omega) (by omega)

end Tammes.CertK
#print axioms Tammes.CertK.outC
#print axioms Tammes.CertK.code_out
