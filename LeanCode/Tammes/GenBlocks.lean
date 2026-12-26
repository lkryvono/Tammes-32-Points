import Tammes.GenBlocksK
import Tammes.GenShow
import Tammes.CertHull
import Tammes.CertCover

/-! # A long list of triangulations in blocks of 128 maps (worker F)

`mapsB nv HB k n`: the maps `k, …, k + n - 1`. `goodB_ok`: the test `goodHulls` for each block gives the test `darts` for each map of the list.
`block_out`: the certificates of one block; `OutB`: all maps of a block with a number from 1 to `n - 1` are excluded; `outB`: all maps of the list. -/

namespace Tammes.Gen
open CertK

theorem hullB_eq (nv : ℕ) (HB : ℕ → ℕ) (k : ℕ) : hullB nv HB k = hullAt (24 * fc nv) (HB (k / 128)) (k % 128) := by
  show hullAt (24 * fc nv) (HB (k >>> 7)) (k &&& 127) = _
  rw [Nat.shiftRight_eq_div_pow, show 127 = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- the maps `k, …, k + n - 1` of a list in blocks -/
def mapsB (nv : ℕ) [NeZero nv] (HB : ℕ → ℕ) (k n : ℕ) : List (List (Fin nv × Fin nv × Fin nv)) := (List.range n).map fun i => mapOf nv (hullB nv HB (k + i))

variable {nv : ℕ} [NeZero nv] {HB : ℕ → ℕ}

theorem mem_mapsB {k n : ℕ} {l : List (Fin nv × Fin nv × Fin nv)} : l ∈ mapsB nv HB k n ↔ ∃ i < n, l = mapOf nv (hullB nv HB (k + i)) := by simp [mapsB, eq_comm]

/-- the first map apart from the others -/
theorem mapsB_cons {n : ℕ} {l : List (Fin nv × Fin nv × Fin nv)} (h : mapOf nv (hullB nv HB 0) = l) : mapsB nv HB 0 (n + 1) = l :: mapsB nv HB 1 n := by
  rw [← h]; unfold mapsB
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg _ (List.map_congr_left fun i _ => ?_)
  show mapOf nv (hullB nv HB (0 + (i + 1))) = _
  rw [show 0 + (i + 1) = 1 + i by omega]

/-- the number of maps in the block `b` of a list of `n` maps -/
def sizeB (n b : ℕ) : ℕ := min 128 (n - 128 * b)

omit [NeZero nv] in
/-- **All maps of the list are good**, from the test for each block. -/
theorem goodB_ok {n : ℕ} (h : ∀ b, 128 * b < n → goodHulls nv (HB b) (sizeB n b) 0 = true) : ∀ k < n, darts (8 * nv) (fc nv) (hullB nv HB k) 0 = true := fun k hk => by
  have hb : 128 * (k / 128) < n := by omega
  rw [hullB_eq]
  exact goodHulls_ok (h _ hb) _ (Nat.zero_le _) (by unfold sizeB; omega)

/-- all maps of the block `b` with a number from 1 to `n - 1` are excluded -/
def OutB (c0 : ℝ) (nv : ℕ) [NeZero nv] (HB : ℕ → ℕ) (n b : ℕ) : Prop :=
  ∀ i < 128, 1 ≤ 128 * b + i → 128 * b + i < n → SOut c0 (mapOf nv (hullAt (24 * fc nv) (HB b) i))

/-- **All maps of the list except the first are excluded.** -/
theorem outB {c0 : ℝ} {n B : ℕ} (hB : n ≤ 128 * B) (h : ∀ b < B, OutB c0 nv HB n b) : ∀ l ∈ mapsB nv HB 1 (n - 1), SOut c0 l := fun l hl => by
  obtain ⟨i, hi, rfl⟩ := mem_mapsB.mp hl
  rw [hullB_eq]
  exact h _ (by omega) _ (Nat.mod_lt _ (by norm_num)) (by omega) (by omega)

/-- all maps of the list are excluded; for a list without a reference -/
theorem outB0 {c0 : ℝ} {n B : ℕ} (hB : n ≤ 128 * B) (h : ∀ b < B, ∀ i < 128, 128 * b + i < n → SOut c0 (mapOf nv (hullAt (24 * fc nv) (HB b) i))) :
    ∀ l ∈ mapsB nv HB 0 n, SOut c0 l := fun l hl => by
  obtain ⟨i, hi, rfl⟩ := mem_mapsB.mp hl
  rw [hullB_eq, Nat.zero_add]
  exact h _ (by omega) _ (Nat.mod_lt _ (by norm_num)) (by omega)

/-- every number below 128 occurs in the list -/
theorem cover128 {L : List ℕ} (h : Nat.beq (bits L) (Nat.sub (Nat.pow 2 128) 1) = true) {i : ℕ} (hi : i < 128) : i ∈ L := by
  apply mem_of_bits
  rw [Nat.eq_of_beq_eq_true h]
  show (2 ^ 128 - 1).testBit i = true
  rw [Nat.testBit_two_pow_sub_one]; simpa using hi

/-- **One block**: certificates on two tables; `ex`: the numbers without a certificate. -/
theorem block_out {c0 : ℝ} (h1 : c0 < 1) {n n' : ℕ} {l l' : List ℕ} {A A' : Tb} (g : Grid c0 n l) (s : Small n l) (t : TbOk n l A) (g' : Grid c0 n' l') (s' : Small n' l')
    (t' : TbOk n' l' A') {H : ℕ} {L L' : List (ℕ × ℕ)} {ex : List ℕ} (a : allH A nv H L = true) (a' : allH A' nv H L' = true)
    (c : Nat.beq (bits (ex ++ (L.map Prod.fst ++ L'.map Prod.fst))) (Nat.sub (Nat.pow 2 128) 1) = true) :
    ∀ i < 128, i ∉ ex → SOut c0 (mapOf nv (hullAt (24 * fc nv) H i)) := fun i hi hx => by
  have m := cover128 c hi
  rw [List.mem_append, List.mem_append] at m
  rcases m.resolve_left hx with m | m
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m; exact allH_sound h1 g s t a p hp
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m; exact allH_sound h1 g' s' t' a' p hp

/-- the numbers without a certificate one by one -/
theorem OutB.of {c0 : ℝ} {n b H : ℕ} {ex : List ℕ} (e : HB b = H) (h : ∀ i < 128, i ∉ ex → SOut c0 (mapOf nv (hullAt (24 * fc nv) H i)))
    (x : ∀ i ∈ ex, 1 ≤ 128 * b + i → 128 * b + i < n → SOut c0 (mapOf nv (hullAt (24 * fc nv) H i))) : OutB c0 nv HB n b := fun i hi a b => by
  rw [e]
  by_cases m : i ∈ ex
  · exact x i m a b
  · exact h i hi m

/-- the same for a list without a reference -/
theorem OutB.of0 {c0 : ℝ} {n b H : ℕ} {ex : List ℕ} (e : HB b = H) (h : ∀ i < 128, i ∉ ex → SOut c0 (mapOf nv (hullAt (24 * fc nv) H i)))
    (x : ∀ i ∈ ex, 1 ≤ 128 * b + i → 128 * b + i < n → SOut c0 (mapOf nv (hullAt (24 * fc nv) H i))) (z : b = 0 → 0 ∉ ex) :
    ∀ i < 128, 128 * b + i < n → SOut c0 (mapOf nv (hullAt (24 * fc nv) (HB b) i)) := fun i hi a => by
  rw [e]
  by_cases m : i ∈ ex
  · refine x i m (Nat.one_le_iff_ne_zero.mpr fun c => ?_) a
    obtain ⟨rfl, rfl⟩ : b = 0 ∧ i = 0 := by omega
    exact z rfl m
  · exact h i hi m

/-- a map with a tree of boxes: the tree is about the code `F` of the map -/
theorem out_code {c0 : ℝ} {H i F : ℕ} (hF : F = hcode nv H i) (h : SOut c0 (triples nv F)) : SOut c0 (mapOf nv (hullAt (24 * fc nv) H i)) := by
  subst hF; rw [← triples_conv]; exact h

end Tammes.Gen
#print axioms Tammes.Gen.outB
#print axioms Tammes.Gen.block_out
#print axioms Tammes.Gen.goodB_ok
