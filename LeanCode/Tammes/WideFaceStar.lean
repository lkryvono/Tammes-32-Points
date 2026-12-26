import Tammes.FaceStarK
import Tammes.FaceCol
import Tammes.WidePrice

/-! # Slacks of stars from prices with opposite degrees: soundness (worker B)

`slack4`: the checks of one profile give integer slacks of the vertices with sum at most the budget, and the entry of the table for the word of a star, read from any neighbour in
both directions, is at most the slack of the vertex. These are the fields `sum`, `fw`, `bw` of `Input`. `none4`: with a negative budget there is no triangulation with this profile. -/

noncomputable section
open Finset
namespace Tammes.Wide.Star4
open Tammes.Star4
open Hull27 Hull27.Atlas Wide
open FaceK (and2)
open CertK (cFee gM4 colP)

/-! ### Words that fit into the profile -/
structure Fits (n0 n1 n2 n3 : ℕ) (l : List ℕ) : Prop where
  lt : ∀ d ∈ l, d < 4
  c0 : l.count 0 ≤ n0
  c1 : l.count 1 ≤ n1
  c2 : l.count 2 ≤ n2
  c3 : l.count 3 ≤ n3

theorem and2_iff {a b : Bool} : and2 a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [and2]

theorem pick_ok {k : ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {n0 n1 n2 n3 : ℕ} (h : pick k n0 n1 n2 n3 = true) {d : ℕ} {l : List ℕ} (F : Fits n0 n1 n2 n3 (d :: l)) :
    ∃ m0 m1 m2 m3, k d m0 m1 m2 m3 = true ∧ Fits m0 m1 m2 m3 l := by
  unfold pick at h
  rw [and2_iff, and2_iff, and2_iff] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨lt, c0, c1, c2, c3⟩ := F
  have hd := lt d (by simp)
  have lt' : ∀ x ∈ l, x < 4 := fun x hx => lt x (by simp [hx])
  simp only [List.count_cons] at c0 c1 c2 c3
  obtain rfl | rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  · simp at c0 c1 c2 c3
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n0 by omega)
    exact ⟨m, n1, n2, n3, h0, lt', by omega, by omega, by omega, by omega⟩
  · simp at c0 c1 c2 c3
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n1 by omega)
    exact ⟨n0, m, n2, n3, h1, lt', by omega, by omega, by omega, by omega⟩
  · simp at c0 c1 c2 c3
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n2 by omega)
    exact ⟨n0, n1, m, n3, h2, lt', by omega, by omega, by omega, by omega⟩
  · simp at c0 c1 c2 c3
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n3 by omega)
    exact ⟨n0, n1, n2, m, h3, lt', by omega, by omega, by omega, by omega⟩

/-! ### The payments along a word -/
/-- the sum of the numbers for all windows of four letters; `W` the three letters before -/
def win (G : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | W, d :: l => fld G (4 * W + d) + win G ((4 * W + d) % 64) l
theorem force_eq {α : Type} (e : ℕ) (f : ℕ → α) : FaceK.force e f = f e := rfl
theorem put_eq {α : Type} (G W s d : ℕ) (f : ℕ → ℕ → α) : put G W s d f = f ((4 * W + d) % 64) (s + fld G (4 * W + d)) := rfl

variable {e : ℕ → ℕ} {den G K a b c : ℕ}
theorem walk4_ok : ∀ {l : List ℕ} {W s x n0 n1 n2 n3 : ℕ}, walk4 e den G K a b c l.length W s x n0 n1 n2 n3 = true → Fits n0 n1 n2 n3 l →
    den * e (l.foldl (fun y d => 5 * y + (d + 1)) x) + K ≤ s + win G W (l ++ [a, b, c])
  | [], W, s, x, _, _, _, _, h, _ => by
    have h : Nat.ble (den * e x + K) (s + fld G (4 * W + a) + fld G (4 * ((4 * W + a) % 64) + b) + fld G (4 * ((4 * ((4 * W + a) % 64) + b) % 64) + c)) = true := h
    have h := Nat.le_of_ble_eq_true h
    simp only [List.foldl_nil, List.nil_append, win]; omega
  | d :: l, W, s, x, _, _, _, _, h, F => by
    obtain ⟨m0, m1, m2, m3, h, F⟩ := pick_ok (k := fun d n0 n1 n2 n3 => put G W s d fun W s => FaceK.force (Nat.add (Nat.mul 5 x) (Nat.succ d)) fun x =>
      walk4 e den G K a b c l.length W s x n0 n1 n2 n3) h F
    have h : walk4 e den G K a b c l.length ((4 * W + d) % 64) (s + fld G (4 * W + d)) (5 * x + (d + 1)) m0 m1 m2 m3 = true := h
    have := walk4_ok h F
    rw [List.foldl_cons, List.cons_append, win]; omega

theorem star4_ok {n n0 n1 n2 n3 : ℕ} (h : star4 e den G K n n0 n1 n2 n3 = true) {l : List ℕ} (F : Fits n0 n1 n2 n3 (a :: b :: c :: l)) (hl : l.length = n) :
    den * e (l.foldl (fun y d => 5 * y + (d + 1)) (25 * (a + 1) + (5 * (b + 1) + (c + 1)))) + K ≤ win G (16 * a + (4 * b + c)) (l ++ [a, b, c]) := by
  unfold star4 at h
  obtain ⟨_, _, _, _, h, F⟩ := pick_ok h F
  obtain ⟨_, _, _, _, h, F⟩ := pick_ok h F
  obtain ⟨m0, m1, m2, m3, h, F⟩ := pick_ok h F
  rw [force_eq, force_eq] at h
  subst hl
  have := walk4_ok h F
  rwa [Nat.zero_add] at this

theorem win_range (G : ℕ) (c : ℕ → ℕ) (hc : ∀ i, c i < 4) : ∀ m k, win G (16 * c k + (4 * c (k + 1) + c (k + 2))) ((List.range m).map fun i => c (k + 3 + i)) =
    ∑ i ∈ range m, fld G (64 * c (k + i) + (16 * c (k + i + 1) + (4 * c (k + i + 2) + c (k + i + 3))))
  | 0, k => by simp [win]
  | m + 1, k => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, win, sum_range_succ']
    have := win_range G c hc m (k + 1)
    have h0 := hc k; have h1 := hc (k + 1); have h2 := hc (k + 2); have h3 := hc (k + 3)
    rw [show ((fun i => c (k + 3 + i)) ∘ Nat.succ) = fun i => c (k + 1 + 3 + i) from funext fun i => by simp only [Function.comp]; congr 1; omega]
    rw [Nat.add_zero, show (4 * (16 * c k + (4 * c (k + 1) + c (k + 2))) + c (k + 3)) % 64 = 16 * c (k + 1) + (4 * c (k + 1 + 1) + c (k + 1 + 2)) by
      rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega]; omega, this, Nat.add_comm]
    congr 1
    · exact sum_congr rfl fun i _ => by rw [show k + 1 + i = k + (i + 1) by omega]
    · congr 1; simp only [Nat.add_zero]; omega

/-- the part of `F` for one degree -/
theorem fld_part (F d i : ℕ) (hi : i < 256) : fld (F >>> (8192 * d) % 2 ^ 8192) i = fld F (256 * d + i) := by
  show (F >>> (8192 * d) % 2 ^ 8192) >>> (32 * i) % 4294967296 = F >>> (32 * (256 * d + i)) % 4294967296
  rw [show (4294967296 : ℕ) = 2 ^ 32 by norm_num]
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : j < 32
  · rw [show 8192 * d + (32 * i + j) = 32 * (256 * d + i) + j by ring]
    simp only [h, show 32 * i + j < 8192 by omega, decide_true, Bool.true_and]
  · simp only [h, decide_false, Bool.false_and]

/-! ### Around a vertex -/
variable {nv : ℕ} {T : Atlas nv}
/-- the code `0 .. 3` of the degree -/
def cd (T : Atlas nv) (v : Fin nv) : ℕ := (T.nbr v).card - 4
/-- the number of a corner of `v` with four neighbours in a row -/
def gg (T : Atlas nv) (F : ℕ) (v p q r s : Fin nv) : ℕ := fld F (ix (cd T v) (cd T p) (cd T q) (cd T r) (cd T s))
/-- the corner of `x` in the tile at the dart `x u` -/
def cs (T : Atlas nv) (F : ℕ) (x u : Fin nv) : ℕ := gg T F x (T.turn u x) u (T.turn x u) (T.turn x (T.turn x u))
/-- the numbers around `v` -/
def pay4 (T : Atlas nv) (F : ℕ) (v : Fin nv) : ℕ := ∑ u ∈ T.nbr v, cs T F v u

theorem symOK4_sound {F : ℕ} (h : symOK4 F = true) {d p q r s : ℕ} (hd : d < 4) (hp : p < 4) (hq : q < 4) (hr : r < 4) (hs : s < 4) : fld F (ix d p q r s) = fld F (ix d s r q p) := by
  have a := CertK.all_iff.mp h d hd
  have a := CertK.all_iff.mp a p hp
  have a := CertK.all_iff.mp a q hq
  have a := CertK.all_iff.mp a r hr
  exact Nat.eq_of_beq_eq_true (CertK.all_iff.mp a s hs)

section
variable (r : T.Regular)
include r
theorem nb_l {v x : Fin nv} (h : x ∈ T.nbr v) : T.turn x v ∈ T.nbr v ∧ T.turn v (T.turn x v) = x := by
  have e := r.rev (mem_nbr.mp h)
  exact ⟨mem_nbr.mpr (r.post e), (r.corner e).b.next⟩
theorem nb_r {v x : Fin nv} (h : x ∈ T.nbr v) : T.turn v x ∈ T.nbr v ∧ T.turn (T.turn v x) v = x := by
  have e := r.corner (mem_nbr.mp h)
  exact ⟨mem_nbr.mpr (r.rev e.c.edge), e.c.next⟩

theorem pay_back (F : ℕ) (v : Fin nv) : ∑ x ∈ T.nbr v, gg T F v x (T.turn v x) (T.turn v (T.turn v x)) (T.turn v (T.turn v (T.turn v x))) = pay4 T F v := by
  refine sum_bij' (fun x _ => T.turn v x) (fun u _ => T.turn u v) (fun x hx => (nb_r r hx).1) (fun u hu => (nb_l r hu).1) (fun x hx => (nb_r r hx).2) (fun u hu => (nb_l r hu).2) fun x hx => ?_
  unfold cs; rw [(nb_r r hx).2]

theorem pay_forw {F : ℕ} (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (sy : symOK4 F = true) (v : Fin nv) :
    ∑ x ∈ T.nbr v, gg T F v x (T.turn x v) (T.turn (T.turn x v) v) (T.turn (T.turn (T.turn x v) v) v) = pay4 T F v := by
  refine sum_bij' (fun x _ => T.turn (T.turn x v) v) (fun u _ => T.turn v (T.turn v u)) (fun x hx => (nb_l r (nb_l r hx).1).1) (fun u hu => (nb_r r (nb_r r hu).1).1)
    (fun x hx => by rw [(nb_l r (nb_l r hx).1).2, (nb_l r hx).2]) (fun u hu => by rw [(nb_r r (nb_r r hu).1).2, (nb_r r hu).2]) fun x hx => ?_
  unfold cs; rw [(nb_l r (nb_l r hx).1).2, (nb_l r hx).2]
  have c (y) : cd T y < 4 := by have := reg y; unfold cd; omega
  exact symOK4_sound sy (c _) (c _) (c _) (c _) (c _)
end

/-- the letters of a star fit into the profile -/
theorem fits_star (r : T.Regular) {n0 n1 n2 n3 : ℕ} (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Counts T [n0, n1, n2, n3]) {v u : Fin nv} (e : T.edge v u) :
    Fits n0 n1 n2 n3 (cd T v :: (List.range (T.nbr v).card).map fun i => cd T (T.ringAt v u i)) := by
  classical
  set L : List (Fin nv) := v :: (List.range (T.nbr v).card).map (T.ringAt v u) with hL
  have m : cd T v :: (List.range (T.nbr v).card).map (fun i => cd T (T.ringAt v u i)) = L.map (cd T) := by rw [hL, List.map_cons, List.map_map]; rfl
  have nd : L.Nodup := by
    rw [hL, List.nodup_cons]
    refine ⟨fun h => ?_, List.Nodup.map_on (fun i hi j hj h => ringAt_injOn r e (by simpa using hi) (by simpa using hj) h) List.nodup_range⟩
    obtain ⟨i, -, hi⟩ := List.mem_map.mp h
    exact r.ne (ringAt_edge r e i) hi.symm
  have key (d : ℕ) (hd : d < 4) : (L.map (cd T)).count d ≤ [n0, n1, n2, n3].getD d 0 := by
    have a := n (d + 4) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at a
    rw [← a, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nd.filter _)]
    refine card_le_card fun x hx => ?_
    have h := (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
    have := reg x
    have h : cd T x = d := by simpa using h
    unfold cd at h
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  rw [m]
  refine ⟨fun d hd => ?_, key 0 (by norm_num), key 1 (by norm_num), key 2 (by norm_num), key 3 (by norm_num)⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hd
  have := reg x; unfold cd; omega

theorem toNat_cst {V p2 : List ℤ} {d : ℕ} (h : FaceK.leI 0 (cst V p2 d) = true) : ((cst V p2 d).toNat : ℤ) = cst V p2 d := by
  refine Int.toNat_of_nonneg ?_
  have : FaceK.leI 0 (cst V p2 d) = match cst V p2 d - 0 with | Int.ofNat _ => true | Int.negSucc _ => false := by
    show Int.rec (motive := fun _ => Bool) (fun _ => true) (fun _ => false) (cst V p2 d - 0) = _
    cases cst V p2 d - 0 <;> rfl
  rw [this] at h
  cases k : cst V p2 d - 0 with
  | ofNat n => have := Int.natCast_nonneg n; rw [Int.ofNat_eq_natCast] at k; omega
  | negSucc n => rw [k] at h; exact absurd h (by simp)

set_option exponentiation.threshold 10000 in
/-- **The entry of a star**, in the direction of `turn` -/
theorem star_ok (r : T.Regular) {e : ℕ → ℕ → ℕ} {den F n0 n1 n2 n3 : ℕ} {V p2 : List ℤ} (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Counts T [n0, n1, n2, n3])
    (sc : starOK4 e den F V p2 n0 n1 n2 n3 = true) {v u : Fin nv} (ed : T.edge v u) :
    (den * e (T.nbr v).card (wnum (T.word v u)) : ℕ) + cst V p2 (cd T v) ≤
      (∑ x ∈ T.nbr v, gg T F v x (T.turn x v) (T.turn (T.turn x v) v) (T.turn (T.turn (T.turn x v) v) v) : ℕ) := by
  classical
  obtain ⟨h4, h7⟩ := reg v
  have cv : cd T v + 4 = (T.nbr v).card := by unfold cd; omega
  let c := fun i => cd T (T.ringAt v u i)
  have hc : ∀ i, c i < 4 := fun i => by have := reg (T.ringAt v u i); show cd T _ < 4; unfold cd; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ (T.nbr v).card by omega)
  have per (i : ℕ) : c (3 + (m + i)) = c i := by
    show cd T (T.ringAt v u _) = cd T (T.ringAt v u i)
    rw [show 3 + (m + i) = i + (T.nbr v).card by omega, ringAt_add_card r ed]
  have rg : (List.range (T.nbr v).card).map c = c 0 :: c 1 :: c 2 :: (List.range m).map fun i => c (3 + i) := by
    rw [hm, List.range_succ_eq_map, List.range_succ_eq_map, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map]
    refine congrArg _ (congrArg _ (congrArg _ (List.map_congr_left fun i _ => ?_)))
    simp only [Function.comp]; congr 1; omega
  have F1 := fits_star r reg n ed
  rw [show ((List.range (T.nbr v).card).map fun i => cd T (T.ringAt v u i)) = (List.range (T.nbr v).card).map c from rfl, rg] at F1
  obtain ⟨m0, m1, m2, m3, h, F2⟩ := pick_ok sc F1
  unfold starD at h
  rw [force_eq, force_eq, and2_iff] at h
  obtain ⟨h1, h⟩ := h
  have key := star4_ok h F2 (by simp; omega)
  -- the word
  have w : wnum (T.word v u) = ((List.range m).map fun i => c (3 + i)).foldl (fun y d => 5 * y + (d + 1)) (25 * (c 0 + 1) + (5 * (c 1 + 1) + (c 2 + 1))) := by
    have a : T.word v u = ((List.range (T.nbr v).card).map c).map (· + 4) := by
      unfold Atlas.word; rw [List.map_map]
      refine List.map_congr_left fun i _ => ?_
      have := reg (T.ringAt v u i); show _ = cd T _ + 4; unfold cd; omega
    rw [a, rg]
    unfold wnum
    simp only [List.map_cons, List.foldl_cons]
    rw [List.foldl_map]
    congr 1
    · funext y d; omega
    · omega
  rw [← w] at key
  -- the windows
  have z : (((List.range m).map fun i => c (3 + i)) ++ [c 0, c 1, c 2]) = (List.range (T.nbr v).card).map fun i => c (0 + 3 + i) := by
    rw [hm, List.range_add, List.map_append, List.map_map]
    refine congrArg₂ _ (List.map_congr_left fun i _ => by rw [Nat.zero_add]) ?_
    have q0 := per 0; have q1 := per 1; have q2 := per 2
    simp only [List.range_succ_eq_map, List.range_zero, List.map_nil, List.map_cons, Function.comp, Nat.zero_add]
    rw [q0, q1, q2]
  have G0 : ∀ i < (T.nbr v).card, fld (Nat.mod (Nat.shiftRight F (Nat.mul 8192 (cd T v))) (Nat.pow 2 8192)) (64 * c (0 + i) + (16 * c (0 + i + 1) + (4 * c (0 + i + 2) + c (0 + i + 3)))) =
      gg T F v (T.ringAt v u i) (T.turn (T.ringAt v u i) v) (T.turn (T.turn (T.ringAt v u i) v) v) (T.turn (T.turn (T.turn (T.ringAt v u i) v) v) v) := fun i _ => by
    have a0 := hc (0 + i); have a1 := hc (0 + i + 1); have a2 := hc (0 + i + 2); have a3 := hc (0 + i + 3)
    refine (fld_part F (cd T v) _ (by omega)).trans ?_
    rw [← ringAt_succ, ← ringAt_succ, ← ringAt_succ, Nat.zero_add]; rfl
  have K := win_range (Nat.mod (Nat.shiftRight F (Nat.mul 8192 (cd T v))) (Nat.pow 2 8192)) c hc (T.nbr v).card 0
  rw [sum_congr rfl fun i hi => G0 i (mem_range.mp hi)] at K
  have key : den * e (cd T v + 4) (wnum (T.word v u)) + Int.toNat (cst V p2 (cd T v)) ≤ _ := key
  rw [z, show (16 * c 0 + (4 * c 1 + c 2)) = 16 * c 0 + (4 * c (0 + 1) + c (0 + 2)) from rfl, K, cv] at key
  rw [← toNat_cst h1, ← ringAt_image r ed, sum_image (ringAt_injOn r ed), ringAt_image r ed]
  exact_mod_cast key

/-! ### All stars together -/
variable {n0 n1 n2 n3 F Q den B : ℕ} {V p2 : List ℤ}
theorem occ_ok (r : T.Regular) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Counts T [n0, n1, n2, n3]) {k : ℕ → Bool} (h : occ n0 n1 n2 n3 k = true) (v : Fin nv) :
    k (cd T v) = true := by
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (T.nbr v).card by have := reg v; omega)
  obtain ⟨_, _, _, _, h, _⟩ := pick_ok h (fits_star r reg n (mem_nbr.mp hu))
  exact h

theorem pay4_sum (r : T.Regular) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Counts T [n0, n1, n2, n3]) (pr : Prices4 T (fun d => V.getD (d - 4) 0) (gM4 Q))
    (fc : faceOK4 F Q n0 n1 n2 n3 = true) : ∑ v, ((pay4 T F v : ℤ) - cst V p2 (cd T v)) ≤ bud4 p2 n0 n1 n2 n3 := by
  have md (v) : (T.nbr v).card % 4 = cd T v := by have := reg v; unfold cd; omega
  -- one tile
  have f (x u : Fin nv) (e : T.edge x u) : ((cs T F x u : ℤ) + cs T F u (T.turn x u) + cs T F (T.turn x u) x) ≤ 6442450944 -
      2 * gM4 Q (T.nbr x).card (T.nbr (T.turn (T.turn x u) u)).card (T.nbr u).card (T.nbr (T.turn x (T.turn x u))).card (T.nbr (T.turn x u)).card (T.nbr (T.turn u x)).card := by
    have t := r.corner e
    have o := occ_ok r reg n (occ_ok r reg n (occ_ok r reg n (occ_ok r reg n (occ_ok r reg n (occ_ok r reg n fc x) (T.turn (T.turn x u) u)) u) (T.turn x (T.turn x u))) (T.turn x u)) (T.turn u x)
    have o := Nat.le_of_ble_eq_true o
    have g : gM4 Q (T.nbr x).card (T.nbr (T.turn (T.turn x u) u)).card (T.nbr u).card (T.nbr (T.turn x (T.turn x u))).card (T.nbr (T.turn x u)).card (T.nbr (T.turn u x)).card =
        -(cFee 4 Q (4 * cd T x + cd T (T.turn (T.turn x u) u)) (4 * cd T u + cd T (T.turn x (T.turn x u))) (4 * cd T (T.turn x u) + cd T (T.turn u x)) : ℤ) := by
      unfold gM4 colP; simp only [md]
    rw [g]
    have o : cs T F x u + (cs T F u (T.turn x u) + cs T F (T.turn x u) x) ≤ 6442450944 +
        2 * cFee 4 Q (4 * cd T x + cd T (T.turn (T.turn x u) u)) (4 * cd T u + cd T (T.turn x (T.turn x u))) (4 * cd T (T.turn x u) + cd T (T.turn u x)) := by
      unfold cs gg; rw [t.b.next, t.c.next]; exact o
    omega
  have a1 : ∑ x, ∑ u ∈ T.nbr x, (cs T F u (T.turn x u) : ℤ) = ∑ x, ∑ u ∈ T.nbr x, (cs T F x u : ℤ) := sum_turn r fun x u => (cs T F x u : ℤ)
  have a2 : ∑ x, ∑ u ∈ T.nbr x, (cs T F (T.turn x u) x : ℤ) = ∑ x, ∑ u ∈ T.nbr x, (cs T F x u : ℤ) := by
    rw [← a1, ← sum_turn r fun x u => (cs T F u (T.turn x u) : ℤ)]
    exact sum_congr rfl fun x _ => sum_congr rfl fun u hu => by rw [(r.corner (mem_nbr.mp hu)).b.next]
  have key := sum_le_sum fun x (_ : x ∈ univ) => sum_le_sum fun u (hu : u ∈ T.nbr x) => f x u (mem_nbr.mp hu)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at key
  rw [a1, a2] at key
  have b : ∑ x, ∑ u ∈ T.nbr x, (6442450944 : ℤ) = 3 * ∑ x, 2147483648 * ((T.nbr x).card : ℤ) := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [sum_const, nsmul_eq_mul]; ring
  rw [b] at key
  have P := pr (fun v => (T.nbr v).card) reg
  have q : ∑ v, p2.getD (cd T v) 0 = bud4 p2 n0 n1 n2 n3 := by
    have := n.sum reg fun d => p2.getD (d - 4) 0
    refine Eq.trans this ?_
    show (n0 : ℤ) * p2.getD 0 0 + n1 * p2.getD 1 0 + n2 * p2.getD 2 0 + n3 * p2.getD 3 0 = (n0 * p2.getD 0 0 + n1 * p2.getD 1 0) + (n2 * p2.getD 2 0 + n3 * p2.getD 3 0)
    ring
  have k (v) : cst V p2 (cd T v) = 2147483648 * ((T.nbr v).card : ℤ) - p2.getD (cd T v) 0 - 2 * V.getD ((T.nbr v).card - 4) 0 := by
    have : (cd T v : ℤ) + 4 = (T.nbr v).card := by have := reg v; unfold cd; omega
    show (((cd T v + 4) * 2147483648 : ℕ) : ℤ) - (p2.getD (cd T v) 0 + 2 * V.getD (cd T v) 0) = _
    rw [← this]; push_cast; unfold cd; ring
  have s : ∑ v, (pay4 T F v : ℤ) = ∑ x, ∑ u ∈ T.nbr x, (cs T F x u : ℤ) := by unfold pay4; push_cast; rfl
  simp only [k, sum_sub_distrib, ← mul_sum] at key P ⊢
  rw [s, q]
  linarith

/-- **Slacks of the stars**: the fields `sum`, `fw`, `bw` of the input of the search (`tabVal t 3` is `C.sl`) -/
theorem slack4 (r : T.Regular) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Counts T [n0, n1, n2, n3]) (pr : Prices4 T (fun d => V.getD (d - 4) 0) (gM4 Q)) {t : Tr}
    (sy : symOK4 F = true) (fc : faceOK4 F Q n0 n1 n2 n3 = true) (sc : starOK4 (ent0 t) den F V p2 n0 n1 n2 n3 = true) (hb : bud4 p2 n0 n1 n2 n3 < den * (B + 1)) :
    ∃ s : Fin nv → ℕ, ∑ v, s v ≤ B ∧ (∀ v u, T.edge v u → tabVal t 3 (T.nbr v).card (wnum (T.word v u)) ≤ s v) ∧
      ∀ v u, T.edge v u → tabVal t 3 (T.nbr v).card (wnum (T.word v u).reverse) ≤ s v := by
  have sm := pay4_sum (p2 := p2) r reg n pr fc
  have rf : (Wide.flip T).Regular := flip_regular r r.pure
  have fw (v u) (e : T.edge v u) : (den * tabVal t 3 (T.nbr v).card (wnum (T.word v u)) : ℕ) ≤ (pay4 T F v : ℤ) - cst V p2 (cd T v) := by
    have := star_ok r reg n sc e
    rw [pay_forw r reg sy, ent0_eq t (reg v).1 (reg v).2] at this
    linarith
  have bw (v u) (e : T.edge v u) : (den * tabVal t 3 (T.nbr v).card (wnum (T.word v u).reverse) : ℕ) ≤ (pay4 T F v : ℤ) - cst V p2 (cd T v) := by
    obtain ⟨y, a⟩ := r.pre e
    have h := word_flip r.pure r (r.rev a.edge)
    rw [a.next] at h
    have k := star_ok (T := Wide.flip T) rf reg n sc (r.rev a.edge)
    have k : (den * ent0 t (T.nbr v).card (wnum ((Wide.flip T).word v y)) : ℕ) + cst V p2 (cd T v) ≤
      (∑ x ∈ T.nbr v, gg T F v x (T.turn v x) (T.turn v (T.turn v x)) (T.turn v (T.turn v (T.turn v x))) : ℕ) := k
    rw [pay_back r, ent0_eq t (reg v).1 (reg v).2, h] at k
    linarith
  have pos (v) : 0 ≤ (pay4 T F v : ℤ) - cst V p2 (cd T v) := by
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (T.nbr v).card by have := reg v; omega)
    exact (Int.natCast_nonneg _).trans (fw v u (mem_nbr.mp hu))
  have d0 : 0 < den := by
    rcases Nat.eq_zero_or_pos den with h | h
    · subst h
      have : (0 : ℤ) ≤ ∑ v, ((pay4 T F v : ℤ) - cst V p2 (cd T v)) := sum_nonneg fun v _ => pos v
      simp at hb; omega
    · exact h
  have co (v) : ((((pay4 T F v : ℤ) - cst V p2 (cd T v)).toNat : ℕ) : ℤ) = (pay4 T F v : ℤ) - cst V p2 (cd T v) := Int.toNat_of_nonneg (pos v)
  refine ⟨fun v => ((pay4 T F v : ℤ) - cst V p2 (cd T v)).toNat / den, ?_, fun v u e => ?_, fun v u e => ?_⟩
  · have h1 : (∑ v, ((pay4 T F v : ℤ) - cst V p2 (cd T v)).toNat / den) * den ≤ ∑ v, ((pay4 T F v : ℤ) - cst V p2 (cd T v)).toNat := by
      rw [sum_mul]; exact sum_le_sum fun v _ => Nat.div_mul_le_self _ _
    have h2 : (((∑ v, ((pay4 T F v : ℤ) - cst V p2 (cd T v)).toNat : ℕ)) : ℤ) = ∑ v, ((pay4 T F v : ℤ) - cst V p2 (cd T v)) := by
      push_cast; exact sum_congr rfl fun v _ => by rw [← co v]; rfl
    have h3 : (∑ v, ((pay4 T F v : ℤ) - cst V p2 (cd T v)).toNat / den) * den < (B + 1) * den := by
      zify at h1 ⊢
      have h2' := h2; push_cast at h2'
      rw [mul_comm ((B : ℤ) + 1)]
      refine lt_of_le_of_lt h1 (lt_of_le_of_lt (le_of_eq ?_) (lt_of_le_of_lt sm hb))
      exact_mod_cast h2
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right h3)
  · rw [Nat.le_div_iff_mul_le d0, Nat.mul_comm]; have := fw v u e; rw [← co] at this; exact_mod_cast this
  · rw [Nat.le_div_iff_mul_le d0, Nat.mul_comm]; have := bw v u e; rw [← co] at this; exact_mod_cast this

/-- **A profile with a negative budget is empty.** -/
theorem none4 (r : T.Regular) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Counts T [n0, n1, n2, n3]) (pr : Prices4 T (fun d => V.getD (d - 4) 0) (gM4 Q))
    (sy : symOK4 F = true) (fc : faceOK4 F Q n0 n1 n2 n3 = true) (sc : starOK4 (fun _ _ => 0) 0 F V p2 n0 n1 n2 n3 = true) (hb : bud4 p2 n0 n1 n2 n3 < 0) : False := by
  have sm := pay4_sum (p2 := p2) r reg n pr fc
  have pos (v) : 0 ≤ (pay4 T F v : ℤ) - cst V p2 (cd T v) := by
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (T.nbr v).card by have := reg v; omega)
    have := star_ok r reg n sc (mem_nbr.mp hu)
    rw [pay_forw r reg sy] at this
    simp only [Nat.mul_zero, Nat.cast_zero, zero_add] at this; linarith
  have : (0 : ℤ) ≤ ∑ v, ((pay4 T F v : ℤ) - cst V p2 (cd T v)) := sum_nonneg fun v _ => pos v
  omega

end Tammes.Wide.Star4
