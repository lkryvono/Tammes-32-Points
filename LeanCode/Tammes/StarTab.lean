import Tammes.StarK
import Tammes.CertBlkTab
import Tammes.CertSound

/-! # Lower bounds for stars: the packed tables (worker E)

`Good c0 m l L`: the blocks `L` contain all nodes of the table with the rows `l` (levels in lanes of 42 bits). `fc_ok`: an accepted face is a `TileBound`. The lemmas on lanes are those of
`Tammes/CertBlk.lean` and `Tammes/CertBlkTab.lean` (worker F) for another width. -/

noncomputable section
namespace Tammes.StarK
open FaceK (force and2 nd)
open CertK (and2_iff fast_force up lw up_eq lw_eq Small idx mem_idx idx_map upN_eq lwN_eq)

/-! ### Lanes of 42 bits -/
/-- the lanes `l`, first one lowest -/
def ofB (l : List ℕ) : ℕ := l.foldr (fun a s => a + 4398046511104 * s) 0
@[simp] theorem ofB_nil : ofB [] = 0 := rfl
@[simp] theorem ofB_cons (a : ℕ) (l : List ℕ) : ofB (a :: l) = a + 4398046511104 * ofB l := rfl
section
variable {ι : Type}
theorem ofB_add (l : List ι) (f g : ι → ℕ) : ofB (l.map f) + ofB (l.map g) = ofB (l.map fun x => f x + g x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ofB_cons, ← ih]; ring
theorem ofB_mul (c : ℕ) (l : List ι) (f : ι → ℕ) : c * ofB (l.map f) = ofB (l.map fun x => c * f x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ofB_cons, ← ih]; ring

/-- the bits of a lane -/
theorem bit_ofB : ∀ (l : List ℕ), (∀ a ∈ l, a < 4398046511104) → ∀ i b, b < 42 → (ofB l).testBit (42 * i + b) = (l.getD i 0).testBit b
  | [], _, i, b, _ => by simp
  | a :: l, h, i, b, hb => by
    have ha : a < 2 ^ 42 := h a (List.mem_cons_self ..)
    have e : ofB (a :: l) = 2 ^ 42 * ofB l + a := by rw [ofB_cons, add_comm]; norm_num
    rw [e, Nat.testBit_two_pow_mul_add _ ha]
    cases i with
    | zero => simp [hb]
    | succ i =>
      rw [if_neg (by omega), show 42 * (i + 1) + b - 42 = 42 * i + b by omega, bit_ofB l (fun a h' => h a (List.mem_cons_of_mem _ h')) i b hb]
      simp
theorem bit41 {v : ℕ} (h : v < 4398046511104) : v.testBit 41 = true ↔ 2199023255552 ≤ v := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]; omega
/-- lane `i` of the list `J` -/
theorem lane {J : List ι} {f : ι → ℕ} (h : ∀ x ∈ J, f x < 4398046511104) {i : ℕ} (hi : i < J.length) {b : ℕ} (hb : b < 42) :
    (ofB (J.map f)).testBit (42 * i + b) = (f J[i]).testBit b := by
  rw [bit_ofB _ (fun a ha => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact h x hx) i b hb]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
end


/-! ### The tables -/
/-- the packed tables of a side, `p` the place of a node on this side -/
structure SbOk (l : List ℕ) (J : List (ℕ × ℕ × ℕ)) (p : ℕ × ℕ × ℕ → ℕ) (T : Sb) : Prop where
  A : T.A = ofB (J.map fun x => lw 1 (l.getD x.1 0) (p x))
  X : T.X = ofB (J.map fun x => up 2 (l.getD x.1 0) (p x))
  Y : T.Y = ofB (J.map fun x => lw 3 (l.getD x.1 0) (p x))
  N : T.N = ofB (J.map fun x => up 4 (l.getD x.1 0) (p x))
  Q : T.Q = ofB (J.map fun x => up 6 (l.getD x.1 0) (p x))
/-- the nodes of the block `B` are `J` -/
structure BkOk (n : ℕ) (l : List ℕ) (J : List (ℕ × ℕ × ℕ)) (B : Bk) : Prop where
  mem : ∀ x ∈ J, x.1 < l.length ∧ x.2.1 + x.2.2 < n
  a : SbOk l J (fun x => x.2.1) B.a
  b : SbOk l J (fun x => x.2.2) B.b
  c : SbOk l J (fun x => n - 1 - x.2.1 - x.2.2) B.c
  one : B.one = ofB (J.map fun _ => 1)
  hi : B.hi = 2199023255552 * B.one
/-- everything about a table with `m` parts that is used -/
structure Good (c0 : ℝ) (m : ℕ) (l : List ℕ) (L : List Bk) : Prop where
  cov : Grid.Cov c0 m l
  m0 : 0 < m
  sl : Small (m + 1) l
  bk : ∀ k i j, k < l.length → i + j < m + 1 → ∃ B ∈ L, ∃ J, BkOk (m + 1) l J B ∧ (k, i, j) ∈ J

theorem mg {L : List ℕ} {k : ℕ} (h : k < L.length) : L.getD k 0 ∈ L := by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
theorem ad_eq (c t s : ℕ) : ad c t s = s + c * t := by
  unfold ad
  cases e : Nat.beq c 0 with
  | false => rfl
  | true => obtain rfl : c = 0 := Nat.eq_of_beq_eq_true e
            simp
/-- the value of a side at a node as it is stored -/
def val (a n q p m r i : ℕ) : ℕ := a * lw 1 r i + n * up 4 r i + q * up 6 r i + p * up 2 r i + m * lw 3 r i
variable {c0 : ℝ} {m : ℕ} {l : List ℕ}
theorem sv_pack {J : List (ℕ × ℕ × ℕ)} {p : ℕ × ℕ × ℕ → ℕ} {T : Sb} (H : SbOk l J p T) (a n q x y : ℕ) (f : ℕ × ℕ × ℕ → ℕ) :
    sv T a n q x y (ofB (J.map f)) = ofB (J.map fun z => f z + val a n q x y (l.getD z.1 0) (p z)) := by
  unfold sv
  simp only [ad_eq]
  rw [H.A, H.X, H.Y, H.N, H.Q, ofB_mul, ofB_mul, ofB_mul, ofB_mul, ofB_mul, ofB_add, ofB_add, ofB_add, ofB_add, ofB_add]
  congr 1; refine List.map_congr_left fun z _ => ?_
  unfold val; ring

theorem val_eq {n : ℕ} (h : Small n l) {r i : ℕ} (hr : r ∈ l) (hi : i < n) {a u q x y : ℕ} (xy : x * y = 0) :
    ((val a u q x y r i : ℕ) : ℤ) = Grid.ndv r i (-(a : ℤ), (u : ℤ), (q : ℤ), (x : ℤ) - y) + 262144 * (sum5 a u q x y : ℕ) ∧ val a u q x y r i ≤ 524287 * sum5 a u q x y := by
  obtain ⟨u1, v1⟩ := lw_eq h hr hi (c := 1) (by norm_num)
  obtain ⟨u2, v2⟩ := up_eq h hr hi (c := 2) (by norm_num)
  obtain ⟨u3, v3⟩ := lw_eq h hr hi (c := 3) (by norm_num)
  obtain ⟨u4, v4⟩ := up_eq h hr hi (c := 4) (by norm_num)
  obtain ⟨u6, v6⟩ := up_eq h hr hi (c := 6) (by norm_num)
  norm_num at u1 u2 u3 u4 u6
  have e : sum5 a u q x y = a + u + (q + x) + y := rfl
  constructor
  · unfold val Grid.ndv
    rw [e]; push_cast
    rw [u1, u2, u3, u4, u6]
    have h1 : (if 0 ≤ -(a : ℤ) then -(a : ℤ) * nd r i 5 else -(a : ℤ) * nd r i 6) = -(a : ℤ) * nd r i 6 := by
      split_ifs with c
      · obtain rfl : a = 0 := by omega
        simp
      · rfl
    have h2 : (if 0 ≤ (x : ℤ) - y then ((x : ℤ) - y) * nd r i 7 else ((x : ℤ) - y) * nd r i 8) = x * nd r i 7 - y * nd r i 8 := by
      rcases Nat.mul_eq_zero.mp xy with rfl | rfl
      · by_cases z : y = 0
        · subst z; simp
        · rw [if_neg (by omega)]; simp
      · rw [if_pos (by omega)]; simp
    rw [h1, h2]; ring
  · unfold val; rw [e]
    have := Nat.mul_le_mul_left a v1
    have := Nat.mul_le_mul_left x v2
    have := Nat.mul_le_mul_left y v3
    have := Nat.mul_le_mul_left u v4
    have := Nat.mul_le_mul_left q v6
    omega

variable {L : List Bk}
theorem loop_spec {g : Bk → ℕ} : ∀ {L : List Bk}, loop g L = true → ∀ B ∈ L, g B &&& B.hi = 0
  | [], _, B, h => by simp at h
  | k :: L, h, B, hB => by
    have h : and2 (Nat.beq (Nat.land (g k) k.hi) 0) (loop g L) = true := h
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    rcases List.mem_cons.mp hB with rfl | hB
    · exact Nat.eq_of_beq_eq_true h1
    · exact loop_spec h2 B hB

/-- the coefficients of an edge number -/
def ed (E : ℕ) : ℤ × ℤ × ℤ := ((fE E 0 : ℤ), (fE E 16 : ℤ), (fE E 32 : ℤ) - fE E 48)
theorem fc_ok (H : Good c0 m l L) {a0 E0 a1 E1 a2 E2 M : ℕ} (h : fc L a0 E0 a1 E1 a2 E2 M = true) :
    TileBound c0 (-(a0 : ℤ), ed E0) (-(a1 : ℤ), ed E1) (-(a2 : ℤ), ed E2) ((M : ℤ) - 1099511627776) := by
  refine H.cov.grid H.m0 _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) ?_
  intro r hr i0 i1 i2 hi
  unfold fc at h
  simp only [fast_force, and2_iff] at h
  unfold ed
  generalize fE E0 0 = n0 at *
  generalize fE E0 16 = q0 at *
  generalize fE E0 32 = p0 at *
  generalize fE E0 48 = m0 at *
  generalize fE E1 0 = n1 at *
  generalize fE E1 16 = q1 at *
  generalize fE E1 32 = p1 at *
  generalize fE E1 48 = m1 at *
  generalize fE E2 0 = n2 at *
  generalize fE E2 16 = q2 at *
  generalize fE E2 32 = p2 at *
  generalize fE E2 48 = m2 at *
  obtain ⟨⟨A, z⟩, T, h⟩ := h
  have A : sum5 a0 n0 q0 p0 m0 + (sum5 a1 n1 q1 p1 m1 + sum5 a2 n2 q2 p2 m2) < 2097152 := by simpa using A
  have T : 1099511627776 ≤ M + 262144 * (sum5 a0 n0 q0 p0 m0 + (sum5 a1 n1 q1 p1 m1 + sum5 a2 n2 q2 p2 m2)) := Nat.le_of_ble_eq_true T
  have z : p0 * m0 + (p1 * m1 + p2 * m2) = 0 := Nat.eq_of_beq_eq_true z
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  have kg : l.getD k 0 = l[k] := List.getD_eq_getElem _ _ hk
  obtain ⟨B, hB, J, S, me⟩ := H.bk k i0 i1 hk (by omega)
  obtain ⟨t, ht, et⟩ := List.getElem_of_mem me
  have h := loop_spec h B hB
  have i2e : m + 1 - 1 - i0 - i1 = i2 := by omega
  generalize hD : Nat.sub 3298534883327 (Nat.add M (Nat.mul 262144 (Nat.add (sum5 a0 n0 q0 p0 m0) (Nat.add (sum5 a1 n1 q1 p1 m1) (sum5 a2 n2 q2 p2 m2))))) = D at h
  have hD : 3298534883327 - (M + 262144 * (sum5 a0 n0 q0 p0 m0 + (sum5 a1 n1 q1 p1 m1 + sum5 a2 n2 q2 p2 m2))) = D := hD
  have o1 : Nat.mul D B.one = ofB (J.map fun _ => D * 1) := by rw [S.one]; exact ofB_mul _ _ _
  simp only [o1] at h
  rw [sv_pack S.a, sv_pack S.b, sv_pack S.c, S.hi, S.one, ofB_mul] at h
  have b : ∀ x ∈ J, D * 1 + val a0 n0 q0 p0 m0 (l.getD x.1 0) x.2.1 + val a1 n1 q1 p1 m1 (l.getD x.1 0) x.2.2 + val a2 n2 q2 p2 m2 (l.getD x.1 0) (m + 1 - 1 - x.2.1 - x.2.2) < 4398046511104 := fun x hx => by
    obtain ⟨q1', q2'⟩ := S.mem x hx
    have u0 := (val_eq H.sl (mg q1') (show x.2.1 < m + 1 by omega) (a := a0) (u := n0) (q := q0) (x := p0) (y := m0) (by omega)).2
    have u1 := (val_eq H.sl (mg q1') (show x.2.2 < m + 1 by omega) (a := a1) (u := n1) (q := q1) (x := p1) (y := m1) (by omega)).2
    have u2 := (val_eq H.sl (mg q1') (show m + 1 - 1 - x.2.1 - x.2.2 < m + 1 by omega) (a := a2) (u := n2) (q := q2) (x := p2) (y := m2) (by omega)).2
    omega
  have bz := congrArg (fun a => a.testBit (42 * t + 41)) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at bz
  have hb : ∀ x ∈ J, (fun _ : ℕ × ℕ × ℕ => 2199023255552 * 1) x < 4398046511104 := fun _ _ => by norm_num
  rw [lane b ht (by omega), lane hb ht (by omega), show Nat.testBit (2199023255552 * 1) 41 = true by decide, Bool.and_true] at bz
  have l0 := b _ (List.getElem_mem ht)
  rw [et] at bz l0
  simp only [i2e] at bz l0
  have nb := mt (bit41 l0).mpr (by rw [bz]; decide)
  have w0 := (val_eq H.sl hr (show i0 < m + 1 by omega) (a := a0) (u := n0) (q := q0) (x := p0) (y := m0) (by omega)).1
  have w1 := (val_eq H.sl hr (show i1 < m + 1 by omega) (a := a1) (u := n1) (q := q1) (x := p1) (y := m1) (by omega)).1
  have w2 := (val_eq H.sl hr (show i2 < m + 1 by omega) (a := a2) (u := n2) (q := q2) (x := p2) (y := m2) (by omega)).1
  rw [kg] at nb
  omega

/-! ### The check of the tables -/
theorem ofB_append (l r : List ℕ) : ofB (l ++ r) = ofB l + ofB r <<< (42 * l.length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, ofB_cons, ih, List.length_cons, Nat.shiftLeft_eq, pow_mul, pow_succ]; norm_num; ring
theorem ofB_lt {l : List ℕ} (h : ∀ a ∈ l, a < 4398046511104) : ofB l < 2 ^ (42 * l.length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h a (List.mem_cons_self ..)
    rw [ofB_cons, List.length_cons, show 42 * (l.length + 1) = 42 * l.length + 42 by ring, pow_add]; norm_num; omega
theorem ofB_split {l : List ℕ} (h : ∀ a ∈ l, a < 4398046511104) (k : ℕ) (hk : k ≤ l.length) :
    ofB l &&& (2 ^ (42 * k) - 1) = ofB (l.take k) ∧ ofB l >>> (42 * k) = ofB (l.drop k) := by
  have e : ofB l = ofB (l.take k) + 2 ^ (42 * k) * ofB (l.drop k) := by
    conv_lhs => rw [← List.take_append_drop k l, ofB_append]
    rw [List.length_take, min_eq_left hk, Nat.shiftLeft_eq, mul_comm]
  have b : ofB (l.take k) < 2 ^ (42 * k) := by
    have := ofB_lt (l := l.take k) fun a ha => h a (List.mem_of_mem_take ha)
    rwa [List.length_take, min_eq_left hk] at this
  constructor
  · rw [Nat.and_two_pow_sub_one_eq_mod, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b]
  · rw [Nat.shiftRight_eq_div_pow, e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt b, zero_add]
theorem ones_eq {ι : Type} (l : List ι) : ofB (l.map fun _ => 1) * 4398046511103 + 1 = 2 ^ (42 * l.length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have p : (2 : ℕ) ^ (42 * (l.length + 1)) = 2 ^ (42 * l.length) * 4398046511104 := by rw [show 42 * (l.length + 1) = 42 * l.length + 42 by ring, pow_add]; norm_num
    rw [List.map_cons, ofB_cons, List.length_cons, p, ← ih]; ring
theorem on_eq {ι : Type} (l : List ι) : ofB (l.map fun _ => 1) = on l.length := by
  have e : ∀ k, on k = (2 ^ (42 * k) - 1) / 4398046511103 := fun k => rfl
  rw [e, ← ones_eq l, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by norm_num)]

/-- the pieces one after the other -/
theorem tree_eq {n : ℕ} {cn : ℕ → ℕ → ℕ} {f : ℕ → ℕ} {v : ℕ → List ℕ} (hc : ∀ a c, a + c ≤ n → ((List.range' a c).flatMap v).length = cn a c) (hf : ∀ i < n, f i = ofB (v i)) :
    ∀ d a, a < n → tree n cn f d a = ofB ((List.range' a (min (2 ^ d) (n - a))).flatMap v)
  | 0, a, ha => by
    rw [show min (2 ^ 0) (n - a) = 1 by rw [pow_zero]; omega]
    simp only [List.range'_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hf a ha
  | d + 1, a, ha => by
    have e : tree n cn f (d + 1) a = Bool.rec (motive := fun _ => ℕ) (tree n cn f d a) (tree n cn f d a + (tree n cn f d (a + 2 ^ d)) <<< (42 * cn a (2 ^ d))) (Nat.blt (a + 2 ^ d) n) := by
      show force _ _ = _
      rw [fast_force]; rfl
    rw [e]
    have p : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    cases c : Nat.blt (a + 2 ^ d) n with
    | false =>
      have c : ¬ a + 2 ^ d < n := fun h => by
        have : Nat.blt (a + 2 ^ d) n = true := Nat.ble_eq_true_of_le h
        rw [c] at this; exact absurd this (by decide)
      show tree n cn f d a = _
      rw [tree_eq hc hf d a ha, show min (2 ^ (d + 1)) (n - a) = min (2 ^ d) (n - a) by omega]
    | true =>
      have c : a + 2 ^ d < n := Nat.le_of_ble_eq_true c
      show tree n cn f d a + (tree n cn f d (a + 2 ^ d)) <<< (42 * cn a (2 ^ d)) = _
      rw [tree_eq hc hf d a ha, tree_eq hc hf d _ c, show min (2 ^ d) (n - a) = 2 ^ d by omega, show min (2 ^ (d + 1)) (n - a) = 2 ^ d + min (2 ^ d) (n - (a + 2 ^ d)) by omega,
        ← hc a (2 ^ d) c.le, ← ofB_append, ← List.flatMap_append, List.range'_append_1]

variable {n e : ℕ}
theorem row_eq (n0 : 0 < n) (ne : n ≤ 2 ^ e) (g : ℕ → ℕ) : row n e g = ofB ((List.range n).map g) := by
  unfold row
  rw [tree_eq (v := fun i => [g i]) (fun a c _ => by simp) (fun i _ => by simp) e 0 n0, show min (2 ^ e) (n - 0) = n by omega, List.range_eq_range']
  generalize List.range' 0 n = l
  congr 1
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih]; rfl
theorem cT_eq {f : ℕ → List ℕ} (hf : ∀ i, (f i).length = n - i) (a c : ℕ) (h : a + c ≤ n) : ((List.range' a c).flatMap f).length = cT n a c := by
  have key : ∀ c, a + c ≤ n → 2 * ((List.range' a c).flatMap f).length + c * (c - 1) = 2 * (c * (n - a)) := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      intro h
      have ih := ih (by omega)
      rw [← List.range'_append_1 (s := a) (m := c) (n := 1), List.flatMap_append, List.length_append]
      simp only [List.range'_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, hf]
      obtain ⟨x, rfl⟩ : ∃ x, n = a + c + 1 + x := ⟨n - (a + c + 1), by omega⟩
      rw [show a + c + 1 + x - a = c + 1 + x by omega] at ih ⊢
      rw [show a + c + 1 + x - (a + c) = 1 + x by omega]
      cases c with
      | zero => simp at ih ⊢
      | succ c => simp only [Nat.add_sub_cancel] at ih ⊢; nlinarith
  have := key c h
  show _ = c * (n - a) - c * (c - 1) / 2
  omega
theorem lv0_eq (n0 : 0 < n) (ne : n ≤ 2 ^ e) (g : ℕ → ℕ) : lv0 n e g = ofB ((idx n).map fun p => g p.1) := by
  rw [idx_map]
  unfold lv0
  rw [tree_eq (v := fun i => (List.range (n - i)).map fun _ => g i) (cT_eq fun i => by simp) (fun i _ => ?_) e 0 n0, show min (2 ^ e) (n - 0) = n by omega]
  show g i * on (n - i) = _
  have := on_eq (List.range (n - i))
  rw [List.length_range] at this
  rw [← this, ofB_mul]; simp only [mul_one]
theorem lv1_eq (n0 : 0 < n) (ne : n ≤ 2 ^ e) (g : ℕ → ℕ) (hg : ∀ i < n, g i < 4398046511104) : lv1 n e g = ofB ((idx n).map fun p => g p.2) := by
  rw [idx_map]
  unfold lv1
  rw [fast_force, row_eq n0 ne, tree_eq (v := fun i => (List.range (n - i)).map fun j => g j) (cT_eq fun i => by simp) (fun i _ => ?_) e 0 n0, show min (2 ^ e) (n - 0) = n by omega]
  have := (ofB_split (l := (List.range n).map g) (fun a ha => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha; exact hg i (List.mem_range.mp hi)) (n - i) (by simp)).1
  refine this.trans ?_
  rw [← List.map_take, List.take_range, min_eq_left (by omega)]
theorem lv2_eq (n0 : 0 < n) (ne : n ≤ 2 ^ e) (g : ℕ → ℕ) (hg : ∀ i < n, g i < 4398046511104) : lv2 n e g = ofB ((idx n).map fun p => g (n - 1 - p.1 - p.2)) := by
  rw [idx_map]
  unfold lv2
  simp only [fast_force]
  rw [row_eq n0 ne, tree_eq (v := fun i => (List.range (n - i)).map fun j => g (n - 1 - i - j)) (cT_eq fun i => by simp) (fun i hi => ?_) e 0 n0, show min (2 ^ e) (n - 0) = n by omega]
  have := (ofB_split (l := (List.range n).map fun i => g (n - 1 - i)) (fun a ha => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha; exact hg _ (by omega)) i (by simp; omega)).2
  refine this.trans ?_
  congr 1
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.getElem_drop, List.getElem_map, List.getElem_range]
  congr 1; omega

/-- the nodes of the levels `k0 .. k0 + c - 1` -/
def nodes (n k0 c : ℕ) : List (ℕ × ℕ × ℕ) := (List.range' k0 c).flatMap fun k => (idx n).map fun p => (k, p)
theorem idx_len (n : ℕ) : (idx n).length = cT n 0 n := by
  have := cT_eq (n := n) (f := fun i => (List.range (n - i)).map fun _ => 0) (fun i => by simp) 0 n (by omega)
  rw [← this, ← List.length_map (f := fun _ => 0) (as := idx n), idx_map n fun _ => 0]
theorem nodes_len (n k0 c : ℕ) : (nodes n k0 c).length = c * cT n 0 n := by
  unfold nodes
  simp only [List.length_flatMap, List.length_map, idx_len, List.map_const', List.sum_replicate, smul_eq_mul, List.length_range']
theorem mem_nodes {n k0 c : ℕ} {x : ℕ × ℕ × ℕ} : x ∈ nodes n k0 c ↔ (k0 ≤ x.1 ∧ x.1 < k0 + c) ∧ x.2.1 + x.2.2 < n := by
  constructor
  · intro h
    obtain ⟨k, hk, h⟩ := List.mem_flatMap.mp h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    simp only [idx, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_range'_1] at hp hk
    obtain ⟨i, hi', j, hj, rfl⟩ := hp
    exact ⟨hk, by simp only; omega⟩
  · rintro ⟨h, h'⟩
    exact List.mem_flatMap.mpr ⟨x.1, List.mem_range'_1.mpr h, List.mem_map.mpr ⟨x.2, mem_idx h', rfl⟩⟩
theorem lvs_eq {h : ℕ → ℕ} {v : ℕ → ℕ × ℕ → ℕ} {R : List ℕ} (hv : ∀ r ∈ R, h r = ofB ((idx n).map (v r))) : ∀ (c k0 : ℕ), k0 + c ≤ R.length →
    lvs (cT n 0 n) h ((R.drop k0).take c) = ofB ((nodes n k0 c).map fun x => v (R.getD x.1 0) x.2)
  | 0, k0, _ => by simp [nodes, lvs]
  | c + 1, k0, hk => by
    have e : (R.drop k0).take (c + 1) = R.getD k0 0 :: (R.drop (k0 + 1)).take c := by
      rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.getD_eq_getElem _ _ (by omega)]
    rw [e]
    show force (R.getD k0 0) h + (lvs (cT n 0 n) h ((R.drop (k0 + 1)).take c)) <<< (42 * cT n 0 n) = _
    have e2 : nodes n k0 (c + 1) = ((idx n).map fun p => (k0, p)) ++ nodes n (k0 + 1) c := by unfold nodes; rw [List.range'_succ, List.flatMap_cons]
    rw [fast_force, hv _ (mg (by omega)), lvs_eq hv c (k0 + 1) (by omega), e2, List.map_append, ofB_append, List.length_map, List.length_map, idx_len, List.map_map]; rfl

theorem sb_ok (sl : Small n l) {lv : (ℕ → ℕ) → ℕ} {p : ℕ × ℕ → ℕ}
    (hl : ∀ g : ℕ → ℕ, (∀ i < n, g i < 4398046511104) → lv g = ofB ((idx n).map fun x => g (p x))) {c k0 : ℕ} (hk : k0 + c ≤ l.length) {T : Sb}
    (h : sbOK (cT n 0 n) lv ((l.drop k0).take c) T = true) : SbOk l (nodes n k0 c) (fun x => p x.2) T := by
  unfold sbOK at h
  simp only [and2_iff] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have U {c'} (hc : c' < 8) {t : ℕ} (h : Nat.beq t (lvs (cT n 0 n) (fun r => lv (upN c' r)) ((l.drop k0).take c)) = true) : t = ofB ((nodes n k0 c).map fun x => up c' (l.getD x.1 0) (p x.2)) := by
    rw [Nat.eq_of_beq_eq_true h]
    refine lvs_eq (R := l) (v := fun r x => up c' r (p x)) (fun r hr => ?_) c k0 hk
    rw [show upN c' r = up c' r by rw [← upN_eq]; rfl]
    exact hl _ fun i hi => lt_of_le_of_lt (up_eq sl hr hi hc).2 (by norm_num)
  have L {c'} (hc : c' < 8) {t : ℕ} (h : Nat.beq t (lvs (cT n 0 n) (fun r => lv (lwN c' r)) ((l.drop k0).take c)) = true) : t = ofB ((nodes n k0 c).map fun x => lw c' (l.getD x.1 0) (p x.2)) := by
    rw [Nat.eq_of_beq_eq_true h]
    refine lvs_eq (R := l) (v := fun r x => lw c' r (p x)) (fun r hr => ?_) c k0 hk
    rw [show lwN c' r = lw c' r by rw [← lwN_eq]; rfl]
    exact hl _ fun i hi => lt_of_le_of_lt (lw_eq sl hr hi hc).2 (by norm_num)
  exact ⟨L (by norm_num) h0, U (by norm_num) h1, L (by norm_num) h2, U (by norm_num) h3, U (by norm_num) h4⟩

theorem block_ok (n0 : 0 < n) (ne : n ≤ 2 ^ e) (sl : Small n l) {c k0 : ℕ} (hk : k0 + c ≤ l.length) {B : Bk}
    (h : bOK n e (cT n 0 n) ((l.drop k0).take c) B = true) : BkOk n l (nodes n k0 c) B := by
  unfold bOK at h
  simp only [and2_iff] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨fun x hx => ?_, sb_ok (p := fun x => x.1) sl (fun g _ => lv0_eq n0 ne g) hk h0,
    sb_ok (p := fun x => x.2) sl (fun g => lv1_eq n0 ne g) hk h1,
    sb_ok (p := fun x => n - 1 - x.1 - x.2) sl (fun g => lv2_eq n0 ne g) hk h2, ?_, Nat.eq_of_beq_eq_true h4⟩
  · obtain ⟨a, b⟩ := mem_nodes.mp hx; exact ⟨by omega, b⟩
  · rw [on_eq, nodes_len, Nat.eq_of_beq_eq_true h3, List.length_take, List.length_drop, min_eq_left (by omega)]; rfl

/-- the block with the levels from `s q` on is in the list -/
def HasB (n e s : ℕ) (L : List Bk) (l : List ℕ) (q : ℕ) : Prop := ∃ B ∈ L, bOK n e (cT n 0 n) ((l.drop (s * q)).take s) B = true
theorem seg_spec {s : ℕ} : ∀ (L : List Bk) (c : ℕ) (l : List ℕ), seg n e (cT n 0 n) s L c l = true → ∀ q < c, HasB n e s L l q
  | [], c, l, h, q, hq => by have := Nat.eq_of_beq_eq_true h; omega
  | B :: L, 0, l, h, q, hq => by omega
  | B :: L, c + 1, l, h, q, hq => by
    have h : and2 (bOK n e (cT n 0 n) (l.take s) B) (seg n e (cT n 0 n) s L c (l.drop s)) = true := h
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    cases q with
    | zero => exact ⟨B, List.mem_cons_self .., by simpa using h1⟩
    | succ q =>
      obtain ⟨B', m, b⟩ := seg_spec L c _ h2 q (by omega)
      refine ⟨B', List.mem_cons_of_mem _ m, ?_⟩
      rwa [List.drop_drop, show s + s * q = s * (q + 1) by ring] at b
theorem segs_spec {s a c : ℕ} {L : List Bk} (h : segs n e s L l a c = true) (b : ∀ q < a, HasB n e s L l q) : ∀ q < a + c, HasB n e s L l q := fun q hq => by
  by_cases qa : q < a
  · exact b q qa
  · unfold segs at h
    simp only [fast_force] at h
    obtain ⟨B, m, h⟩ := seg_spec _ _ _ h (q - a) (by omega)
    refine ⟨B, List.mem_of_mem_drop m, ?_⟩
    rw [List.drop_drop] at h
    rwa [show Nat.mul s a + s * (q - a) = s * q by show s * a + _ = _; rw [← Nat.mul_add]; congr 1; omega] at h
theorem none_yet {s : ℕ} {L : List Bk} : ∀ q < 0, HasB n e s L l q := fun q h => absurd h (Nat.not_lt_zero q)

/-- **All facts about a table in blocks.** `s`: levels of a block, `Q`: number of blocks -/
theorem good_of {c0 : ℝ} {m s Q : ℕ} {L : List Bk} (cov : Grid.Cov c0 m l) (m0 : 0 < m) (sl : Small (m + 1) l) (ne : m + 1 ≤ 2 ^ e) (s0 : 0 < s)
    (hQ : l.length ≤ s * Q) (h : ∀ q < Q, HasB (m + 1) e s L l q) : Good c0 m l L where
  cov := cov
  m0 := m0
  sl := sl
  bk := fun k i j hk hij => by
    obtain ⟨B, hB, b⟩ := h (k / s) (Nat.div_lt_of_lt_mul (by omega))
    have e1 : s * (k / s) ≤ k := Nat.mul_div_le k s
    have e2 : k < s * (k / s) + s := by have := Nat.lt_mul_div_succ k s0; rwa [Nat.mul_add, mul_one] at this
    have tk : (l.drop (s * (k / s))).take s = (l.drop (s * (k / s))).take (min s (l.length - s * (k / s))) := by
      rcases le_total s (l.length - s * (k / s)) with c | c
      · rw [min_eq_left c]
      · rw [min_eq_right c, List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp)]
    rw [tk] at b
    exact ⟨B, hB, _, block_ok (by omega) ne sl (by omega) b, mem_nodes.mpr ⟨by simp only; omega, hij⟩⟩

end Tammes.StarK
