import Tammes.CertSign
import Tammes.StarSum

/-! # The step ANGLE of the search (worker E; method of X3 and X1, cert/work/x1/turbo/cuts/CHECK.md)

A part of the triangulation is known: the faces `F`, the degrees of some vertices. Weights of the vertices, a multiplier and a transfer on each edge between two known faces, one common multiplier on
all other edges, a bound for every known face and ONE bound `H` for all unknown faces, corrected by prices `lam` of their corners. `Metric.part`: the basic inequality in this form.
`angle`: with the number of the vertices of each degree it is a finite test, in integers, and no completion of the part has to be known. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Tammes.Cut
open Hull27 Hull27.Atlas
open _root_.Tammes.Star (ds ds_add ds_sub)
open FaceK (nd)
open Grid (ndv4)

/-- the three darts of a triple -/
def dl {α : Type} (f : α × α × α) : List (α × α) := [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]
/-- the three vertices of a triple -/
def ve {α : Type} (f : α × α × α) : List α := [f.1, f.2.1, f.2.2]
/-- the number of triples with the vertex `i` -/
def fc (F : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℕ := (F.flatMap ve).count i

/-- the multiplier `a + b x + c x²` is nonnegative for `0 ≤ x ≤ 3` -/
def NN (e : ℤ × ℤ × ℤ × ℤ) : Prop := 0 ≤ e.1 ∧ 0 ≤ 2 * e.1 + 3 * e.2.1 ∧ 0 ≤ e.1 + 3 * e.2.1 + 9 * e.2.2.1
/-- the numbers of the opposite dart -/
def op (e : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ := (e.1, e.2.1, e.2.2.1, -e.2.2.2)
/-- the function of the dart `x u` -/
def sd {α : Type} (w : α → ℤ) (e : α → α → ℤ × ℤ × ℤ × ℤ) (x u : α) : ℤ × ℤ × ℤ × ℤ := (w x + w u + (e x u).1, (e x u).2.1, (e x u).2.2.1, (e x u).2.2.2)

theorem NN.pos {e : ℤ × ℤ × ℤ × ℤ} (h : NN e) {x : ℝ} (x0 : 0 ≤ x) (x3 : x ≤ 3) : 0 ≤ (e.1 : ℝ) + e.2.1 * x + e.2.2.1 * x ^ 2 := by
  obtain ⟨a, b, c⟩ := h
  have a : (0 : ℝ) ≤ e.1 := by exact_mod_cast a
  have b : (0 : ℝ) ≤ 2 * e.1 + 3 * e.2.1 := by exact_mod_cast b
  have c : (0 : ℝ) ≤ e.1 + 3 * e.2.1 + 9 * e.2.2.1 := by exact_mod_cast c
  have p := mul_nonneg a (sq_nonneg (3 - x))
  have q := mul_nonneg b (mul_nonneg x0 (sub_nonneg.mpr x3))
  have r := mul_nonneg c (sq_nonneg x)
  nlinarith

variable {N : ℕ} {T : Atlas N}

/-- a sum over the darts of the known faces -/
theorem sum_known {F : List (Triple N)} (tri : ∀ f ∈ F, T.Tri f.1 f.2.1 f.2.2) (nd : (F.flatMap dl).Nodup) (G : Fin N → Fin N → ℝ) :
    ds T (fun x u => if (x, u) ∈ F.flatMap dl then G x u else 0) = (F.map fun f => G f.1 f.2.1 + G f.2.1 f.2.2 + G f.2.2 f.1).sum := by
  have hD : ∀ p ∈ F.flatMap dl, T.edge p.1 p.2 := by
    intro p hp
    obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp hp
    have t := tri f hf
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact t.xu
    · exact t.uy
    · exact t.yx
  have e1 : (F.map fun f => G f.1 f.2.1 + G f.2.1 f.2.2 + G f.2.2 f.1).sum = ((F.flatMap dl).map fun p => G p.1 p.2).sum := by
    clear nd tri hD
    induction F with
    | nil => rfl
    | cons f L ih => simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ih, dl, List.map_nil, List.sum_nil]; ring
  rw [e1, ← List.sum_toFinset _ nd]
  unfold ds
  simp only [Atlas.nbr, sum_filter]
  rw [← sum_product', univ_product_univ]
  symm
  refine (sum_congr rfl fun p hp => ?_).trans (sum_subset (subset_univ _) fun p _ hp => ?_)
  · have hp := List.mem_toFinset.mp hp
    rw [if_pos (hD p hp), if_pos hp]
  · have hp := fun h => hp (List.mem_toFinset.mpr h)
    split_ifs <;> rfl

theorem known_rot {F : List (Triple N)} (tri : ∀ f ∈ F, T.Tri f.1 f.2.1 f.2.2) {x u y : Fin N} (t : T.Tri x u y) (h : (x, u) ∈ F.flatMap dl) : (u, y) ∈ F.flatMap dl := by
  obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp h
  have s := tri f hf
  refine List.mem_flatMap.mpr ⟨f, hf, ?_⟩
  simp only [dl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h ⊢
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, t.a.next.symm.trans s.a.next⟩)
  · exact .inr (.inr ⟨rfl, t.a.next.symm.trans s.b.next⟩)
  · exact .inl ⟨rfl, t.a.next.symm.trans s.c.next⟩

/-- **The basic inequality for a part of the triangulation.** -/
theorem part {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} (r : T.Regular) (M : Metric T c0 Y R g) (s : Sep c0 Y) (h0 : 0 ≤ c0) (h1 : c0 < 1)
    {F : List (Triple N)} (tri : ∀ f ∈ F, T.Tri f.1 f.2.1 f.2.2) (nd : (F.flatMap dl).Nodup) (w lam : Fin N → ℤ) (e : Fin N → Fin N → ℤ × ℤ × ℤ × ℤ)
    (sy : ∀ x u, T.edge x u → e u x = op (e x u)) (po : ∀ x u, T.edge x u → NN (e x u)) {m : Triple N → ℤ} {H : ℤ}
    (known : ∀ f ∈ F, TileBound c0 (sd w e f.1 f.2.1) (sd w e f.2.1 f.2.2) (sd w e f.2.2 f.1) (m f))
    (out : ∀ x u y, T.Tri x u y → (x, u) ∉ F.flatMap dl → TileBound c0 (sd w e x u) (sd w e u y) (sd w e y x) (H + lam x + lam u + lam y)) :
    2 ^ 16 * (2 * Real.pi * ∑ x, (w x : ℝ)) ≤ (F.map fun f => (m f : ℝ)).sum + H * ((∑ x, ((T.nbr x).card : ℝ)) / 3 - F.length)
      + (∑ x, ((T.nbr x).card : ℝ) * lam x - (F.map fun f => (lam f.1 + lam f.2.1 + lam f.2.2 : ℝ)).sum) := by
  set D := F.flatMap dl with hD
  let xx := fun x u => xs c0 (R x u) (g x u)
  let G := fun x u => 2 ^ 16 * side c0 (sd w e x u).1 (sd w e x u).2.1 (sd w e x u).2.2.1 (sd w e x u).2.2.2 (R x u) (g x u)
  have ex : ∀ x u, T.edge x u → xx x u = (c0 - ⟪Y x, Y u⟫) / (1 - c0) := fun x u a => by simp only [xx, xs]; rw [M.prd_eq a]
  have x0 : ∀ x u, T.edge x u → 0 ≤ xx x u := fun x u a => by
    rw [ex x u a]; exact div_nonneg (sub_nonneg.mpr (s.2 _ _ (r.ne a))) (by linarith)
  have x3 : ∀ x u, T.edge x u → xx x u ≤ 3 := fun x u a => by rw [ex x u a]; exact CertK.edge_lt h0 h1 M a
  have xr : ∀ x u, T.edge x u → xx u x = xx x u := fun x u a => by rw [ex x u a, ex u x (r.rev a), real_inner_comm]
  have a := M.basic r (fun x => (w x : ℝ)) (fun x u => ((e x u).1 + (e x u).2.1 * xx x u + (e x u).2.2.1 * xx x u ^ 2) / 2) (fun x u => (e x u).2.2.2 * xx x u)
    (fun x u a => div_nonneg ((po x u a).pos (x0 x u a) (x3 x u a)) (by norm_num)) (fun x u a => by simp only [sy x u a, op, xr x u a])
    (fun x u a => by simp only [sy x u a, op, xr x u a]; push_cast; ring)
  have b : 2 ^ 16 * (2 * Real.pi * ∑ x, (w x : ℝ)) ≤ ds T G := by
    refine (mul_le_mul_of_nonneg_left a (by norm_num)).trans (le_of_eq ?_)
    show _ = ∑ x, ∑ u ∈ T.nbr x, G x u
    rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun u _ => ?_
    simp only [G, side, sd, xx]; push_cast; ring
  have sp : ds T G = ds T (fun x u => if (x, u) ∈ D then G x u else 0) + ds T fun x u => if (x, u) ∈ D then 0 else G x u := by
    rw [← ds_add]; exact Star.ds_congr fun x u _ => by split_ifs <;> ring
  -- one face
  have one {x u y : Fin N} (t : T.Tri x u y) {B : ℤ} (h : TileBound c0 (sd w e x u) (sd w e u y) (sd w e y x) B) : G x u + G u y + G y x ≤ B := by
    have := h _ _ _ _ (M.tile r s t)
    have e1 : R u y = R x u := M.R_tri t
    have e2 : R y x = R x u := (M.R_tri t.rot).trans e1
    simp only [G, e1, e2]
    rw [le_div_iff₀ (by norm_num)] at this; linarith
  have k : ds T (fun x u => if (x, u) ∈ D then G x u else 0) ≤ (F.map fun f => (m f : ℝ)).sum := by
    rw [sum_known tri nd]
    exact List.sum_le_sum fun f hf => one (tri f hf) (known f hf)
  have o : ds T (fun x u => if (x, u) ∈ D then 0 else G x u) ≤ ds T fun x u => if (x, u) ∈ D then 0 else (H / 3 + lam x : ℝ) := by
    refine r.sum_tiles _ _ fun x u y t => ?_
    by_cases i : (x, u) ∈ D
    · have i1 := known_rot tri t i
      have i2 := known_rot tri t.rot i1
      simp only [← hD] at i1 i2
      rw [if_pos i, if_pos i1, if_pos i2, if_pos i, if_pos i1, if_pos i2]
    · have i1 : (u, y) ∉ D := fun h => i (known_rot tri t.rot.rot (known_rot tri t.rot h))
      have i2 : (y, x) ∉ D := fun h => i (known_rot tri t.rot.rot h)
      simp only [if_neg i, if_neg i1, if_neg i2]
      have := one t (out x u y t i)
      push_cast at this; linarith
  have c : ds T (fun x u => if (x, u) ∈ D then 0 else (H / 3 + lam x : ℝ)) = ds T (fun x _ => (H / 3 + lam x : ℝ))
      - ds T fun x u => if (x, u) ∈ D then (H / 3 + lam x : ℝ) else 0 := by
    rw [← ds_sub]; exact Star.ds_congr fun x u _ => by split_ifs <;> ring
  have c1 : ds T (fun x _ => (H / 3 + lam x : ℝ)) = H * ((∑ x, ((T.nbr x).card : ℝ)) / 3) + ∑ x, ((T.nbr x).card : ℝ) * lam x := by
    unfold ds
    simp only [sum_const, nsmul_eq_mul, mul_add, sum_add_distrib]
    rw [← sum_mul]; ring
  have c2 : ds T (fun x u => if (x, u) ∈ D then (H / 3 + lam x : ℝ) else 0) = H * F.length + (F.map fun f => (lam f.1 + lam f.2.1 + lam f.2.2 : ℝ)).sum := by
    rw [sum_known tri nd fun x _ => (H / 3 + lam x : ℝ)]
    clear * -
    induction F with
    | nil => simp
    | cons f L ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring
  rw [c, c1, c2] at o
  linarith

/-! ### Bounds at the nodes -/
/-- the value of a weight at a node, the sign decides the table -/
def av (r i : ℕ) (w : ℤ) : ℤ := if 0 ≤ w then w * nd r i 5 else w * nd r i 6
theorem av_neg {r i : ℕ} {w : ℤ} (h : w ≤ 0) : av r i w = w * nd r i 6 := by
  unfold av; split_ifs with k
  · rw [le_antisymm h k, zero_mul, zero_mul]
  · rfl

section nodes
variable {c0 : ℝ} {m : ℕ} {l : List ℕ}
/-- the grid theorem for functions of the nodes -/
theorem nodes (C : Grid.Cov c0 m l) (hm : 0 < m) {S0 S1 S2 : ℝ → ℝ → ℝ} {V0 V1 V2 : ℕ → ℕ → ℤ} {M : ℤ}
    (s0 : ∀ k lam b R g, Grid.InCell c0 l m k lam b R g → ∀ i < m, ∀ be : ℝ, 0 ≤ be → be ≤ 1 → b = i + be → 2 ^ 16 * S0 R g ≤ Grid.bil (fun k i => (V0 k i : ℤ)) k lam i be)
    (s1 : ∀ k lam b R g, Grid.InCell c0 l m k lam b R g → ∀ i < m, ∀ be : ℝ, 0 ≤ be → be ≤ 1 → b = i + be → 2 ^ 16 * S1 R g ≤ Grid.bil (fun k i => (V1 k i : ℤ)) k lam i be)
    (s2 : ∀ k lam b R g, Grid.InCell c0 l m k lam b R g → ∀ i < m, ∀ be : ℝ, 0 ≤ be → be ≤ 1 → b = i + be → 2 ^ 16 * S2 R g ≤ Grid.bil (fun k i => (V2 k i : ℤ)) k lam i be)
    (H : ∀ k < l.length, ∀ i0 i1 i2, i0 + i1 + i2 = m → V0 k i0 + V1 k i1 + V2 k i2 ≤ M) {R g0 g1 g2 : ℝ} (t : Tile c0 c0 R g0 g1 g2) :
    S0 R g0 + S1 R g1 + S2 R g2 ≤ M / 2 ^ 16 := by
  obtain ⟨k, hk, lam, l0, l1, b0, b1, b2, h0, h1, h2, sum, c1, c2, c3⟩ := C _ _ _ _ t
  obtain ⟨i0, p0, e0, r0, s0', t0⟩ := Grid.place hm h0 (by linarith)
  obtain ⟨i1, p1, e1, r1, s1', t1⟩ := Grid.place hm h1 (by linarith)
  obtain ⟨i2, p2, e2, r2, s2', t2⟩ := Grid.place hm h2 (by linarith)
  have a0 := s0 _ _ _ _ _ c1 _ p0 _ r0 s0' t0
  have a1 := s1 _ _ _ _ _ c2 _ p1 _ r1 s1' t1
  have a2 := s2 _ _ _ _ _ c3 _ p2 _ r2 s2' t2
  have lev : ∀ k1, (k1 = k ∨ k1 = k + 1) → _ := fun k1 hk1 =>
    Grid.level_le (m := m) (M := (M : ℝ)) (fun i => ((V0 k1 i : ℤ) : ℝ)) (fun i => ((V1 k1 i : ℤ) : ℝ)) (fun i => ((V2 k1 i : ℤ) : ℝ)) r0 s0' r1 s1' r2 s2'
      (by rw [← t0, ← t1, ← t2]; exact sum) (fun j0 j1 j2 _ _ _ d => by exact_mod_cast H k1 (by omega) j0 j1 j2 d)
  have u := mul_le_mul_of_nonneg_left (lev k (.inl rfl)) (sub_nonneg.mpr l1)
  have v := mul_le_mul_of_nonneg_left (lev (k + 1) (.inr rfl)) l0
  unfold Grid.bil at a0 a1 a2
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- a known face -/
theorem bound4 (C : Grid.Cov c0 m l) (hm : 0 < m) {f0 f1 f2 : ℤ × ℤ × ℤ × ℤ} {M : ℤ}
    (H : ∀ k < l.length, ∀ i0 i1 i2, i0 + i1 + i2 = m → ndv4 (l.getD k 0) i0 f0 + ndv4 (l.getD k 0) i1 f1 + ndv4 (l.getD k 0) i2 f2 ≤ M) : TileBound c0 f0 f1 f2 M := fun _ _ _ _ t =>
  nodes C hm (S0 := fun R g => side c0 f0.1 f0.2.1 f0.2.2.1 f0.2.2.2 R g) (S1 := fun R g => side c0 f1.1 f1.2.1 f1.2.2.1 f1.2.2.2 R g)
    (S2 := fun R g => side c0 f2.1 f2.2.1 f2.2.2.1 f2.2.2.2 R g) (V0 := fun k i => ndv4 (l.getD k 0) i f0) (V1 := fun k i => ndv4 (l.getD k 0) i f1)
    (V2 := fun k i => ndv4 (l.getD k 0) i f2) (fun _ _ _ _ _ h _ hi _ a b c => Grid.side_le4 h hi a b c) (fun _ _ _ _ _ h _ hi _ a b c => Grid.side_le4 h hi a b c)
    (fun _ _ _ _ _ h _ hi _ a b c => Grid.side_le4 h hi a b c) H t

/-- a side with two weights and a function, three signs -/
theorem side_split {k : ℕ} {lam b R g : ℝ} (h : Grid.InCell c0 l m k lam b R g) {f : ℤ × ℤ × ℤ × ℤ} (u v : ℤ) {i : ℕ} (hi : i < m) {be : ℝ} (h0 : 0 ≤ be) (h1 : be ≤ 1)
    (e : b = i + be) : 2 ^ 16 * side c0 (u + v + f.1 : ℤ) f.2.1 f.2.2.1 f.2.2.2 R g
      ≤ Grid.bil (fun k i => ((av (l.getD k 0) i u + av (l.getD k 0) i v + ndv4 (l.getD k 0) i f : ℤ) : ℝ)) k lam i be := by
  have a := Grid.side_le4 h (f := f) hi h0 h1 e
  have w (u : ℤ) : 2 ^ 16 * ((u : ℝ) * om R g) ≤ Grid.bil (fun k i => ((av (l.getD k 0) i u : ℤ) : ℝ)) k lam i be := by
    have := Grid.side_le4 h (f := (u, 0, 0, 0)) hi h0 h1 e
    simpa [side, ndv4, av] using this
  have e1 : (fun k i => ((av (l.getD k 0) i u + av (l.getD k 0) i v + ndv4 (l.getD k 0) i f : ℤ) : ℝ))
      = fun k i => ((av (l.getD k 0) i u : ℤ) : ℝ) + ((av (l.getD k 0) i v : ℤ) : ℝ) + ((ndv4 (l.getD k 0) i f : ℤ) : ℝ) := by funext k i; push_cast; ring
  have e2 (a b c : ℕ → ℕ → ℝ) : Grid.bil (fun k i => a k i + b k i + c k i) k lam i be = Grid.bil a k lam i be + Grid.bil b k lam i be + Grid.bil c k lam i be := by
    unfold Grid.bil; ring
  rw [e1, e2]
  have e3 : side c0 (u + v + f.1 : ℤ) f.2.1 f.2.2.1 f.2.2.2 R g = u * om R g + v * om R g + side c0 f.1 f.2.1 f.2.2.1 f.2.2.2 R g := by unfold side; push_cast; ring
  rw [e3]; linarith [w u, w v]

/-- the slot `(w, lam)` is allowed for the bound `g` of the corners: `k` level, `i j` the places of the two sides at the corner -/
def Slot (l : List ℕ) (m : ℕ) (g : ℕ → ℕ → ℕ → ℤ) (w lam : ℤ) : Prop :=
  ∀ k < l.length, ∀ i j, i + j ≤ m → av (l.getD k 0) i w + av (l.getD k 0) j w - lam ≤ g k i j

/-- the common function of the edges -/
def com (C : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ := (C.1, C.2.1, C.2.2, 0)

/-- an unknown face -/
theorem bound_out (C : Grid.Cov c0 m l) (hm : 0 < m) {f : ℤ × ℤ × ℤ × ℤ} {g : ℕ → ℕ → ℕ → ℤ} {H : ℤ}
    (h : ∀ k < l.length, ∀ i0 i1 i2, i0 + i1 + i2 = m → ndv4 (l.getD k 0) i0 f + ndv4 (l.getD k 0) i1 f + ndv4 (l.getD k 0) i2 f + g k i2 i0 + g k i0 i1 + g k i1 i2 ≤ H)
    {w0 w1 w2 l0 l1 l2 : ℤ} (s0 : Slot l m g w0 l0) (s1 : Slot l m g w1 l1) (s2 : Slot l m g w2 l2) :
    TileBound c0 (w0 + w1 + f.1, f.2.1, f.2.2.1, f.2.2.2) (w1 + w2 + f.1, f.2.1, f.2.2.1, f.2.2.2) (w2 + w0 + f.1, f.2.1, f.2.2.1, f.2.2.2) (H + l0 + l1 + l2) := fun _ _ _ _ t => by
  refine nodes C hm (S0 := fun R g => side c0 (w0 + w1 + f.1 : ℤ) f.2.1 f.2.2.1 f.2.2.2 R g) (S1 := fun R g => side c0 (w1 + w2 + f.1 : ℤ) f.2.1 f.2.2.1 f.2.2.2 R g)
    (S2 := fun R g => side c0 (w2 + w0 + f.1 : ℤ) f.2.1 f.2.2.1 f.2.2.2 R g) (V0 := fun k i => av (l.getD k 0) i w0 + av (l.getD k 0) i w1 + ndv4 (l.getD k 0) i f)
    (V1 := fun k i => av (l.getD k 0) i w1 + av (l.getD k 0) i w2 + ndv4 (l.getD k 0) i f) (V2 := fun k i => av (l.getD k 0) i w2 + av (l.getD k 0) i w0 + ndv4 (l.getD k 0) i f)
    (fun _ _ _ _ _ h _ hi _ a b c => side_split h _ _ hi a b c) (fun _ _ _ _ _ h _ hi _ a b c => side_split h _ _ hi a b c)
    (fun _ _ _ _ _ h _ hi _ a b c => side_split h _ _ hi a b c) (fun k hk i0 i1 i2 hi => ?_) t
  have a := h k hk i0 i1 i2 hi
  have b0 := s0 k hk i2 i0 (by omega)
  have b1 := s1 k hk i0 i1 (by omega)
  have b2 := s2 k hk i1 i2 (by omega)
  linarith
end nodes

/-! ### Parts of the triangulation with labels -/
/-- the degree of `v` is not known -/
def Free (n : ℕ) (φ : ℕ → Fin N) (h : ℕ → ℕ) (v : Fin N) : Prop := ∀ i, 1 ≤ i → i ≤ n → h i ≠ 0 → φ i ≠ v
/-- **What the search knows**: `φ` numbers the known vertices `1 … n`; `F`: known faces, the least label first; `h i ≠ 0` is the degree of the vertex `i`, `h i = 0` if it is not known;
`q j`: the number of the vertices of degree `j` without the vertices with `h i ≠ 0`. -/
structure Part (T : Atlas N) (n : ℕ) (φ : ℕ → Fin N) (F : List (ℕ × ℕ × ℕ)) (h q : ℕ → ℕ) : Prop where
  inj : ∀ x y, 1 ≤ x → x ≤ n → 1 ≤ y → y ≤ n → φ x = φ y → x = y
  nd : F.Nodup
  lt : ∀ f ∈ F, f.1 < f.2.1 ∧ f.1 < f.2.2
  lab : ∀ f ∈ F, 1 ≤ f.1 ∧ f.2.1 ≤ n ∧ f.2.2 ≤ n
  tri : ∀ f ∈ F, T.Tri (φ f.1) (φ f.2.1) (φ f.2.2)
  deg : ∀ i, 1 ≤ i → i ≤ n → h i ≠ 0 → (T.nbr (φ i)).card = h i
  reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7
  quo : ∀ j, 4 ≤ j → j ≤ 7 → q j = (univ.filter fun v => (T.nbr v).card = j ∧ Free n φ h v).card

namespace Part
variable {n : ℕ} {φ : ℕ → Fin N} {F : List (ℕ × ℕ × ℕ)} {h q : ℕ → ℕ}
def mp (φ : ℕ → Fin N) (f : ℕ × ℕ × ℕ) : Triple N := (φ f.1, φ f.2.1, φ f.2.2)

/-- the labels of a dart -/
theorem ids (P : Part T n φ F h q) {p : ℕ × ℕ} (hp : p ∈ F.flatMap dl) : (1 ≤ p.1 ∧ p.1 ≤ n) ∧ 1 ≤ p.2 ∧ p.2 ≤ n := by
  obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp hp
  have a := P.lt f hf
  have b := P.lab f hf
  simp only [dl, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> dsimp only <;> omega

theorem dl_mp (φ : ℕ → Fin N) (F : List (ℕ × ℕ × ℕ)) : (F.map (mp φ)).flatMap dl = (F.flatMap dl).map (Prod.map φ φ) := by
  induction F with
  | nil => rfl
  | cons f L ih => simp only [List.map_cons, List.flatMap_cons, List.map_append, ih]; rfl

theorem inj2 (P : Part T n φ F h q) {p p' : ℕ × ℕ} (hp : p ∈ F.flatMap dl) (hp' : p' ∈ F.flatMap dl) (e : Prod.map φ φ p = Prod.map φ φ p') : p = p' := by
  have a := P.ids hp
  have b := P.ids hp'
  have e := Prod.mk.inj e
  exact Prod.ext (P.inj _ _ a.1.1 a.1.2 b.1.1 b.1.2 e.1) (P.inj _ _ a.2.1 a.2.2 b.2.1 b.2.2 e.2)

theorem nodup1 (P : Part T n φ F h q) (r : T.Regular) : (F.flatMap dl).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun f hf => ?_, P.nd.imp_of_mem fun {f f'} hf hf' ne => ?_⟩
  · have a := P.lt f hf
    have b : f.2.1 ≠ f.2.2 := fun e => r.ne (P.tri f hf).uy (by rw [e])
    simp only [dl, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or, not_and, List.nodup_nil, not_false_eq_true, and_true]
    omega
  · intro p hp hp'
    refine ne ?_
    have a := P.lt f hf; have a' := P.lt f' hf'
    have b := P.lab f hf; have b' := P.lab f' hf'
    have t := P.tri f hf; have t' := P.tri f' hf'
    have th : ∀ {x u y x' u' y' : ℕ}, T.Tri (φ x) (φ u) (φ y) → T.Tri (φ x') (φ u') (φ y') → x = x' → u = u' → 1 ≤ y → y ≤ n → 1 ≤ y' → y' ≤ n → y = y' := by
      rintro x u y _ _ y' t t' rfl rfl h1 h2 h3 h4
      exact P.inj _ _ h1 h2 h3 h4 (t.a.next.symm.trans t'.a.next)
    obtain ⟨x, y, z⟩ := f
    obtain ⟨x', y', z'⟩ := f'
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false] at hp hp' a a' b b' t t' ⊢
    rcases hp with rfl | rfl | rfl <;> rcases hp' with e | e | e <;> obtain ⟨e1, e2⟩ := Prod.mk.inj e
    · have := th t t' e1 e2 (by omega) (by omega) (by omega) (by omega); rw [e1, e2, this]
    · have := th t t'.rot e1 e2 (by omega) (by omega) (by omega) (by omega); omega
    · have := th t t'.rot.rot e1 e2 (by omega) (by omega) (by omega) (by omega); omega
    · have := th t.rot t' e1 e2 (by omega) (by omega) (by omega) (by omega); omega
    · have := th t.rot t'.rot e1 e2 (by omega) (by omega) (by omega) (by omega); rw [e1, e2, this]
    · have := th t.rot t'.rot.rot e1 e2 (by omega) (by omega) (by omega) (by omega); omega
    · have := th t.rot.rot t' e1 e2 (by omega) (by omega) (by omega) (by omega); omega
    · have := th t.rot.rot t'.rot e1 e2 (by omega) (by omega) (by omega) (by omega); omega
    · have := th t.rot.rot t'.rot.rot e1 e2 (by omega) (by omega) (by omega) (by omega); rw [e1, e2, this]

theorem nodup (P : Part T n φ F h q) (r : T.Regular) : ((F.map (mp φ)).flatMap dl).Nodup := by
  rw [dl_mp]; exact (P.nodup1 r).map_on fun _ a _ b e => P.inj2 a b e

theorem mem_dl (P : Part T n φ F h q) {a b : ℕ} (a1 : 1 ≤ a) (an : a ≤ n) (b1 : 1 ≤ b) (bn : b ≤ n) :
    (φ a, φ b) ∈ (F.map (mp φ)).flatMap dl ↔ (a, b) ∈ F.flatMap dl := by
  rw [dl_mp, List.mem_map]
  constructor
  · rintro ⟨p, hp, e⟩
    have i := P.ids hp
    have e := Prod.mk.inj e
    have : p = (a, b) := Prod.ext (P.inj _ _ i.1.1 i.1.2 a1 an e.1) (P.inj _ _ i.2.1 i.2.2 b1 bn e.2)
    rwa [← this]
  · exact fun k => ⟨_, k, rfl⟩

theorem tri' (P : Part T n φ F h q) : ∀ f ∈ F.map (mp φ), T.Tri f.1 f.2.1 f.2.2 := by
  intro f hf
  obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
  exact P.tri f' hf'

/-- a sum over the corners of the known faces -/
theorem sum_fc (P : Part T n φ F h q) (a : ℕ → ℝ) : (F.map fun f => a f.1 + a f.2.1 + a f.2.2).sum = ∑ i ∈ Icc 1 n, (fc F i : ℝ) * a i := by
  have e : (F.map fun f => a f.1 + a f.2.1 + a f.2.2).sum = ((F.flatMap ve).map a).sum := by
    clear P
    induction F with
    | nil => rfl
    | cons f L ih => simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ih, ve, List.map_nil, List.sum_nil]; ring
  rw [e, sum_list_map_count]
  simp only [nsmul_eq_mul]
  refine sum_subset (fun i hi => ?_) fun i _ hi => ?_
  · obtain ⟨f, hf, k⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hi)
    have a := P.lt f hf
    have b := P.lab f hf
    simp only [ve, List.mem_cons, List.not_mem_nil, or_false] at k
    rw [mem_Icc]; omega
  · rw [List.count_eq_zero.mpr fun k => hi (List.mem_toFinset.mpr k)]; simp

/-- a vertex with all its faces: every face at it is known -/
theorem full (P : Part T n φ F h q) (r : T.Regular) {i : ℕ} (i1 : 1 ≤ i) (i2 : i ≤ n) (h0 : h i ≠ 0) (e : fc F i = h i) {u : Fin N} (k : T.edge (φ i) u) :
    (φ i, u) ∈ (F.map (mp φ)).flatMap dl := by
  have a := sum_known P.tri' (P.nodup r) fun x _ => if x = φ i then (1 : ℝ) else 0
  rw [List.map_map] at a
  have b : (F.map ((fun f : Triple N => (if f.1 = φ i then (1 : ℝ) else 0) + (if f.2.1 = φ i then 1 else 0) + if f.2.2 = φ i then 1 else 0) ∘ mp φ)).sum
      = (F.map fun f => (if f.1 = i then (1 : ℝ) else 0) + (if f.2.1 = i then 1 else 0) + if f.2.2 = i then 1 else 0).sum := by
    refine congrArg _ (List.map_congr_left fun f hf => ?_)
    have a := P.lt f hf
    have b := P.lab f hf
    have ph {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ n) : φ x = φ i ↔ x = i := ⟨P.inj _ _ h1 h2 i1 i2, congrArg φ⟩
    simp only [Function.comp, mp, ph b.1 (by omega), ph (by omega : 1 ≤ f.2.1) b.2.1, ph (by omega : 1 ≤ f.2.2) b.2.2]
  rw [b, P.sum_fc fun x => if x = i then (1 : ℝ) else 0] at a
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_Icc, i1, i2, and_self, if_true] at a
  by_contra no
  have c : ds T (fun x u => if (x, u) ∈ (F.map (mp φ)).flatMap dl then (if x = φ i then (1 : ℝ) else 0) else 0) < (T.nbr (φ i)).card := by
    have e1 : ds T (fun x u => if (x, u) ∈ (F.map (mp φ)).flatMap dl then (if x = φ i then (1 : ℝ) else 0) else 0)
        = ds T fun x u => if x = φ i then (if (x, u) ∈ (F.map (mp φ)).flatMap dl then 1 else 0) else 0 := Star.ds_congr fun x u _ => by split_ifs <;> rfl
    rw [e1, Star.ds_at (p := fun x u => if (x, u) ∈ (F.map (mp φ)).flatMap dl then (1 : ℝ) else 0)]
    unfold Star.st
    calc _ < ∑ u ∈ T.nbr (φ i), (1 : ℝ) := sum_lt_sum (fun u _ => by dsimp only; split_ifs <;> norm_num) ⟨u, mem_nbr.mpr k, by dsimp only; rw [if_neg no]; norm_num⟩
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]
  rw [a, P.deg i i1 i2 h0, e] at c
  exact lt_irrefl _ c

/-- the number of the known vertices -/
theorem le (P : Part T n φ F h q) : n ≤ N := by
  have := card_le_card_of_injOn (s := Icc 1 n) (t := (univ : Finset (Fin N))) φ (fun _ _ => mem_univ _) fun x hx y hy e =>
    P.inj x y (mem_Icc.mp hx).1 (mem_Icc.mp hx).2 (mem_Icc.mp hy).1 (mem_Icc.mp hy).2 e
  simpa using this

/-- the unseen vertices -/
def un (n : ℕ) (φ : ℕ → Fin N) : Finset (Fin N) := univ \ (Icc 1 n).image φ
theorem mem_un {v : Fin N} : v ∈ un n φ ↔ ∀ i, 1 ≤ i → i ≤ n → φ i ≠ v := by
  simp only [un, mem_sdiff, mem_univ, true_and, mem_image, mem_Icc, not_exists, not_and, and_imp]
/-- a sum over all vertices: the known and the unseen ones -/
theorem split (P : Part T n φ F h q) (a : Fin N → ℝ) : ∑ v, a v = ∑ i ∈ Icc 1 n, a (φ i) + ∑ v ∈ un n φ, a v := by
  rw [un, ← sum_image (f := a) (g := φ) (s := Icc 1 n) fun x hx y hy e => P.inj x y (mem_Icc.mp hx).1 (mem_Icc.mp hx).2 (mem_Icc.mp hy).1 (mem_Icc.mp hy).2 e, add_comm]
  exact (sum_sdiff (subset_univ _)).symm
theorem card_un (P : Part T n φ F h q) : ((un n φ).card : ℝ) = N - n := by
  have := P.split fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin, Nat.card_Icc, Nat.add_sub_cancel] at this
  linarith

/-- the quotas: a function of the degree, summed over the vertices without known degree -/
theorem quota (P : Part T n φ F h q) (a : ℕ → ℝ) :
    ∑ j ∈ Icc 4 7, (q j : ℝ) * a j = (∑ i ∈ Icc 1 n, if h i = 0 then a (T.nbr (φ i)).card else 0) + ∑ v ∈ un n φ, a (T.nbr v).card := by
  have b := P.split fun v => if Free n φ h v then a (T.nbr v).card else 0
  have c1 : ∀ i ∈ Icc 1 n, (if Free n φ h (φ i) then a (T.nbr (φ i)).card else 0) = if h i = 0 then a (T.nbr (φ i)).card else 0 := by
    intro i hi
    have hi := mem_Icc.mp hi
    refine if_congr ⟨fun k => ?_, fun k i' h1 h2 h3 e => h3 (P.inj _ _ h1 h2 hi.1 hi.2 e ▸ k)⟩ rfl rfl
    by_contra h0; exact k i hi.1 hi.2 h0 rfl
  have c2 : ∀ v ∈ un n φ, (if Free n φ h v then a (T.nbr v).card else 0) = a (T.nbr v).card := fun v hv =>
    if_pos fun i h1 h2 _ => mem_un.mp hv i h1 h2
  rw [sum_congr rfl c1, sum_congr rfl c2] at b
  rw [← b, ← sum_filter (p := Free n φ h), ← sum_fiberwise_of_maps_to (t := Icc 4 7) (g := fun v => (T.nbr v).card) fun v _ => mem_Icc.mpr (P.reg v)]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_Icc.mp hj
  rw [sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2], sum_const, nsmul_eq_mul, P.quo j hj.1 hj.2, filter_filter]
  simp only [and_comm]
theorem quota_pos (P : Part T n φ F h q) {v : Fin N} (k : Free n φ h v) : q (T.nbr v).card ≠ 0 := by
  rw [P.quo _ (P.reg v).1 (P.reg v).2]
  exact (card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, rfl, k⟩⟩).ne'

/-- the label of a vertex, 0 for the unseen ones -/
def lb (n : ℕ) (φ : ℕ → Fin N) (v : Fin N) : ℕ := if k : ∃ i, 1 ≤ i ∧ i ≤ n ∧ φ i = v then k.choose else 0
theorem lb_eq (P : Part T n φ F h q) {i : ℕ} (i1 : 1 ≤ i) (i2 : i ≤ n) : lb n φ (φ i) = i := by
  have k : ∃ j, 1 ≤ j ∧ j ≤ n ∧ φ j = φ i := ⟨i, i1, i2, rfl⟩
  unfold lb; rw [dif_pos k]
  exact P.inj _ _ k.choose_spec.1 k.choose_spec.2.1 i1 i2 k.choose_spec.2.2
theorem lb_ph {v : Fin N} (k : 1 ≤ lb n φ v) : φ (lb n φ v) = v ∧ lb n φ v ≤ n := by
  unfold lb at k ⊢
  split_ifs at k ⊢ with e
  · exact ⟨e.choose_spec.2.2, e.choose_spec.2.1⟩
  · omega
/-- a vertex is known or unseen -/
theorem cases (v : Fin N) : (∃ i, 1 ≤ i ∧ i ≤ n ∧ φ i = v) ∨ v ∈ un n φ := by
  by_cases k : ∃ i, 1 ≤ i ∧ i ≤ n ∧ φ i = v
  · exact .inl k
  · exact .inr (mem_un.mpr fun i a b c => k ⟨i, a, b, c⟩)
theorem not_un {i : ℕ} (i1 : 1 ≤ i) (i2 : i ≤ n) : φ i ∉ un n φ := fun k => mem_un.mp k i i1 i2 rfl
end Part

section final
variable {n : ℕ} {φ : ℕ → Fin N} {F : List (ℕ × ℕ × ℕ)} {h q lo : ℕ → ℕ} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {m : ℕ} {l : List ℕ}
  {w lam : ℕ → ℤ} {wu lu eta pu : ℕ → ℤ} {C : ℤ × ℤ × ℤ} {e : ℕ → ℕ → ℤ × ℤ × ℤ × ℤ} {mx : ℕ × ℕ × ℕ → ℤ} {co : ℕ → ℕ → ℕ → ℤ} {H : ℤ} {b : ℕ → ℤ} {U pn : ℤ}

/-- **The step ANGLE.** No triangulation with the known part `Part T n φ F h q` belongs to a configuration.
`w lam`: weight and price of the known vertices, `wu lu`: of the unseen vertices, by the degree; `eta`: prices of the quotas; `e`: multiplier and transfer of an edge between two known
faces, `C` on all other edges; `mx`: bounds of the known faces; `co`: bound of a corner, `H`: bound of an unknown face; `b`, `U`: bounds of the terms of a known and of an unseen vertex;
`pu`, `pn`: lower bounds of `2 π` times the weights. -/
theorem angle (P : Part T n φ F h q) (r : T.Regular) (M : Metric T c0 Y R g) (s : Sep c0 Y) (h0 : 0 ≤ c0) (h1 : c0 < 1) (cov : Grid.Cov c0 m l) (m0 : 0 < m)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * N) (low : ∀ i, 1 ≤ i → i ≤ n → h i = 0 → lo i ≤ (T.nbr (φ i)).card)
    (cn : NN (com C)) (en : ∀ x y, (x, y) ∈ F.flatMap dl → (y, x) ∈ F.flatMap dl → NN (e x y) ∧ e y x = op (e x y))
    (eb : ∀ x y, (x, y) ∈ F.flatMap dl → (y, x) ∉ F.flatMap dl → e x y = com C)
    (known : ∀ f ∈ F, ∀ k < l.length, ∀ i0 i1 i2, i0 + i1 + i2 = m →
      ndv4 (l.getD k 0) i0 (sd w e f.1 f.2.1) + ndv4 (l.getD k 0) i1 (sd w e f.2.1 f.2.2) + ndv4 (l.getD k 0) i2 (sd w e f.2.2 f.1) ≤ mx f)
    (slot : ∀ i, 1 ≤ i → i ≤ n → ¬ (h i ≠ 0 ∧ fc F i = h i) → Slot l m co (w i) (lam i))
    (slotu : n < N → ∀ j, 4 ≤ j → j ≤ 7 → q j ≠ 0 → Slot l m co (wu j) (lu j))
    (out : ∀ k < l.length, ∀ i0 i1 i2, i0 + i1 + i2 = m →
      ndv4 (l.getD k 0) i0 (com C) + ndv4 (l.getD k 0) i1 (com C) + ndv4 (l.getD k 0) i2 (com C) + co k i2 i0 + co k i0 i1 + co k i1 i2 ≤ H)
    (b1 : ∀ i, 1 ≤ i → i ≤ n → h i ≠ 0 → ((h i : ℤ) - fc F i) * lam i ≤ b i)
    (b2 : ∀ i, 1 ≤ i → i ≤ n → h i = 0 → ∀ j, 4 ≤ j → j ≤ 7 → q j ≠ 0 → lo i ≤ j → ((j : ℤ) - fc F i) * lam i - eta j ≤ b i)
    (b3 : n < N → ∀ j, 4 ≤ j → j ≤ 7 → q j ≠ 0 → (pu j : ℝ) ≤ 2 * Real.pi * 65536 * wu j ∧ j * lu j - eta j - pu j ≤ U)
    (pn1 : (pn : ℝ) ≤ 2 * Real.pi * 65536 * ∑ i ∈ Icc 1 n, (w i : ℝ))
    (fin : (F.map mx).sum + H * (2 * N - 4 - F.length) + ∑ j ∈ Icc 4 7, (q j : ℤ) * eta j + ∑ i ∈ Icc 1 n, b i + (N - n) * U < pn) : False := by
  set D := F.flatMap dl with hD
  let L := Part.lb n φ
  let wv : Fin N → ℤ := fun v => if v ∈ Part.un n φ then wu (T.nbr v).card else w (L v)
  let lv : Fin N → ℤ := fun v => if v ∈ Part.un n φ then lu (T.nbr v).card else lam (L v)
  let ev : Fin N → Fin N → ℤ × ℤ × ℤ × ℤ := fun x u => if (L x, L u) ∈ D ∧ (L u, L x) ∈ D then e (L x) (L u) else com C
  have wk : ∀ i, 1 ≤ i → i ≤ n → wv (φ i) = w i := fun i i1 i2 => by simp only [wv, if_neg (Part.not_un i1 i2), L, P.lb_eq i1 i2]
  have lk : ∀ i, 1 ≤ i → i ≤ n → lv (φ i) = lam i := fun i i1 i2 => by simp only [lv, if_neg (Part.not_un i1 i2), L, P.lb_eq i1 i2]
  have wn : ∀ v ∈ Part.un n φ, wv v = wu (T.nbr v).card := fun v hv => if_pos hv
  have ln : ∀ v ∈ Part.un n φ, lv v = lu (T.nbr v).card := fun v hv => if_pos hv
  have unN : ∀ v ∈ Part.un n φ, n < N ∧ q (T.nbr v).card ≠ 0 := fun v hv => by
    refine ⟨?_, P.quota_pos fun i i1 i2 _ => Part.mem_un.mp hv i i1 i2⟩
    have c := P.card_un
    have : (0 : ℝ) < ((Part.un n φ).card : ℝ) := by exact_mod_cast card_pos.mpr ⟨v, hv⟩
    rw [c] at this
    exact_mod_cast sub_pos.mp this
  -- the edges
  have opop : ∀ a, op (op a) = a := fun a => by simp [op]
  have opc : op (com C) = com C := by simp [op, com]
  have back : ∀ x u, (L x, L u) ∈ D → (x, u) ∈ (F.map (Part.mp φ)).flatMap dl := fun x u k => by
    have i := P.ids k
    have a := Part.lb_ph i.1.1
    have a' := Part.lb_ph i.2.1
    have := (P.mem_dl i.1.1 i.1.2 i.2.1 i.2.2).mpr k
    simp only [L] at this
    rwa [a.1, a'.1] at this
  have ek : ∀ x y, (x, y) ∈ D → ev (φ x) (φ y) = e x y := fun x y k => by
    have i := P.ids k
    simp only [ev, L, P.lb_eq i.1.1 i.1.2, P.lb_eq i.2.1 i.2.2]
    split_ifs with c
    · rfl
    · exact (eb x y k fun k' => c ⟨k, k'⟩).symm
  have sdk : ∀ x y, (x, y) ∈ D → sd wv ev (φ x) (φ y) = sd w e x y := fun x y k => by
    have i := P.ids k
    simp only [sd, wk _ i.1.1 i.1.2, wk _ i.2.1 i.2.2, ek x y k]
  have a := part r M s h0 h1 P.tri' (P.nodup r) wv lv ev
    (fun x u _ => by
      simp only [ev]
      split_ifs with c d d
      · exact (en _ _ d.1 d.2).2
      · exact absurd ⟨c.2, c.1⟩ d
      · exact absurd ⟨d.2, d.1⟩ c
      · exact opc.symm)
    (fun x u _ => by simp only [ev]; split_ifs with c; exacts [(en _ _ c.1 c.2).1, cn])
    (m := fun t => mx (L t.1, L t.2.1, L t.2.2)) (H := H)
    (fun f' hf' => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
      have d {p : ℕ × ℕ} (hp : p ∈ dl f) : p ∈ D := List.mem_flatMap.mpr ⟨f, hf, hp⟩
      have d1 : (f.1, f.2.1) ∈ D := d (by simp [dl])
      have d2 : (f.2.1, f.2.2) ∈ D := d (by simp [dl])
      have d3 : (f.2.2, f.1) ∈ D := d (by simp [dl])
      simp only [Part.mp, sdk _ _ d1, sdk _ _ d2, sdk _ _ d3, L, P.lb_eq (P.ids d1).1.1 (P.ids d1).1.2, P.lb_eq (P.ids d2).1.1 (P.ids d2).1.2, P.lb_eq (P.ids d3).1.1 (P.ids d3).1.2]
      exact bound4 cov m0 (known f hf))
    (fun x u y t no => by
      have n1 : (u, y) ∉ (F.map (Part.mp φ)).flatMap dl := fun h => no (known_rot P.tri' t.rot.rot (known_rot P.tri' t.rot h))
      have n2 : (y, x) ∉ (F.map (Part.mp φ)).flatMap dl := fun h => no (known_rot P.tri' t.rot.rot h)
      have ec : ∀ x u, (x, u) ∉ (F.map (Part.mp φ)).flatMap dl → ev x u = com C := fun x u no => if_neg fun k => no (back x u k.1)
      have sl : ∀ x u, T.edge x u → (x, u) ∉ (F.map (Part.mp φ)).flatMap dl → Slot l m co (wv x) (lv x) := fun x u k no => by
        rcases Part.cases (n := n) (φ := φ) x with ⟨i, i1, i2, rfl⟩ | hx
        · rw [wk i i1 i2, lk i i1 i2]
          exact slot i i1 i2 fun c => no (P.full r i1 i2 c.1 c.2 k)
        · rw [wn x hx, ln x hx]
          exact slotu (unN x hx).1 _ (P.reg x).1 (P.reg x).2 (unN x hx).2
      have := bound_out cov m0 (f := com C) (H := H) out (sl _ _ t.xu no) (sl _ _ t.uy n1) (sl _ _ t.yx n2)
      simpa only [sd, ec _ _ no, ec _ _ n1, ec _ _ n2] using this)
  -- the sums
  have dg : (∑ v, ((T.nbr v).card : ℝ)) = 6 * N - 12 := by
    have : ((∑ v, (T.nbr v).card : ℕ) : ℝ) + 12 = 6 * N := by exact_mod_cast deg
    push_cast at this; linarith
  have s1 : ((F.map (Part.mp φ)).map fun f : Triple N => ((mx (L f.1, L f.2.1, L f.2.2) : ℤ) : ℝ)).sum = (((F.map mx).sum : ℤ) : ℝ) := by
    rw [List.map_map, Int.cast_list_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun f hf => ?_)
    have x := P.lt f hf
    have y := P.lab f hf
    simp only [Function.comp, Part.mp, L, P.lb_eq y.1 (by omega : f.1 ≤ n), P.lb_eq (by omega : 1 ≤ f.2.1) y.2.1, P.lb_eq (by omega : 1 ≤ f.2.2) y.2.2]
  have s2 : ((F.map (Part.mp φ)).map fun f : Triple N => (lv f.1 + lv f.2.1 + lv f.2.2 : ℝ)).sum = ∑ i ∈ Icc 1 n, (fc F i : ℝ) * lam i := by
    rw [← P.sum_fc fun i => (lam i : ℝ), List.map_map]
    refine congrArg _ (List.map_congr_left fun f hf => ?_)
    have x := P.lt f hf
    have y := P.lab f hf
    simp only [Function.comp, Part.mp, lk _ y.1 (by omega : f.1 ≤ n), lk _ (by omega : 1 ≤ f.2.1) y.2.1, lk _ (by omega : 1 ≤ f.2.2) y.2.2]
  rw [s1, s2, dg, List.length_map, P.split, P.split] at a
  have t1 : ∑ i ∈ Icc 1 n, ((wv (φ i) : ℤ) : ℝ) = ∑ i ∈ Icc 1 n, (w i : ℝ) := sum_congr rfl fun i hi => by rw [wk i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2]
  have t2 : ∑ v ∈ Part.un n φ, ((wv v : ℤ) : ℝ) = ∑ v ∈ Part.un n φ, (wu (T.nbr v).card : ℝ) := sum_congr rfl fun v hv => by rw [wn v hv]
  have t3 : ∑ i ∈ Icc 1 n, ((T.nbr (φ i)).card : ℝ) * lv (φ i) = ∑ i ∈ Icc 1 n, ((T.nbr (φ i)).card : ℝ) * lam i := sum_congr rfl fun i hi => by rw [lk i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2]
  have t4 : ∑ v ∈ Part.un n φ, ((T.nbr v).card : ℝ) * lv v = ∑ v ∈ Part.un n φ, ((T.nbr v).card : ℝ) * lu (T.nbr v).card := sum_congr rfl fun v hv => by rw [ln v hv]
  rw [t1, t2, t3, t4] at a
  have qu := P.quota fun j => (eta j : ℝ)
  -- the known vertices
  have k1 : ∑ i ∈ Icc 1 n, (((T.nbr (φ i)).card : ℝ) * lam i - fc F i * lam i) ≤ ∑ i ∈ Icc 1 n, ((b i : ℝ) + if h i = 0 then (eta (T.nbr (φ i)).card : ℝ) else 0) := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨i1, i2⟩ := mem_Icc.mp hi
    split_ifs with z
    · have := b2 i i1 i2 z _ (P.reg (φ i)).1 (P.reg (φ i)).2 (P.quota_pos fun j j1 j2 nz e => nz (P.inj _ _ j1 j2 i1 i2 e ▸ z)) (low i i1 i2 z)
      have : (((T.nbr (φ i)).card : ℝ) - fc F i) * lam i - eta (T.nbr (φ i)).card ≤ b i := by exact_mod_cast this
      linarith
    · have := b1 i i1 i2 z
      have : ((h i : ℝ) - fc F i) * lam i ≤ b i := by exact_mod_cast this
      rw [P.deg i i1 i2 z]; linarith
  -- the unseen vertices
  have k2 : ∑ v ∈ Part.un n φ, (((T.nbr v).card : ℝ) * lu (T.nbr v).card - 2 * Real.pi * 65536 * wu (T.nbr v).card) ≤ ∑ v ∈ Part.un n φ, ((U : ℝ) + eta (T.nbr v).card) := by
    refine sum_le_sum fun v hv => ?_
    obtain ⟨nN, qv⟩ := unN v hv
    obtain ⟨x, y⟩ := b3 nN _ (P.reg v).1 (P.reg v).2 qv
    have y : ((T.nbr v).card : ℝ) * lu (T.nbr v).card - eta (T.nbr v).card - pu (T.nbr v).card ≤ U := by exact_mod_cast y
    linarith
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, P.card_un, ← mul_sum] at k1 k2
  have fin : (((F.map mx).sum : ℤ) : ℝ) + H * (2 * N - 4 - F.length) + ∑ j ∈ Icc 4 7, (q j : ℝ) * eta j + ∑ i ∈ Icc 1 n, (b i : ℝ) + (N - n) * U < pn := by exact_mod_cast fin
  nlinarith

end final

end Tammes.Cut
