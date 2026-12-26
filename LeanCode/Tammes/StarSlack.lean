import Tammes.StarMix
import Tammes.WideColF

/-! # Prices of the stars for hulls (worker E)

`Geo c0 T`: `T` is the triangulation of the hull of points with pairwise inner products at most `c0`, and every 3-cycle is a tile. `slack`: the prices of a class in the form of the search
(`StarsP`); `none`, `none_sing`: the classes that are excluded. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
open FaceK (force and2)
open CertK (and2_iff fast_force)

variable {nv : ℕ} {T : Atlas nv} {c0 : ℝ} {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → V} {P P0 P1 : Pm} {V V0 V1 : Vl} {n0 n1 n2 n3 m : ℕ}

structure Geo (c0 : ℝ) (T : Atlas nv) : Prop where
  met : ∃ Y R g, Sep c0 Y ∧ IsHull T c0 Y R g
  clique : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x

/-- the bounds of the table `V` hold for the cost with the parameters `P` -/
def RowsOk (c0 : ℝ) (nv : ℕ) (P : Pm) (V : Vl) : Prop := ∀ (T : Atlas nv) (Y : Fin nv → Tammes.V) (R g : Fin nv → Fin nv → ℝ), Hyp T c0 Y R g P.q P.e (mark T) →
  (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → Cost T (pc T c0 R g P) ∧ VOk V T (pc T c0 R g P)

/-- **The budget**: the sum of the costs of all faces -/
theorem bud_ok (H : Hyp T c0 Y R g P.q P.e (mark T)) (dg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Wide.Counts T [n0, n1, n2, n3]) {B : ℕ}
    (h : bud P nv n0 n1 B = true) : ds T (pc T c0 R g P) ≤ 3 * B := by
  unfold bud at h
  simp only [fast_force, and2_iff] at h
  obtain ⟨h1, h2⟩ := h
  have h1 : P.e * (n0 + n1) ≤ P.S * nv := Nat.le_of_ble_eq_true h1
  have h2 : 411774832291321479168 * (P.S * nv - P.e * (n0 + n1)) + 1000000000000000 * (P.e * P.an * (4 * n0 + 5 * n1)) ≤ 1000000000000000 * (B + P.b * (2 * nv - 4)) := Nat.le_of_ble_eq_true h2
  have h2 := (Nat.cast_le (α := ℝ)).mpr h2
  have n2' : 2 ≤ nv := by omega
  push_cast [Nat.cast_sub h1, Nat.cast_sub (show 4 ≤ 2 * nv by omega)] at h2
  have h1 : ((P.e * (n0 + n1) : ℕ) : ℝ) ≤ ((P.S * nv : ℕ) : ℝ) := Nat.cast_le.mpr h1
  push_cast at h1
  have dg : (∑ v, ((T.nbr v).card : ℝ)) + 12 = 6 * nv := by exact_mod_cast dg
  -- the vertices of degree 4 and 5
  have cv (v) : (T.nbr v).card = cd T v + 4 := by have := reg v; unfold cd; omega
  have a1 : ∑ v, mark T v = n0 + n1 := by
    have := tot_sum reg n fun c => if c ≤ 1 then 1 else 0
    have t : tot (fun c => if c ≤ 1 then 1 else 0) n0 n1 n2 n3 = n0 + n1 := by
      show n0 * 1 + n1 * 1 + (n2 * 0 + n3 * 0) = _; ring
    rw [t] at this
    push_cast at this
    rw [← this]; refine sum_congr rfl fun v _ => ?_
    unfold mark; rw [cv v]
    by_cases z : cd T v ≤ 1
    · rw [if_pos z, if_pos (by omega)]
    · rw [if_neg z, if_neg (by omega)]
  have a2 : ∑ v, mark T v * (T.nbr v).card = 4 * n0 + 5 * n1 := by
    have := tot_sum reg n fun c => if c ≤ 1 then c + 4 else 0
    have t : tot (fun c => if c ≤ 1 then c + 4 else 0) n0 n1 n2 n3 = 4 * n0 + 5 * n1 := by
      show n0 * 4 + n1 * 5 + (n2 * 0 + n3 * 0) = _; ring
    rw [t] at this
    push_cast at this
    rw [← this]; refine sum_congr rfl fun v _ => ?_
    unfold mark; rw [cv v]
    by_cases z : cd T v ≤ 1
    · rw [if_pos z, if_pos (by omega)]; push_cast; ring
    · rw [if_neg z, if_neg (by omega)]; ring
  have s := H.sum (S := P.S) (b := P.b) (an := P.an)
  have s : ds T (pc T c0 R g P) = _ := s
  have a3 : ∑ v, mark T v * (2 * (2 ^ 16 * Real.pi) - ((P.an : ℤ) : ℝ) * (T.nbr v).card) = (n0 + n1) * (2 * (2 ^ 16 * Real.pi)) - P.an * (4 * n0 + 5 * n1) := by
    rw [← a1, ← a2, sum_mul, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    push_cast; ring
  rw [a3] at s
  rw [s]
  have p2 := Real.pi_lt_d20
  have k := mul_le_mul_of_nonneg_left (show 1000000000000000 * (2 * (2 ^ 16 * Real.pi)) ≤ (411774832291321479168 : ℝ) by linarith) (sub_nonneg.mpr h1)
  push_cast
  have dg' : (∑ v, ((T.nbr v).card : ℝ)) = 6 * nv - 12 := by linarith
  rw [dg']
  linarith

theorem Geo.data (h : Geo c0 T) (c1 : c0 < 1) : ∃ Y R g, (∀ P : Pm, Hyp T c0 Y R g P.q P.e (mark T)) ∧ IsHull T c0 Y R g := by
  obtain ⟨Y, R, g, s, H⟩ := h.met
  refine ⟨Y, R, g, fun P => ⟨H.sphere.toRegular, H.toMetric, s, c1, Int.natCast_nonneg _, Int.natCast_nonneg _, fun v => ?_, fun v => ?_⟩, H⟩ <;> unfold mark <;> split_ifs <;> norm_num

/-- the hypotheses of the class check -/
theorem Geo.cok (h : Geo c0 T) (c1 : c0 < 1) {C : Cl} (F0 : RowsOk c0 nv P0 C.V0) (F1 : RowsOk c0 nv P1 C.V1) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Wide.Counts T [n0, n1, n2, n3])
    (k : C.ok P0 P1 nv m n0 n1 n2 n3 = true) : ∃ p0 p1, COk C T p0 p1 m n0 n1 n2 n3 := by
  obtain ⟨Y, R, g, H, I⟩ := h.data c1
  obtain ⟨c0', v0⟩ := F0 T Y R g (H P0) reg
  obtain ⟨c1', v1⟩ := F1 T Y R g (H P1) reg
  unfold Cl.ok at k
  simp only [and2_iff] at k
  obtain ⟨⟨o0, o1⟩, ⟨b0, b1⟩, ⟨t0, t1⟩, f⟩ := k
  exact ⟨_, _, c0', c1', v0, v1, bud_ok (H P0) I.degsum reg n b0, bud_ok (H P1) I.degsum reg n b1, o0, o1, Nat.eq_of_beq_eq_true t0, Nat.eq_of_beq_eq_true t1, f⟩

/-! ### Numbers of words in the table of the search -/
theorem num5_eq : ∀ (w : List ℕ) (x : ℕ), num5 w x = (w.map (· + 4)).foldl (fun a p => p - 3 + 5 * a) x
  | [], _ => rfl
  | a :: w, x => by
    have h : num5 (a :: w) x = force (Nat.add (Nat.mul 5 x) (Nat.succ a)) (num5 w) := rfl
    rw [h, fast_force, List.map_cons, List.foldl_cons, num5_eq w]
    congr 1
    show 5 * x + (a + 1) = _; omega
theorem num5r_eq : ∀ w : List ℕ, num5r w = Wide.wnum ((w.map (· + 4)).reverse)
  | [] => rfl
  | a :: w => by
    have h : num5r (a :: w) = 5 * num5r w + (a + 1) := rfl
    rw [h, num5r_eq w, List.map_cons, List.reverse_cons]
    unfold Wide.wnum
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; omega
theorem word_wd (r : T.Regular) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) {v u : Fin nv} (e : T.edge v u) : T.word v u = ((wd T v (T.turn v u)).map (· + 4)).reverse := by
  rw [← List.map_reverse, ← wd_flip r e, wd_eq, List.map_map]
  conv_lhs => rw [← List.map_id (T.word v u)]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  have := reg (T.ringAt v u i)
  simp only [id, Function.comp]; omega

/-- **The prices of the stars of a class.** -/
theorem slack (c1 : c0 < 1) {C : Cl} (F0 : RowsOk c0 nv P0 C.V0) (F1 : RowsOk c0 nv P1 C.V1) (big : 9 < nv) {X : Wide.Cls} (k : C.ok P0 P1 nv X.B n0 n1 n2 n3 = true)
    (h : cls C (Wide.ent0 X.t) n0 n1 n2 n3 = true) : Wide.StarsP (Geo (nv := nv) c0) X [n0, n1, n2, n3] := by
  intro T r reg n G
  obtain ⟨p0, p1, O⟩ := G.cok c1 F0 F1 reg n k
  obtain ⟨Y, R, g, s, H⟩ := G.met
  obtain ⟨-, s, h1, h2⟩ := cls_ok r reg n G.clique (mixed_of r reg H.linked big) O h
  refine ⟨s, h1, fun v u e => ?_⟩
  have e' : T.edge v (T.turn v u) := r.rev (r.corner e).yx
  obtain ⟨a, b⟩ := h2 v _ e'
  rw [Wide.ent0_eq _ (reg v).1 (reg v).2] at a b
  rw [num5r_eq, ← word_wd r reg e] at b
  have a' : num5 (wd T v (T.turn v u)) 0 = Wide.wnum (T.word v u).reverse := by rw [word_wd r reg e, List.reverse_reverse, num5_eq]; rfl
  rw [a'] at a
  exact ⟨b, a⟩

/-- **An excluded class** -/
theorem none (c1 : c0 < 1) {C : Cl} (F0 : RowsOk c0 nv P0 C.V0) (F1 : RowsOk c0 nv P1 C.V1) (big : 9 < nv) (k : C.ok P0 P1 nv 0 n0 n1 n2 n3 = true) (z : C.Z = 0)
    (h : cls C (fun _ _ => 0) n0 n1 n2 n3 = true) {T : Atlas nv} (r : T.Regular) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Wide.Counts T [n0, n1, n2, n3]) (G : Geo c0 T) : False := by
  obtain ⟨p0, p1, O⟩ := G.cok c1 F0 F1 reg n k
  obtain ⟨Y, R, g, s, H⟩ := G.met
  exact (cls_ok r reg n G.clique (mixed_of r reg H.linked big) O h).1 z

/-- **A class that the single stars exclude** -/
theorem none_sing (c1 : c0 < 1) (F0 : RowsOk c0 nv P V) {B : ℕ} (k : sing V P nv B n0 n1 n2 n3 = true)
    {T : Atlas nv} (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Wide.Counts T [n0, n1, n2, n3]) (G : Geo c0 T) : False := by
  obtain ⟨Y, R, g, H, I⟩ := G.data c1
  obtain ⟨_, v0⟩ := F0 T Y R g (H P) reg
  obtain ⟨b, h⟩ := and2_iff.mp k
  exact sing_no reg n v0 (bud_ok (H P) I.degsum reg n b) (Nat.le_of_ble_eq_true h)

end Tammes.Star
