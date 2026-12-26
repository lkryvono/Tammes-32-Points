import Tammes.StarHubK
import Tammes.StarSlack

/-! # The star of one vertex of high degree (worker D)

All vertices but one have the degrees 4 to 7, the vertex `h` has the degree `D > 7`, and every 3-cycle is a tile. `hub_words`: the degrees around `h` are a word that the kernel check
`hubL` leaves (Tammes/StarHubK.lean), up to turns and the mirror image. The bounds of the stars with their second rings are the rows of worker X4 (cert/work/x4/aux, patch8), proved by
worker E's `ring_ok`. New is `far_sum`: the vertices that do not touch the star with its second ring pay in addition to it. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
open FaceK (force and2)
open CertK (and2_iff fast_force all_iff)

variable {nv : ℕ} {T : Atlas nv}

theorem mixed_low (r : T.Regular) (reg : ∀ v, 4 ≤ (T.nbr v).card) (link : Linked (relation T) (support (relation T))) (big : ∀ v, (T.nbr v).card + 2 < nv) : Mixed T := by
  intro v
  by_contra no
  -- a neighbour `u` such that all others have degree 4
  have split := card_filter_add_card_filter_not (s := T.nbr v) (p := fun x => (T.nbr x).card = 4)
  have dv := reg v
  obtain ⟨u, hu, all4⟩ : ∃ u ∈ T.nbr v, ∀ x ∈ T.nbr v, x ≠ u → (T.nbr x).card = 4 := by
    rcases ((T.nbr v).filter fun x => ¬ (T.nbr x).card = 4).eq_empty_or_nonempty with h | ⟨u, h⟩
    · obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (T.nbr v).card by omega)
      exact ⟨u, hu, fun x hx _ => by by_contra k; exact absurd (mem_filter.mpr ⟨hx, k⟩) (by rw [h]; simp)⟩
    · refine ⟨u, (mem_filter.mp h).1, fun x hx ne => ?_⟩
      by_contra k
      exact ne (card_le_one.mp (by omega) x (mem_filter.mpr ⟨hx, k⟩) u h)
  have e := mem_nbr.mp hu
  let x := lk T v u
  have xe (i : ℕ) : T.edge v (x i) := lk_edge r e i
  have x0 : x 0 = u := rfl
  have xD : x (T.nbr v).card = u := lk_card0 r e
  -- the vertex after `x i` around `x (i + 1)`
  let o : ℕ → Fin nv := fun i => T.turn (x (i + 1)) (x i)
  have tri (i : ℕ) : T.Tri v (x i) (x (i + 1)) := lk_tri r e i
  have deg4 (i : ℕ) (h1 : 1 ≤ i) (h2 : i < (T.nbr v).card) : (T.nbr (x i)).card = 4 := all4 _ (mem_nbr.mpr (xe i)) fun h => by
    have := lk_inj r e h2 (show 0 < (T.nbr v).card by omega) h
    omega
  -- around a neighbour of degree 4
  have four (i : ℕ) (h : (T.nbr (x (i + 1))).card = 4) : T.turn (x (i + 1)) (o i) = x (i + 2) := by
    have e' := r.rev (xe (i + 1))
    have a1 : lk T (x (i + 1)) v 1 = x i := by
      have := lk_one r (xe i)
      rwa [show T.turn v (x i) = x (i + 1) from (lk_succ i).symm] at this
    have a2 : lk T (x (i + 1)) v 2 = o i := by rw [lk_succ, a1]
    have a3 : lk T (x (i + 1)) v 3 = x (i + 2) := by
      have := lk_last r (xe (i + 1))
      rw [h] at this
      rw [show 3 = 4 - 1 by norm_num, this, lk_succ]; exact (lk_succ (i + 1)).symm
    rw [← a2, ← lk_succ, a3]
  have tO (i : ℕ) : T.Tri (x (i + 1)) (x i) (o i) := r.corner (r.rev (tri i).uy)
  have eo (i : ℕ) : T.edge (x (i + 1)) (o i) := r.rev (tO i).yx
  have step (i : ℕ) (h : (T.nbr (x (i + 1))).card = 4) : o (i + 1) = o i := by
    have t := r.corner (eo i)
    rw [four i h] at t
    exact t.rot.rot.a.next
  have o0 (i : ℕ) (hi : i < (T.nbr v).card) : o i = o 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [step i (deg4 (i + 1) (by omega) hi), ih (by omega)]
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ (T.nbr v).card by omega)
  -- around `u`
  have u4 : (T.nbr u).card = 4 := by
    have b0 : x (D + 1) = u := by rw [← hD]; exact xD
    have b1 : lk T u v 1 = x D := by
      have := lk_one r (xe D)
      rwa [show T.turn v (x D) = x (D + 1) from (lk_succ D).symm, b0] at this
    have b2 : lk T u v 2 = o 0 := by
      rw [lk_succ, b1, ← o0 D (by omega)]; show _ = T.turn (x (D + 1)) (x D); rw [b0]
    have b3 : lk T u v 3 = x 1 := by rw [lk_succ, b2]; exact (tO 0).rot.a.next
    have b4 : lk T u v 4 = v := by rw [lk_succ, b3]; exact (tri 0).rot.a.next
    by_contra ne
    have := reg u
    have := lk_inj r (r.rev e) (i := 4) (j := 0) (by omega) (by omega) b4
    omega
  have all (y : Fin nv) (hy : T.edge v y) : (T.nbr y).card = 4 := by
    by_cases h : y = u
    · rw [h, u4]
    · exact all4 y (mem_nbr.mpr hy) h
  have oc (i : ℕ) : o i = o 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [step i (all _ (xe _)), ih]
  have num (y : Fin nv) (hy : T.edge v y) : ∃ i, y = x (i + 1) := by
    have hx : y ∈ (range (T.nbr v).card).image (lk T v u) := by
      rw [show (range (T.nbr v).card).image (lk T v u) = T.nbr v from ringAt_image (T := Wide.flip T) (Wide.flip_regular r r.pure) e]; exact mem_nbr.mpr hy
    obtain ⟨j, -, rfl⟩ := mem_image.mp hx
    rcases j with _ | j
    · exact ⟨D, by rw [← hD]; exact xD.symm⟩
    · exact ⟨j, rfl⟩
  -- the neighbours of the last vertex
  have ro (b : Fin nv) (h : T.edge (o 0) b) : T.edge v b := by
    refine r.cycle (o 0) (fun y => T.edge v y) (fun y _ hv => ?_) (x 0) (tO 0).uy (xe 0) b (r.rev h)
    obtain ⟨i, rfl⟩ := num y hv
    have := (tO (i + 1)).rot.a.next
    rw [oc] at this
    rw [this]; exact xe _
  have cl : ClosedOn (relation T) (support (relation T)) fun y => y = v ∨ T.edge v y ∨ y = o 0 := by
    intro a b _ _ hab h
    have hab := relation_edge.mp hab
    rcases h with rfl | h | rfl
    · exact Or.inr (Or.inl hab)
    · obtain ⟨i, rfl⟩ := num a h
      have e' := r.rev (xe (i + 1))
      have hb : b ∈ (range (T.nbr (x (i + 1))).card).image (lk T (x (i + 1)) v) := by
        rw [show (range (T.nbr (x (i + 1))).card).image (lk T (x (i + 1)) v) = T.nbr (x (i + 1)) from ringAt_image (T := Wide.flip T) (Wide.flip_regular r r.pure) e']; exact mem_nbr.mpr hab
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
      have hk := mem_range.mp hk
      rw [all _ h] at hk
      have a1 : lk T (x (i + 1)) v 1 = x i := by
        have := lk_one r (xe i)
        rwa [show T.turn v (x i) = x (i + 1) from (lk_succ i).symm] at this
      have a2 : lk T (x (i + 1)) v 2 = o i := by rw [lk_succ, a1]
      have a3 : lk T (x (i + 1)) v 3 = x (i + 2) := by rw [lk_succ, a2, four i (all _ h)]
      obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      · exact Or.inl rfl
      · rw [a1]; exact Or.inr (Or.inl (xe _))
      · rw [a2, oc]; exact Or.inr (Or.inr rfl)
      · rw [a3]; exact Or.inr (Or.inl (xe _))
    · exact Or.inr (Or.inl (ro b hab))
  have sub : (univ : Finset (Fin nv)) ⊆ insert v (insert (o 0) (T.nbr v)) := by
    intro y _
    have s := relation_support r
    have := link _ cl v (by rw [s]; exact mem_univ _) (Or.inl rfl) y (by rw [s]; exact mem_univ _)
    simp only [mem_insert, mem_nbr]; tauto
  have c := card_le_card sub
  rw [card_univ, Fintype.card_fin] at c
  have c1 := card_insert_le v (insert (o 0) (T.nbr v))
  have c2 := card_insert_le (o 0) (T.nbr v)
  have := big v
  omega
variable {c0 : ℝ} {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → V} {P : Pm} {p : Fin nv → Fin nv → ℝ} {h : Fin nv}

/-- `h`, its neighbours and the neighbours of its neighbours -/
def Near (T : Atlas nv) (h : Fin nv) : Finset (Fin nv) := insert h (T.nbr h) ∪ (T.nbr h).biUnion T.nbr
theorem near_h : h ∈ Near T h := mem_union_left _ (mem_insert_self _ _)
theorem near_1 {x : Fin nv} (e : T.edge h x) : x ∈ Near T h := mem_union_left _ (mem_insert_of_mem (mem_nbr.mpr e))
theorem near_2 {x b : Fin nv} (e : T.edge h x) (e' : T.edge x b) : b ∈ Near T h := mem_union_right _ (mem_biUnion.mpr ⟨x, mem_nbr.mpr e, mem_nbr.mpr e'⟩)

/-- **The star with its second ring, and the vertices that do not touch it** -/
theorem far_sum (r : T.Regular) (c : Cost T p) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) :
    3 * Rs T p h + ∑ v ∈ univ \ Near T h, st T p v ≤ ds T p := by
  let A : Fin nv → Fin nv → Prop := fun x b => x ∈ Near T h ∧ b ∈ Near T h ∧ T.turn x b ∈ Near T h
  let p' : Fin nv → Fin nv → ℝ := fun x b => if A x b then p x b else 0
  have pA {x b : Fin nv} (a : A x b) : p' x b = p x b := if_pos a
  have C' : Cost T p' := by
    constructor
    · intro x u e
      have t := r.corner e
      have t1 : T.turn u (T.turn x u) = x := t.b.next
      have q := c.rot x u e
      by_cases a : A x u
      · rw [pA a, pA (show A u (T.turn x u) from ⟨a.2.1, a.2.2, by rw [t1]; exact a.1⟩), q]
      · have b : ¬ A u (T.turn x u) := fun b => a ⟨by have := b.2.2; rwa [t1] at this, b.1, b.2.1⟩
        simp only [p', if_neg a, if_neg b]
    · intro x u e
      simp only [p']
      split_ifs
      · exact c.pos x u e
      · exact le_rfl
  have eq : Rs T p' h = Rs T p h := by
    rw [Rs_eq r C', Rs_eq r c]
    congr 1
    · refine sum_congr rfl fun x hx => pA ?_
      have e := mem_nbr.mp hx
      exact ⟨near_h, near_1 e, near_1 (r.rev (r.corner e).yx)⟩
    · refine sum_congr rfl fun x hx => sum_congr rfl fun b hb => ?_
      have e := mem_nbr.mp hx
      have e' := mem_nbr.mp hb
      rw [pA (show A x b from ⟨near_1 e, near_2 e e', near_2 e (r.rev (r.corner e').yx)⟩)]
  have k := Rs_le r C' cl h
  rw [eq] at k
  have s1 : ds T p' = ∑ v ∈ Near T h, st T p' v := by
    show ∑ v, st T p' v = _
    refine (sum_subset (subset_univ _) fun v _ hv => ?_).symm
    exact sum_eq_zero fun x _ => if_neg fun a => hv a.1
  have s2 : ∑ v ∈ Near T h, st T p' v ≤ ∑ v ∈ Near T h, st T p v := sum_le_sum fun v _ => sum_le_sum fun x hx => by
    simp only [p']
    split_ifs
    · exact le_rfl
    · exact c.pos v x (mem_nbr.mp hx)
  have s3 : ∑ v ∈ univ \ Near T h, st T p v + ∑ v ∈ Near T h, st T p v = ds T p := sum_sdiff (subset_univ _)
  linarith

/-- **The size of the second ring** -/
theorem near_card (r : T.Regular) (d4 : ∀ v, 4 ≤ (T.nbr v).card) (mx : ∃ x ∈ T.nbr h, (T.nbr x).card ≠ 4) :
    (Near T h).card ≤ 1 + (T.nbr h).card + ∑ x ∈ T.nbr h, ((T.nbr x).card - 4) := by
  let O : Fin nv → Finset (Fin nv) := fun x => (Icc 2 ((T.nbr x).card - 3)).image (lk T x h)
  have oc (x) : (O x).card ≤ (T.nbr x).card - 4 := by
    refine card_image_le.trans ?_
    rw [Nat.card_Icc]; have := d4 x; omega
  have sub : Near T h ⊆ insert h (T.nbr h) ∪ (T.nbr h).biUnion O := by
    intro b hb
    rcases mem_union.mp hb with hb | hb
    · exact mem_union_left _ hb
    obtain ⟨u, hu, hb⟩ := mem_biUnion.mp hb
    by_contra no
    have n1 : b ≠ h := fun k => no (mem_union_left _ (by rw [k]; exact mem_insert_self _ _))
    have n2 : ¬ T.edge h b := fun k => no (mem_union_left _ (mem_insert_of_mem (mem_nbr.mpr k)))
    have n3 (x) (e : T.edge h x) (k : ℕ) (h1 : 2 ≤ k) (h2 : k ≤ (T.nbr x).card - 3) : b ≠ lk T x h k := fun q =>
      no (mem_union_right _ (mem_biUnion.mpr ⟨x, mem_nbr.mpr e, mem_image.mpr ⟨k, mem_Icc.mpr ⟨h1, h2⟩, q.symm⟩⟩))
    have e := mem_nbr.mp hu
    -- a neighbour of `x` outside is the last one before the next neighbour of `h`
    have an (x) (e : T.edge h x) (k : T.edge x b) : b = lk T x h ((T.nbr x).card - 2) := by
      have e' := r.rev e
      have hb : b ∈ (range (T.nbr x).card).image (lk T x h) := by
        rw [show (range (T.nbr x).card).image (lk T x h) = T.nbr x from ringAt_image (T := Wide.flip T) (Wide.flip_regular r r.pure) e']; exact mem_nbr.mpr k
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
      have hi := mem_range.mp hi
      have := d4 x
      by_contra ne
      have c1 : i ≠ (T.nbr x).card - 2 := fun q => ne (by rw [← q])
      have c2 : i ≠ 0 := fun q => n1 (by rw [q]; rfl)
      have c3 : i ≠ 1 := fun q => n2 (by rw [q, lk_succ]; exact (r.corner e').uy)
      have c4 : i ≠ (T.nbr x).card - 1 := fun q => n2 (by rw [q, lk_last r e, lk_succ]; exact r.rev (r.corner e).yx)
      exact n3 x e i (by omega) (by omega) rfl
    let x := lk T h u
    have xe (i : ℕ) : T.edge h (x i) := lk_edge r e i
    have step (i : ℕ) (k : T.edge (x i) b) : T.edge (x (i + 1)) b ∧ b = lk T (x (i + 1)) h 2 := by
      have a := an _ (xe i) k
      have l := lk_last r (xe i)
      have := d4 (x i)
      rw [show (T.nbr (x i)).card - 1 = (T.nbr (x i)).card - 2 + 1 by omega, lk_succ, ← a] at l
      have l : T.turn (x i) b = x (i + 1) := l.trans ((lk_succ 0).trans (lk_succ i).symm)
      have t := r.corner k
      rw [l] at t
      have t2 : T.turn (x (i + 1)) (x i) = b := t.c.next
      refine ⟨r.rev t.uy, ?_⟩
      have a1 : lk T (x (i + 1)) h 1 = x i := by
        have := lk_one r (xe i)
        rwa [show T.turn h (x i) = x (i + 1) from (lk_succ i).symm] at this
      rw [lk_succ, a1, t2]
    have all (i : ℕ) : T.edge (x i) b := by
      induction i with
      | zero => exact mem_nbr.mp hb
      | succ i ih => exact (step i ih).1
    obtain ⟨z, hz, z4⟩ := mx
    have hz : z ∈ (range (T.nbr h).card).image (lk T h u) := by
      rw [show (range (T.nbr h).card).image (lk T h u) = T.nbr h from ringAt_image (T := Wide.flip T) (Wide.flip_regular r r.pure) e]; exact hz
    obtain ⟨j, -, rfl⟩ := mem_image.mp hz
    have := d4 h
    have c := (step (j + (T.nbr h).card - 1) (all _)).2
    rw [show j + (T.nbr h).card - 1 + 1 = j + (T.nbr h).card by omega, show x (j + (T.nbr h).card) = lk T h u j from lk_card r e j] at c
    have := d4 (lk T h u j)
    exact n3 _ (xe j) 2 le_rfl (show 2 ≤ (T.nbr (lk T h u j)).card - 3 by omega) c
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  have a := card_insert_le h (T.nbr h)
  have b : ((T.nbr h).biUnion O).card ≤ ∑ x ∈ T.nbr h, ((T.nbr x).card - 4) := card_biUnion_le.trans (sum_le_sum fun x _ => oc x)
  omega

/-! ### The classes -/
/-- a sum over the other vertices -/
theorem sum_other {n : List ℕ} (h8 : 7 < (T.nbr h).card) (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Wide.Counts T n) (f : ℕ → ℕ) :
    ∑ v ∈ univ.erase h, f (cd T v) = tot f (‹List ℕ›.getD 0 0) (‹List ℕ›.getD 1 0) (‹List ℕ›.getD 2 0) (‹List ℕ›.getD 3 0) := by
  rename_i l
  have m : ∀ v ∈ univ.erase h, cd T v ∈ range 4 := fun v hv => by have := reg v (ne_of_mem_erase hv); unfold cd; exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to m]
  have k (j : ℕ) (hj : j < 4) : ∑ v ∈ (univ.erase h).filter (fun v => cd T v = j), f (cd T v) = l.getD j 0 * f j := by
    have a := n (j + 4) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at a
    rw [← a, sum_congr rfl (fun v hv => by rw [(mem_filter.mp hv).2] : ∀ v ∈ (univ.erase h).filter (fun v => cd T v = j), f (cd T v) = f j), sum_const, smul_eq_mul]
    congr 2
    ext v
    simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
    constructor
    · rintro ⟨ne, e⟩; have := reg v ne; unfold cd at e; omega
    · intro e; exact ⟨fun q => by rw [q] at e; omega, by unfold cd; omega⟩
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one, k 0 (by norm_num), k 1 (by norm_num), k 2 (by norm_num), k 3 (by norm_num)]
  show _ = l.getD 0 0 * f 0 + l.getD 1 0 * f 1 + (l.getD 2 0 * f 2 + l.getD 3 0 * f 3)
  ring

/-- the budget with one vertex of high degree -/
theorem hub_bud (H : Hyp T c0 Y R g P.q P.e (mark T)) (dg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (h8 : 7 < (T.nbr h).card)
    (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) {n0 n1 n2 n3 : ℕ} (n : Wide.Counts T [n0, n1, n2, n3]) {B : ℕ}
    (k : bud P nv n0 n1 B = true) : ds T (pc T c0 R g P) ≤ 3 * B := by
  unfold bud at k
  simp only [fast_force, and2_iff] at k
  obtain ⟨h1, h2⟩ := k
  have h1 : P.e * (n0 + n1) ≤ P.S * nv := Nat.le_of_ble_eq_true h1
  have h2 : 411774832291321479168 * (P.S * nv - P.e * (n0 + n1)) + 1000000000000000 * (P.e * P.an * (4 * n0 + 5 * n1)) ≤ 1000000000000000 * (B + P.b * (2 * nv - 4)) := Nat.le_of_ble_eq_true h2
  have h2 := (Nat.cast_le (α := ℝ)).mpr h2
  push_cast [Nat.cast_sub h1, Nat.cast_sub (show 4 ≤ 2 * nv by omega)] at h2
  have h1 : ((P.e * (n0 + n1) : ℕ) : ℝ) ≤ ((P.S * nv : ℕ) : ℝ) := Nat.cast_le.mpr h1
  push_cast at h1
  have dg : (∑ v, ((T.nbr v).card : ℝ)) + 12 = 6 * nv := by exact_mod_cast dg
  have cv (v) (ne : v ≠ h) : (T.nbr v).card = cd T v + 4 := by have := reg v ne; unfold cd; omega
  have mh : mark T h = 0 := by unfold mark; rw [if_neg (by omega)]
  have spl (F : Fin nv → ℝ) (hF : F h = 0) : ∑ v, F v = ∑ v ∈ univ.erase h, F v := by rw [← add_sum_erase _ _ (mem_univ h), hF, zero_add]
  have a1 : ∑ v, mark T v = n0 + n1 := by
    have := sum_other h8 reg n fun c => if c ≤ 1 then 1 else 0
    have t : tot (fun c => if c ≤ 1 then 1 else 0) n0 n1 n2 n3 = n0 + n1 := by
      show n0 * 1 + n1 * 1 + (n2 * 0 + n3 * 0) = _; ring
    have this : _ = tot (fun c => if c ≤ 1 then 1 else 0) n0 n1 n2 n3 := this
    rw [t] at this
    have := congrArg (Nat.cast (R := ℝ)) this
    push_cast at this
    rw [spl _ mh, ← this]; refine sum_congr rfl fun v hv => ?_
    unfold mark; rw [cv v (ne_of_mem_erase hv)]
    by_cases z : cd T v ≤ 1
    · rw [if_pos z, if_pos (by omega)]
    · rw [if_neg z, if_neg (by omega)]
  have a2 : ∑ v, mark T v * (T.nbr v).card = 4 * n0 + 5 * n1 := by
    have := sum_other h8 reg n fun c => if c ≤ 1 then c + 4 else 0
    have t : tot (fun c => if c ≤ 1 then c + 4 else 0) n0 n1 n2 n3 = 4 * n0 + 5 * n1 := by
      show n0 * 4 + n1 * 5 + (n2 * 0 + n3 * 0) = _; ring
    have this : _ = tot (fun c => if c ≤ 1 then c + 4 else 0) n0 n1 n2 n3 := this
    rw [t] at this
    have := congrArg (Nat.cast (R := ℝ)) this
    push_cast at this
    rw [spl _ (by rw [mh, zero_mul]), ← this]; refine sum_congr rfl fun v hv => ?_
    unfold mark; rw [cv v (ne_of_mem_erase hv)]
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

/-! ### Words -/
theorem or2_iff {a b : Bool} : or2 a b = true ↔ a = true ∨ b = true := by cases a <;> simp [or2]
theorem cnt_sum (f : ℕ → ℕ) : ∀ l : List ℕ, cnt f l = (l.map f).sum
  | [] => rfl
  | a :: l => by
    have h : cnt f (a :: l) = f a + cnt f l := rfl
    rw [h, cnt_sum f l, List.map_cons, List.sum_cons]
theorem Turn.perm {z w : List ℕ} (t : Turn z w) : z.Perm w := by
  obtain ⟨k, rfl | rfl⟩ := t
  · exact List.rotate_perm w k
  · exact (List.rotate_perm _ k).trans (List.reverse_perm w)
theorem Turn.cnt {z w : List ℕ} (t : Turn z w) (f : ℕ → ℕ) : cnt f z = cnt f w := by rw [cnt_sum, cnt_sum]; exact (t.perm.map f).sum_eq
theorem tot_cnt (f : ℕ → ℕ) : ∀ {w : List ℕ}, (∀ a ∈ w, a < 4) → tot f (cnt (one4 0) w) (cnt (one4 1) w) (cnt (one4 2) w) (cnt (one4 3) w) = cnt f w
  | [], _ => by show 0 * f 0 + 0 * f 1 + (0 * f 2 + 0 * f 3) = 0; ring
  | a :: w, h => by
    have ih := tot_cnt f (w := w) fun x hx => h x (by simp [hx])
    have e (g : ℕ → ℕ) : cnt g (a :: w) = g a + cnt g w := rfl
    have t (a b c d : ℕ) : tot f a b c d = a * f 0 + b * f 1 + (c * f 2 + d * f 3) := rfl
    rw [e, e, e, e, e, ← ih, t, t]
    have : a < 4 := h a (by simp)
    interval_cases a
    · show (1 + _) * _ + (0 + _) * _ + ((0 + _) * _ + (0 + _) * _) = _; ring
    · show (0 + _) * _ + (1 + _) * _ + ((0 + _) * _ + (0 + _) * _) = _; ring
    · show (0 + _) * _ + (0 + _) * _ + ((1 + _) * _ + (0 + _) * _) = _; ring
    · show (0 + _) * _ + (0 + _) * _ + ((0 + _) * _ + (1 + _) * _) = _; ring
/-- the word in the form of the search -/
theorem word_low (r : T.Regular) (d4 : ∀ v, 4 ≤ (T.nbr v).card) {v u : Fin nv} (e : T.edge v u) : T.word v u = ((wd T v (T.turn v u)).map (· + 4)).reverse := by
  rw [← List.map_reverse, ← wd_flip r e, wd_eq, List.map_map]
  conv_lhs => rw [← List.map_id (T.word v u)]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  have := d4 (T.ringAt v u i)
  simp only [id, Function.comp]; omega
theorem turn_imgs {z x : List ℕ} (t : Turn z x) (h0 : 0 < x.length) : (z.map (· + 4)).reverse ∈ Wide.imgs (x.map (· + 4)) := by
  have rot (y : List ℕ) (hy : y.length = x.length) (k : ℕ) : ∃ i < (x.map (· + 4)).length, (y.map (· + 4)).rotate k = Wide.turned (y.map (· + 4)) i := by
    refine ⟨k % x.length, by rw [List.length_map]; exact Nat.mod_lt _ h0, ?_⟩
    rw [← List.rotate_mod, List.length_map, hy, List.rotate_eq_drop_append_take (by rw [List.length_map, hy]; exact (Nat.mod_lt _ h0).le)]
    rfl
  unfold Wide.imgs
  rw [List.mem_flatMap]
  obtain ⟨k, rfl | rfl⟩ := t
  · obtain ⟨i, hi, q⟩ := rot x.reverse (List.length_reverse ..) (x.length - k % x.length)
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    rw [List.map_rotate, List.reverse_rotate, List.length_map, ← List.map_reverse, q, List.map_reverse]
    simp
  · obtain ⟨i, hi, q⟩ := rot x rfl (x.length - k % x.length)
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    rw [List.map_rotate, List.reverse_rotate, List.length_map, List.length_reverse, List.map_reverse, List.reverse_reverse, q]
    simp

theorem covW_ok {d : ℕ} (d0 : 0 < d) {W : List (List Rw)} (k : covW (4 ^ (d - 1)) d W = true) {z : List ℕ} (zl : z.length = d) (z4 : ∀ a ∈ z, a < 4) : ∃ l ∈ W, ∃ r ∈ l, Turn z r.w := by
  obtain ⟨mm, M, h⟩ := covLL_ok (Q := fun z _ => ∃ l ∈ W, ∃ r ∈ l, Turn z r.w) d0 (fun l hl r hr z t => ⟨l, hl, r, hr, t⟩) (fun z _ _ h => by simp at h) k
  have lt := cod_lt z4
  have h : mm + 1 = 2 ^ (4 * 4 ^ (d - 1)) := Nat.eq_of_beq_eq_true h
  have e : 4 * 4 ^ (d - 1) = 4 ^ d := by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' d0; rw [Nat.add_sub_cancel, pow_succ]; ring
  have h : mm = 2 ^ (4 ^ d) - 1 := by rw [← e, ← h]; rfl
  obtain ⟨s, -, q⟩ := M z zl z4 (by rw [h, Nat.testBit_two_pow_sub_one, decide_eq_true_iff, ← zl]; exact lt)
  exact q

/-- the prices of the single stars -/
def covH (S : HSet) (l : List Sg) : Bool := FaceK.all 4 fun a => exL (fun r => and2 (Nat.beq r.n a) (Nat.ble (S.s a) r.s)) l
/-- at most one letter is not 0 -/
def few (D : ℕ) (r : Rw) : Bool := Nat.ble D (Nat.add (cnt (one4 0) r.w) 1)

/-- **The words around the vertex of high degree.** `W`: the rows, `X`: the words with at most one neighbour of degree above 4 -/
theorem hub_words {m : ℕ} {l : List ℕ} {S : HSet} {cls : List HCls} {S4 : List Sg} {W : List (List Rw)} {X : List Rw} (G : Good c0 m l P.L) (B : base P = true)
    (H : Hyp T c0 Y R g P.q P.e (mark T)) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x)
    (link : Linked (relation T) (support (relation T))) (dg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (hN : S.N = nv) (hD : (T.nbr h).card = S.D) (D8 : 7 < S.D) (big : S.D + 2 < S.N)
    (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (hS : allL (sgOK P) S4 = true) (cS : covH S S4 = true) (hW : ∀ l ∈ W, allL (ringOK P) l = true)
    (hL : ∀ l ∈ W, hubL S cls l = true) (hX : allL (few S.D) X = true) (kC : allL (clsOK P S) cls = true) (kA : clsAll S cls = true) (kW : covW (4 ^ (S.D - 1)) S.D (X :: W) = true) :
    ∃ c ∈ cls, Wide.Counts T [c.n0, c.n1, c.n2, c.n3] ∧ ∃ u, T.edge h u ∧ ∃ x ∈ c.W, T.word h u ∈ Wide.imgs (x.map (· + 4)) := by
  have r := H.r
  have h8 : 7 < (T.nbr h).card := by rw [hD]; exact D8
  have d4 (v) : 4 ≤ (T.nbr v).card := by
    by_cases q : v = h
    · rw [q]; omega
    · exact (reg v q).1
  have ca (v) : (T.nbr v).card = cd T v + 4 := by have := d4 v; unfold cd; omega
  have C := pos_ok G B H
  -- a neighbour and the word
  obtain ⟨u0, hu0⟩ := card_pos.mp (show 0 < (T.nbr h).card by omega)
  have e0 := mem_nbr.mp hu0
  have z4 : ∀ a ∈ wd T h u0, a < 4 := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    have := reg _ (r.ne (lk_edge r e0 i)).symm
    unfold cd; omega
  have mix : Mixed T := mixed_low r d4 link fun v => by
    by_cases q : v = h
    · rw [q]; omega
    · have := reg v q; omega
  obtain ⟨l', hl, w, hw, tn⟩ := covW_ok (by omega) kW (by rw [wd_len, hD]) z4
  have cw (f : ℕ → ℕ) : cnt f w.w = ∑ x ∈ T.nbr h, f (cd T x) := by
    rw [← tn.cnt]; have := cnt_wd r e0 f; exact_mod_cast this
  have w4 : ∀ a ∈ w.w, a < 4 := fun a ha => z4 a (tn.perm.mem_iff.mpr ha)
  have cw4 : cnt (one4 0) w.w = ((T.nbr h).filter fun x => (T.nbr x).card = 4).card := by
    rw [cw, card_filter]
    refine sum_congr rfl fun x _ => ?_
    unfold one4
    cases q : Nat.beq (cd T x) 0 with
    | true => rw [if_pos (by rw [ca, Nat.eq_of_beq_eq_true q])]
    | false => rw [if_neg (fun k => by have := ca x; rw [show cd T x = 0 by omega] at q; exact absurd q (by decide))]
  have mh := mix h
  rcases List.mem_cons.mp hl with rfl | hl
  · have a := allL_iff.mp hX w hw
    have a : S.D ≤ cnt (one4 0) w.w + 1 := Nat.le_of_ble_eq_true a
    omega
  -- the bound of the star with the second ring
  have hR : (w.s : ℝ) ≤ Rs T (pc T c0 R g P) h := by
    obtain ⟨k, hk⟩ := tn
    exact ring_turn H d4 C (fun T' R' g' H' v' u' e' q => ring_ok G B H' (allL_iff.mp (hW l' hl) w hw) e' q) e0 hk
  -- the class
  let num : ℕ → ℕ := fun j => (univ.filter fun v => (T.nbr v).card = j + 4).card
  have n : Wide.Counts T [num 0, num 1, num 2, num 3] := by
    intro k h1 h2
    obtain rfl | rfl | rfl | rfl : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    all_goals rfl
  have so (f : ℕ → ℕ) : ∑ v ∈ univ.erase h, f (cd T v) = tot f (num 0) (num 1) (num 2) (num 3) := sum_other h8 reg n f
  have n1 : num 0 + num 1 + num 2 + num 3 = nv - 1 := by
    have a := so fun _ => 1
    rw [sum_const, card_erase_of_mem (mem_univ h), card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at a
    have b : tot (fun _ => 1) (num 0) (num 1) (num 2) (num 3) = num 0 * 1 + num 1 * 1 + (num 2 * 1 + num 3 * 1) := rfl
    omega
  have n2 : 4 * num 0 + 5 * num 1 + 6 * num 2 + 7 * num 3 + S.D + 12 = 6 * nv := by
    have a := so fun c => c + 4
    have b : tot (fun c => c + 4) (num 0) (num 1) (num 2) (num 3) = num 0 * 4 + num 1 * 5 + (num 2 * 6 + num 3 * 7) := rfl
    rw [← add_sum_erase _ _ (mem_univ h), sum_congr rfl fun v _ => ca v] at dg
    omega
  obtain ⟨c, hc, c0', c1', c2', c3'⟩ : ∃ c ∈ cls, c.n0 = num 0 ∧ c.n1 = num 1 ∧ c.n2 = num 2 ∧ c.n3 = num 3 := by
    have k := all_iff.mp (all_iff.mp kA (num 0) (by omega)) (num 3) (by omega)
    simp only [fast_force] at k
    have x1 : Nat.sub (Nat.add (Nat.add S.D 6) (num 3)) (Nat.mul 2 (num 0)) = num 1 := by show S.D + 6 + num 3 - 2 * num 0 = _; omega
    rw [x1] at k
    rcases or2_iff.mp k with k | k
    · have k : S.D + 6 + num 3 < 2 * num 0 := Nat.le_of_ble_eq_true k
      omega
    rcases or2_iff.mp k with k | k
    · have k : S.N ≤ num 0 + num 1 + num 3 := Nat.le_of_ble_eq_true k
      omega
    obtain ⟨c, hc, k⟩ := exL_iff k
    simp only [and2_iff] at k
    obtain ⟨⟨k0, k1⟩, k2, k3⟩ := k
    have k2 : c.n2 = S.N - 1 - (num 0 + num 1 + num 3) := Nat.eq_of_beq_eq_true k2
    exact ⟨c, hc, Nat.eq_of_beq_eq_true k0, Nat.eq_of_beq_eq_true k1, by omega, Nat.eq_of_beq_eq_true k3⟩
  rw [← c0', ← c1', ← c2', ← c3'] at n so
  refine ⟨c, hc, n, ?_⟩
  -- the budget
  have k := allL_iff.mp kC c hc
  unfold clsOK at k
  simp only [and2_iff] at k
  obtain ⟨b1, b2, ⟨t0, t1⟩, t2, t3⟩ := k
  rw [hN] at b1
  have b1 := hub_bud H dg h8 reg n b1
  have b2 : 3 * c.B ≤ c.B3 := Nat.le_of_ble_eq_true b2
  have b3 : ds T (pc T c0 R g P) ≤ c.B3 := b1.trans (by exact_mod_cast b2)
  have fs := far_sum (h := h) r C cl
  -- the vertices that do not touch the star
  have far : S.N - (1 + S.D + sumL w.w) ≤ (univ \ Near T h).card := by
    have a := near_card r d4 (h := h) (by
      by_contra q
      push_neg at q
      rw [filter_true_of_mem q] at mh
      omega)
    have b : sumL w.w = ∑ x ∈ T.nbr h, ((T.nbr x).card - 4) := cw fun x => x
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, b, hN, ← hD]
    omega
  have single (v) (hv : v ≠ h) : (S.s (cd T v) : ℝ) ≤ st T (pc T c0 R g P) v := by
    obtain ⟨q, hq, a⟩ := exL_iff (all_iff.mp cS _ (show cd T v < 4 by have := reg v hv; unfold cd; omega))
    obtain ⟨a1, a2⟩ := and2_iff.mp a
    have a2 : S.s (cd T v) ≤ q.s := Nat.le_of_ble_eq_true a2
    exact (Nat.cast_le.mpr a2).trans (sg_ok G B H (allL_iff.mp hS q hq) (by rw [ca, Nat.eq_of_beq_eq_true a1]))
  have key (l : ℕ) : gK S (3 * w.s) (S.N - (1 + S.D + sumL w.w)) (cnt (one4 0) w.w) (cnt (one4 1) w.w) (cnt (one4 2) w.w) (cnt (one4 3) w.w) l
      ≤ c.B3 + tot (fun i => l - S.s i) c.n0 c.n1 c.n2 c.n3 := by
    have g1 : gK S (3 * w.s) (S.N - (1 + S.D + sumL w.w)) (cnt (one4 0) w.w) (cnt (one4 1) w.w) (cnt (one4 2) w.w) (cnt (one4 3) w.w) l
        = 3 * w.s + l * (S.N - (1 + S.D + sumL w.w)) + tot (fun i => l - S.s i) (cnt (one4 0) w.w) (cnt (one4 1) w.w) (cnt (one4 2) w.w) (cnt (one4 3) w.w) := rfl
    rw [g1, tot_cnt _ w4, cw, ← so]
    have dj : Disjoint (univ \ Near T h) (T.nbr h) := disjoint_left.mpr fun v a b => (mem_sdiff.mp a).2 (near_1 (mem_nbr.mp b))
    have s1 : ∑ v ∈ univ \ Near T h, (l - S.s (cd T v)) + ∑ v ∈ T.nbr h, (l - S.s (cd T v)) ≤ ∑ v ∈ univ.erase h, (l - S.s (cd T v)) := by
      rw [← sum_union dj]
      refine sum_le_sum_of_subset fun v hv => mem_erase.mpr ⟨fun q => ?_, mem_univ _⟩
      rcases mem_union.mp hv with a | a
      · exact (mem_sdiff.mp a).2 (by rw [q]; exact near_h)
      · exact r.ne (mem_nbr.mp a) q.symm
    have s2 : (l * (univ \ Near T h).card : ℝ) ≤ ∑ v ∈ univ \ Near T h, st T (pc T c0 R g P) v + ((∑ v ∈ univ \ Near T h, (l - S.s (cd T v)) : ℕ) : ℝ) := by
      rw [Nat.cast_sum, ← sum_add_distrib, mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun v hv => ?_
      have a := single v fun q => (mem_sdiff.mp hv).2 (by rw [q]; exact near_h)
      have b : (l : ℝ) ≤ S.s (cd T v) + ((l - S.s (cd T v) : ℕ) : ℝ) := by exact_mod_cast (show l ≤ S.s (cd T v) + (l - S.s (cd T v)) by omega)
      linarith
    have s3 : l * (S.N - (1 + S.D + sumL w.w)) ≤ l * (univ \ Near T h).card := Nat.mul_le_mul_left l far
    have s3 := (Nat.cast_le (α := ℝ)).mpr s3
    have s1 := (Nat.cast_le (α := ℝ)).mpr s1
    have fin : ((3 * w.s + l * (S.N - (1 + S.D + sumL w.w)) + ∑ v ∈ T.nbr h, (l - S.s (cd T v)) : ℕ) : ℝ) ≤ ((c.B3 + ∑ v ∈ univ.erase h, (l - S.s (cd T v)) : ℕ) : ℝ) := by
      rw [Nat.cast_add] at s1
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul 3 w.s]
      rw [Nat.cast_mul l (univ \ Near T h).card] at s3
      push_cast at s1 s2 s3 ⊢
      linarith
    exact_mod_cast fin
  have three : 3 * w.s ≤ c.B3 := by
    have a : 0 ≤ ∑ v ∈ univ \ Near T h, st T (pc T c0 R g P) v := sum_nonneg fun v _ => st_nonneg C v
    have : ((3 * w.s : ℕ) : ℝ) ≤ c.B3 := by push_cast; linarith
    exact_mod_cast this
  have cnt_le (j : ℕ) (hj : j < 4) : cnt (one4 j) w.w ≤ num j := by
    rw [cw]
    have : ∑ x ∈ T.nbr h, one4 j (cd T x) = ((T.nbr h).filter fun x => cd T x = j).card := by
      rw [card_filter]
      refine sum_congr rfl fun x _ => ?_
      unfold one4
      cases q : Nat.beq (cd T x) j with
      | true => rw [if_pos (Nat.eq_of_beq_eq_true q)]
      | false => rw [if_neg (Nat.ne_of_beq_eq_false q)]
    rw [this]
    refine card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [ca, (mem_filter.mp hx).2]
  have k := allL_iff.mp (hL l' hl) w hw
  unfold hubW at k
  simp only [fast_force] at k
  have k := allL_iff.mp k c hc
  simp only [or2_iff] at k
  have th {l x : ℕ} (a : tK S c l x = true) (b : Nat.blt x (gK S (3 * w.s) (S.N - (1 + S.D + sumL w.w)) (cnt (one4 0) w.w) (cnt (one4 1) w.w) (cnt (one4 2) w.w) (cnt (one4 3) w.w) l) = true) : False := by
    have a : c.B3 + tot (fun i => l - S.s i) c.n0 c.n1 c.n2 c.n3 ≤ x := Nat.le_of_ble_eq_true a
    exact absurd (key l) (not_le.mpr (lt_of_le_of_lt a (Nat.le_of_ble_eq_true b)))
  rcases k with k | ((k | k) | (k | k)) | (((k | k) | (k | k)) | k)
  · exact absurd three (not_le.mpr (Nat.le_of_ble_eq_true k))
  · exact absurd (cnt_le 0 (by norm_num)) (not_le.mpr (c0' ▸ Nat.le_of_ble_eq_true k))
  · exact absurd (cnt_le 1 (by norm_num)) (not_le.mpr (c1' ▸ Nat.le_of_ble_eq_true k))
  · exact absurd (cnt_le 2 (by norm_num)) (not_le.mpr (c2' ▸ Nat.le_of_ble_eq_true k))
  · exact absurd (cnt_le 3 (by norm_num)) (not_le.mpr (c3' ▸ Nat.le_of_ble_eq_true k))
  · exact (th t0 k).elim
  · exact (th t1 k).elim
  · exact (th t2 k).elim
  · exact (th t3 k).elim
  · obtain ⟨x, hx, k⟩ := exL_iff k
    unfold eqW at k
    simp only [and2_iff] at k
    obtain ⟨a1, a2, a3⟩ := k
    have a1 : x.length = S.D := by rw [← len_eq]; exact Nat.eq_of_beq_eq_true a1
    have wl : w.w.length = S.D := by rw [← tn.perm.length_eq, wd_len, hD]
    obtain rfl : x = w.w := cod_inj (by rw [a1, wl]) (small4_iff a2) w4 (Nat.eq_of_beq_eq_true a3)
    -- the neighbour before `u0`
    have e2 := r.rev e0
    have t := r.corner e2
    have e3 : T.edge h (T.turn u0 h) := t.uy
    have e4 : T.turn h (T.turn u0 h) = u0 := t.b.next
    refine ⟨_, e3, _, hx, ?_⟩
    rw [word_low r d4 e3, e4]
    exact turn_imgs tn (by omega)
end Tammes.Star
