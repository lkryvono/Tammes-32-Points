import Tammes.StarCls

/-! # A star has two neighbours that do not have degree 4 (worker E)

If all neighbours of `v` but at most one have degree 4, all of them have degree 4 and the second ring is one vertex; then there are at most 9 vertices. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas

variable {nv : ℕ} {T : Atlas nv}

theorem mixed_of (r : T.Regular) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (link : Linked (relation T) (support (relation T))) (big : 9 < nv) : Mixed T := by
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
  omega

end Tammes.Star
