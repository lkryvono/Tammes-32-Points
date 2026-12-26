import Tammes.StarRow
import Tammes.WideFound

/-! # Mirror images and turns of a star (worker E)

The cost of a face and the cost of a star with its second ring do not change in the mirror image `Wide.flip T`; the word of a star is read from the mirror image in the other direction. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas StarK

variable {nv : ℕ} {T : Atlas nv} {c0 : ℝ} {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → V} {P : Pm} {q e : ℤ}

theorem flip_nbr (v : Fin nv) : (Wide.flip T).nbr v = T.nbr v := rfl
theorem flip_mark : mark (Wide.flip T) = mark T := rfl

theorem Hyp.flip (H : Hyp T c0 Y R g q e (mark T)) : Hyp (Wide.flip T) c0 Y (fun x u => R u x) (fun x u => g u x) q e (mark (Wide.flip T)) where
  r := Wide.flip_regular H.r H.r.pure
  M := by have := H.M.flip H.r; rwa [← Wide.flip_eq H.r] at this
  s := H.s
  c1 := H.c1
  q0 := H.q0
  e0 := H.e0
  l0 := H.l0
  l1 := H.l1

/-- the cost in the mirror image -/
theorem cost_flip (H : Hyp T c0 Y R g q e (mark T)) {x u : Fin nv} (k : T.edge x u) :
    pc (Wide.flip T) c0 (fun x u => R u x) (fun x u => g u x) P x u = pc T c0 R g P u x := by
  have r := H.r
  have t := r.corner (r.rev k)
  -- the face on the left of `u → x` is `u, x, y`; in the mirror image it is on the left of `x → u`
  have h1 : (Wide.flip T).turn x u = T.turn u x := rfl
  have e1 : (Wide.flip T).turn u (T.turn u x) = x := t.c.next
  have e2 : (Wide.flip T).turn (T.turn u x) x = u := t.b.next
  have e3 : T.turn x (T.turn u x) = u := t.b.next
  have e4 : T.turn (T.turn u x) u = x := t.c.next
  have ex (a b : Fin nv) : xx c0 (fun x u => R u x) (fun x u => g u x) a b = xx c0 R g b a := rfl
  have o (a b : Fin nv) : oo (fun x u => R u x) (fun x u => g u x) a b = oo R g b a := rfl
  unfold pc cost shr kap
  simp only [h1, e1, e2, e3, e4, flip_mark, o, ex]
  ring

variable {p : Fin nv → Fin nv → ℝ}
theorem st_flip (r : T.Regular) (c : Cost T p) {p' : Fin nv → Fin nv → ℝ} (h : ∀ x u, T.edge x u → p' x u = p u x) (v : Fin nv) : st (Wide.flip T) p' v = st T p v := by
  rw [← st_rev r c.rot v]
  exact sum_congr rfl fun x hx => h _ _ (mem_nbr.mp hx)
theorem Rs_flip (r : T.Regular) (c : Cost T p) {p' : Fin nv → Fin nv → ℝ} (h : ∀ x u, T.edge x u → p' x u = p u x) (v : Fin nv) : Rs (Wide.flip T) p' v = Rs T p v := by
  unfold Rs
  rw [st_flip r c h]
  congr 1
  show ∑ x ∈ T.nbr v, (st (Wide.flip T) p' x - p' (T.turn x v) x) = _
  rw [sum_sub_distrib, sum_sub_distrib]
  congr 1
  · exact sum_congr rfl fun x _ => st_flip r c h x
  · rw [← nbr_next r v fun x => p' (T.turn x v) x]
    refine sum_congr rfl fun x hx => ?_
    have t := r.corner (mem_nbr.mp hx)
    show p' (T.turn (T.turn v x) v) (T.turn v x) = _
    rw [t.c.next]; exact h _ _ t.uy

/-! ### Words -/
/-- the code of the degree -/
def cd (T : Atlas nv) (v : Fin nv) : ℕ := (T.nbr v).card - 4
/-- the codes of the neighbours of `v` from `u` on, in the order of `turn` -/
def wd (T : Atlas nv) (v u : Fin nv) : List ℕ := (List.range (T.nbr v).card).map fun i => cd T (lk T v u i)
@[simp] theorem wd_len (v u : Fin nv) : (wd T v u).length = (T.nbr v).card := by simp [wd]
theorem wd_eq (v u : Fin nv) : wd T v u = ((Wide.flip T).word v u).map (· - 4) := by
  unfold wd Atlas.word; rw [List.map_map]; rfl
theorem wd_rotate (r : T.Regular) {v u : Fin nv} (e : T.edge v u) (k : ℕ) : wd T v (lk T v u k) = (wd T v u).rotate k := by
  rw [wd_eq, wd_eq, ← List.map_rotate]
  exact congrArg _ (Wide.word_rotate (T := Wide.flip T) (Wide.flip_regular r r.pure) e k)
/-- a word of the mirror image is a word in the other direction -/
theorem wd_flip (r : T.Regular) {v u : Fin nv} (e : T.edge v u) : wd (Wide.flip T) v u = (wd T v (T.turn v u)).reverse := by
  rw [wd_eq, wd_eq, ← List.map_reverse]
  have := Wide.word_flip (T := Wide.flip T) (v := v) (u := u) (Wide.flip_regular r r.pure).pure (Wide.flip_regular r r.pure) e
  exact congrArg _ this
theorem wd_word {v u : Fin nv} (h4 : ∀ v, 4 ≤ (T.nbr v).card) {w : List ℕ} (h : wd T v u = w) : Word T v u w := by
  subst h
  refine ⟨(wd_len v u).symm, fun i hi => ?_⟩
  rw [List.getD_eq_getElem _ _ hi]
  simp only [wd, cd, List.getElem_map, List.getElem_range]
  exact (Nat.sub_add_cancel (h4 _)).symm

/-- **A bound for one word is a bound for all its turns, in both directions.** -/
theorem ring_turn {s : ℝ} {w : List ℕ} {v u : Fin nv} (H : Hyp T c0 Y R g P.q P.e (mark T)) (h4 : ∀ v, 4 ≤ (T.nbr v).card) (C : Cost T (pc T c0 R g P))
    (h : ∀ (T : Atlas nv) (R g : Fin nv → Fin nv → ℝ), Hyp T c0 Y R g P.q P.e (mark T) → ∀ v u, T.edge v u → Word T v u w → s ≤ Rs T (pc T c0 R g P) v)
    (e : T.edge v u) {k : ℕ} (z : wd T v u = w.rotate k ∨ wd T v u = w.reverse.rotate k) : s ≤ Rs T (pc T c0 R g P) v := by
  have key : ∀ w' : List ℕ, wd T v u = w'.rotate k → ∃ u', T.edge v u' ∧ wd T v u' = w' := by
    intro w' z
    have l : w'.length = (T.nbr v).card := by rw [← wd_len v u, z, List.length_rotate]
    have p0 : 0 < (T.nbr v).card := by have := h4 v; omega
    refine ⟨lk T v u ((T.nbr v).card - k % (T.nbr v).card), lk_edge H.r e _, ?_⟩
    rw [wd_rotate H.r e, z, List.rotate_rotate, ← List.rotate_mod, ← l]
    have := Nat.mod_lt k (show 0 < w'.length by omega)
    have h0 : (k + (w'.length - k % w'.length)) % w'.length = 0 := by
      have a := Nat.mod_add_div k w'.length
      have b : k + (w'.length - k % w'.length) = w'.length * (k / w'.length + 1) := by rw [Nat.mul_add]; omega
      rw [b]; exact Nat.mul_mod_right _ _
    rw [h0, List.rotate_zero]
  rcases z with z | z
  · obtain ⟨u', e', z⟩ := key _ z
    exact h T R g H v u' e' (wd_word h4 z)
  · obtain ⟨u', e', z⟩ := key _ z
    -- the neighbour before `u'`
    have e2 := H.r.rev e'
    have t := (H.r.corner e2)
    have a : T.edge v (T.turn u' v) := t.uy
    have n : T.turn v (T.turn u' v) = u' := t.b.next
    have f := wd_flip H.r a
    rw [n, z, List.reverse_reverse] at f
    have := h (Wide.flip T) _ _ H.flip v _ a (wd_word (T := Wide.flip T) h4 f)
    rwa [Rs_flip H.r C (fun x u k => cost_flip H k)] at this

end Tammes.Star
