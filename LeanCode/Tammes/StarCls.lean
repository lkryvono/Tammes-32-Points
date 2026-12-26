import Tammes.StarCov
import Tammes.WideFaceStar

/-! # The prices of the stars of one class (worker E)

`leaf_ok`: the inequality of one word, `cls_ok`: the prices of all stars add up to at most the budget, `cls_none`: a class that is excluded. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
open FaceK (force and2)
open CertK (and2_iff fast_force all_iff)

variable {nv : ℕ} {T : Atlas nv} {p : Fin nv → Fin nv → ℝ}

/-! ### Folds over a word -/
section
variable (F : ℕ → ℕ)
theorem cnt_map (f : ℕ → ℕ) : ∀ n k, cnt f ((List.range n).map fun i => F (k + i)) = ∑ i ∈ range n, f (F (k + i))
  | 0, k => rfl
  | n + 1, k => by
    have h := cnt_map f n (k + 1)
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, sum_range_succ']
    have e : cnt f (F (k + 0) :: (List.range n).map ((fun i => F (k + i)) ∘ Nat.succ)) = f (F (k + 0)) + cnt f ((List.range n).map ((fun i => F (k + i)) ∘ Nat.succ)) := rfl
    rw [e, show ((fun i => F (k + i)) ∘ Nat.succ) = fun i => F (k + 1 + i) from funext fun i => by simp only [Function.comp]; congr 1; omega, h, Nat.add_comm]
    congr 1; exact sum_congr rfl fun i _ => by rw [show k + 1 + i = k + (i + 1) by omega]
theorem sp_map (f : ℕ → ℕ → ℕ) : ∀ n k, sp f ((List.range n).map fun i => F (k + 1 + i)) (F k) = ∑ i ∈ range n, f (F (k + i)) (F (k + i + 1))
  | 0, k => rfl
  | n + 1, k => by
    have h := sp_map f n (k + 1)
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, sum_range_succ']
    have e : sp f (F (k + 1 + 0) :: (List.range n).map ((fun i => F (k + 1 + i)) ∘ Nat.succ)) (F k) = f (F k) (F (k + 1 + 0)) + sp f ((List.range n).map ((fun i => F (k + 1 + i)) ∘ Nat.succ)) (F (k + 1 + 0)) := rfl
    rw [e, show ((fun i => F (k + 1 + i)) ∘ Nat.succ) = fun i => F (k + 1 + 1 + i) from funext fun i => by simp only [Function.comp]; congr 1; omega, Nat.add_zero, h, Nat.add_comm]
    congr 1; exact sum_congr rfl fun i _ => by rw [show k + 1 + i = k + (i + 1) by omega]
theorem mn_le (f : ℕ → ℕ → ℕ → ℕ → ℕ) : ∀ n k m, mn f ((List.range n).map fun i => F (k + 3 + i)) (F k) (F (k + 1)) (F (k + 2)) m ≤ m ∧
    ∀ i < n, mn f ((List.range n).map fun i => F (k + 3 + i)) (F k) (F (k + 1)) (F (k + 2)) m ≤ f (F (k + i)) (F (k + i + 1)) (F (k + i + 2)) (F (k + i + 3))
  | 0, k, m => ⟨le_rfl, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | n + 1, k, m => by
    have e : mn f ((List.range (n + 1)).map fun i => F (k + 3 + i)) (F k) (F (k + 1)) (F (k + 2)) m
        = mn f ((List.range n).map fun i => F (k + 1 + 3 + i)) (F (k + 1)) (F (k + 1 + 1)) (F (k + 1 + 2)) (if f (F k) (F (k + 1)) (F (k + 2)) (F (k + 3)) ≤ m then f (F k) (F (k + 1)) (F (k + 2)) (F (k + 3)) else m) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      have e : mn f (F (k + 3 + 0) :: (List.range n).map ((fun i => F (k + 3 + i)) ∘ Nat.succ)) (F k) (F (k + 1)) (F (k + 2)) m = force (f (F k) (F (k + 1)) (F (k + 2)) (F (k + 3 + 0))) fun v =>
        Bool.rec (motive := fun _ => ℕ) (mn f ((List.range n).map ((fun i => F (k + 3 + i)) ∘ Nat.succ)) (F (k + 1)) (F (k + 2)) (F (k + 3 + 0)) m)
          (mn f ((List.range n).map ((fun i => F (k + 3 + i)) ∘ Nat.succ)) (F (k + 1)) (F (k + 2)) (F (k + 3 + 0)) v) (Nat.ble v m) := rfl
      rw [e, fast_force, show ((fun i => F (k + 3 + i)) ∘ Nat.succ) = fun i => F (k + 1 + 3 + i) from funext fun i => by simp only [Function.comp]; congr 1; omega, Nat.add_zero]
      cases b : Nat.ble (f (F k) (F (k + 1)) (F (k + 2)) (F (k + 3))) m with
      | true => rw [if_pos (Nat.le_of_ble_eq_true b)]
      | false => rw [if_neg fun h => by rw [Nat.ble_eq_true_of_le h] at b; exact absurd b (by simp)]
    rw [e]
    set z := if f (F k) (F (k + 1)) (F (k + 2)) (F (k + 3)) ≤ m then f (F k) (F (k + 1)) (F (k + 2)) (F (k + 3)) else m with hz
    obtain ⟨h1, h2⟩ := mn_le f n (k + 1) z
    have z1 : z ≤ m ∧ z ≤ f (F k) (F (k + 1)) (F (k + 2)) (F (k + 3)) := by rw [hz]; split_ifs <;> omega
    refine ⟨h1.trans z1.1, fun i hi => ?_⟩
    rcases i with _ | i
    · exact h1.trans z1.2
    · have := h2 i (by omega)
      rwa [show k + 1 + i = k + (i + 1) by omega] at this
theorem app_eq : ∀ l m : List ℕ, app l m = l ++ m
  | [], _ => rfl
  | a :: l, m => congrArg (a :: ·) (app_eq l m)
end

theorem orT_or {a b : Bool} (h : orT a b = true) : a = true ∨ b = true := by cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

/-! ### The multipliers of a class -/
namespace Mul
variable (T) (M : Mu)
def g (v : Fin nv) : ℝ := 2 * (f64 M.h (cd T v) : ℕ)
def l (v x : Fin nv) : ℝ := (f64 M.l (4 * cd T v + cd T x) : ℕ)
def u (v x y : Fin nv) : ℝ := (f64 M.u (16 * cd T v + (4 * cd T x + cd T y)) : ℕ) - 1099511627776
def w (v x y : Fin nv) : ℝ := (f64 M.w (16 * cd T v + (4 * cd T x + cd T y)) : ℕ) - 1099511627776
end Mul
variable {v u : Fin nv}
/-- the term of the star of `v` for the multipliers `M` -/
def Et (T : Atlas nv) (p : Fin nv → Fin nv → ℝ) (M : Mu) (v : Fin nv) : ℝ := Ev T p M.K M.B (Mul.g T M) (Mul.l T M) (Mul.u T M) (Mul.w T M) v

theorem Et_sum (r : T.Regular) (c : Cost T p) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) {M : Mu} (h : M.ok = true) : ∑ v, Et T p M v = M.K * ds T p := by
  have cl (v) : cd T v < 4 := by have := reg v; unfold cd; omega
  have h (a b : Fin nv) := and2_iff.mp (all_iff.mp (all_iff.mp h _ (cl a)) _ (cl b))
  refine sum_Ev r c (fun v x => ?_) (fun x y z _ => ?_) (fun x y z _ => ?_)
  · have := Nat.eq_of_beq_eq_true (h v x).1
    exact congrArg Nat.cast this
  · have := Nat.eq_of_beq_eq_true (and2_iff.mp (all_iff.mp (h x y).2 _ (cl z))).1
    have : f64 M.u (16 * cd T x + (4 * cd T y + cd T z)) + (f64 M.u (16 * cd T y + (4 * cd T z + cd T x)) + f64 M.u (16 * cd T z + (4 * cd T x + cd T y))) = 3298534883328 := this
    have : ((f64 M.u (16 * cd T x + (4 * cd T y + cd T z)) + (f64 M.u (16 * cd T y + (4 * cd T z + cd T x)) + f64 M.u (16 * cd T z + (4 * cd T x + cd T y))) : ℕ) : ℝ) = 3298534883328 := by rw [this]; norm_num
    push_cast at this
    unfold Mul.u; linarith
  · have := Nat.eq_of_beq_eq_true (and2_iff.mp (all_iff.mp (h x y).2 _ (cl z))).2
    have : f64 M.w (16 * cd T x + (4 * cd T y + cd T z)) + (f64 M.w (16 * cd T y + (4 * cd T z + cd T x)) + f64 M.w (16 * cd T z + (4 * cd T x + cd T y))) = 3298534883328 := this
    have : ((f64 M.w (16 * cd T x + (4 * cd T y + cd T z)) + (f64 M.w (16 * cd T y + (4 * cd T z + cd T x)) + f64 M.w (16 * cd T z + (4 * cd T x + cd T y))) : ℕ) : ℝ) = 3298534883328 := by rw [this]; norm_num
    push_cast at this
    unfold Mul.w; linarith

/-- sums over the neighbours as sums over the word -/
theorem cnt_wd (r : T.Regular) (e : T.edge v u) (f : ℕ → ℕ) : ((cnt f (wd T v u) : ℕ) : ℝ) = ∑ x ∈ T.nbr v, (f (cd T x) : ℝ) := by
  have := cnt_map (fun i => cd T (lk T v u i)) f (T.nbr v).card 0
  simp only [Nat.zero_add] at this
  rw [sum_lk r e, wd, this]; push_cast; rfl

theorem rec_pos {a b : Bool} : ∀ {n : ℕ}, n ≠ 0 → (Nat.rec (motive := fun _ => Bool) a (fun _ _ => b) n) = b
  | 0, h => absurd rfl h
  | _ + 1, _ => rfl
variable {V : Vl} {M : Mu}
/-- **One cost in the inequality of a word** -/
theorem comp_ok (r : T.Regular) (c : Cost T p) (H : VOk V T p) (e : T.edge v u) (hB : ds T p ≤ 3 * M.B) {a b k : ℕ} {l : List ℕ} (hw : wd T v u = a :: b :: k :: l) {R : ℕ} (hR : (R : ℝ) ≤ Rs T p v)
    {x y : ℕ} {f : ℕ → ℕ → Bool} (h : comp V M (cd T v) (T.nbr v).card a b k l (wd T v u) R x y f = true) :
    ∃ x' y' : ℕ, f x' y' = true ∧ (x' : ℝ) - y' ≤ x - y + M.lam * Et T p M v := by
  unfold comp at h
  rcases Nat.eq_zero_or_pos M.lam with eM | eM
  · rw [eM] at h ⊢; exact ⟨x, y, h, by simp⟩
  · rw [rec_pos (by omega)] at h
    simp only [fast_force] at h
    set F : ℕ → ℕ := fun i => cd T (lk T v u i) with hF
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ (T.nbr v).card from r.degree v)
    have per (i : ℕ) : F (n + 3 + i) = F i := by show cd T (lk T v u _) = _; rw [← hn, Nat.add_comm, lk_card r e]
    have ew : wd T v u = F 0 :: F 1 :: F 2 :: (List.range n).map fun i => F (3 + i) := by
      show (List.range (T.nbr v).card).map F = _
      rw [hn, List.range_succ_eq_map, List.range_succ_eq_map, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map]
      refine congrArg _ (congrArg _ (congrArg _ (List.map_congr_left fun i _ => ?_)))
      simp only [Function.comp]; congr 1; omega
    rw [ew] at hw
    obtain ⟨rfl, rfl, rfl, rfl⟩ : F 0 = a ∧ F 1 = b ∧ F 2 = k ∧ ((List.range n).map fun i => F (3 + i)) = l := by simpa using hw
    have e3 : app ((List.range n).map fun i => F (3 + i)) [F 0, F 1, F 2] = (List.range (T.nbr v).card).map fun i => F (0 + 3 + i) := by
      rw [app_eq, hn, List.range_add, List.map_append, List.map_map]
      refine congrArg₂ _ (List.map_congr_left fun i _ => by rw [Nat.zero_add]) ?_
      simp only [List.range_succ_eq_map, List.range_zero, List.map_nil, List.map_cons, Function.comp, Nat.zero_add]
      have q0 := per 0; have q1 := per 1; have q2 := per 2
      rw [show 3 + (n + 0) = n + 3 + 0 by ring, show 3 + (n + Nat.succ 0) = n + 3 + 1 by ring, show 3 + (n + (Nat.succ (Nat.succ 0))) = n + 3 + 2 by ring, q0, q1, q2]
    have e1 : F 1 :: F 2 :: app ((List.range n).map fun i => F (3 + i)) [F 0] = (List.range (T.nbr v).card).map fun i => F (0 + 1 + i) := by
      rw [app_eq, hn, show n + 3 = n + 1 + 1 + 1 by ring, List.range_succ_eq_map, List.range_succ_eq_map, List.range_succ]
      simp only [List.map_cons, List.map_map, List.map_append, List.map_nil]
      refine congrArg _ (congrArg _ (congrArg₂ _ (List.map_congr_left fun i _ => ?_) ?_))
      · simp only [Function.comp]; congr 1; omega
      · show [F 0] = [F (0 + 1 + Nat.succ (Nat.succ n))]
        rw [show 0 + 1 + Nat.succ (Nat.succ n) = n + 3 + 0 by omega, per 0]
    have sP := sp_map F (fun a b => f64 M.w (Nat.add (Nat.mul 16 (cd T v)) (Nat.add (Nat.mul 4 a) b))) (T.nbr v).card 0
    have mN := (mn_le F (M.cor (cd T v)) (T.nbr v).card 0 1208925819614629174706176).2
    rw [← e1] at sP
    rw [← e3] at mN
    simp only [Nat.zero_add] at sP mN
    rw [sP] at h
    set m := mn (M.cor (cd T v)) (app ((List.range n).map fun i => F (3 + i)) [F 0, F 1, F 2]) (F 0) (F 1) (F 2) 1208925819614629174706176 with hm
    set D := (T.nbr v).card with hD
    -- the two sums over the letters
    have s1 := cnt_wd r e fun x => Nat.mul 2 (Nat.add (f64 M.h x) (f64 M.l (Nat.add (Nat.mul 4 (cd T v)) x)))
    have s2 := cnt_wd r e fun x => force (Nat.add (Nat.mul 4 (cd T v)) x) fun i => Nat.mul (f64 M.l i) (f64 V.D i)
    set q1 := cnt (fun x => Nat.mul 2 (Nat.add (f64 M.h x) (f64 M.l (Nat.add (Nat.mul 4 (cd T v)) x)))) (wd T v u)
    set q2 := cnt (fun x => force (Nat.add (Nat.mul 4 (cd T v)) x) fun i => Nat.mul (f64 M.l i) (f64 V.D i)) (wd T v u)
    have s1 : (q1 : ℝ) = ∑ x ∈ T.nbr v, (Mul.g T M x + 2 * Mul.l T M v x) := by
      rw [s1]; refine sum_congr rfl fun x _ => ?_
      show ((2 * (f64 M.h (cd T x) + f64 M.l (4 * cd T v + cd T x)) : ℕ) : ℝ) = _
      unfold Mul.g Mul.l; push_cast; ring
    have s2 : (q2 : ℝ) = ∑ x ∈ T.nbr v, Mul.l T M v x * (f64 V.D (4 * cd T v + cd T x) : ℕ) := by
      rw [s2]; refine sum_congr rfl fun x _ => ?_
      rw [fast_force]
      show ((f64 M.l (4 * cd T v + cd T x) * f64 V.D (4 * cd T v + cd T x) : ℕ) : ℝ) = _
      unfold Mul.l; push_cast; ring
    set q3 := ∑ i ∈ range D, f64 M.w (Nat.add (Nat.mul 16 (cd T v)) (Nat.add (Nat.mul 4 (F i)) (F (i + 1))))
    have s3 : (q3 : ℝ) - D * 1099511627776 = ∑ x ∈ T.nbr v, Mul.w T M v x (T.turn v x) := by
      rw [sum_lk r e]
      show _ = ∑ i ∈ range D, _
      have : ∀ i ∈ range D, Mul.w T M v (lk T v u i) (T.turn v (lk T v u i)) = (f64 M.w (Nat.add (Nat.mul 16 (cd T v)) (Nat.add (Nat.mul 4 (F i)) (F (i + 1)))) : ℕ) - 1099511627776 := fun i _ => by
        rw [← lk_succ]; rfl
      rw [sum_congr rfl this, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← Nat.cast_sum]
    -- the inequality of the star
    have key := Ev_ge (K := M.K) (B := M.B) (g := Mul.g T M) (l := Mul.l T M) (u := Mul.u T M) (w := Mul.w T M) (v := v) (R := R) (L := (f64 V.L (cd T v) : ℕ))
      (hm := (M.K + Mul.g T M v + m) - (1099511627776 + q1)) (D := fun x => (f64 V.D (4 * cd T v + cd T x) : ℕ))
      (S := if (0 : ℝ) ≤ (M.K + Mul.g T M v + m) - (1099511627776 + q1) then ((M.K + Mul.g T M v + m) - (1099511627776 + q1)) * (f64 V.L (cd T v) : ℕ) else ((M.K + Mul.g T M v + m) - (1099511627776 + q1)) * M.B)
      c (by unfold Mul.g; positivity) (fun x _ => by unfold Mul.l; positivity) hR (fun x hx => H.D v x (mem_nbr.mp hx)) (fun x hx => by
        -- the corner between `x` and the next neighbour
        obtain ⟨i, hi, rfl⟩ : ∃ i < D, x = lk T v u (i + 1) := by
          have hx : x ∈ (range D).image (lk T v u) := by
            rw [show (range D).image (lk T v u) = T.nbr v from ringAt_image (T := Wide.flip T) (Wide.flip_regular r r.pure) e]; exact hx
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
          have hj := mem_range.mp hj
          rcases j with _ | j
          · exact ⟨n + 2, by omega, by rw [show n + 2 + 1 = 0 + D by omega, hD, lk_card r e]⟩
          · exact ⟨j, by omega, rfl⟩
        have := mN i hi
        have t1 : T.turn (lk T v u (i + 1)) v = lk T v u i := by rw [lk_succ]; exact (r.corner (lk_edge r e i)).c.next
        have t2 : T.turn v (lk T v u (i + 1)) = lk T v u (i + 2) := (lk_succ (i + 1)).symm
        have t3 : T.turn v (lk T v u (i + 2)) = lk T v u (i + 3) := (lk_succ (i + 2)).symm
        have this : (m : ℝ) ≤ ((f64 M.h (F i) + f64 M.h (F (i + 3)) + (f64 M.l (4 * cd T v + F (i + 1)) + f64 M.l (4 * cd T v + F (i + 2)) + f64 M.u (16 * cd T v + (4 * F (i + 1) + F (i + 2)))) : ℕ) : ℝ) := Nat.cast_le.mpr this
        push_cast at this
        unfold Hc
        rw [t1, t2, t3, ← s1]
        have g1 : Mul.g T M (lk T v u i) = 2 * (f64 M.h (F i) : ℕ) := rfl
        have g2 : Mul.g T M (lk T v u (i + 3)) = 2 * (f64 M.h (F (i + 3)) : ℕ) := rfl
        have g3 : Mul.l T M v (lk T v u (i + 1)) = (f64 M.l (4 * cd T v + F (i + 1)) : ℕ) := rfl
        have g4 : Mul.l T M v (lk T v u (i + 2)) = (f64 M.l (4 * cd T v + F (i + 2)) : ℕ) := rfl
        have g5 : Mul.u T M v (lk T v u (i + 1)) (lk T v u (i + 2)) = (f64 M.u (16 * cd T v + (4 * F (i + 1) + F (i + 2))) : ℕ) - 1099511627776 := rfl
        rw [g1, g2, g3, g4, g5]; linarith)
      (by split_ifs <;> exact le_rfl) (H.L v) (by have := st_le r c v; linarith)
    rw [sum_add_distrib, ← s2, ← mul_sum, ← s3] at key
    have key : Mul.g T M v * R + (q2 + M.B * (q3 - D * 1099511627776)) + _ ≤ Et T p M v := key
    have lam0 : (0 : ℝ) ≤ M.lam := Nat.cast_nonneg _
    have gv : Mul.g T M v = 2 * (f64 M.h (cd T v) : ℕ) := rfl
    have key := mul_le_mul_of_nonneg_left key lam0
    set EP := Nat.add (Nat.add M.K (Nat.mul 2 (f64 M.h (cd T v)))) m
    set EQ := Nat.add oz q1
    have eP : (EP : ℝ) = M.K + Mul.g T M v + m := by show ((M.K + 2 * f64 M.h (cd T v) + m : ℕ) : ℝ) = _; rw [gv]; push_cast; ring
    have eQ : (EQ : ℝ) = 1099511627776 + q1 := by show ((1099511627776 + q1 : ℕ) : ℝ) = _; push_cast; ring
    rw [← eP, ← eQ] at key
    set EX := Nat.add x (Nat.mul M.lam (Nat.add (Nat.add (Nat.mul (Nat.mul 2 (f64 M.h (cd T v))) R) q2) (Nat.mul M.B q3)))
    set EY := Nat.add y (Nat.mul M.lam (Nat.mul M.B (Nat.mul D oz)))
    have eX : (EX : ℝ) = x + M.lam * (Mul.g T M v * R + q2 + M.B * q3) := by show ((x + M.lam * (2 * f64 M.h (cd T v) * R + q2 + M.B * q3) : ℕ) : ℝ) = _; rw [gv]; push_cast; ring
    have eY : (EY : ℝ) = y + M.lam * (M.B * (D * 1099511627776)) := by show ((y + M.lam * (M.B * (D * 1099511627776)) : ℕ) : ℝ) = _; push_cast; ring
    cases b : Nat.ble EQ EP with
    | true =>
      rw [b] at h
      have b : EQ ≤ EP := Nat.le_of_ble_eq_true b
      refine ⟨_, _, h, ?_⟩
      have z : ((Nat.add EX (Nat.mul M.lam (Nat.mul (Nat.sub EP EQ) (f64 V.L (cd T v)))) : ℕ) : ℝ) = EX + M.lam * ((EP - EQ) * (f64 V.L (cd T v) : ℕ)) := by
        show ((EX + M.lam * ((EP - EQ) * f64 V.L (cd T v)) : ℕ) : ℝ) = _; push_cast [Nat.cast_sub b]; ring
      have b2 : (0 : ℝ) ≤ (EP : ℝ) - (EQ : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr b)
      rw [if_pos b2] at key
      have fin : ((Nat.add EX (Nat.mul M.lam (Nat.mul (Nat.sub EP EQ) (f64 V.L (cd T v)))) : ℕ) : ℝ) - (EY : ℝ) ≤ x - y + M.lam * Et T p M v := by rw [z, eX, eY]; linarith
      exact fin
    | false =>
      rw [b] at h
      have b : ¬ EQ ≤ EP := fun h => by rw [Nat.ble_eq_true_of_le h] at b; exact absurd b (by simp)
      have b' : EP ≤ EQ := by omega
      refine ⟨_, _, h, ?_⟩
      have z : ((Nat.add EY (Nat.mul M.lam (Nat.mul (Nat.sub EQ EP) M.B)) : ℕ) : ℝ) = EY + M.lam * ((EQ - EP) * M.B) := by
        show ((EY + M.lam * ((EQ - EP) * M.B) : ℕ) : ℝ) = _; push_cast [Nat.cast_sub b']; ring
      have b2 : ¬ (0 : ℝ) ≤ (EP : ℝ) - (EQ : ℝ) := fun k => b (Nat.cast_le.mp (sub_nonneg.mp k))
      rw [if_neg b2] at key
      have fin : (EX : ℝ) - ((Nat.add EY (Nat.mul M.lam (Nat.mul (Nat.sub EQ EP) M.B)) : ℕ) : ℝ) ≤ x - y + M.lam * Et T p M v := by rw [z, eX, eY]; linarith
      exact fin

/-! ### One word -/
/-- a vertex has at least two neighbours that do not have degree 4 -/
def Mixed (T : Atlas nv) : Prop := ∀ v, ((T.nbr v).filter fun x => (T.nbr x).card = 4).card + 1 < (T.nbr v).card

theorem no_imp (r : T.Regular) (c : Cost T p) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (H : VOk V T p) (e : T.edge v u) {B t R : ℕ} (hB : ds T p ≤ 3 * B)
    (ht : (t : ℝ) = ∑ x, (f64 V.L (cd T x) : ℝ)) (hR : (R : ℝ) ≤ Rs T p v) : imp V B t (cd T v) R (wd T v u) ≠ true := by
  intro h
  unfold imp at h
  cases b : Nat.blt B R with
  | true =>
    have b : B < R := Nat.le_of_ble_eq_true b
    have := Rs_le r c cl v
    have : (B : ℝ) < R := Nat.cast_lt.mpr b
    linarith
  | false =>
    rw [b] at h
    have h : 3 * B + cnt (f64 V.L) (wd T v u) < R + f64 V.L (cd T v) + t := Nat.le_of_ble_eq_true h
    have h : ((3 * B + cnt (f64 V.L) (wd T v u) : ℕ) : ℝ) < ((R + f64 V.L (cd T v) + t : ℕ) : ℝ) := Nat.cast_lt.mpr h
    have k := ring_test r c H.L hR
    push_cast at h
    rw [cnt_wd r e] at h
    linarith

variable {C : Cl} {p0 p1 : Fin nv → Fin nv → ℝ}
/-- **The inequality of a word** -/
theorem leaf_ok (r : T.Regular) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (c0 : Cost T p0) (c1 : Cost T p1)
    (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (mx : Mixed T) (H0 : VOk C.V0 T p0) (H1 : VOk C.V1 T p1)
    (B0 : ds T p0 ≤ 3 * C.M0.B) (B1 : ds T p1 ≤ 3 * C.M1.B) (t0 : (C.t0 : ℝ) = ∑ x, (f64 C.V0.L (cd T x) : ℝ)) (t1 : (C.t1 : ℝ) = ∑ x, (f64 C.V1.L (cd T x) : ℝ))
    {e : ℕ → ℕ} (k : T.edge v u) (h : leaf C e (cd T v) (cd T v + 4) (wd T v u) = true) :
    (fw C.P (cd T v) : ℝ) + C.Z * e (num5 (wd T v u) 0) ≤ C.M0.lam * Et T p0 C.M0 v + C.M1.lam * Et T p1 C.M1 v + fw C.N (cd T v) ∧
    (fw C.P (cd T v) : ℝ) + C.Z * e (num5r (wd T v u)) ≤ C.M0.lam * Et T p0 C.M0 v + C.M1.lam * Et T p1 C.M1 v + fw C.N (cd T v) := by
  have hD : cd T v + 4 = (T.nbr v).card := by have := reg v; unfold cd; omega
  rw [hD] at h
  unfold leaf at h
  simp only [fast_force] at h
  rcases orT_or h with h | h
  · -- too many neighbours of degree 4
    exfalso
    have h : (T.nbr v).card ≤ cnt (fun x => Nat.rec (motive := fun _ => ℕ) 1 (fun _ _ => 0) x) (wd T v u) + 1 := Nat.le_of_ble_eq_true h
    have q := cnt_wd r k fun x => Nat.rec (motive := fun _ => ℕ) 1 (fun _ _ => 0) x
    have q' : ∑ x ∈ T.nbr v, (((Nat.rec (motive := fun _ => ℕ) 1 (fun _ _ => 0) (cd T x) : ℕ)) : ℝ) = (((T.nbr v).filter fun x => (T.nbr x).card = 4).card : ℕ) := by
      rw [card_filter]; push_cast
      refine sum_congr rfl fun x _ => ?_
      have := reg x
      by_cases z : (T.nbr x).card = 4
      · rw [if_pos z, show cd T x = 0 by unfold cd; omega]; simp
      · rw [if_neg z, show cd T x = ((T.nbr x).card - 5) + 1 by unfold cd; omega]; simp
    rw [q'] at q
    have := Nat.cast_injective q
    have := mx v
    omega
  rcases orT_or h with h | h
  · exact absurd h (no_imp r c0 cl H0 k B0 t0 (H0.R v u k))
  rcases orT_or h with h | h
  · exact absurd h (no_imp r c1 cl H1 k B1 t1 (H1.R v u k))
  -- the three first letters
  have n3 : 3 ≤ (wd T v u).length := by rw [wd_len]; exact r.degree v
  obtain ⟨a, b, m, l, hw⟩ : ∃ a b m l, wd T v u = a :: b :: m :: l := by
    match wd T v u, n3 with
    | a :: b :: m :: l, _ => exact ⟨a, b, m, l, rfl⟩
  rw [hw] at h
  have h : comp C.V0 C.M0 (cd T v) (T.nbr v).card a b m l (a :: b :: m :: l) (f40 (C.V0.R (cd T v)) (cod (a :: b :: m :: l))) 0 0 (fun p n => comp C.V1 C.M1 (cd T v) (T.nbr v).card a b m l
    (a :: b :: m :: l) (f40 (C.V1.R (cd T v)) (cod (a :: b :: m :: l))) p n fun p n => and2 (Nat.ble (Nat.add (Nat.add n (fw C.P (cd T v))) (Nat.mul C.Z (e (num5 (a :: b :: m :: l) 0)))) (Nat.add p (fw C.N (cd T v))))
      (Nat.ble (Nat.add (Nat.add n (fw C.P (cd T v))) (Nat.mul C.Z (e (num5r (a :: b :: m :: l))))) (Nat.add p (fw C.N (cd T v))))) = true := h
  rw [← hw] at h
  obtain ⟨x, y, h, d0⟩ := comp_ok r c0 H0 k B0 hw (H0.R v u k) h
  obtain ⟨x', y', h, d1⟩ := comp_ok r c1 H1 k B1 hw (H1.R v u k) h
  obtain ⟨h1, h2⟩ := and2_iff.mp h
  have h1 : y' + fw C.P (cd T v) + C.Z * e (num5 (wd T v u) 0) ≤ x' + fw C.N (cd T v) := Nat.le_of_ble_eq_true h1
  have h2 : y' + fw C.P (cd T v) + C.Z * e (num5r (wd T v u)) ≤ x' + fw C.N (cd T v) := Nat.le_of_ble_eq_true h2
  have h1 : ((y' + fw C.P (cd T v) + C.Z * e (num5 (wd T v u) 0) : ℕ) : ℝ) ≤ ((x' + fw C.N (cd T v) : ℕ) : ℝ) := Nat.cast_le.mpr h1
  have h2 : ((y' + fw C.P (cd T v) + C.Z * e (num5r (wd T v u)) : ℕ) : ℝ) ≤ ((x' + fw C.N (cd T v) : ℕ) : ℝ) := Nat.cast_le.mpr h2
  push_cast at h1 h2 d0
  constructor <;> linarith

/-! ### All words of a class -/
open Wide.Star4 (Fits fits_star)
variable {n0 n1 n2 n3 : ℕ}
theorem words_ok {f : List ℕ → Bool} : ∀ {l w : List ℕ} {n0 n1 n2 n3 : ℕ}, words f l.length w n0 n1 n2 n3 = true → Fits n0 n1 n2 n3 l → f (l.reverse ++ w) = true
  | [], w, _, _, _, _, h, _ => h
  | a :: l, w, _, _, _, _, h, F => by
    obtain ⟨m0, m1, m2, m3, h, F⟩ := Wide.Star4.pick_ok (k := fun a => words f l.length (a :: w)) h F
    have := words_ok h F
    rwa [List.reverse_cons, List.append_assoc]
theorem cls_leaf (r : T.Regular) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Wide.Counts T [n0, n1, n2, n3]) {e : ℕ → ℕ → ℕ} (h : cls C e n0 n1 n2 n3 = true)
    (k : T.edge v u) : leaf C (e (T.nbr v).card) (cd T v) (cd T v + 4) (wd T v u) = true := by
  have hD : cd T v + 4 = (T.nbr v).card := by have := reg v; unfold cd; omega
  have F : Fits n0 n1 n2 n3 (cd T v :: wd T v u) := fits_star (T := Wide.flip T) (Wide.flip_regular r r.pure) reg n k
  have F' : Fits n0 n1 n2 n3 (cd T v :: (wd T v u).reverse) := by
    obtain ⟨a, b0, b1, b2, b3⟩ := F
    have c (x : ℕ) : (cd T v :: (wd T v u).reverse).count x = (cd T v :: wd T v u).count x := by rw [List.count_cons, List.count_cons, List.count_reverse]
    exact ⟨fun d hd => a d (by simpa using hd), by rw [c]; exact b0, by rw [c]; exact b1, by rw [c]; exact b2, by rw [c]; exact b3⟩
  obtain ⟨m0, m1, m2, m3, h, F⟩ := Wide.Star4.pick_ok (k := fun d => words (leaf C (e (Nat.add d 4)) d (Nat.add d 4)) (Nat.add d 4) []) h F'
  have h : words (leaf C (e (cd T v + 4)) (cd T v) (cd T v + 4)) (cd T v + 4) [] m0 m1 m2 m3 = true := h
  have len : cd T v + 4 = (wd T v u).reverse.length := by rw [List.length_reverse, wd_len, hD]
  have h' : words (leaf C (e (cd T v + 4)) (cd T v) (cd T v + 4)) (wd T v u).reverse.length [] m0 m1 m2 m3 = true := by rw [← len]; exact h
  have := words_ok h' F
  rw [List.reverse_reverse, List.append_nil] at this
  rw [← hD]; exact this

/-- sums over the vertices by degrees -/
theorem tot_sum (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Wide.Counts T [n0, n1, n2, n3]) (f : ℕ → ℕ) : ∑ v, (f (cd T v) : ℝ) = tot f n0 n1 n2 n3 := by
  have h := n.sum reg fun d => (f (d - 4) : ℤ)
  have h : (∑ v, (f (cd T v) : ℤ)) = n0 * f 0 + n1 * f 1 + n2 * f 2 + n3 * f 3 := h
  have t : ((tot f n0 n1 n2 n3 : ℕ) : ℤ) = n0 * f 0 + n1 * f 1 + n2 * f 2 + n3 * f 3 := by
    show ((n0 * f 0 + n1 * f 1 + (n2 * f 2 + n3 * f 3) : ℕ) : ℤ) = _; push_cast; ring
  rw [← t] at h
  exact_mod_cast h

/-- what `Cl.ok` says besides the budgets -/
structure COk (C : Cl) (T : Atlas nv) (p0 p1 : Fin nv → Fin nv → ℝ) (m n0 n1 n2 n3 : ℕ) : Prop where
  c0 : Cost T p0
  c1 : Cost T p1
  H0 : VOk C.V0 T p0
  H1 : VOk C.V1 T p1
  B0 : ds T p0 ≤ 3 * C.M0.B
  B1 : ds T p1 ≤ 3 * C.M1.B
  o0 : C.M0.ok = true
  o1 : C.M1.ok = true
  t0 : C.t0 = tot (f64 C.V0.L) n0 n1 n2 n3
  t1 : C.t1 = tot (f64 C.V1.L) n0 n1 n2 n3
  fin : C.fin m n0 n1 n2 n3 = true

/-- **The prices of a class.** `e` the entries of the table by degree and number of the word -/
theorem cls_ok (r : T.Regular) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Wide.Counts T [n0, n1, n2, n3])
    (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (mx : Mixed T) {m : ℕ} (O : COk C T p0 p1 m n0 n1 n2 n3) {e : ℕ → ℕ → ℕ} (h : cls C e n0 n1 n2 n3 = true) :
    C.Z ≠ 0 ∧ ∃ s : Fin nv → ℕ, ∑ v, s v ≤ m ∧ ∀ v u, T.edge v u → e (T.nbr v).card (num5 (wd T v u) 0) ≤ s v ∧ e (T.nbr v).card (num5r (wd T v u)) ≤ s v := by
  let val : Fin nv → ℝ := fun v => C.M0.lam * Et T p0 C.M0 v + C.M1.lam * Et T p1 C.M1 v + fw C.N (cd T v) - fw C.P (cd T v)
  have t0 : (C.t0 : ℝ) = ∑ x, (f64 C.V0.L (cd T x) : ℝ) := by rw [O.t0, tot_sum reg n]
  have t1 : (C.t1 : ℝ) = ∑ x, (f64 C.V1.L (cd T x) : ℝ) := by rw [O.t1, tot_sum reg n]
  have key (v u) (k : T.edge v u) : (C.Z : ℝ) * e (T.nbr v).card (num5 (wd T v u) 0) ≤ val v ∧ (C.Z : ℝ) * e (T.nbr v).card (num5r (wd T v u)) ≤ val v := by
    have := leaf_ok r reg O.c0 O.c1 cl mx O.H0 O.H1 O.B0 O.B1 t0 t1 k (cls_leaf r reg n h k)
    simp only [val]
    constructor <;> linarith [this.1, this.2]
  have pos (v) : 0 ≤ val v := by
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (T.nbr v).card by have := reg v; omega)
    exact le_trans (by positivity) (key v u (mem_nbr.mp hu)).1
  have sm : ∑ v, val v < C.Z * (m + 1) := by
    have f := O.fin
    have f : C.M0.lam * (3 * C.M0.K * C.M0.B) + C.M1.lam * (3 * C.M1.K * C.M1.B) + tot (fw C.N) n0 n1 n2 n3 < C.Z * (m + 1) + tot (fw C.P) n0 n1 n2 n3 := Nat.le_of_ble_eq_true f
    have f : ((C.M0.lam * (3 * C.M0.K * C.M0.B) + C.M1.lam * (3 * C.M1.K * C.M1.B) + tot (fw C.N) n0 n1 n2 n3 : ℕ) : ℝ) < ((C.Z * (m + 1) + tot (fw C.P) n0 n1 n2 n3 : ℕ) : ℝ) := Nat.cast_lt.mpr f
    push_cast at f
    rw [← tot_sum reg n, ← tot_sum reg n] at f
    simp only [val]
    rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, Et_sum r O.c0 reg O.o0, Et_sum r O.c1 reg O.o1]
    have a0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left O.B0 (Nat.cast_nonneg (α := ℝ) C.M0.K)) (Nat.cast_nonneg (α := ℝ) C.M0.lam)
    have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left O.B1 (Nat.cast_nonneg (α := ℝ) C.M1.K)) (Nat.cast_nonneg (α := ℝ) C.M1.lam)
    linarith
  have Z0 : C.Z ≠ 0 := fun h => by
    rw [h, Nat.cast_zero, zero_mul] at sm
    exact absurd (sum_nonneg fun v _ => pos v) (not_le.mpr sm)
  have Zp : (0 : ℝ) < C.Z := Nat.cast_pos.mpr (Nat.pos_of_ne_zero Z0)
  refine ⟨Z0, fun v => ⌊val v / C.Z⌋₊, ?_, fun v u k => ?_⟩
  · have : ((∑ v, ⌊val v / C.Z⌋₊ : ℕ) : ℝ) < (m : ℝ) + 1 := by
      push_cast
      calc ∑ v, (⌊val v / C.Z⌋₊ : ℝ) ≤ ∑ v, val v / C.Z := sum_le_sum fun v _ => Nat.floor_le (div_nonneg (pos v) Zp.le)
        _ = (∑ v, val v) / C.Z := by rw [sum_div]
        _ < m + 1 := by rw [div_lt_iff₀ Zp]; linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  · obtain ⟨h1, h2⟩ := key v u k
    exact ⟨Nat.le_floor (by rw [le_div_iff₀ Zp]; linarith), Nat.le_floor (by rw [le_div_iff₀ Zp]; linarith)⟩

/-- the single stars alone exclude a class -/
theorem sing_no (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Wide.Counts T [n0, n1, n2, n3]) (H : VOk V T p) {B : ℕ} (hB : ds T p ≤ 3 * B)
    (h : 3 * B < tot (f64 V.L) n0 n1 n2 n3) : False := by
  have h : ((3 * B : ℕ) : ℝ) < (tot (f64 V.L) n0 n1 n2 n3 : ℕ) := Nat.cast_lt.mpr h
  rw [← tot_sum reg n] at h
  have := sum_le_sum fun v (_ : v ∈ univ) => H.L v
  rw [sum_st] at this
  push_cast at h; linarith

end Tammes.Star
