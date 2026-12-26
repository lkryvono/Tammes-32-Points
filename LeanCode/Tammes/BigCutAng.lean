import Tammes.BigCutLem
import Tammes.CutAngle

/-! # The kernel check ANGLE is sound (worker E, first half from a draft of worker C)

`GrOk`: the packed tables of a grid. `Tammes.Big.C.angle … = true` gives all hypotheses of `Tammes.Cut.angle` for the known part of the triangulation, so this state of the search has no completion. -/

noncomputable section
namespace Tammes.Big.C
open Hull27 Hull27.Atlas Finset
open scoped Classical
open Tammes.Wide (View byt)
open Tammes.Packed
open Tammes.Cut (Part fc dl ve NN op com sd av av_neg Slot)
open Grid (ndv4)
open FaceK (nd)
open CertK (up lw Small up_eq lw_eq)

/-! ## Lanes -/
abbrev Nd := ℕ × ℕ × ℕ
def pk (J : List Nd) (f : Nd → ℕ) : ℕ := packSum 48 J.length fun j => f (J.getD j (0, 0, 0))
section lanes
variable {J : List Nd} {f g : Nd → ℕ}
theorem getD_mem {j : ℕ} (hj : j < J.length) : J.getD j (0, 0, 0) ∈ J := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
theorem pk_add : pk J f + pk J g = pk J fun x => f x + g x := (packSum_add 48 J.length _ _).symm
theorem pk_mul (c : ℕ) : c * pk J f = pk J fun x => c * f x := (packSum_mul 48 J.length c _).symm
theorem pk_one (c : ℕ) : c * pk J (fun _ => 1) = pk J fun _ => c := by rw [pk_mul]; simp
theorem pk_congr (h : ∀ x ∈ J, f x = g x) : pk J f = pk J g := packSum_congr _ _ fun _ hj => h _ (getD_mem hj)
theorem pk_sub (h : ∀ x ∈ J, g x ≤ f x) : pk J f - pk J g = pk J fun x => f x - g x := packSum_sub _ _ _ _ fun _ hj => h _ (getD_mem hj)
theorem pk_and (hf : ∀ x ∈ J, f x < 2 ^ 48) (hg : ∀ x ∈ J, g x < 2 ^ 48) : pk J f &&& pk J g = pk J fun x => f x &&& g x :=
  packSum_and 48 J.length _ _ (fun _ hj => hf _ (getD_mem hj)) fun _ hj => hg _ (getD_mem hj)
theorem pk_lt (hf : ∀ x ∈ J, f x < 2 ^ 48) (h : pk J f &&& pk J (fun _ => 2 ^ 47) = 0) : ∀ x ∈ J, f x < 2 ^ 47 := by
  have e : pk J (fun _ => 2 ^ 47) = (2 ^ 48 - 2 ^ 47) * packSum 48 J.length (fun _ => 1) := by rw [← packSum_const]; rfl
  rw [e] at h
  have k := slots_lt_of_and_hi 48 47 J.length _ (by norm_num) (fun j hj => hf _ (getD_mem hj)) h
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have := k j hj
  rwa [List.getD_eq_getElem _ _ hj] at this

theorem lmax_ok (hf : ∀ x ∈ J, f x < 2 ^ 47) (hg : ∀ x ∈ J, g x < 2 ^ 47) : lmax (pk J fun _ => 2 ^ 47) (pk J f) (pk J g) = pk J fun x => max (f x) (g x) := by
  unfold lmax
  simp only [force_eq]
  show pk J g + ((pk J f + pk J (fun _ => 2 ^ 47) - pk J g) &&& (((pk J f + pk J (fun _ => 2 ^ 47) - pk J g) &&& pk J fun _ => 2 ^ 47) - ((pk J f + pk J (fun _ => 2 ^ 47) - pk J g) &&& pk J fun _ => 2 ^ 47) >>> 47)) = _
  have d : pk J f + pk J (fun _ => 2 ^ 47) - pk J g = pk J fun x => f x + 2 ^ 47 - g x := by
    rw [pk_add, pk_sub]; intro x hx; have := hg x hx; omega
  have lt : ∀ x ∈ J, f x + 2 ^ 47 - g x < 2 ^ 48 := by intro x hx; have := hf x hx; omega
  have e : ∀ x ∈ J, (f x + 2 ^ 47 - g x) &&& 2 ^ 47 = 2 ^ 47 * ((f x + 2 ^ 47 - g x) / 2 ^ 47) := fun x hx => by
    have := and_hi 48 47 _ (by norm_num) (lt x hx)
    rwa [show 2 ^ 48 - 2 ^ 47 = 2 ^ 47 by norm_num] at this
  rw [d, pk_and lt (fun _ _ => by norm_num), pk_congr e, ← pk_mul, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos 47), pk_mul, pk_sub (fun x _ => by omega)]
  rw [pk_and lt ?_, pk_add]
  · refine pk_congr fun x hx => ?_
    have h1 := hf x hx
    have h2 := hg x hx
    by_cases c : g x ≤ f x
    · have q : (f x + 2 ^ 47 - g x) / 2 ^ 47 = 1 := by omega
      rw [q, show 2 ^ 47 * 1 - 1 = 2 ^ 47 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, max_eq_left c]; omega
    · have q : (f x + 2 ^ 47 - g x) / 2 ^ 47 = 0 := by omega
      rw [q, max_eq_right (by omega), Nat.mul_zero, Nat.zero_sub, Nat.and_zero, Nat.add_zero]
  · intro x hx
    have := lt x hx
    have : (f x + 2 ^ 47 - g x) / 2 ^ 47 ≤ 1 := by omega
    omega

theorem le_ok {M s : ℕ} (b : ∀ x ∈ J, f x ≤ 524287 * s) (h : le (pk J fun _ => 1) (pk J fun _ => 2 ^ 47) (pk J f) M s = true) : ∀ x ∈ J, f x + 2 ^ 46 ≤ M + 262144 * s := by
  unfold le at h
  simp only [force_eq] at h
  obtain ⟨h1, h⟩ := an_iff.mp h
  obtain ⟨h2, h3⟩ := an_iff.mp h
  have h1 : M + 262144 * s ≤ 211106232532991 := ble_iff.mp h1
  have h2 := ble_iff.mp h2
  have h3 : (pk J f + (211106232532991 - (M + 262144 * s)) * pk J fun _ => 1) &&& pk J (fun _ => 2 ^ 47) = 0 := beq_iff.mp h3
  rw [pk_one, pk_add] at h3
  have k := pk_lt (fun x hx => by have := b x hx; omega) h3
  intro x hx
  have := k x hx
  omega
end lanes

/-! ## Numbers with a sign -/
def val (v : ℕ) : ℤ := if 67108864 ≤ v then -((v - 67108864 : ℕ) : ℤ) else v
def sgv (v u l : ℕ) : ℕ := if 67108864 ≤ v then (v - 67108864) * l else v * u
theorem sz_eq (v : ℕ) : sz v = if 67108864 ≤ v then v - 67108864 else v := by
  unfold sz; rw [ite_eq]; simp only [ble_iff]; rfl
theorem pn_eq (v : ℕ) : (pos v : ℤ) - neg v = val v := by
  unfold pos neg val; rw [ite_eq, ite_eq]; simp only [ble_iff]
  split_ifs
  · rw [Nat.sub_eq, Nat.cast_zero, zero_sub]
  · simp
theorem sg_pk {J : List Nd} {U L g : Nd → ℕ} (v : ℕ) : sg v (pk J U) (pk J L) (pk J g) = pk J fun x => g x + sgv v (U x) (L x) := by
  unfold sg sgv; rw [ite_eq, ite_eq]; simp only [beq_iff, ble_iff]
  by_cases h0 : v = 0
  · subst h0; simp
  · rw [if_neg h0]
    split_ifs
    · show pk J g + (v - 67108864) * pk J L = _; rw [pk_mul, pk_add]
    · show pk J g + v * pk J U = _; rw [pk_mul, pk_add]
theorem sgv_val {v u l : ℕ} {U L : ℤ} (hu : (u : ℤ) = 262144 + U) (hl : (l : ℤ) = 262144 - L) :
    ((sgv v u l : ℕ) : ℤ) = (if 0 ≤ val v then val v * U else val v * L) + 262144 * (sz v : ℕ) := by
  rw [sz_eq]
  unfold sgv val
  by_cases h : 67108864 ≤ v
  · simp only [if_pos h]
    generalize v - 67108864 = k
    by_cases z : k = 0
    · subst z; simp
    · rw [if_neg (by omega)]; push_cast; rw [hl]; ring
  · simp only [if_neg h]
    rw [if_pos (Int.natCast_nonneg v)]; push_cast; rw [hu]; ring
theorem sgv_le {v u l : ℕ} (hu : u ≤ 524287) (hl : l ≤ 524287) : sgv v u l ≤ 524287 * sz v := by
  rw [sz_eq]; unfold sgv
  split_ifs
  · rw [mul_comm 524287]; exact Nat.mul_le_mul_left _ hl
  · rw [mul_comm 524287]; exact Nat.mul_le_mul_left _ hu

/-! ## The grids -/
structure SdOk (J : List Nd) (p : Nd → ℕ) (T : Sd) : Prop where
  AU : T.AU = pk J fun x => up 0 x.1 (p x)
  AL : T.AL = pk J fun x => lw 1 x.1 (p x)
  NU : T.NU = pk J fun x => up 4 x.1 (p x)
  NL : T.NL = pk J fun x => lw 5 x.1 (p x)
  QU : T.QU = pk J fun x => up 6 x.1 (p x)
  QL : T.QL = pk J fun x => lw 7 x.1 (p x)
  XU : T.XU = pk J fun x => up 2 x.1 (p x)
  XL : T.XL = pk J fun x => lw 3 x.1 (p x)
/-- the packed tables `G` belong to the grid with the rows `l` and `m` parts -/
structure GrOk (G : Gr) (c0 : ℝ) (m : ℕ) (l : List ℕ) (J : List Nd) : Prop where
  cov : Grid.Cov c0 m l
  m0 : 0 < m
  sl : Small (m + 1) l
  ud : ∀ r ∈ l, ∀ i < m + 1, nd r i 6 ≤ nd r i 5
  inl : ∀ x ∈ J, x.1 ∈ l ∧ x.2.1 + x.2.2 ≤ m
  all : ∀ r ∈ l, ∀ i j, i + j ≤ m → (r, i, j) ∈ J
  a : SdOk J (fun x => x.2.1) G.a
  b : SdOk J (fun x => x.2.2) G.b
  c : SdOk J (fun x => m - x.2.1 - x.2.2) G.c
  one : G.one = pk J fun _ => 1
  ext : ∀ r ∈ l, ∀ i j, i + j ≤ m → G.lo ≤ lw 1 r i + lw 1 r j ∧ lw 1 r i + lw 1 r j ≤ G.hh

/-! ## One side -/
def ra (E : ℕ) : ℕ := Nat.land E 67108863
def rb (E : ℕ) : ℕ := fd E 26 134217727
def rc (E : ℕ) : ℕ := fd E 53 134217727
def rt (E : ℕ) : ℕ := fd E 80 134217727
/-- the coefficients of a record -/
def dec (E : ℕ) : ℤ × ℤ × ℤ × ℤ := (ra E, val (rb E), val (rc E), val (rt E))
def dr (o : Bool) (e : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ := if o = true then e else op e
def ab (E : ℕ) : ℕ := ra E + (sz (rb E) + (sz (rc E) + sz (rt E)))
def sv (o : Bool) (E r i : ℕ) : ℕ :=
  ra E * up 0 r i + sgv (rb E) (up 4 r i) (lw 5 r i) + sgv (rc E) (up 6 r i) (lw 7 r i) + sgv (rt E) (if o = true then up 2 r i else lw 3 r i) (if o = true then lw 3 r i else up 2 r i)

theorem side_ok {J : List Nd} {p g : Nd → ℕ} {T : Sd} (H : SdOk J p T) {o : Bool} {E s : ℕ} {k : ℕ → ℕ → Bool} (h : side T o E (pk J g) s k = true) :
    (o = true → nneg (ra E) (rb E) (rc E) = true) ∧ k (pk J fun x => g x + sv o E x.1 (p x)) (s + ab E) = true := by
  unfold side rec4 at h
  simp only [force_eq] at h
  obtain ⟨h1, h2⟩ := an_iff.mp h
  refine ⟨fun ho => ?_, ?_⟩
  · subst ho
    rcases oor_iff.mp h1 with h | h
    · exact absurd h (by decide)
    · exact h
  · have i1 : ite o T.XU T.XL = pk J fun x => if o = true then up 2 x.1 (p x) else lw 3 x.1 (p x) := by rw [ite_eq, H.XU, H.XL]; split_ifs <;> rfl
    have i2 : ite o T.XL T.XU = pk J fun x => if o = true then lw 3 x.1 (p x) else up 2 x.1 (p x) := by rw [ite_eq, H.XU, H.XL]; split_ifs <;> rfl
    rw [i1, i2, H.AU, H.NU, H.NL, H.QU, H.QL] at h2
    have e : ∀ F : Nd → ℕ, Nat.add (pk J g) (Nat.mul (ra E) (pk J F)) = pk J fun x => g x + ra E * F x := fun F => by
      show pk J g + ra E * pk J F = _; rw [pk_mul, pk_add]
    have h2 : k (sg (rt E) _ _ (sg (rc E) _ _ (sg (rb E) _ _ (Nat.add (pk J g) (Nat.mul (ra E) (pk J fun x => up 0 x.1 (p x))))))) (s + ab E) = true := h2
    rw [e, sg_pk, sg_pk, sg_pk] at h2
    convert h2 using 2
    refine pk_congr fun x _ => ?_
    unfold sv; ring

theorem nneg_ok {E : ℕ} (h : nneg (ra E) (rb E) (rc E) = true) : NN (dec E) := by
  unfold nneg at h
  obtain ⟨h1, h2⟩ := an_iff.mp h
  have h1 : 3 * neg (rb E) ≤ 2 * ra E + 3 * pos (rb E) := ble_iff.mp h1
  have h2 : 3 * neg (rb E) + 9 * neg (rc E) ≤ ra E + (3 * pos (rb E) + 9 * pos (rc E)) := ble_iff.mp h2
  have p := pn_eq (rb E)
  have q := pn_eq (rc E)
  unfold NN dec
  dsimp only
  omega

theorem sv_val {n : ℕ} {l : List ℕ} (h : Small n l) {r i : ℕ} (hr : r ∈ l) (hi : i < n) (o : Bool) (E : ℕ) :
    ((sv o E r i : ℕ) : ℤ) = ndv4 r i (dr o (dec E)) + 262144 * (ab E : ℕ) ∧ sv o E r i ≤ 524287 * ab E := by
  obtain ⟨u0, v0⟩ := up_eq h hr hi (c := 0) (by norm_num)
  obtain ⟨u2, v2⟩ := up_eq h hr hi (c := 2) (by norm_num)
  obtain ⟨u3, v3⟩ := lw_eq h hr hi (c := 3) (by norm_num)
  obtain ⟨u4, v4⟩ := up_eq h hr hi (c := 4) (by norm_num)
  obtain ⟨u5, v5⟩ := lw_eq h hr hi (c := 5) (by norm_num)
  obtain ⟨u6, v6⟩ := up_eq h hr hi (c := 6) (by norm_num)
  obtain ⟨u7, v7⟩ := lw_eq h hr hi (c := 7) (by norm_num)
  norm_num at u0 u2 u3 u4 u5 u6 u7
  constructor
  · have k1 := sgv_val (v := rb E) u4 u5
    have k2 := sgv_val (v := rc E) u6 u7
    have k0 : ((ra E * up 0 r i : ℕ) : ℤ) = (if (0 : ℤ) ≤ (ra E : ℤ) then (ra E : ℤ) * nd r i 5 else (ra E : ℤ) * nd r i 6) + 262144 * (ra E : ℕ) := by
      rw [if_pos (Int.natCast_nonneg _)]; push_cast; rw [u0]; ring
    cases o with
    | true =>
      have k3 := sgv_val (v := rt E) u2 u3
      unfold sv ab dr ndv4 dec
      simp only [if_true]
      push_cast at k0 k1 k2 k3 ⊢
      rw [k0, k1, k2, k3]; ring
    | false =>
      have k3 := sgv_val (v := rt E) (u := lw 3 r i) (l := up 2 r i) (U := -nd r i 8) (L := -nd r i 7) (by rw [u3]; ring) (by rw [u2]; ring)
      have k4 : (if 0 ≤ val (rt E) then val (rt E) * -nd r i 8 else val (rt E) * -nd r i 7) = if 0 ≤ -val (rt E) then -val (rt E) * nd r i 7 else -val (rt E) * nd r i 8 := by
        rcases lt_trichotomy (val (rt E)) 0 with c | c | c
        · rw [if_neg (by omega), if_pos (by omega)]; ring
        · rw [c]; simp
        · rw [if_pos (by omega), if_neg (by omega)]; ring
      rw [k4] at k3
      unfold sv ab dr ndv4 dec op
      simp only [Bool.false_eq_true, if_false]
      push_cast at k0 k1 k2 k3 ⊢
      rw [k0, k1, k2, k3]; ring
  · have b1 := sgv_le (v := rb E) v4 v5
    have b2 := sgv_le (v := rc E) v6 v7
    have b3 : sgv (rt E) (if o = true then up 2 r i else lw 3 r i) (if o = true then lw 3 r i else up 2 r i) ≤ 524287 * sz (rt E) := by
      split_ifs
      · exact sgv_le v2 v3
      · exact sgv_le v3 v2
    have b0 : ra E * up 0 r i ≤ 524287 * ra E := by rw [mul_comm 524287]; exact Nat.mul_le_mul_left _ v0
    unfold sv ab; omega

/-- two weights and a function -/
theorem nd_add {r i : ℕ} (h : nd r i 6 ≤ nd r i 5) (u v : ℕ) {e : ℤ × ℤ × ℤ × ℤ} (e0 : 0 ≤ e.1) :
    ndv4 r i (-(u : ℤ) + -(v : ℤ) + e.1, e.2.1, e.2.2.1, e.2.2.2) ≤ ndv4 r i e - (u + v) * nd r i 6 := by
  unfold ndv4
  dsimp only
  have k : (if 0 ≤ -(u : ℤ) + -(v : ℤ) + e.1 then (-(u : ℤ) + -(v : ℤ) + e.1) * nd r i 5 else (-(u : ℤ) + -(v : ℤ) + e.1) * nd r i 6) ≤ (if 0 ≤ e.1 then e.1 * nd r i 5 else e.1 * nd r i 6) - (u + v) * nd r i 6 := by
    rw [if_pos e0]
    have a : (0 : ℤ) ≤ (u : ℤ) + v := by positivity
    split_ifs
    · nlinarith [mul_le_mul_of_nonneg_left h a]
    · nlinarith [mul_le_mul_of_nonneg_left h e0]
  linarith

/-! ## Weights and prices, lines -/
def vx (WL x : ℕ) : ℕ := fd WL (Nat.mul 66 x) 73786976294838206463
theorem wt_eq (WL x : ℕ) : wt WL x = vx WL x % 8388608 := by
  show fd WL (Nat.mul 66 x) (2 ^ 23 - 1) = fd WL (Nat.mul 66 x) (2 ^ 66 - 1) % 8388608
  rw [fd_eq, fd_eq]; exact (Nat.mod_mod_of_dvd _ (by norm_num)).symm
theorem lm_eq (WL x : ℕ) : lm WL x = vx WL x / 8388608 := by
  show fd WL (66 * x + 23) (2 ^ 43 - 1) = fd WL (66 * x) (2 ^ 66 - 1) / 8388608
  rw [fd_eq, fd_eq, pow_add, ← Nat.div_div_eq_div_mul, show (2 : ℕ) ^ 66 = 2 ^ 23 * 2 ^ 43 by norm_num, show (8388608 : ℕ) = 2 ^ 23 by norm_num, Nat.mod_mul_right_div_self]
theorem wt_lt (WL x : ℕ) : wt WL x < 8388608 := by rw [wt_eq]; exact Nat.mod_lt _ (by norm_num)
theorem lm_lt (WL x : ℕ) : lm WL x < 8796093022208 := fd_lt 43 WL _

def lnN (LN i t : ℕ) : ℕ := wt LN i * t + (8796093022208 - (lm LN i + 524288 * wt LN i))
def cvN (LN t s : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) (lnN LN 0 t) (fun i r => max (lnN LN (i + 1) t) r) s
theorem cvN_succ (LN t s : ℕ) : cvN LN t (s + 1) = max (lnN LN (s + 1) t) (cvN LN t s) := rfl
theorem cv_le {LN t s i : ℕ} (h : i ≤ s) : lnN LN i t ≤ cvN LN t s := by
  induction s with
  | zero => obtain rfl : i = 0 := by omega
            exact le_rfl
  | succ s ih =>
    rw [cvN_succ]
    rcases Nat.lt_or_ge s i with c | c
    · obtain rfl : i = s + 1 := by omega
      exact le_max_left _ _
    · exact (ih c).trans (le_max_right _ _)
theorem lnN_lt {LN t i : ℕ} (h : t < 1048576) : lnN LN i t ≤ 2 ^ 44 := by
  have a := wt_lt LN i
  have : wt LN i * t ≤ 8388608 * 1048576 := Nat.mul_le_mul a.le h.le
  unfold lnN; omega
theorem cv_lt {LN t s : ℕ} (h : t < 1048576) : cvN LN t s ≤ 2 ^ 44 := by
  induction s with
  | zero => exact lnN_lt h
  | succ s ih => rw [cvN_succ]; exact max_le (lnN_lt h) ih
theorem cor_ok {J : List Nd} {t : Nd → ℕ} (ht : ∀ x ∈ J, t x < 1048576) (LN s : ℕ) :
    cor (pk J fun _ => 1) (pk J fun _ => 2 ^ 47) LN (pk J t) s = pk J fun x => cvN LN (t x) s := by
  have l : ∀ i, ln (pk J fun _ => 1) (pk J t) (wt LN i) (lm LN i) = pk J fun x => lnN LN i (t x) := fun i => by
    show wt LN i * pk J t + (8796093022208 - (lm LN i + 524288 * wt LN i)) * pk J (fun _ => 1) = _
    rw [pk_mul, pk_one, pk_add]; rfl
  induction s with
  | zero => exact l 0
  | succ s ih =>
    have e : cor (pk J fun _ => 1) (pk J fun _ => 2 ^ 47) LN (pk J t) (s + 1)
      = lmax (pk J fun _ => 2 ^ 47) (ln (pk J fun _ => 1) (pk J t) (wt LN (s + 1)) (lm LN (s + 1))) (cor (pk J fun _ => 1) (pk J fun _ => 2 ^ 47) LN (pk J t) s) := rfl
    rw [e, ih, l, lmax_ok (fun x hx => lt_of_le_of_lt (lnN_lt (ht x hx)) (by norm_num)) fun x hx => lt_of_le_of_lt (cv_lt (ht x hx)) (by norm_num)]
    rfl

theorem tp_ok (m : ℕ) : 2 * Real.pi * 65536 * m ≤ tp m := by
  have e : tp m = 1 + 105414358 * m / 256 := by
    show 1 + (105414358 * m) >>> 8 = _; rw [Nat.shiftRight_eq_div_pow]
  have h : 105414358 * m < 256 * tp m := by rw [e]; omega
  have h : (105414358 : ℝ) * m ≤ 256 * tp m := by exact_mod_cast h.le
  have p := Real.pi_lt_d20
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_le_mul_of_nonneg_right p.le m0]

/-! ## Slots -/
theorem lnN_val {LN i t : ℕ} (h : lm LN i + 524288 * wt LN i ≤ 8796093022208) : ((lnN LN i t : ℕ) : ℤ) = wt LN i * ((t : ℤ) - 524288) + 8796093022208 - lm LN i := by
  unfold lnN; push_cast [Nat.cast_sub h]; ring
/-- the bound of a corner -/
def cor0 (LN s : ℕ) (l : List ℕ) (k i j : ℕ) : ℤ := (cvN LN (lw 1 (l.getD k 0) i + lw 1 (l.getD k 0) j) s : ℕ) - 4398046511104

variable {G : Gr} {c0 : ℝ} {m : ℕ} {l : List ℕ} {J : List Nd}
theorem slot_ok (O : GrOk G c0 m l J) {LN s WL x : ℕ} (hL : linesOK LN s = true) (h : slotK G LN s (fd WL (Nat.mul 66 x) 73786976294838206463) = true) :
    Slot l m (cor0 LN s l) (-(wt WL x : ℕ)) ((lm WL x : ℕ) - 4398046511104) := by
  intro k hk i j hij
  obtain ⟨n, hn, h⟩ := ex_ok h
  have hr : l.getD k 0 ∈ l := by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  obtain ⟨e1, -⟩ := lw_eq O.sl hr (show i < m + 1 by omega) (c := 1) (by norm_num)
  obtain ⟨e2, -⟩ := lw_eq O.sl hr (show j < m + 1 by omega) (c := 1) (by norm_num)
  obtain ⟨x1, x2⟩ := O.ext _ hr i j hij
  rw [av_neg (by omega), av_neg (by omega)]
  have li : lm LN n + 524288 * wt LN n ≤ 8796093022208 := ble_iff.mp (all_iff.mp hL n (Nat.lt_succ_of_le hn))
  have cv := cv_le (LN := LN) (t := lw 1 (l.getD k 0) i + lw 1 (l.getD k 0) j) hn
  have v := lnN_val (t := lw 1 (l.getD k 0) i + lw 1 (l.getD k 0) j) li
  unfold cor0
  have e1 : ((lw 1 (l.getD k 0) i : ℕ) : ℤ) = 262144 - nd (l.getD k 0) i 6 := e1
  have e2 : ((lw 1 (l.getD k 0) j : ℕ) : ℤ) = 262144 - nd (l.getD k 0) j 6 := e2
  generalize ht : lw 1 (l.getD k 0) i + lw 1 (l.getD k 0) j = t at *
  have ht : (t : ℤ) - 524288 = -(nd (l.getD k 0) i 6 + nd (l.getD k 0) j 6) := by rw [← ht]; push_cast; rw [e1, e2]; ring
  -- the slot lies below the line
  have key : (wt WL x : ℤ) * ((t : ℤ) - 524288) - lm WL x ≤ wt LN n * ((t : ℤ) - 524288) - lm LN n := by
    rw [force_eq] at h
    rcases oor_iff.mp h with h | h
    · have e : vx WL x = vx LN n := beq_iff.mp h
      rw [wt_eq, wt_eq, lm_eq, lm_eq, e]
    · simp only [force_eq] at h
      obtain ⟨h1, h2⟩ := an_iff.mp h
      have ew : ∀ L y, Nat.land (fd L (Nat.mul 66 y) 73786976294838206463) 8388607 = wt L y := fun L y => by
        rw [wt_eq]; exact Nat.and_two_pow_sub_one_eq_mod _ 23
      have el : ∀ L y, Nat.shiftRight (fd L (Nat.mul 66 y) 73786976294838206463) 23 = lm L y := fun L y => by
        rw [lm_eq]; exact Nat.shiftRight_eq_div_pow _ 23
      rw [ew, ew, el, el] at h1 h2
      have h1 : wt WL x * G.lo + (lm LN n + 524288 * wt LN n) ≤ wt LN n * G.lo + (lm WL x + 524288 * wt WL x) := ble_iff.mp h1
      have h2 : wt WL x * G.hh + (lm LN n + 524288 * wt LN n) ≤ wt LN n * G.hh + (lm WL x + 524288 * wt WL x) := ble_iff.mp h2
      generalize wt WL x = p at *
      generalize wt LN n = q at *
      zify at h1 h2 x1 x2
      rcases le_total (p : ℤ) q with c | c
      · nlinarith [mul_le_mul_of_nonneg_left x1 (sub_nonneg.mpr c)]
      · nlinarith [mul_le_mul_of_nonneg_left x2 (sub_nonneg.mpr c)]
  rw [ht] at key v
  have cv : ((lnN LN n t : ℕ) : ℤ) ≤ (cvN LN t s : ℕ) := by exact_mod_cast cv
  nlinarith

/-! ## The edges -/
/-- the number of the edge `x y` -/
def ef (D EM CC x y : ℕ) : ℤ × ℤ × ℤ × ℤ := dr (Nat.blt x y) (dec (er D EM CC x y))
theorem op_op (e : ℤ × ℤ × ℤ × ℤ) : op (op e) = e := by simp [op]
theorem NN_op {e : ℤ × ℤ × ℤ × ℤ} (h : NN e) : NN (op e) := h
theorem dr_flip {x y : ℕ} (h : x ≠ y) (e : ℤ × ℤ × ℤ × ℤ) : dr (Nat.blt y x) e = op (dr (Nat.blt x y) e) := by
  unfold dr
  rcases lt_trichotomy x y with c | c | c
  · have a : Nat.blt x y = true := blt_iff.mpr c
    have b : ¬Nat.blt y x = true := fun h => by have := blt_iff.mp h; omega
    rw [if_pos a, if_neg b]
  · exact absurd c h
  · have a : Nat.blt y x = true := blt_iff.mpr c
    have b : ¬Nat.blt x y = true := fun h => by have := blt_iff.mp h; omega
    rw [if_pos a, if_neg b, op_op]
theorem er_symm {D EM CC x y : ℕ} (h : x ≠ y) : er D EM CC y x = er D EM CC x y := by
  unfold er
  simp only [ite_eq, an_iff, blt_iff]
  rcases Nat.lt_or_gt_of_ne h with c | c
  · rw [if_pos c, if_neg (by omega : ¬y < x)]
    exact if_congr and_comm rfl rfl
  · rw [if_pos c, if_neg (by omega : ¬x < y)]
    exact if_congr and_comm rfl rfl
theorem rt_zero {CC : ℕ} (h : CC < 1208925819614629174706176) : rt CC = 0 := by
  show fd CC 80 (2 ^ 27 - 1) = 0
  rw [fd_eq, Nat.div_eq_of_lt (by norm_num; exact h), Nat.zero_mod]
theorem dec_com {CC : ℕ} (h : CC < 1208925819614629174706176) : dec CC = com (ra CC, val (rb CC), val (rc CC)) := by
  unfold dec com; rw [rt_zero h]; rfl
theorem dr_com (o : Bool) (C : ℤ × ℤ × ℤ) : dr o (com C) = com C := by
  unfold dr; split_ifs <;> simp [op, com]

/-! ## One known face -/
theorem ef_fst (D EM CC x y : ℕ) : 0 ≤ (ef D EM CC x y).1 := by
  unfold ef dr dec op; split_ifs <;> exact Int.natCast_nonneg _
abbrev kk (J : List Nd) (p q : Nd → ℕ) : ℕ := pk J fun x => lw 1 x.1 (p x) + lw 1 x.1 (q x)
theorem face_ok (O : GrOk G c0 m l J) {D EM CC WL M x y z : ℕ} (xy : x < y) (xz : x < z)
    (h : face G (pk J fun _ => 2 ^ 47) (kk J (fun x => x.2.1) fun x => x.2.2) (kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2) (kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1)
      D EM CC WL M x y z = true) :
    NN (ef D EM CC x y) ∧ (y < z → NN (ef D EM CC y z)) ∧ ∀ r ∈ l, ∀ i0 i1 i2, i0 + i1 + i2 = m →
      ndv4 r i0 (sd (fun v => -(wt WL v : ℤ)) (ef D EM CC) x y) + ndv4 r i1 (sd (fun v => -(wt WL v : ℤ)) (ef D EM CC) y z)
        + ndv4 r i2 (sd (fun v => -(wt WL v : ℤ)) (ef D EM CC) z x) ≤ M - 70368744177664 := by
  unfold face at h
  simp only [force_eq] at h
  generalize hu : wt WL x = u at h
  generalize hv : wt WL y = v at h
  generalize hw : wt WL z = w at h
  have e0 : Nat.add (Nat.mul u (kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1)) (Nat.add (Nat.mul v (kk J (fun x => x.2.1) fun x => x.2.2)) (Nat.mul w (kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2)))
      = pk J fun x => u * (lw 1 x.1 (m - x.2.1 - x.2.2) + lw 1 x.1 x.2.1) + (v * (lw 1 x.1 x.2.1 + lw 1 x.1 x.2.2) + w * (lw 1 x.1 x.2.2 + lw 1 x.1 (m - x.2.1 - x.2.2))) := by
    rw [← pk_add, ← pk_add, ← pk_mul, ← pk_mul, ← pk_mul]; rfl
  rw [e0] at h
  obtain ⟨n1, h⟩ := side_ok O.a h
  try dsimp only at h
  obtain ⟨n2, h⟩ := side_ok O.b h
  try dsimp only at h
  obtain ⟨-, h⟩ := side_ok O.c h
  try dsimp only at h
  rw [O.one] at h
  have a1 : Nat.blt x y = true := blt_iff.mpr xy
  have a3 : Nat.blt z x = false := Bool.eq_false_iff.mpr fun h => by have := blt_iff.mp h; omega
  have k1 : ef D EM CC x y = dr true (dec (er D EM CC x y)) := by unfold ef; rw [a1]
  have k3 : ef D EM CC z x = dr false (dec (er D EM CC z x)) := by unfold ef; rw [a3]
  refine ⟨?_, fun yz => ?_, fun r hr i0 i1 i2 hi => ?_⟩
  · rw [k1]; exact nneg_ok (n1 rfl)
  · have a2 : Nat.blt y z = true := blt_iff.mpr yz
    unfold ef; rw [a2]; exact nneg_ok (n2 a2)
  · have b := le_ok (fun q hq => ?_) h (r, i0, i1) (O.all r hr i0 i1 (by omega))
    · dsimp only at b
      rw [show m - i0 - i1 = i2 by omega] at b
      obtain ⟨s1, -⟩ := sv_val O.sl hr (show i0 < m + 1 by omega) true (er D EM CC x y)
      obtain ⟨s2, -⟩ := sv_val O.sl hr (show i1 < m + 1 by omega) (Nat.blt y z) (er D EM CC y z)
      obtain ⟨s3, -⟩ := sv_val O.sl hr (show i2 < m + 1 by omega) false (er D EM CC z x)
      rw [← k1] at s1
      rw [← k3] at s3
      rw [show dr (Nat.blt y z) (dec (er D EM CC y z)) = ef D EM CC y z from rfl] at s2
      obtain ⟨t0, -⟩ := lw_eq O.sl hr (show i0 < m + 1 by omega) (c := 1) (by norm_num)
      obtain ⟨t1, -⟩ := lw_eq O.sl hr (show i1 < m + 1 by omega) (c := 1) (by norm_num)
      obtain ⟨t2, -⟩ := lw_eq O.sl hr (show i2 < m + 1 by omega) (c := 1) (by norm_num)
      have t0 : ((lw 1 r i0 : ℕ) : ℤ) = 262144 - nd r i0 6 := t0
      have t1 : ((lw 1 r i1 : ℕ) : ℤ) = 262144 - nd r i1 6 := t1
      have t2 : ((lw 1 r i2 : ℕ) : ℤ) = 262144 - nd r i2 6 := t2
      have c1 := nd_add (O.ud r hr i0 (by omega)) u v (ef_fst D EM CC x y)
      have c2 := nd_add (O.ud r hr i1 (by omega)) v w (ef_fst D EM CC y z)
      have c3 := nd_add (O.ud r hr i2 (by omega)) w u (ef_fst D EM CC z x)
      subst hu hv hw
      refine (add_le_add (add_le_add c1 c2) c3).trans ?_
      simp only [Nat.mul_eq, Nat.add_eq] at b
      zify at b
      rw [s1, s2, s3, t0, t1, t2] at b
      push_cast at b
      linarith
    · obtain ⟨q1, q2⟩ := O.inl q hq
      obtain ⟨-, l0⟩ := lw_eq O.sl q1 (show q.2.1 < m + 1 by omega) (c := 1) (by norm_num)
      obtain ⟨-, l1⟩ := lw_eq O.sl q1 (show q.2.2 < m + 1 by omega) (c := 1) (by norm_num)
      obtain ⟨-, l2⟩ := lw_eq O.sl q1 (show m - q.2.1 - q.2.2 < m + 1 by omega) (c := 1) (by norm_num)
      obtain ⟨-, s1⟩ := sv_val O.sl q1 (show q.2.1 < m + 1 by omega) true (er D EM CC x y)
      obtain ⟨-, s2⟩ := sv_val O.sl q1 (show q.2.2 < m + 1 by omega) (Nat.blt y z) (er D EM CC y z)
      obtain ⟨-, s3⟩ := sv_val O.sl q1 (show m - q.2.1 - q.2.2 < m + 1 by omega) false (er D EM CC z x)
      have r1 := Nat.mul_le_mul_left u (add_le_add l2 l0)
      have r2 := Nat.mul_le_mul_left v (add_le_add l0 l1)
      have r3 := Nat.mul_le_mul_left w (add_le_add l1 l2)
      show _ ≤ 524287 * (2 * (u + (v + w)) + _ + _ + _)
      linarith

/-! ## The unknown faces -/
theorem out_ok (O : GrOk G c0 m l J) {LN s CC H : ℕ}
    (h : out G (pk J fun _ => 2 ^ 47) (kk J (fun x => x.2.1) fun x => x.2.2) (kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2) (kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1) LN s CC H = true) :
    CC < 1208925819614629174706176 ∧ linesOK LN s = true ∧ NN (com (ra CC, val (rb CC), val (rc CC))) ∧ ∀ k < l.length, ∀ i0 i1 i2, i0 + i1 + i2 = m →
      ndv4 (l.getD k 0) i0 (com (ra CC, val (rb CC), val (rc CC))) + ndv4 (l.getD k 0) i1 (com (ra CC, val (rb CC), val (rc CC))) + ndv4 (l.getD k 0) i2 (com (ra CC, val (rb CC), val (rc CC)))
        + cor0 LN s l k i2 i0 + cor0 LN s l k i0 i1 + cor0 LN s l k i1 i2 ≤ H - 13194139533312 := by
  unfold out at h
  obtain ⟨h1, h⟩ := an_iff.mp h
  obtain ⟨h1, h2⟩ := an_iff.mp h1
  have h1 := blt_iff.mp h1
  have t2 : ∀ p q : Nd → ℕ, (∀ x ∈ J, p x < m + 1) → (∀ x ∈ J, q x < m + 1) → ∀ x ∈ J, lw 1 x.1 (p x) + lw 1 x.1 (q x) < 1048576 := fun p q hp hq x hx => by
    obtain ⟨-, a⟩ := lw_eq O.sl (O.inl x hx).1 (hp x hx) (c := 1) (by norm_num)
    obtain ⟨-, b⟩ := lw_eq O.sl (O.inl x hx).1 (hq x hx) (c := 1) (by norm_num)
    omega
  have p0 : ∀ x ∈ J, x.2.1 < m + 1 := fun x hx => by have := (O.inl x hx).2; omega
  have p1 : ∀ x ∈ J, x.2.2 < m + 1 := fun x hx => by have := (O.inl x hx).2; omega
  have p2 : ∀ x ∈ J, m - x.2.1 - x.2.2 < m + 1 := fun x _ => by omega
  rw [O.one, cor_ok (t2 _ _ p0 p1), cor_ok (t2 _ _ p1 p2), cor_ok (t2 _ _ p2 p0)] at h
  rw [show ∀ a b c : ℕ, Nat.add a (Nat.add b c) = a + (b + c) from fun _ _ _ => rfl, pk_add, pk_add] at h
  obtain ⟨n1, h⟩ := side_ok O.a h
  try dsimp only at h
  obtain ⟨-, h⟩ := side_ok O.b h
  try dsimp only at h
  obtain ⟨-, h⟩ := side_ok O.c h
  try dsimp only at h
  simp only [force_eq] at h
  obtain ⟨h3, h⟩ := an_iff.mp h
  obtain ⟨h4, h⟩ := an_iff.mp h
  have h3 : H + 262144 * (0 + ab CC + ab CC + ab CC) ≤ 140737488355327 := ble_iff.mp h3
  have h4 : 0 + ab CC + ab CC + ab CC ≤ 67108864 := ble_iff.mp h4
  have h := beq_iff.mp h
  rw [show ∀ a b c d : ℕ, Nat.land (Nat.add a (Nat.mul b c)) d = (a + b * c) &&& d from fun _ _ _ _ => rfl, pk_one, pk_add] at h
  have dc := dec_com h1
  refine ⟨h1, h2, ?_, fun k hk i0 i1 i2 hi => ?_⟩
  · rw [← dc]; exact nneg_ok (n1 rfl)
  · have hr : l.getD k 0 ∈ l := by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    have b := pk_lt (fun q hq => ?_) h (l.getD k 0, i0, i1) (O.all _ hr i0 i1 (by omega))
    · dsimp only at b
      rw [show m - i0 - i1 = i2 by omega] at b
      obtain ⟨s1, -⟩ := sv_val O.sl hr (show i0 < m + 1 by omega) true CC
      obtain ⟨s2, -⟩ := sv_val O.sl hr (show i1 < m + 1 by omega) true CC
      obtain ⟨s3, -⟩ := sv_val O.sl hr (show i2 < m + 1 by omega) true CC
      rw [dc, dr_com] at s1 s2 s3
      unfold cor0
      have e : Nat.sub 140737488355327 (Nat.add H (Nat.mul 262144 (0 + ab CC + ab CC + ab CC))) = 140737488355327 - (H + 262144 * (0 + ab CC + ab CC + ab CC)) := rfl
      rw [e] at b
      have b' : cvN LN (lw 1 (l.getD k 0) i0 + lw 1 (l.getD k 0) i1) s + (cvN LN (lw 1 (l.getD k 0) i1 + lw 1 (l.getD k 0) i2) s + cvN LN (lw 1 (l.getD k 0) i2 + lw 1 (l.getD k 0) i0) s)
          + sv true CC (l.getD k 0) i0 + sv true CC (l.getD k 0) i1 + sv true CC (l.getD k 0) i2 ≤ H + 262144 * (0 + ab CC + ab CC + ab CC) := by omega
      zify at b'
      rw [s1, s2, s3] at b'
      linarith
    · obtain ⟨q1, q2⟩ := O.inl q hq
      obtain ⟨-, s1⟩ := sv_val O.sl q1 (p0 q hq) true CC
      obtain ⟨-, s2⟩ := sv_val O.sl q1 (p1 q hq) true CC
      obtain ⟨-, s3⟩ := sv_val O.sl q1 (p2 q hq) true CC
      have c0 := cv_lt (LN := LN) (s := s) (t2 _ _ p0 p1 q hq)
      have c1 := cv_lt (LN := LN) (s := s) (t2 _ _ p1 p2 q hq)
      have c2 := cv_lt (LN := LN) (s := s) (t2 _ _ p2 p0 q hq)
      have e : Nat.sub 140737488355327 (Nat.add H (Nat.mul 262144 (0 + ab CC + ab CC + ab CC))) = 140737488355327 - (H + 262144 * (0 + ab CC + ab CC + ab CC)) := rfl
      rw [e]
      norm_num at c0 c1 c2 ⊢
      omega

/-! ## The vertices -/
theorem four_iff {p : ℕ → Bool} : four p = true ↔ ∀ j < 4, p j = true := by
  unfold four; rw [an_iff, an_iff, an_iff]
  constructor
  · rintro ⟨a, b, c, d⟩ j hj
    interval_cases j <;> assumption
  · exact fun h => ⟨h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num)⟩
theorem mx4_le {f : ℕ → ℕ} {j : ℕ} (hj : j < 4) : f j ≤ mx4 f := by
  unfold mx4; rw [mx_eq, mx_eq, mx_eq]; interval_cases j <;> omega
theorem sm4_eq (f : ℕ → ℕ) : sm4 f = f 0 + f 1 + f 2 + f 3 := by
  show f 0 + (f 1 + (f 2 + f 3)) = _; ring
theorem al_iff {S k j : ℕ} : al S k j = true ↔ 0 < qu S j ∧ k ≤ j + 4 := by
  unfold al; rw [an_iff, blt_iff, ble_iff]
theorem tl_val {r L b : ℕ} (h : r ≤ b) : ((tl r L b : ℕ) : ℤ) = r * ((L : ℤ) - 4398046511104) + 4398046511104 * b := by
  have e : tl r L b = r * L + 4398046511104 * (b - r) := rfl
  rw [e]; push_cast [Nat.cast_sub h]; ring
/-- the price of the quota `j + 4` -/
def et (ET j : ℕ) : ℕ := fd ET (Nat.mul 48 j) 281474976710655

theorem vok_ok {S c WL LN s x d f k : ℕ} (h1 : dg S x = d) (h2 : bt c x = f) (h3 : kn S x = k) (h : vok G S c WL LN s x = true) :
    (d ≠ 0 ∧ f = d) ∨ (slotK G LN s (fd WL (Nat.mul 66 x) 73786976294838206463) = true ∧ (d ≠ 0 → f ≤ d) ∧ (d = 0 → ∀ j < 4, qu S j ≠ 0 → k ≤ j + 4 → f ≤ j + 4)) := by
  unfold vok at h
  simp only [force_eq] at h
  rw [h1, h2, h3, oor_iff, an_iff, an_iff, blt_iff, beq_iff, ite_eq] at h
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact .inl ⟨by omega, b⟩
  · refine .inr ⟨a, fun d0 => ?_, fun d0 j hj q0 kj => ?_⟩
    · rw [if_pos (blt_iff.mpr (by omega))] at b; exact ble_iff.mp b
    · rw [if_neg (fun k => by have := blt_iff.mp k; omega)] at b
      have b := four_iff.mp b j hj
      rw [oor_iff, ite_eq, if_pos (al_iff.mpr ⟨by omega, kj⟩)] at b
      rcases b with b | b
      · exact absurd b (by decide)
      · exact ble_iff.mp b
theorem vb_ok {S c WL ET x d f k : ℕ} (h1 : dg S x = d) (h2 : bt c x = f) (h3 : kn S x = k) :
    (d ≠ 0 → vb S c WL ET x = tl (d - f) (lm WL x) 64) ∧ (d = 0 → ∀ j < 4, qu S j ≠ 0 → k ≤ j + 4 → tl (j + 4 - f) (lm WL x) 96 ≤ vb S c WL ET x + et ET j) := by
  unfold vb
  simp only [force_eq]
  rw [h1, h2, h3, ite_eq]
  refine ⟨fun d0 => by rw [if_pos (blt_iff.mpr (by omega))]; rfl, fun d0 j hj q0 kj => ?_⟩
  rw [if_neg (fun k => by have := blt_iff.mp k; omega)]
  have := mx4_le (f := fun j => ite (al S k j) (Nat.sub (tl (Nat.sub (Nat.add j 4) f) (lm WL x) 96) (fd ET (Nat.mul 48 j) 281474976710655)) 0) hj
  try dsimp only at this
  rw [ite_eq, if_pos (al_iff.mpr ⟨by omega, kj⟩)] at this
  have this : tl (j + 4 - f) (lm WL x) 96 - et ET j ≤ _ := this
  omega
theorem ub_ok {S UL ET j : ℕ} (hj : j < 4) (q0 : qu S j ≠ 0) : tl (j + 4) (lm UL j) 96 + tp (wt UL j) ≤ ub S UL ET + et ET j := by
  have := mx4_le (f := fun j => ite (Nat.blt 0 (qu S j)) (Nat.sub (Nat.add (tl (Nat.add j 4) (lm UL j) 96) (tp (wt UL j))) (fd ET (Nat.mul 48 j) 281474976710655)) 0) hj
  try dsimp only at this
  rw [ite_eq, if_pos (blt_iff.mpr (by omega))] at this
  have this : tl (j + 4) (lm UL j) 96 + tp (wt UL j) - et ET j ≤ ub S UL ET := this
  omega

theorem sum_shift (n : ℕ) (f : ℕ → ℤ) : ∑ i ∈ Icc 1 n, f i = ∑ i ∈ range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]
theorem fac_inj {S FL st nf : ℕ} (h : ordK S FL st nf = true) {i j : ℕ} (hi : i < nf) (hj : j < nf) (e : fac S FL st i = fac S FL st j) : i = j := by
  have e1 : cd FL st i % 32 = cd FL st j % 32 := congrArg Prod.fst e
  have e2 : cd FL st i / 32 = cd FL st j / 32 := congrArg (fun p => p.2.1) e
  rcases lt_trichotomy i j with l | l | l
  · have := ord_mono h i j l hj; omega
  · exact l
  · have := ord_mono h j i l hi; omega

/-! ## The assembly -/
variable {nv : ℕ} {T : Atlas nv} {S nf FL WL UL ET LN CC H : ℕ} {V : View} {φ : ℕ → Fin nv} {Hs : List (List ℕ)} {w : Fin nv → ℕ} {b : ℕ} {P0 : ℕ → Prop}
  {Y : Fin nv → Tammes.V} {Rr g : Fin nv → Fin nv → ℝ}

theorem angle_asm (O : GrOk G c0 m l J) (E : Enc S V) (Re : Wide.Real T w V b P0 Hs φ) (ht : T.Sphere) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y Rr g) (sp : Sep c0 Y) (h0 : 0 ≤ c0) (h1 : c0 < 1) {EM : ℕ} (s : ℕ) (ho : ordK S FL 58 nf = true)
    (hf : ∀ i < nf, face G (pk J fun _ => 2 ^ 47) (kk J (fun x => x.2.1) fun x => x.2.2) (kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2) (kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1)
      (drt S FL 58 nf) EM CC WL (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655) (fac S FL 58 i).1 (fac S FL 58 i).2.1 (fac S FL 58 i).2.2 = true)
    (hout : out G (pk J fun _ => 2 ^ 47) (kk J (fun x => x.2.1) fun x => x.2.2) (kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2) (kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1) LN s CC H = true)
    (hu : V.n < nv → ∀ j < 4, qu S j ≠ 0 → slotK G LN s (fd UL (Nat.mul 66 j) 73786976294838206463) = true)
    (hv : ∀ i < V.n, vok G S (cnt S FL 58 nf) WL LN s (i + 1) = true) (hn : nf + 4 ≤ 2 * nv)
    (hfin : ∑ i ∈ range nf, fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 + (H * (2 * nv - (nf + 4)) + (sm4 (fun j => Nat.mul (qu S j) (et ET j))
        + (∑ i ∈ range V.n, vb S (cnt S FL 58 nf) WL ET (i + 1) + ((nv - V.n) * ub S UL ET + tp (∑ i ∈ range V.n, wt WL (i + 1))))))
      < 70368744177664 * nf + (13194139533312 * (2 * nv - (nf + 4)) + (140737488355328 * sm4 (fun j => qu S j) + 281474976710656 * (V.n + (nv - V.n))))) : False := by
  have n31 := E.n28
  have P := part_ok E Re reg ho
  have hnN : V.n ≤ nv := P.le
  obtain ⟨cc, hL, cn, hO⟩ := out_ok O hout
  have dgT : ∀ v, Wide.deg T v = (T.nbr v).card := fun v => min_eq_left (reg v).2
  let mf : ℕ × ℕ × ℕ → ℤ := fun f => if h : ∃ i, i < nf ∧ fac S FL 58 i = f then (fd FL (Nat.add (Nat.mul 58 h.choose) 10) 281474976710655 : ℕ) - 70368744177664 else 0
  have mfe : ∀ i < nf, mf (fac S FL 58 i) = (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) - 70368744177664 := fun i hi => by
    have h : ∃ j, j < nf ∧ fac S FL 58 j = fac S FL 58 i := ⟨i, hi, rfl⟩
    have e : h.choose = i := fac_inj ho h.choose_spec.1 hi h.choose_spec.2
    simp only [mf, dif_pos h, e]
  have F1 := fun i (hi : i < nf) => face_ok O (ord_facts ho hi).2.1 (ord_facts ho hi).2.2 (hf i hi)
  have bits : ∀ {x y : ℕ}, x ≤ 31 → y ≤ 31 → (bit (drt S FL 58 nf) (Nat.add (Nat.mul 32 x) y) = true ↔ (x, y) ∈ (Fs S FL 58 nf).flatMap dl) := fun hx hy => drt_ok E P hx hy
  have ids : ∀ {x y : ℕ}, (x, y) ∈ (Fs S FL 58 nf).flatMap dl → x ≠ y ∧ x ≤ 31 ∧ y ≤ 31 := fun {x y} hp => by
    have i := P.ids hp
    refine ⟨fun e => ?_, by omega, by omega⟩
    obtain ⟨f, hf', k⟩ := List.mem_flatMap.mp hp
    have t := P.tri f hf'
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at k
    rcases k with k | k | k
    · exact ht.toRegular.ne t.a.edge (by rw [← k.1, ← k.2, e])
    · exact ht.toRegular.ne t.b.edge (by rw [← k.1, ← k.2, e])
    · exact ht.toRegular.ne t.c.edge (by rw [← k.1, ← k.2, e])
  -- from the smaller to the larger label the sign of the multiplier is tested
  have pos : ∀ {x y : ℕ}, (x, y) ∈ (Fs S FL 58 nf).flatMap dl → x < y → NN (ef (drt S FL 58 nf) EM CC x y) := fun {x y} hp xy => by
    obtain ⟨f, hf', k⟩ := List.mem_flatMap.mp hp
    obtain ⟨i, hi, rfl⟩ := mem_Fs.mp hf'
    have o := ord_facts ho hi
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at k
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (F1 i hi).1
    · exact (F1 i hi).2.1 xy
    · omega
  have fcv : ∀ x, 1 ≤ x → x ≤ V.n → bt (cnt S FL 58 nf) x = fc (Fs S FL 58 nf) x := fun x x1 x2 => cnt_ok E P ht.toRegular x1 x2
  have VO := fun x (x1 : 1 ≤ x) (x2 : x ≤ V.n) => vok_ok (G := G) (LN := LN) (s := s) (WL := WL) (dg_ok E x1 (by omega)) (fcv x x1 x2) (kn_ok E x1 x2)
    (by have := hv (x - 1) (by omega); rwa [Nat.sub_add_cancel x1] at this)
  have VB := fun x (x1 : 1 ≤ x) (x2 : x ≤ V.n) => vb_ok (WL := WL) (ET := ET) (dg_ok E x1 (by omega)) (fcv x x1 x2) (kn_ok E x1 x2)
  have quv : ∀ j, 4 ≤ j → j ≤ 7 → qu S (j - 4) = V.q j := fun j j4 j7 => by rw [qu_ok E (by omega), Nat.sub_add_cancel j4]
  refine Cut.angle P ht.toRegular M sp h0 h1 O.cov O.m0 deg (lo := V.kn) (fun i i1 i2 _ => dgT (φ i) ▸ Re.kn_le ht ⟨i1, i2⟩) cn (e := ef (drt S FL 58 nf) EM CC)
    (fun x y hx hy => ?_) (fun x y hx hy => ?_) (w := fun v => -(wt WL v : ℤ)) (mx := mf) (fun f hf' k hk i0 i1 i2 hi => ?_) (co := cor0 LN s l) (lam := fun v => (lm WL v : ℕ) - 4398046511104)
    (fun i i1 i2 no => ?_) (wu := fun j => -(wt UL (j - 4) : ℤ)) (lu := fun j => (lm UL (j - 4) : ℕ) - 4398046511104) (fun nN j j4 j7 q0 => slot_ok O hL (hu nN (j - 4) (by omega) (by rw [quv j j4 j7]; exact q0)))
    (H := H - 13194139533312) hO (b := fun i => (vb S (cnt S FL 58 nf) WL ET i : ℕ) - 281474976710656) (eta := fun j => (et ET (j - 4) : ℕ) - 140737488355328)
    (fun i i1 i2 li => ?_) (fun i i1 i2 li j j4 j7 q0 kj => ?_) (U := (ub S UL ET : ℕ) - 281474976710656) (pu := fun j => -(tp (wt UL (j - 4)) : ℤ)) (fun nN j j4 j7 q0 => ⟨?_, ?_⟩)
    (pn := -(tp (∑ i ∈ range V.n, wt WL (i + 1)) : ℤ)) ?_ ?_
  · have i := ids hx
    have e2 : ef (drt S FL 58 nf) EM CC y x = op (ef (drt S FL 58 nf) EM CC x y) := by unfold ef; rw [er_symm i.1, dr_flip i.1]
    refine ⟨?_, e2⟩
    rcases Nat.lt_or_gt_of_ne i.1 with c | c
    · exact pos hx c
    · have := NN_op (pos hy c)
      rwa [e2, op_op] at this
  · have i := ids hx
    have e : er (drt S FL 58 nf) EM CC x y = CC := by
      unfold er
      rw [ite_eq, if_neg]
      rw [an_iff, bits i.2.1 i.2.2, bits i.2.2 i.2.1]
      exact fun k => hy k.2
    unfold ef; rw [e, dec_com cc, dr_com]
  · obtain ⟨i, hi', rfl⟩ := mem_Fs.mp hf'
    rw [mfe i hi']
    exact (F1 i hi').2.2 _ (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk) i0 i1 i2 hi
  · rcases VO i i1 i2 with k | k
    · exact absurd k no
    · exact slot_ok O hL k.1
  · have fl : fc (Fs S FL 58 nf) i ≤ V.lab i := by
      rcases VO i i1 i2 with k | k
      · exact k.2.le
      · exact k.2.1 li
    have l7 := lab_le E i1 (by omega : i ≤ 31)
    have v := tl_val (L := lm WL i) (b := 64) (by omega : V.lab i - fc (Fs S FL 58 nf) i ≤ 64)
    rw [(VB i i1 i2).1 li, v]; push_cast [Nat.cast_sub fl]; linarith
  · have q0' : qu S (j - 4) ≠ 0 := by rw [quv j j4 j7]; exact q0
    have fl : fc (Fs S FL 58 nf) i ≤ j := by
      rcases VO i i1 i2 with k | k
      · exact absurd li k.1
      · have := k.2.2 li (j - 4) (by omega) q0' (by omega); omega
    have u := (VB i i1 i2).2 li (j - 4) (by omega) q0' (by omega)
    rw [Nat.sub_add_cancel j4] at u
    have v := tl_val (L := lm WL i) (b := 96) (by omega : j - fc (Fs S FL 58 nf) i ≤ 96)
    zify at u
    rw [v] at u
    push_cast [Nat.cast_sub fl] at u
    linarith
  · have := tp_ok (wt UL (j - 4))
    push_cast; linarith
  · have u := ub_ok (S := S) (UL := UL) (ET := ET) (by omega : j - 4 < 4) (by rw [quv j j4 j7]; exact q0)
    rw [Nat.sub_add_cancel j4] at u
    have v := tl_val (L := lm UL (j - 4)) (b := 96) (by omega : j ≤ 96)
    zify at u
    rw [v] at u
    push_cast at u
    linarith
  · have a := tp_ok (∑ i ∈ range V.n, wt WL (i + 1))
    have e : ∑ i ∈ Icc 1 V.n, ((-(wt WL i : ℤ) : ℤ) : ℝ) = -((∑ i ∈ range V.n, wt WL (i + 1) : ℕ) : ℝ) := by
      have := sum_shift V.n fun i => -(wt WL i : ℤ)
      have := congrArg (Int.cast : ℤ → ℝ) this
      push_cast at this ⊢
      rw [this, sum_neg_distrib]
    rw [e]; push_cast at a ⊢; linarith
  · have e1 : ((Fs S FL 58 nf).map mf).sum = ((∑ i ∈ range nf, fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) : ℤ) - 70368744177664 * nf := by
      rw [sum_Fs S FL 58 nf (fun i _ => (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) - 70368744177664) mf mfe, sum_sub_distrib]
      push_cast; simp; ring
    have e2 : ((Fs S FL 58 nf).length : ℤ) = nf := by unfold Fs; simp
    have e3 : ∑ i ∈ Icc 1 V.n, (((vb S (cnt S FL 58 nf) WL ET i : ℕ) : ℤ) - 281474976710656) = ((∑ i ∈ range V.n, vb S (cnt S FL 58 nf) WL ET (i + 1) : ℕ) : ℤ) - 281474976710656 * V.n := by
      rw [sum_shift, sum_sub_distrib]; push_cast; simp; ring
    have e4 : ∑ j ∈ Icc 4 7, (V.q j : ℤ) * ((et ET (j - 4) : ℕ) - 140737488355328) = ((sm4 fun j => Nat.mul (qu S j) (et ET j) : ℕ) : ℤ) - 140737488355328 * ((sm4 fun j => qu S j : ℕ) : ℤ) := by
      rw [show (Icc 4 7 : Finset ℕ) = {4, 5, 6, 7} from rfl, sm4_eq, sm4_eq, qu_ok E (by norm_num : 0 < 4), qu_ok E (by norm_num : 1 < 4), qu_ok E (by norm_num : 2 < 4), qu_ok E (by norm_num : 3 < 4)]
      simp only [Nat.mul_eq]
      rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
      push_cast; ring
    rw [e1, e2, e3, e4]
    obtain ⟨u, rfl⟩ : ∃ u, u = nv - V.n := ⟨_, rfl⟩
    obtain ⟨t, ht'⟩ : ∃ t, t = 2 * nv - (nf + 4) := ⟨_, rfl⟩
    have t1 : (t : ℤ) = 2 * nv - 4 - nf := by omega
    have u1 : ((nv - V.n : ℕ) : ℤ) = nv - V.n := by omega
    rw [← ht'] at hfin
    rw [← t1, ← u1]
    generalize nv - V.n = u at *
    zify at hfin
    push_cast at hfin ⊢
    nlinarith [hfin]

/-- **The check ANGLE is sound**: a state of the search with an accepted certificate has no completion. -/
theorem angle_ok (O : GrOk G c0 m l J) (E : Enc S V) (Re : Wide.Real T w V b P0 Hs φ) (ht : T.Sphere) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y Rr g) (sp : Sep c0 Y) (h0 : 0 ≤ c0) (h1 : c0 < 1) {R EN s : ℕ}
    (h : angle G nv S nf FL R EN WL UL ET s LN CC H = true) : False := by
  unfold angle at h
  rw [force_eq] at h
  obtain ⟨ho, h⟩ := pas_ok h
  simp only [force_eq] at h
  have hi : Nat.shiftLeft G.one 47 = pk J fun _ => 2 ^ 47 := by
    rw [O.one]; show (pk J fun _ => 1) <<< 47 = _; rw [Nat.shiftLeft_eq, mul_comm, pk_one]
  have k0 : Nat.add G.a.AL G.b.AL = kk J (fun x => x.2.1) fun x => x.2.2 := by rw [O.a.AL, O.b.AL]; exact pk_add
  have k1 : Nat.add G.b.AL G.c.AL = kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2 := by rw [O.b.AL, O.c.AL]; exact pk_add
  have k2 : Nat.add G.c.AL G.a.AL = kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1 := by rw [O.c.AL, O.a.AL]; exact pk_add
  rw [hi, k0, k1, k2, nn_ok E] at h
  obtain ⟨hf, h⟩ := an_iff.mp h
  obtain ⟨hout, h⟩ := an_iff.mp h
  obtain ⟨hu, h⟩ := an_iff.mp h
  obtain ⟨hv, h⟩ := an_iff.mp h
  obtain ⟨hn, h⟩ := an_iff.mp h
  have h := blt_iff.mp h
  rw [sm_eq, sm_eq, sm_eq] at h
  have hf := all_iff.mp hf
  simp only [fa_eq] at hf
  refine angle_asm O E Re ht reg deg M sp h0 h1 s ho hf hout (fun nN j hj q0 => ?_) (all_iff.mp hv) (ble_iff.mp hn) h
  · rcases oor_iff.mp hu with k | k
    · have := ble_iff.mp k; omega
    · rcases oor_iff.mp (four_iff.mp k j hj) with k | k
      · exact absurd (beq_iff.mp k) q0
      · exact k
end Tammes.Big.C
