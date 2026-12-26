import Tammes.BigCutLem
import Tammes.CutPack

/-! # The kernel check PACK is sound (worker E)

`Tammes.Big.C.pack … = true` gives all hypotheses of `Tammes.Cut.pack` for the known part of the triangulation, so this state of the search has no completion within the budget.
The charges: number `x` of `chm` (16 bits for each row) holds the amounts of the rows with the vertex `x`; the disjunction of three of them holds the amounts of the rows that touch the face; the remainder
modulo `2^16 - 1` is the sum of all amounts in it. -/

noncomputable section
namespace Tammes.Big.C
open Hull27 Hull27.Atlas Finset
open scoped Classical
open Tammes.Wide (View byt)
open Tammes.Packed
open Tammes.Cut (Part Row fc dl ve chg)
open Tammes.Star (Cost VOk ds)
open StarK (Vl f64 f40 cod)

/-! ## Packed numbers -/
theorem or_split (k a b c d : ℕ) (hb : b < 2 ^ k) (hd : d < 2 ^ k) : (b + 2 ^ k * a) ||| (d + 2 ^ k * c) = (b ||| d) + 2 ^ k * (a ||| c) := by
  have h1 : ((b + 2 ^ k * a) ||| (d + 2 ^ k * c)) % 2 ^ k = b ||| d := by
    rw [Nat.or_mod_two_pow, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd]
  have h2 : ((b + 2 ^ k * a) ||| (d + 2 ^ k * c)) / 2 ^ k = a ||| c := by
    rw [Nat.or_div_two_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hd, zero_add, zero_add]
  have := Nat.mod_add_div ((b + 2 ^ k * a) ||| (d + 2 ^ k * c)) (2 ^ k)
  rw [h1, h2] at this
  exact this.symm
theorem packSum_or (w : ℕ) : ∀ (m : ℕ) (f g : ℕ → ℕ), (∀ j, j < m → f j < 2 ^ w) → (∀ j, j < m → g j < 2 ^ w) → packSum w m f ||| packSum w m g = packSum w m (fun j => f j ||| g j)
  | 0, f, g, _, _ => by simp
  | m + 1, f, g, hf, hg => by
    rw [packSum_succ w m f, packSum_succ w m g, packSum_succ w m (fun j => f j ||| g j), or_split w _ _ _ _ (hf 0 (Nat.succ_pos m)) (hg 0 (Nat.succ_pos m)),
      packSum_or w m _ _ (fun j hj => hf (j + 1) (Nat.succ_lt_succ hj)) (fun j hj => hg (j + 1) (Nat.succ_lt_succ hj))]
/-- casting out `2^16 - 1` -/
theorem packSum_cast (r : ℕ) (f : ℕ → ℕ) : packSum 16 r f % 65535 = (∑ j ∈ range r, f j) % 65535 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e : packSum 16 (r + 1) f = packSum 16 r f + f r * 2 ^ (16 * r) := by unfold packSum; rw [sum_range_succ]
    have p : 2 ^ (16 * r) % 65535 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
    rw [e, sum_range_succ, Nat.add_mod, ih, Nat.mul_mod, p, mul_one, Nat.mod_mod, ← Nat.add_mod]
/-- the set of the numbers in a list -/
theorem ms_eq {Wd : ℕ} (W0 : 0 < Wd) : ∀ {L : List ℕ}, (∀ y ∈ L, y < 32) → ms Wd L = packSum Wd 32 fun y => if y ∈ L then 1 else 0
  | [], _ => by simp [ms, packSum]
  | y :: L, h => by
    have hy := h y (List.mem_cons_self ..)
    have e : ms Wd (y :: L) = pw (Nat.mul Wd y) ||| ms Wd L := rfl
    have e2 : pw (Nat.mul Wd y) = packSum Wd 32 fun k => if k = y then 1 else 0 := by
      rw [pw_eq]
      unfold packSum
      rw [sum_eq_single y (fun b _ hb => by dsimp only; rw [if_neg hb, zero_mul]) fun h => absurd (mem_range.mpr hy) h]; dsimp only; rw [if_pos rfl, one_mul]; rfl
    have one : (1 : ℕ) < 2 ^ Wd := Nat.one_lt_two_pow (by omega)
    rw [e, e2, ms_eq W0 fun x hx => h x (List.mem_cons_of_mem _ hx), packSum_or _ _ _ _ (fun j _ => by split_ifs <;> omega) fun j _ => by split_ifs <;> omega]
    refine packSum_congr _ _ fun j _ => ?_
    simp only [List.mem_cons]
    by_cases a : j = y
    · subst a; rw [if_pos rfl, if_pos (Or.inl rfl)]; split_ifs <;> rfl
    · by_cases b : j ∈ L
      · rw [if_neg a, if_pos b, if_pos (Or.inr b)]; rfl
      · rw [if_neg a, if_neg b, if_neg (by tauto)]; rfl

/-! ## The rows -/
/-- the row `R` of the certificate -/
def rowL (S RW R : ℕ) : Row := row S RW R (fun a x => .one a x) (fun a x y => .two a x y) fun a x L => .ring a x L
theorem row_eq {α : Type} (S RW R : ℕ) (one : ℕ → ℕ → α) (two : ℕ → ℕ → ℕ → α) (rng : ℕ → ℕ → List ℕ → α) :
    row S RW R one two rng = Row.rec (motive := fun _ => α) one two rng (rowL S RW R) := by
  unfold rowL row
  simp only [force_eq]
  generalize Nat.land (fd RW (Nat.mul 24 R) 16777215) 3 = k
  rcases k with _ | _ | k <;> rfl
theorem amt_lt (S RW R : ℕ) : (rowL S RW R).amt < 4096 := by
  have a : Nat.shiftRight (fd RW (Nat.mul 24 R) 16777215) 12 < 4096 := by
    have := fd_lt 24 RW (Nat.mul 24 R)
    show (fd RW (Nat.mul 24 R) (2 ^ 24 - 1)) >>> 12 < 4096
    rw [Nat.shiftRight_eq_div_pow]; omega
  unfold rowL row
  simp only [force_eq]
  generalize Nat.land (fd RW (Nat.mul 24 R) 16777215) 3 = k
  rcases k with _ | _ | k <;> exact a

variable {nv : ℕ} {T : Atlas nv} {S RW r nf FL : ℕ} {V : View} {φ : ℕ → Fin nv} {Hs : List (List ℕ)} {w : Fin nv → ℕ} {b : ℕ} {P0 : ℕ → Prop} {F : List (ℕ × ℕ × ℕ)}

theorem idk_iff {n x : ℕ} : idk n x = true ↔ 1 ≤ x ∧ x ≤ n := by unfold idk; rw [an_iff, ble_iff, ble_iff]
/-- the list of the neighbours -/
theorem ring_succ (S x d y : ℕ) : ring S x (d + 1) y = y :: ring S x d (th S x y) := rfl
theorem ring_len (S x : ℕ) : ∀ d y, (ring S x d y).length = d
  | 0, _ => rfl
  | d + 1, y => by rw [ring_succ, List.length_cons, ring_len S x d]
theorem ring_next (S x : ℕ) : ∀ d y i, i + 1 < d → (ring S x d y).getD (i + 1) 0 = th S x ((ring S x d y).getD i 0)
  | 0, _, _, h => absurd h (by omega)
  | d + 1, y, i, h => by
    rw [ring_succ]
    cases i with
    | zero =>
      obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      rw [ring_succ]; rfl
    | succ i =>
      rw [List.getD_cons_succ, List.getD_cons_succ]; exact ring_next S x d _ i (by omega)
theorem rngK_iff {S n x : ℕ} {L : List ℕ} : rngK S n x L = true ↔ ∀ y ∈ L, (1 ≤ y ∧ y ≤ n) ∧ 0 < dg S y ∧ 0 < th S x y := by
  induction L with
  | nil => simp [rngK]
  | cons y L ih =>
    have e : rngK S n x (y :: L) = an (an (an (idk n y) (Nat.blt 0 (dg S y))) (Nat.blt 0 (th S x y))) (rngK S n x L) := rfl
    rw [e, an_iff, an_iff, an_iff, idk_iff, blt_iff, blt_iff, ih, List.forall_mem_cons]; tauto

theorem row_good (E : Enc S V) (Re : Wide.Real T w V b P0 Hs φ) (rg : T.Regular) {R : ℕ} (h : rowOK S V.n RW R = true) : (rowL S RW R).Good T V.n φ V.lab := by
  have n31 := E.n28
  have ed : ∀ {x y : ℕ}, 1 ≤ x ∧ x ≤ V.n → 1 ≤ y ∧ y ≤ V.n → 0 < th S x y → T.edge (φ x) (φ y) ∧ T.turn (φ x) (φ y) = φ (th S x y) := fun {x y} hx hy ht => by
    rw [th_ok E (by omega) hy.1 (by omega)] at ht ⊢
    exact Re.map.edge x y (by omega)
  have d0 : ∀ {x : ℕ}, 1 ≤ x ∧ x ≤ V.n → 0 < dg S x → V.lab x ≠ 0 := fun hx h => by rw [dg_ok E hx.1 (by omega)] at h; omega
  unfold rowOK at h
  rw [row_eq] at h
  have rl : ∀ a x L, rowL S RW R = .ring a x L → ∃ y, L = ring S x (dg S x) y := by
    intro a x L e
    unfold rowL row at e
    simp only [force_eq] at e
    generalize Nat.land (fd RW (Nat.mul 24 R) 16777215) 3 = k at e
    rcases k with _ | _ | k
    · exact absurd e (by simp)
    · exact absurd e (by simp)
    · injection e with e1 e2 e3
      subst e2; exact ⟨_, e3.symm⟩
  cases hR : rowL S RW R with
  | one a x => rw [hR] at h; exact idk_iff.mp h
  | two a x y =>
    rw [hR] at h
    obtain ⟨h1, h2⟩ := an_iff.mp h
    obtain ⟨a1, a2⟩ := an_iff.mp h1
    obtain ⟨h2, h3⟩ := an_iff.mp h2
    obtain ⟨b1, b2⟩ := an_iff.mp h2
    have a1 := idk_iff.mp a1
    have b1 := idk_iff.mp b1
    have h3 : 0 < th S x y + th S y x := blt_iff.mp h3
    refine ⟨⟨a1.1, a1.2, d0 a1 (blt_iff.mp a2)⟩, ⟨b1.1, b1.2, d0 b1 (blt_iff.mp b2)⟩, ?_⟩
    by_cases c : 0 < th S x y
    · exact (ed a1 b1 c).1
    · exact rg.rev (ed b1 a1 (by omega)).1
  | ring a x L =>
    obtain ⟨y, hL⟩ := rl a x L hR
    rw [hR] at h
    obtain ⟨h1, h2⟩ := an_iff.mp h
    obtain ⟨a1, a2⟩ := an_iff.mp h1
    have a1 := idk_iff.mp a1
    have h2 := rngK_iff.mp h2
    have ln : L.length = V.lab x := by rw [hL, ring_len, dg_ok E a1.1 (by omega)]
    have at' : ∀ i, i < V.lab x → L.getD i 0 ∈ L := fun i hi => by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    refine ⟨⟨a1.1, a1.2, d0 a1 (blt_iff.mp a2)⟩, fun y hy => ⟨(h2 y hy).1.1, (h2 y hy).1.2, d0 (h2 y hy).1 (h2 y hy).2.1⟩, ln, fun i hi => (ed a1 (h2 _ (at' i hi)).1 (h2 _ (at' i hi)).2.2).1, fun i hi => ?_⟩
    rw [(ed a1 (h2 _ (at' i (by omega))).1 (h2 _ (at' i (by omega))).2.2).2]
    congr 1
    rw [hL, ring_next S x _ y i (by rw [dg_ok E a1.1 (by omega)]; exact hi)]

theorem good_lt {n : ℕ} (n31 : n ≤ 31) {h : ℕ → ℕ} {R : Row} (g : R.Good T n φ h) : ∀ y ∈ R.marks, y < 32 := by
  intro y hy
  cases R with
  | one a x => simp only [Row.marks, List.mem_singleton] at hy; have := g.2; omega
  | two a x z =>
    simp only [Row.marks, List.mem_cons, List.not_mem_nil, or_false] at hy
    have := g.1.2.1; have := g.2.1.2.1; omega
  | ring a x L =>
    simp only [Row.marks, List.mem_cons] at hy
    rcases hy with rfl | hy
    · have := g.1.2.1; omega
    · have := (g.2.1 y hy).2.1; omega

/-! ## The charges -/
def rows (S RW r : ℕ) : List Row := (List.range r).map (rowL S RW)
theorem sum_rows (f : Row → ℕ) : ((rows S RW r).map f).sum = ∑ R ∈ range r, f (rowL S RW R) := by
  unfold rows
  induction r with
  | zero => rfl
  | succ r ih => rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih, sum_range_succ]; simp
/-- the amounts of the rows with the vertex `x` -/
def lnv (S RW : ℕ) (D : Row → Prop) (R : ℕ) : ℕ := if D (rowL S RW R) then (rowL S RW R).amt else 0
theorem lnv_lt (S RW : ℕ) (D : Row → Prop) (R : ℕ) : lnv S RW D R < 2 ^ 16 := by
  unfold lnv; have := amt_lt S RW R; split_ifs <;> omega
theorem ite_same (j a : ℕ) (L : List ℕ) {i i' : Decidable (j ∈ L)} : @_root_.ite ℕ (j ∈ L) i a 0 = @_root_.ite ℕ (j ∈ L) i' a 0 := by
  rw [Subsingleton.elim i i']
theorem chm_eq (r0 : 0 < r) (g : ∀ R < r, ∀ y ∈ (rowL S RW R).marks, y < 32) :
    chm S RW r (16 * r) = packSum (16 * r) 32 fun x => packSum 16 r (lnv S RW fun R => x ∈ R.marks) := by
  have e1 : ∀ R < r, (row S RW R (fun a x => Nat.shiftLeft (Nat.mul a (ms (16 * r) [x])) (Nat.mul 16 R)) (fun a x y => Nat.shiftLeft (Nat.mul a (ms (16 * r) [x, y])) (Nat.mul 16 R))
      fun a x L => Nat.shiftLeft (Nat.mul a (ms (16 * r) (List.cons x L))) (Nat.mul 16 R)) = packSum (16 * r) 32 fun x => lnv S RW (fun R => x ∈ R.marks) R * 2 ^ (16 * R) := by
    intro R hR
    have e : ∀ a L, (∀ y ∈ L, y < 32) → Nat.shiftLeft (Nat.mul a (ms (16 * r) L)) (Nat.mul 16 R) = packSum (16 * r) 32 fun x => (if x ∈ L then a else 0) * 2 ^ (16 * R) := by
      intro a L hL
      show (a * ms (16 * r) L) <<< (16 * R) = _
      rw [Nat.shiftLeft_eq, ms_eq (by omega) hL, mul_assoc, mul_comm (packSum _ _ _), ← mul_assoc, ← packSum_mul]
      exact packSum_congr _ _ fun j _ => by split_ifs <;> ring
    have gR := g R hR
    rw [row_eq]
    unfold lnv
    cases hr : rowL S RW R with
    | one a x =>
      rw [hr] at gR
      show Nat.shiftLeft (Nat.mul a (ms (16 * r) [x])) (Nat.mul 16 R) = _
      rw [e a [x] gR]; exact packSum_congr _ _ fun j _ => congrArg (· * 2 ^ (16 * R)) (ite_same j a [x])
    | two a x y =>
      rw [hr] at gR
      show Nat.shiftLeft (Nat.mul a (ms (16 * r) [x, y])) (Nat.mul 16 R) = _
      rw [e a [x, y] gR]; exact packSum_congr _ _ fun j _ => congrArg (· * 2 ^ (16 * R)) (ite_same j a [x, y])
    | ring a x L =>
      rw [hr] at gR
      show Nat.shiftLeft (Nat.mul a (ms (16 * r) (x :: L))) (Nat.mul 16 R) = _
      rw [e a (x :: L) gR]; exact packSum_congr _ _ fun j _ => congrArg (· * 2 ^ (16 * R)) (ite_same j a (x :: L))
  unfold chm
  rw [sm_eq, sum_congr rfl fun R hR => e1 R (mem_range.mp hR), ← packSum_sum]
  exact packSum_congr _ _ fun x _ => rfl
theorem lane_eq (g : ∀ R < r, ∀ y ∈ (rowL S RW R).marks, y < 32) {x : ℕ} (hx : x < 32) :
    lane (chm S RW r (Nat.mul 16 r)) (Nat.mul 16 r) (Nat.sub (pw (Nat.mul 16 r)) 1) x = packSum 16 r (lnv S RW fun R => x ∈ R.marks) := by
  rcases Nat.eq_zero_or_pos r with rfl | r0
  · have : chm S RW 0 (Nat.mul 16 0) = 0 := rfl
    rw [this]; simp [lane, pw]
  · rw [show Nat.mul 16 r = 16 * r from rfl, chm_eq r0 g, pw_eq]
    show fd _ (16 * r * x) (2 ^ (16 * r) - 1) = _
    rw [fd_eq, ← slot_eq, slot_packSum _ _ _ (fun j _ => packSum_lt _ _ _ fun R _ => lnv_lt S RW _ R) x hx]
/-- the sum of the amounts, without a remainder -/
theorem cast_ok (h : amts S RW r < 65535) (D : Row → Prop) : packSum 16 r (lnv S RW D) % 65535 = chg (rows S RW r) D := by
  have a : chg (rows S RW r) D = ∑ R ∈ range r, lnv S RW D R := sum_rows _
  have c : amts S RW r = ∑ R ∈ range r, (rowL S RW R).amt := by
    unfold amts; rw [sm_eq]
    refine sum_congr rfl fun R _ => ?_
    rw [row_eq]; cases rowL S RW R <;> rfl
  have d : ∑ R ∈ range r, lnv S RW D R ≤ ∑ R ∈ range r, (rowL S RW R).amt := sum_le_sum fun R _ => by unfold lnv; split_ifs <;> omega
  rw [packSum_cast, a, Nat.mod_eq_of_lt (by omega)]
theorem lor_ok (D E' : Row → Prop) : packSum 16 r (lnv S RW D) ||| packSum 16 r (lnv S RW E') = packSum 16 r (lnv S RW fun R => D R ∨ E' R) := by
  rw [packSum_or _ _ _ _ (fun R _ => lnv_lt S RW _ R) fun R _ => lnv_lt S RW _ R]
  refine packSum_congr _ _ fun R _ => ?_
  unfold lnv
  by_cases c : D (rowL S RW R) <;> by_cases d : E' (rowL S RW R) <;> simp [c, d]

/-! ## The prices -/
theorem codL_eq (E : Enc S V) : ∀ {L : List ℕ}, (∀ y ∈ L, 1 ≤ y ∧ y ≤ V.n) → codL S L = cod (L.map fun i => V.lab i - 4)
  | [], _ => rfl
  | y :: L, h => by
    have n31 := E.n28
    have e : codL S (y :: L) = (dg S y - 4) + 4 * codL S L := rfl
    have hy := h y (List.mem_cons_self ..)
    rw [e, codL_eq E fun x hx => h x (List.mem_cons_of_mem _ hx), dg_ok E hy.1 (by omega)]; rfl
theorem pr_eq (E : Enc S V) {U : Vl} {z R : ℕ} (g : (rowL S RW R).Good T V.n φ V.lab) : prK U S z RW R = (rowL S RW R).amt * (rowL S RW R).pr U V.lab z := by
  have n31 := E.n28
  unfold prK
  rw [row_eq]
  cases hr : rowL S RW R with
  | one a x =>
    rw [hr] at g
    simp only [force_eq, ite_eq, Row.amt, Row.pr]
    rw [dg_ok E g.1 (by have := g.2; omega)]
    show a * _ = a * _
    congr 1
    by_cases c : V.lab x = 0
    · rw [if_pos c, if_neg (fun k => by have := blt_iff.mp k; omega)]
    · rw [if_neg c, if_pos (blt_iff.mpr (by omega))]; rfl
  | two a x y =>
    rw [hr] at g
    simp only [Row.amt, Row.pr]
    rw [dg_ok E g.1.1 (by have := g.1.2.1; omega), dg_ok E g.2.1.1 (by have := g.2.1.2.1; omega)]; rfl
  | ring a x L =>
    rw [hr] at g
    simp only [Row.amt, Row.pr]
    rw [dg_ok E g.1.1 (by have := g.1.2.1; omega), codL_eq E fun y hy => ⟨(g.2.1 y hy).1, (g.2.1 y hy).2.1⟩]; rfl

/-- **The check PACK is sound**: a state of the search with an accepted certificate has no completion with the lower bounds `U` and the budget `B`. -/
theorem pack_ok {p : Fin nv → Fin nv → ℝ} (E : Enc S V) (Re : Wide.Real T w V b P0 Hs φ) (rg : T.Regular) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (c : Cost T p)
    (clq : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) {U : Vl} (H : VOk U T p) {B : ℕ} (hB : ds T p ≤ 3 * B) {m z : ℕ}
    (h : pack U B S nf FL r RW m z = true) : False := by
  have n31 := E.n28
  unfold pack at h
  rw [force_eq] at h
  obtain ⟨ho, h⟩ := pas_ok h
  simp only [force_eq] at h
  rw [nn_ok E] at h
  obtain ⟨hr, h⟩ := an_iff.mp h
  obtain ⟨ha, h⟩ := an_iff.mp h
  obtain ⟨hf, h⟩ := an_iff.mp h
  obtain ⟨hv, h⟩ := an_iff.mp h
  have h := blt_iff.mp h
  have ha := blt_iff.mp ha
  have P := part_ok E Re reg ho
  have good : ∀ R < r, (rowL S RW R).Good T V.n φ V.lab := fun R hR => row_good E Re rg (all_iff.mp hr R hR)
  have g32 : ∀ R < r, ∀ y ∈ (rowL S RW R).marks, y < 32 := fun R hR => good_lt n31 (good R hR)
  refine Cut.pack P rg c clq H hB (rows := rows S RW r) (fun R hRr => ?_) (m := m) (z := z) (fun f hf' => ?_) (fun i i1 i2 no => ?_) ?_
  · obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hRr; exact good R (List.mem_range.mp hR)
  · obtain ⟨i, hi, rfl⟩ := mem_Fs.mp hf'
    have k := all_iff.mp hf i hi
    try dsimp only at k
    rw [fa_eq] at k
    have l := P.lab _ hf'
    have t := P.lt _ hf'
    rw [lane_eq g32 (by omega), lane_eq g32 (by omega), lane_eq g32 (by omega)] at k
    rw [show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, lor_ok, lor_ok] at k
    have k := ble_iff.mp k
    rw [show ∀ a b : ℕ, Nat.mod a b = a % b from fun _ _ => rfl, cast_ok ha] at k
    exact k
  · have k := all_iff.mp hv (i - 1) (by omega)
    try dsimp only at k
    rw [show Nat.add (i - 1) 1 = i from Nat.sub_add_cancel i1] at k
    rcases oor_iff.mp k with k | k
    · exact absurd ((cl_ok E P rg i1 i2).mp k) no
    · rw [lane_eq g32 (by omega)] at k
      have k := ble_iff.mp k
      rwa [show ∀ a b : ℕ, Nat.mod a b = a % b from fun _ _ => rfl, cast_ok ha] at k
  · have e1 : ((Icc 1 V.n).filter (V.lab · = 0)).card = sm V.n fun i => ite (Nat.blt 0 (dg S (Nat.add i 1))) 0 1 := by
      rw [sm_eq, card_filter]
      have sh : ∀ n (f : ℕ → ℕ), ∑ i ∈ Icc 1 n, f i = ∑ i ∈ range n, f (i + 1) := fun n f => by
        induction n with
        | zero => simp
        | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]
      rw [sh]
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.mp hi
      rw [ite_eq, show Nat.add i 1 = i + 1 from rfl, dg_ok E (by omega) (by omega)]
      by_cases c : V.lab (i + 1) = 0
      · rw [if_pos c, if_neg (fun k => by have := blt_iff.mp k; omega)]
      · rw [if_neg c, if_pos (blt_iff.mpr (by omega))]
    have e2 : ((rows S RW r).map fun R => R.amt * R.pr U V.lab z).sum = sm r fun R => prK U S z RW R := by
      rw [sum_rows, sm_eq]; exact sum_congr rfl fun R hR => (pr_eq E (good R (mem_range.mp hR))).symm
    have e3 : ∑ j ∈ Icc 4 7, V.q j * min (f64 U.L (j - 4)) z = sm4 fun j => Nat.mul (qu S j) (mn (f64 U.L j) z) := by
      rw [show (Icc 4 7 : Finset ℕ) = {4, 5, 6, 7} from rfl]
      show _ = Nat.mul (qu S 0) (mn (f64 U.L 0) z) + (Nat.mul (qu S 1) (mn (f64 U.L 1) z) + (Nat.mul (qu S 2) (mn (f64 U.L 2) z) + Nat.mul (qu S 3) (mn (f64 U.L 3) z)))
      rw [qu_ok E (by norm_num : 0 < 4), qu_ok E (by norm_num : 1 < 4), qu_ok E (by norm_num : 2 < 4), qu_ok E (by norm_num : 3 < 4), mn_eq, mn_eq, mn_eq, mn_eq,
        sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
      rfl
    rw [e1, e2, e3]
    exact h
end Tammes.Big.C
