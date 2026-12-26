import Tammes.StarClsK
import Tammes.StarFlip

/-! # Every stated bound holds (worker E)

`VOk V T p`: the numbers of the table `V` are lower bounds for the stars, the pairs of adjacent stars and the stars with their second rings in `T`, for the cost `p`. `vok_of`: this follows
from the kernel checks of the rows and of the coverage. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
open FaceK (force and2)
open CertK (and2_iff fast_force all_iff)

variable {nv : ℕ} {T : Atlas nv} {c0 : ℝ} {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → V} {P : Pm} {m : ℕ} {l : List ℕ}

structure VOk (V : Vl) (T : Atlas nv) (p : Fin nv → Fin nv → ℝ) : Prop where
  L : ∀ v, (f64 V.L (cd T v) : ℝ) ≤ st T p v
  D : ∀ v x, T.edge v x → (f64 V.D (4 * cd T v + cd T x) : ℝ) ≤ Ds T p v x
  R : ∀ v u, T.edge v u → (f40 (V.R (cd T v)) (cod (wd T v u)) : ℝ) ≤ Rs T p v

theorem allL_iff {α : Type} {f : α → Bool} : ∀ {l : List α}, allL f l = true ↔ ∀ x ∈ l, f x = true
  | [] => by simp [allL]
  | a :: l => by
    have : allL f (a :: l) = and2 (f a) (allL f l) := rfl
    rw [this, and2_iff, allL_iff, List.forall_mem_cons]
theorem exL_iff {α : Type} {f : α → Bool} : ∀ {l : List α}, exL f l = true → ∃ x ∈ l, f x = true
  | [], h => absurd h (by simp [exL])
  | a :: l, h => by
    have : exL f (a :: l) = Bool.rec (motive := fun _ => Bool) (exL f l) true (f a) := rfl
    rw [this] at h
    cases e : f a with
    | true => exact ⟨a, List.mem_cons_self .., e⟩
    | false => rw [e] at h; obtain ⟨x, hx, h⟩ := exL_iff h; exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

theorem allL_app {α : Type} {f : α → Bool} {a b : List α} (h : allL f a = true) (k : allL f b = true) : allL f (a ++ b) = true :=
  allL_iff.mpr fun x hx => (List.mem_append.mp hx).elim (allL_iff.mp h x) (allL_iff.mp k x)
theorem all_nil {α : Type} {f : α → Prop} : ∀ x ∈ ([] : List α), f x := fun _ h => absurd h (List.not_mem_nil)
theorem all_cons {α : Type} {f : α → Prop} {a : α} {l : List α} (h : f a) (k : ∀ x ∈ l, f x) : ∀ x ∈ a :: l, f x := List.forall_mem_cons.mpr ⟨h, k⟩

/-! ### Numbers of words -/
theorem cod_cons (a : ℕ) (w : List ℕ) : cod (a :: w) = a + 4 * cod w := rfl
theorem cod_app (a : ℕ) : ∀ w : List ℕ, cod (w ++ [a]) = cod w + 4 ^ w.length * a
  | [] => by rw [List.nil_append, cod_cons]; simp [cod]
  | b :: w => by rw [List.cons_append, cod_cons, cod_cons, cod_app a w, List.length_cons, pow_succ]; ring
theorem cod_inj : ∀ {w z : List ℕ}, w.length = z.length → (∀ a ∈ w, a < 4) → (∀ a ∈ z, a < 4) → cod w = cod z → w = z
  | [], [], _, _, _, _ => rfl
  | [], b :: z, h, _, _, _ => by simp at h
  | a :: w, [], h, _, _, _ => by simp at h
  | a :: w, b :: z, h, h1, h2, e => by
    rw [cod_cons, cod_cons] at e
    have := h1 a (by simp); have := h2 b (by simp)
    obtain rfl : a = b := by omega
    have e' : cod w = cod z := by omega
    exact congrArg (a :: ·) (cod_inj (by simpa using h) (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx])) e')
theorem codr_eq : ∀ (w z : List ℕ), codr w (cod z) = cod (w.reverse ++ z)
  | [], _ => rfl
  | a :: w, z => by
    have h : codr (a :: w) (cod z) = force (Nat.add a (Nat.mul 4 (cod z))) (codr w) := rfl
    rw [h, fast_force]
    refine (codr_eq w (a :: z)).trans ?_
    rw [List.reverse_cons, List.append_assoc]; rfl
theorem cod_lt : ∀ {w : List ℕ}, (∀ a ∈ w, a < 4) → cod w < 4 ^ w.length
  | [], _ => by simp [cod]
  | a :: w, h => by
    have := cod_lt (w := w) fun x hx => h x (by simp [hx])
    have := h a (by simp)
    rw [cod_cons, List.length_cons, pow_succ]; omega
theorem small4_iff : ∀ {w : List ℕ}, small4 w = true → ∀ a ∈ w, a < 4
  | [], _ => by simp
  | a :: w, h => by
    have h : and2 (Nat.blt a 4) (small4 w) = true := h
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    exact List.forall_mem_cons.mpr ⟨Nat.le_of_ble_eq_true h1, small4_iff h2⟩
/-- one turn -/
theorem cod_turn {w : List ℕ} (h : ∀ a ∈ w, a < 4) (h0 : 0 < w.length) : cod w / 4 + 4 ^ (w.length - 1) * (cod w % 4) = cod (w.rotate 1) := by
  cases w with
  | nil => simp at h0
  | cons a w =>
    have := h a (by simp)
    rw [List.rotate_cons_succ, List.rotate_zero, cod_app, cod_cons, List.length_cons, Nat.add_sub_cancel]
    rw [show (a + 4 * cod w) / 4 = cod w by omega, show (a + 4 * cod w) % 4 = a by omega]

/-- `z` is a turn of `w` or of its reflection -/
def Turn (z w : List ℕ) : Prop := ∃ k, z = w.rotate k ∨ z = w.reverse.rotate k
/-- the marks `mm` are words with a row in `L` that is large enough -/
def Mark (T d mm : ℕ) (Q : List ℕ → ℕ → Prop) : Prop := ∀ z : List ℕ, z.length = d → (∀ a ∈ z, a < 4) → mm.testBit (cod z) = true → ∃ s, f40 T (cod z) ≤ s ∧ Q z s

theorem orb_ok {t s d : ℕ} {Q : List ℕ → ℕ → Prop} {f : ℕ → Bool} (d0 : 0 < d) : ∀ {n : ℕ} {w : List ℕ} {mm : ℕ}, w.length = d → (∀ a ∈ w, a < 4) → (∀ k, Q (w.rotate k) s) → Mark t d mm Q →
    orb t s (4 ^ (d - 1)) n (cod w) mm f = true → ∃ mm', Mark t d mm' Q ∧ f mm' = true
  | 0, w, mm, _, _, _, M, h => ⟨mm, M, h⟩
  | n + 1, w, mm, wl, w4, q, M, h => by
    have h : and2 (Nat.ble (f40 t (cod w)) s) (force (Nat.lor mm (Nat.shiftLeft 1 (cod w))) fun mm => force (Nat.add (Nat.div (cod w) 4) (Nat.mul (4 ^ (d - 1)) (Nat.mod (cod w) 4))) fun c =>
      orb t s (4 ^ (d - 1)) n c mm f) = true := h
    simp only [fast_force, and2_iff] at h
    obtain ⟨h1, h⟩ := h
    have e : Nat.add (Nat.div (cod w) 4) (Nat.mul (4 ^ (d - 1)) (Nat.mod (cod w) 4)) = cod (w.rotate 1) := by rw [← cod_turn w4 (by omega), wl]; rfl
    rw [e] at h
    refine orb_ok d0 (w := w.rotate 1) (by rw [List.length_rotate, wl]) (fun a ha => w4 a (List.mem_rotate.mp ha)) (fun k => by rw [List.rotate_rotate]; exact q _) ?_ h
    intro z zl z4 hz
    have hz : (mm ||| (1 <<< cod w)).testBit (cod z) = true := hz
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft] at hz
    rcases hz with hz | hz
    · exact M z zl z4 hz
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
      have hc : cod z = cod w := by
        have a := hz.2
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at a
        have := hz.1; omega
      obtain rfl := cod_inj (by rw [zl, wl]) z4 w4 hc
      exact ⟨s, Nat.le_of_ble_eq_true h1, by simpa using q 0⟩

theorem cov1_ok {t d : ℕ} {Q : List ℕ → ℕ → Prop} {f : ℕ → Bool} (d0 : 0 < d) {r : Rw} {mm : ℕ} (q : ∀ z, Turn z r.w → Q z r.s) (M : Mark t d mm Q) (h : cov1 t (4 ^ (d - 1)) d r mm f = true) :
    ∃ mm', Mark t d mm' Q ∧ f mm' = true := by
  unfold cov1 at h
  simp only [fast_force, and2_iff] at h
  obtain ⟨⟨h1, h2⟩, h⟩ := h
  have wl : r.w.length = d := by rw [← len_eq]; exact Nat.eq_of_beq_eq_true h1
  have w4 := small4_iff h2
  obtain ⟨mm', M', h⟩ := orb_ok d0 wl w4 (fun k => q _ ⟨k, Or.inl rfl⟩) M h
  have e : codr r.w 0 = cod r.w.reverse := by have := codr_eq r.w []; rwa [List.append_nil] at this
  rw [e] at h
  exact orb_ok d0 (by rw [List.length_reverse, wl]) (fun a ha => w4 a (List.mem_reverse.mp ha)) (fun k => q _ ⟨k, Or.inr rfl⟩) M' h
theorem covL_ok {t d : ℕ} {Q : List ℕ → ℕ → Prop} {f : ℕ → Bool} (d0 : 0 < d) : ∀ {l : List Rw} {mm : ℕ}, (∀ r ∈ l, ∀ z, Turn z r.w → Q z r.s) → Mark t d mm Q → covL t (4 ^ (d - 1)) d l mm f = true →
    ∃ mm', Mark t d mm' Q ∧ f mm' = true
  | [], mm, _, M, h => ⟨mm, M, h⟩
  | r :: l, mm, q, M, h => by
    have h : cov1 t (4 ^ (d - 1)) d r mm (fun mm => covL t (4 ^ (d - 1)) d l mm f) = true := h
    obtain ⟨mm', M', h⟩ := cov1_ok d0 (q r (by simp)) M h
    exact covL_ok d0 (fun r hr => q r (by simp [hr])) M' h
theorem covLL_ok {t d : ℕ} {Q : List ℕ → ℕ → Prop} {f : ℕ → Bool} (d0 : 0 < d) : ∀ {l : List (List Rw)} {mm : ℕ}, (∀ l' ∈ l, ∀ r ∈ l', ∀ z, Turn z r.w → Q z r.s) → Mark t d mm Q →
    covLL t (4 ^ (d - 1)) d l mm f = true → ∃ mm', Mark t d mm' Q ∧ f mm' = true
  | [], mm, _, M, h => ⟨mm, M, h⟩
  | r :: l, mm, q, M, h => by
    have h : covL t (4 ^ (d - 1)) d r mm (fun mm => covLL t (4 ^ (d - 1)) d l mm f) = true := h
    obtain ⟨mm', M', h⟩ := covL_ok d0 (q r (by simp)) M h
    exact covLL_ok d0 (fun r hr => q r (by simp [hr])) M' h

/-- **Every word has a row or the bound 0.** -/
theorem covD_ok {t d : ℕ} {l : List (List Rw)} {Q : List ℕ → ℕ → Prop} (d0 : 0 < d) (q : ∀ l' ∈ l, ∀ r ∈ l', ∀ z, Turn z r.w → Q z r.s) (h : covD t (4 ^ (d - 1)) d l = true)
    {z : List ℕ} (zl : z.length = d) (z4 : ∀ a ∈ z, a < 4) : f40 t (cod z) = 0 ∨ ∃ s, f40 t (cod z) ≤ s ∧ Q z s := by
  obtain ⟨mm, M, h⟩ := covLL_ok d0 q (mm := 0) (fun z _ _ h => by simp at h) h
  have lt := cod_lt z4
  rw [zl, show d = d - 1 + 1 by omega, pow_succ] at lt
  unfold rest0 at h
  have h := all_iff.mp (all_iff.mp h (cod z / 4) (by omega)) (cod z % 4) (Nat.mod_lt _ (by norm_num))
  rw [fast_force, show Nat.add (Nat.mul 4 (cod z / 4)) (cod z % 4) = cod z from Nat.div_add_mod _ _] at h
  cases b : Nat.testBit mm (cod z) with
  | true => exact Or.inr (M z zl z4 b)
  | false => rw [b] at h; exact Or.inl (Nat.eq_of_beq_eq_true h)

/-- **All bounds of a table hold.** -/
theorem vok_of (G : Good c0 m l P.L) (B : base P = true) (H : Hyp T c0 Y R g P.q P.e (mark T)) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) {V : Vl}
    {S : List Sg} {U : List Pr} {W0 W1 W2 W3 : List (List Rw)} (hS : allL (sgOK P) S = true) (hU : allL (prOK P) U = true)
    (h0 : ∀ l ∈ W0, allL (ringOK P) l = true) (h1 : ∀ l ∈ W1, allL (ringOK P) l = true) (h2 : ∀ l ∈ W2, allL (ringOK P) l = true) (h3 : ∀ l ∈ W3, allL (ringOK P) l = true)
    (cS : covS V S = true) (cU : covP V U = true) (k0 : covD V.R0 64 4 W0 = true) (k1 : covD V.R1 256 5 W1 = true) (k2 : covD V.R2 1024 6 W2 = true) (k3 : covD V.R3 4096 7 W3 = true) :
    VOk V T (pc T c0 R g P) := by
  have cl (v) : cd T v < 4 := by have := reg v; unfold cd; omega
  have ca (v) : (T.nbr v).card = cd T v + 4 := by have := reg v; unfold cd; omega
  have hS := allL_iff.mp hS
  have hU := allL_iff.mp hU
  have C := pos_ok G B H
  refine ⟨fun v => ?_, fun v x e => ?_, fun v u e => ?_⟩
  · obtain ⟨r, hr, h⟩ := exL_iff (all_iff.mp cS _ (cl v))
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    have h1 : r.n = cd T v := Nat.eq_of_beq_eq_true h1
    have h2 : f64 V.L (cd T v) ≤ r.s := Nat.le_of_ble_eq_true h2
    exact (Nat.cast_le.mpr h2).trans (sg_ok G B H (hS r hr) (by rw [ca, h1]))
  · have h := all_iff.mp (all_iff.mp cU _ (cl v)) _ (cl x)
    rw [fast_force] at h
    obtain ⟨r, hr, h⟩ := exL_iff h
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    have h1 : f64 V.D (4 * cd T v + cd T x) ≤ r.s := Nat.le_of_ble_eq_true h1
    refine (Nat.cast_le.mpr h1).trans ?_
    cases b : and2 (Nat.beq r.n (cd T v)) (Nat.beq r.k (cd T x)) with
    | true =>
      obtain ⟨a, b⟩ := and2_iff.mp b
      exact pr_ok G B H (hU r hr) e (by rw [ca, Nat.eq_of_beq_eq_true a]) (by rw [ca, Nat.eq_of_beq_eq_true b])
    | false =>
      rw [b] at h2
      obtain ⟨a, b⟩ := and2_iff.mp h2
      have := pr_ok G B H (hU r hr) (H.r.rev e) (by rw [ca, Nat.eq_of_beq_eq_true a]) (by rw [ca, Nat.eq_of_beq_eq_true b])
      refine this.trans (le_of_eq ?_)
      unfold Ds; ring
  · have q (W : List (List Rw)) (hW : ∀ l ∈ W, allL (ringOK P) l = true) : ∀ l' ∈ W, ∀ r ∈ l', ∀ z, Turn z r.w → (z = wd T v u → (r.s : ℝ) ≤ Rs T (pc T c0 R g P) v) := by
      rintro l' hl r hr z ⟨k, hk⟩ rfl
      exact ring_turn H (fun v => (reg v).1) C (fun T' R' g' H' v' u' e' w => ring_ok G B H' (allL_iff.mp (hW l' hl) r hr) e' w) e hk
    have z4 : ∀ a ∈ wd T v u, a < 4 := by
      intro a ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      exact cl _
    have fin (t d : ℕ) (W : List (List Rw)) (hW : ∀ l ∈ W, allL (ringOK P) l = true) (dd : (T.nbr v).card = d) (h : covD t (4 ^ (d - 1)) d W = true) :
        (f40 t (cod (wd T v u)) : ℝ) ≤ Rs T (pc T c0 R g P) v := by
      rcases covD_ok (Q := fun z s => z = wd T v u → (s : ℝ) ≤ Rs T (pc T c0 R g P) v) (by have := reg v; omega) (q W hW) h (by rw [wd_len, dd]) z4 with h | ⟨s, hs, h⟩
      · rw [h, Nat.cast_zero, Rs_eq H.r C]
        exact add_nonneg (st_nonneg C v) (sum_nonneg fun x hx => sum_nonneg fun b hb => by
          split_ifs
          · exact C.pos _ _ (mem_nbr.mp hb)
          · exact le_rfl)
      · exact (Nat.cast_le.mpr hs).trans (h rfl)
    have hc := ca v
    have h4 := cl v
    obtain h | h | h | h : cd T v = 0 ∨ cd T v = 1 ∨ cd T v = 2 ∨ cd T v = 3 := by omega
    all_goals rw [h] at hc ⊢
    · exact fin _ 4 W0 h0 hc k0
    · exact fin _ 5 W1 h1 hc k1
    · exact fin _ 6 W2 h2 hc k2
    · exact fin _ 7 W3 h3 hc k3

end Tammes.Star
