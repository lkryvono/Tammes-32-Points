import Tammes.BiggCutK
import Tammes.BigCutLem
import Tammes.BiggState

/-! # Soundness of the checks of the cuts for up to 32 labels, common part: a state of the search as a known part of the triangulation -/

noncomputable section
namespace Tammes.Big.C.L32
open Hull27 Hull27.Atlas Finset
open scoped Classical
open Tammes.Wide (View byt code)
open Tammes.Packed
open Tammes.Cut (Part fc dl ve)
open Tammes.Bigg (fld)

/-! ## Reading the state -/
/-- `S` shows the view `V`: the number of a state divided by 8 -/
structure Rd (S : ℕ) (V : View) : Prop where
  n28 : V.n ≤ 32
  n : nn S = V.n
  dg : ∀ x, 1 ≤ x → x ≤ 32 → dg S x = V.lab x
  kn : ∀ x, 1 ≤ x → x ≤ V.n → kn S x = V.kn x
  qu : ∀ j < 4, qu S j = V.q (j + 4)
  th : ∀ x y, 1 ≤ x → x ≤ 32 → 1 ≤ y → y ≤ 32 → th S x y = V.τ x y
  lab : ∀ x, 1 ≤ x → x ≤ 32 → V.lab x ≤ 7

theorem rd_ok {w : ℕ} {V : View} (E : Bigg.Enc w V) : Rd (Nat.shiftRight w 3) V := by
  have e : Nat.shiftRight w 3 = w / 8 := Nat.shiftRight_eq_div_pow w 3
  have f : ∀ k, fld w k = 8 * bt (Nat.shiftRight w 3) k := fun k => by rw [e, bt_eq]; rfl
  have E28 := E.n28
  refine ⟨E28, ?_, fun x h1 h2 => ?_, fun x h1 h2 => ?_, fun j hj => ?_, fun x y h1 h2 h3 h4 => ?_, fun x h1 h2 => ?_⟩
  · have := E.n; rw [f] at this; show bt _ 0 = _; omega
  · have := E.lab x h1 h2
    rw [f] at this
    show bt _ x - 24 = _
    unfold code at this
    rcases E.lab7 x h1 h2 with h | h
    · rw [if_pos h] at this; omega
    · rw [if_neg (by omega)] at this; omega
  · have := E.kn x h1 (by omega)
    rw [f, if_pos h2] at this
    show bt _ (1056 + x) - 24 = _; omega
  · have a := E.q (j + 4) (by omega) (by omega)
    have b := E.q28 (j + 4)
    rw [f, show Bigg.cnt (j + 4) = 1185 + j by unfold Bigg.cnt; omega] at a
    show 63 - bt _ (1185 + j) = _; omega
  · have := E.third x y h1 h2 h3 h4
    rw [f] at this
    show bt _ (32 * y + x) = _; omega
  · rcases E.lab7 x h1 h2 with h | h <;> omega
section state
variable {S : ℕ} {V : View} (E : Rd S V)
include E
theorem nn_ok : nn S = V.n := E.n
theorem dg_ok {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 32) : dg S x = V.lab x := E.dg x h1 h2
theorem kn_ok {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ V.n) : kn S x = V.kn x := E.kn x h1 h2
theorem qu_ok {j : ℕ} (h : j < 4) : qu S j = V.q (j + 4) := E.qu j h
theorem th_ok {x y : ℕ} (h0 : 1 ≤ x) (hx : x ≤ 32) (h1 : 1 ≤ y) (h2 : y ≤ 32) : th S x y = V.τ x y := E.th x y h0 hx h1 h2
theorem lab_le {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 32) : V.lab x ≤ 7 := E.lab x h1 h2
end state

/-! ## The known faces -/
def fac (S FL st i : ℕ) : ℕ × ℕ × ℕ := (cd FL st i % 32 + 1, cd FL st i / 32 + 1, th S (cd FL st i % 32 + 1) (cd FL st i / 32 + 1))
theorem fa_eq {α : Type} (S FL st i : ℕ) (k : ℕ → ℕ → ℕ → α) : fa S FL st i k = k (fac S FL st i).1 (fac S FL st i).2.1 (fac S FL st i).2.2 := by
  unfold fa fac
  simp only [force_eq]
  rw [show ∀ c : ℕ, Nat.land c 31 = c % 32 from fun c => Nat.and_two_pow_sub_one_eq_mod c 5, show ∀ c : ℕ, Nat.shiftRight c 5 = c / 32 from fun c => Nat.shiftRight_eq_div_pow c 5]
  rfl
/-- the list of the known faces -/
def Fs (S FL st nf : ℕ) : List (ℕ × ℕ × ℕ) := (List.range nf).map (fac S FL st)
theorem Fs_succ (S FL st nf : ℕ) : Fs S FL st (nf + 1) = Fs S FL st nf ++ [fac S FL st nf] := by unfold Fs; rw [List.range_succ, List.map_append]; rfl

theorem pas_ok {S FL st nf : ℕ} {k : ℕ → ℕ → Bool} (h : pas S FL st nf k = true) : ordK S FL st nf = true ∧ k (drt S FL st nf) (cnt S FL st nf) = true := by
  have key : ∀ n D c, (Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun D c => k D c) (fun i ih D c => fa S FL st i fun x y z =>
      an (an (Nat.blt (fd FL (Nat.mul st i) 1023) (fd FL (Nat.mul st (Nat.add i 1)) 1023)) (an (Nat.blt x y) (Nat.blt x z)))
      (force (Nat.lor D (Nat.lor (pw (Nat.add (Nat.mul 32 x) y)) (Nat.lor (pw (Nat.add (Nat.mul 32 y) z)) (pw (Nat.add (Nat.mul 32 z) x))))) fun D =>
        force (Nat.add c (Nat.add (pw (Nat.mul 8 x)) (Nat.add (pw (Nat.mul 8 y)) (pw (Nat.mul 8 z))))) fun c => ih D c)) n D c : Bool) = true →
      ordK S FL st n = true ∧ k (D ||| drt S FL st n) (c + cnt S FL st n) = true := by
    intro n
    induction n with
    | zero => intro D c h; exact ⟨rfl, by simpa [drt, orr, cnt, sm] using h⟩
    | succ n ih =>
      intro D c h
      dsimp only at h
      rw [fa_eq] at h
      obtain ⟨h1, h2⟩ := an_iff.mp h
      obtain ⟨a, b⟩ := ih _ _ h2
      refine ⟨?_, ?_⟩
      · show an _ (ordK S FL st n) = true
        refine an_iff.mpr ⟨?_, a⟩
        dsimp only
        rw [fa_eq]; exact h1
      · have e1 : drt S FL st (n + 1) = drt S FL st n ||| _ := rfl
        have e2 : cnt S FL st (n + 1) = cnt S FL st n + _ := rfl
        rw [e1, e2]
        dsimp only
        rw [fa_eq, fa_eq]
        convert b using 2
        · rw [Nat.lor_comm (drt S FL st n), ← Nat.lor_assoc]; rfl
        · rw [add_comm (cnt S FL st n), ← add_assoc]; rfl
  have := key nf 0 0 h
  simpa using this

theorem ord_facts {S FL st nf i : ℕ} (h : ordK S FL st nf = true) (hi : i < nf) :
    cd FL st i < cd FL st (i + 1) ∧ (fac S FL st i).1 < (fac S FL st i).2.1 ∧ (fac S FL st i).1 < (fac S FL st i).2.2 := by
  have := all_iff.mp h i hi
  rw [fa_eq] at this
  obtain ⟨a, b⟩ := an_iff.mp this
  obtain ⟨b, c⟩ := an_iff.mp b
  exact ⟨blt_iff.mp a, blt_iff.mp b, blt_iff.mp c⟩
theorem ord_mono {S FL st nf : ℕ} (h : ordK S FL st nf = true) : ∀ i j, i < j → j < nf → cd FL st i < cd FL st j := by
  intro i j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hi hj
    have a := (ord_facts h (by omega : j < nf)).1
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact (ih hi (by omega)).trans a
    · exact a

variable {nv : ℕ} {T : Atlas nv} {S FL st nf : ℕ} {V : View} {φ : ℕ → Fin nv} {Hs : List (List ℕ)} {s : Fin nv → ℕ} {b : ℕ}

theorem mem_Fs {f : ℕ × ℕ × ℕ} : f ∈ Fs S FL st nf ↔ ∃ i < nf, fac S FL st i = f := by unfold Fs; simp

theorem fac_ok (E : Rd S V) (R : Wide.Map T V b' φ) (h : ordK S FL st nf = true) {f : ℕ × ℕ × ℕ} (hf : f ∈ Fs S FL st nf) :
    f.1 < f.2.1 ∧ f.1 < f.2.2 ∧ f.2.2 = V.τ f.1 f.2.1 ∧ f.2.2 ≠ 0 ∧ V.id f.1 ∧ V.id f.2.1 ∧ V.id f.2.2 := by
  obtain ⟨i, hi, rfl⟩ := mem_Fs.mp hf
  obtain ⟨-, a, c⟩ := ord_facts h hi
  have l := cd_lt FL st i
  have e : (fac S FL st i).2.2 = V.τ (fac S FL st i).1 (fac S FL st i).2.1 := by
    have : 0 < (fac S FL st i).2.1 := by omega
    exact th_ok E (show 1 ≤ cd FL st i % 32 + 1 by omega) (show cd FL st i % 32 + 1 ≤ 32 by omega) this (show cd FL st i / 32 + 1 ≤ 32 by omega)
  have nz : (fac S FL st i).2.2 ≠ 0 := by omega
  have d := R.dom _ _ (e ▸ nz)
  exact ⟨a, c, e, nz, d.1, d.2.1, e ▸ d.2.2⟩

/-- **A state of the search is a known part of the triangulation.** -/
theorem part_ok {P0 : ℕ → Prop} (E : Rd S V) (R : Wide.Real T s V b P0 Hs φ) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (h : ordK S FL st nf = true) :
    Part T V.n φ (Fs S FL st nf) V.lab V.q := by
  have dgT : ∀ v, Wide.deg T v = (T.nbr v).card := fun v => min_eq_left (reg v).2
  refine ⟨fun x y a b c d => R.map.inj x y ⟨a, b⟩ ⟨c, d⟩, ?_, fun f hf => ?_, fun f hf => ?_, fun f hf => ?_, fun i i1 i2 h0 => ?_, reg, fun j j4 j7 => ?_⟩
  · refine List.Nodup.map_on (fun i hi j hj e => ?_) List.nodup_range
    have hi := List.mem_range.mp hi
    have hj := List.mem_range.mp hj
    have e1 : cd FL st i % 32 + 1 = cd FL st j % 32 + 1 := congrArg Prod.fst e
    have e2 : cd FL st i / 32 + 1 = cd FL st j / 32 + 1 := congrArg (fun p => p.2.1) e
    rcases lt_trichotomy i j with l | l | l
    · have := ord_mono h i j l hj; omega
    · exact l
    · have := ord_mono h j i l hi; omega
  · have := fac_ok E R.map h hf; exact ⟨this.1, this.2.1⟩
  · obtain ⟨-, -, -, -, a, b, c⟩ := fac_ok E R.map h hf; exact ⟨a.1, b.2, c.2⟩
  · obtain ⟨-, -, e, nz, a, b, c⟩ := fac_ok E R.map h hf
    have t1 : V.τ f.1 f.2.1 ≠ 0 := e ▸ nz
    have r1 := R.map.rot _ _ t1
    rw [← e] at r1
    have t2 : V.τ f.2.1 f.2.2 ≠ 0 := by rw [r1]; have := a.1; omega
    have r2 := R.map.rot _ _ t2
    rw [r1] at r2
    have t3 : V.τ f.2.2 f.1 ≠ 0 := by rw [r2]; have := b.1; omega
    have m1 := R.map.edge _ _ t1
    have m2 := R.map.edge _ _ t2
    have m3 := R.map.edge _ _ t3
    rw [← e] at m1
    rw [r1] at m2
    rw [r2] at m3
    exact ⟨⟨m1.1, m1.2⟩, ⟨m2.1, m2.2⟩, ⟨m3.1, m3.2⟩⟩
  · rw [← dgT, ← R.lab i ⟨i1, i2⟩ h0]
  · have q := R.q j j4 j7
    have n : Wide.num T j = (univ.filter fun v => (T.nbr v).card = j).card := by unfold Wide.num; simp only [dgT]
    rw [n] at q
    have im : ((Icc 1 V.n).filter (V.lab · = j)).card = (((Icc 1 V.n).filter (V.lab · = j)).image φ).card := (card_image_of_injOn fun x hx y hy e => by
      have hx := mem_Icc.mp (mem_filter.mp hx).1
      have hy := mem_Icc.mp (mem_filter.mp hy).1
      exact R.map.inj x y hx hy e).symm
    have sp : (univ.filter fun v => (T.nbr v).card = j) = (univ.filter fun v => (T.nbr v).card = j ∧ Cut.Free V.n φ V.lab v) ∪ ((Icc 1 V.n).filter (V.lab · = j)).image φ := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, mem_Icc]
      constructor
      · intro hv
        by_cases c : Cut.Free V.n φ V.lab v
        · exact Or.inl ⟨hv, c⟩
        · unfold Cut.Free at c
          push Not at c
          obtain ⟨i, i1, i2, i3, i4⟩ := c
          exact Or.inr ⟨i, ⟨⟨i1, i2⟩, by rw [R.lab i ⟨i1, i2⟩ i3, dgT, i4, hv]⟩, i4⟩
      · rintro (h | ⟨i, ⟨⟨i1, i2⟩, i3⟩, i4⟩)
        · exact h.1
        · rw [← i4, ← dgT, ← R.lab i ⟨i1, i2⟩ (by omega), i3]
    have dj : Disjoint (univ.filter fun v => (T.nbr v).card = j ∧ Cut.Free V.n φ V.lab v) (((Icc 1 V.n).filter (V.lab · = j)).image φ) := by
      rw [disjoint_left]
      intro v hv hv'
      obtain ⟨i, hi, e⟩ := mem_image.mp hv'
      obtain ⟨hi, k⟩ := mem_filter.mp hi
      have hi := mem_Icc.mp hi
      exact (mem_filter.mp hv).2.2 i hi.1 hi.2 (by omega) e
    rw [sp, card_union_of_disjoint dj, ← im] at q
    omega

theorem pow_list (l : List ℕ) (h : ∀ a ∈ l, a < 33) : (l.map fun a => 2 ^ (8 * a)).sum = packSum 8 33 fun k => l.count k := by
  induction l with
  | nil => simp [packSum]
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have e : packSum 8 33 (fun k => (a :: l).count k) = packSum 8 33 (fun k => l.count k) + packSum 8 33 fun k => if k = a then 1 else 0 := by
      rw [← packSum_add]
      refine packSum_congr _ _ fun k _ => ?_
      by_cases c : k = a
      · subst c; rw [List.count_cons_self, if_pos rfl]
      · rw [List.count_cons_of_ne (Ne.symm c), if_neg c, add_zero]
    have e2 : packSum 8 33 (fun k => if k = a then 1 else 0) = 2 ^ (8 * a) := by
      unfold packSum
      rw [sum_eq_single a (fun b _ hb => by dsimp only; rw [if_neg hb, zero_mul]) fun h => absurd (mem_range.mpr ha) h]; dsimp only; rw [if_pos rfl, one_mul]
    rw [e, e2, List.map_cons, List.sum_cons, ih fun x hx => h x (List.mem_cons_of_mem _ hx), add_comm]
theorem cnt_eq (S FL st nf : ℕ) : cnt S FL st nf = (((Fs S FL st nf).flatMap ve).map fun a => 2 ^ (8 * a)).sum := by
  induction nf with
  | zero => rfl
  | succ n ih =>
    have e : cnt S FL st (n + 1) = cnt S FL st n + fa S FL st n fun x y z => Nat.add (pw (Nat.mul 8 x)) (Nat.add (pw (Nat.mul 8 y)) (pw (Nat.mul 8 z))) := rfl
    rw [e, fa_eq, ih, Fs_succ, List.flatMap_append, List.map_append, List.sum_append]
    simp only [pw_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil, ve, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rfl
theorem cnt_ok (E : Rd S V) (P : Part T V.n φ (Fs S FL st nf) V.lab V.q) (r : T.Regular) {x : ℕ} (x1 : 1 ≤ x) (x2 : x ≤ V.n) : bt (cnt S FL st nf) x = fc (Fs S FL st nf) x := by
  have n31 := E.n28
  have mem : ∀ a ∈ (Fs S FL st nf).flatMap ve, 1 ≤ a ∧ a ≤ V.n := fun a ha => by
    obtain ⟨f, hf, k⟩ := List.mem_flatMap.mp ha
    have l := P.lab f hf
    have t := P.lt f hf
    simp only [ve, List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with rfl | rfl | rfl <;> omega
  have small : ∀ k < 33, ((Fs S FL st nf).flatMap ve).count k < 2 ^ 8 := fun k _ => by
    by_cases c : 1 ≤ k ∧ k ≤ V.n
    · have a := fc_le P r c.1 c.2
      have b := (P.reg (φ k)).2
      unfold fc at a; omega
    · rw [List.count_eq_zero.mpr fun h => c (mem k h)]; norm_num
  have e := slot_packSum 8 33 (fun k => ((Fs S FL st nf).flatMap ve).count k) small x (by omega)
  rw [bt_eq, cnt_eq, pow_list _ fun a ha => by have := mem a ha; omega]
  rw [slot_eq, pow_mul] at e
  exact e
theorem drt_ok (E : Rd S V) (P : Part T V.n φ (Fs S FL st nf) V.lab V.q) {x y : ℕ} (x1 : 1 ≤ x) (hx : x ≤ 32) (y1 : 1 ≤ y) (hy : y ≤ 32) :
    bit (drt S FL st nf) (Nat.add (Nat.mul 32 x) y) = true ↔ (x, y) ∈ (Fs S FL st nf).flatMap dl := by
  have n31 := E.n28
  have p2 (a b : ℕ) : (2 ^ a).testBit b = true ↔ a = b := by rw [Nat.testBit_two_pow]; simp
  rw [bit_iff]
  unfold drt
  rw [orr_bit, List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨fac S FL st i, mem_Fs.mpr ⟨i, hi, rfl⟩, ?_⟩
    have l := P.lab _ (mem_Fs.mpr ⟨i, hi, rfl⟩)
    have t := P.lt _ (mem_Fs.mpr ⟨i, hi, rfl⟩)
    rw [fa_eq] at h
    simp only [pw_eq] at h
    rw [show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, Nat.testBit_lor, Nat.testBit_lor, Bool.or_eq_true, Bool.or_eq_true, p2, p2, p2] at h
    simp only [Nat.add_eq, Nat.mul_eq] at h
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    omega
  · rintro ⟨f, hf, k⟩
    obtain ⟨i, hi, rfl⟩ := mem_Fs.mp hf
    refine ⟨i, hi, ?_⟩
    rw [fa_eq]
    simp only [pw_eq]
    rw [show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, Nat.testBit_lor, Nat.testBit_lor, Bool.or_eq_true, Bool.or_eq_true, p2, p2, p2]
    simp only [Nat.add_eq, Nat.mul_eq]
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at k
    omega
theorem cl_ok (E : Rd S V) (P : Part T V.n φ (Fs S FL st nf) V.lab V.q) (r : T.Regular) {x : ℕ} (x1 : 1 ≤ x) (x2 : x ≤ V.n) :
    cl S (cnt S FL st nf) x = true ↔ V.lab x ≠ 0 ∧ fc (Fs S FL st nf) x = V.lab x := by
  have n31 := E.n28
  unfold cl
  rw [force_eq, dg_ok E x1 (by omega), an_iff, blt_iff, beq_iff, cnt_ok E P r x1 x2, Nat.pos_iff_ne_zero]
theorem sum_Fs (S FL st nf : ℕ) (g : ℕ → ℕ × ℕ × ℕ → ℤ) (G : ℕ × ℕ × ℕ → ℤ) (h : ∀ i < nf, G (fac S FL st i) = g i (fac S FL st i)) :
    ((Fs S FL st nf).map G).sum = ∑ i ∈ range nf, g i (fac S FL st i) := by
  induction nf with
  | zero => rfl
  | succ n ih =>
    rw [Fs_succ, List.map_append, List.sum_append, sum_range_succ, ih fun i hi => h i (by omega), List.map_singleton, List.sum_singleton, h n (by omega)]
end Tammes.Big.C.L32
