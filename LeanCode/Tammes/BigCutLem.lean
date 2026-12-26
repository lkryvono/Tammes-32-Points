import Tammes.BigCutK
import Tammes.BigState
import Tammes.CutPack

/-! # Soundness of the checks of the cuts, common part: a state of the search as a known part of the triangulation, and lanes of 48 bits -/

noncomputable section
namespace Tammes.Big.C
open Hull27 Hull27.Atlas Finset
open scoped Classical
open Tammes.Wide (View byt code)
open Tammes.Packed
open Tammes.Cut (Part fc dl ve)

@[simp] theorem force_eq {α : Type} (e : ℕ) (f : ℕ → α) : force e f = f e := rfl
theorem an_iff {a b : Bool} : an a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [an]
theorem oor_iff {a b : Bool} : oor a b = true ↔ a = true ∨ b = true := by cases a <;> cases b <;> simp [oor]
theorem ite_eq {α : Type} (c : Bool) (a b : α) : ite c a b = if c = true then a else b := by cases c <;> rfl
theorem all_iff {n : ℕ} {p : ℕ → Bool} : all n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [all]
  | succ n ih =>
    have e : all (n + 1) p = an (p n) (all n p) := rfl
    rw [e, an_iff, ih]
    exact ⟨fun h i hi => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (h.2 i) fun e => e ▸ h.1, fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩⟩
theorem ex_ok {n : ℕ} {p : ℕ → Bool} (h : ex n p = true) : ∃ i ≤ n, p i = true := by
  induction n with
  | zero => exact ⟨0, le_rfl, h⟩
  | succ n ih =>
    rcases oor_iff.mp (show oor (p (n + 1)) (ex n p) = true from h) with h | h
    · exact ⟨n + 1, le_rfl, h⟩
    · obtain ⟨i, hi, k⟩ := ih h; exact ⟨i, by omega, k⟩
theorem sm_eq (n : ℕ) (f : ℕ → ℕ) : sm n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl
theorem orr_bit {n : ℕ} {f : ℕ → ℕ} {k : ℕ} : (orr n f).testBit k = true ↔ ∃ i < n, (f i).testBit k = true := by
  induction n with
  | zero => simp [orr]
  | succ n ih =>
    have e : orr (n + 1) f = orr n f ||| f n := rfl
    rw [e, Nat.testBit_lor, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact Or.inl ⟨i, hi, h⟩
      · exact Or.inr h
theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := ⟨fun h => Nat.le_of_ble_eq_true h, fun h => Nat.ble_eq_true_of_le h⟩
theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := ⟨fun h => Nat.le_of_ble_eq_true h, fun h => Nat.ble_eq_true_of_le h⟩
theorem beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩
theorem mx_eq (a b : ℕ) : mx a b = max a b := by
  unfold mx; simp only [force_eq, ite_eq, ble_iff]; split_ifs <;> omega
theorem mn_eq (a b : ℕ) : mn a b = min a b := by
  unfold mn; simp only [force_eq, ite_eq, ble_iff]; split_ifs <;> omega
theorem fd_eq (w E p : ℕ) : fd E p (2 ^ w - 1) = E / 2 ^ p % 2 ^ w := by
  show (E >>> p) &&& (2 ^ w - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
theorem fd_lt (w E p : ℕ) : fd E p (2 ^ w - 1) < 2 ^ w := by rw [fd_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
theorem bt_eq (S k : ℕ) : bt S k = byt S k := by
  show fd S (8 * k) (2 ^ 8 - 1) = _
  rw [fd_eq, pow_mul]; rfl
theorem pw_eq (k : ℕ) : pw k = 2 ^ k := by show 1 <<< k = _; rw [Nat.one_shiftLeft]
theorem bit_iff {D k : ℕ} : bit D k = true ↔ D.testBit k = true := by
  unfold bit
  rw [beq_iff, show Nat.land (Nat.shiftRight D k) 1 = (D >>> k) &&& (2 ^ 1 - 1) from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  simp

/-! ## Reading the state -/
section state
variable {S : ℕ} {V : View} (E : Enc S V)
include E
theorem nn_ok : nn S = V.n := by
  unfold nn; rw [bt_eq, E.n]; show (8 * V.n) >>> 3 = _; rw [Nat.shiftRight_eq_div_pow]; omega
theorem dg_ok {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 31) : dg S x = V.lab x := by
  unfold dg; rw [bt_eq, E.lab x h1 h2]; show (code (V.lab x)) >>> 3 - 24 = _; rw [Nat.shiftRight_eq_div_pow]
  unfold code; rcases E.lab7 x h1 h2 with h | h
  · simp [h]
  · rw [if_neg (by omega)]; omega
theorem kn_ok {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ V.n) : kn S x = V.kn x := by
  have := E.n28
  unfold kn; rw [bt_eq, show Nat.add 1024 x = 1024 + x from rfl, E.kn x h1 (by omega), if_pos h2]; show (192 + 8 * V.kn x) >>> 3 - 24 = _; rw [Nat.shiftRight_eq_div_pow]; omega
theorem qu_ok {j : ℕ} (h : j < 4) : qu S j = V.q (j + 4) := by
  have a := E.q (j + 4) (by omega) (by omega)
  have b := E.q28 (j + 4)
  unfold qu; rw [bt_eq, show Nat.add 1152 j = Big.cnt (j + 4) by unfold Big.cnt; show 1152 + j = _; omega, a]; show 255 - (255 - V.q (j + 4)) = _; omega
theorem th_ok {x y : ℕ} (hx : x ≤ 31) (h1 : 1 ≤ y) (h2 : y ≤ 31) : th S x y = V.τ x y := by
  unfold th; rw [bt_eq, show Nat.add (Nat.mul 32 y) x = 32 * y + x from rfl, E.third x y hx h1 h2]; show (8 * V.τ x y) >>> 3 = _; rw [Nat.shiftRight_eq_div_pow]; omega
theorem lab_le {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 31) : V.lab x ≤ 7 := by rcases E.lab7 x h1 h2 with h | h <;> omega
end state

/-! ## The known faces -/
def cd (FL st i : ℕ) : ℕ := fd FL (Nat.mul st i) 1023
def fac (S FL st i : ℕ) : ℕ × ℕ × ℕ := (cd FL st i % 32, cd FL st i / 32, th S (cd FL st i % 32) (cd FL st i / 32))
theorem cd_lt (FL st i : ℕ) : cd FL st i < 1024 := fd_lt 10 FL (Nat.mul st i)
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

theorem fac_ok (E : Enc S V) (R : Wide.Map T V b' φ) (h : ordK S FL st nf = true) {f : ℕ × ℕ × ℕ} (hf : f ∈ Fs S FL st nf) :
    f.1 < f.2.1 ∧ f.1 < f.2.2 ∧ f.2.2 = V.τ f.1 f.2.1 ∧ f.2.2 ≠ 0 ∧ V.id f.1 ∧ V.id f.2.1 ∧ V.id f.2.2 := by
  obtain ⟨i, hi, rfl⟩ := mem_Fs.mp hf
  obtain ⟨-, a, c⟩ := ord_facts h hi
  have l := cd_lt FL st i
  have e : (fac S FL st i).2.2 = V.τ (fac S FL st i).1 (fac S FL st i).2.1 := by
    have : 0 < (fac S FL st i).2.1 := by omega
    exact th_ok E (show cd FL st i % 32 ≤ 31 by omega) this (show cd FL st i / 32 ≤ 31 by omega)
  have nz : (fac S FL st i).2.2 ≠ 0 := by omega
  have d := R.dom _ _ (e ▸ nz)
  exact ⟨a, c, e, nz, d.1, d.2.1, e ▸ d.2.2⟩

/-- **A state of the search is a known part of the triangulation.** -/
theorem part_ok {P0 : ℕ → Prop} (E : Enc S V) (R : Wide.Real T s V b P0 Hs φ) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (h : ordK S FL st nf = true) :
    Part T V.n φ (Fs S FL st nf) V.lab V.q := by
  have dgT : ∀ v, Wide.deg T v = (T.nbr v).card := fun v => min_eq_left (reg v).2
  refine ⟨fun x y a b c d => R.map.inj x y ⟨a, b⟩ ⟨c, d⟩, ?_, fun f hf => ?_, fun f hf => ?_, fun f hf => ?_, fun i i1 i2 h0 => ?_, reg, fun j j4 j7 => ?_⟩
  · refine List.Nodup.map_on (fun i hi j hj e => ?_) List.nodup_range
    have hi := List.mem_range.mp hi
    have hj := List.mem_range.mp hj
    have e1 : cd FL st i % 32 = cd FL st j % 32 := congrArg Prod.fst e
    have e2 : cd FL st i / 32 = cd FL st j / 32 := congrArg (fun p => p.2.1) e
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

/-- the number of the known faces at a vertex is at most its degree -/
theorem fc_le {n : ℕ} {F : List (ℕ × ℕ × ℕ)} {h q : ℕ → ℕ} (P : Part T n φ F h q) (r : T.Regular) {i : ℕ} (i1 : 1 ≤ i) (i2 : i ≤ n) : fc F i ≤ (T.nbr (φ i)).card := by
  have e : fc F i = ((F.flatMap dl).filter fun p => decide (p.1 = i)).length := by
    have g : (F.flatMap dl).map Prod.fst = F.flatMap ve := by
      rw [List.map_flatMap]; rfl
    unfold fc
    rw [← g, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    congr 1
  have nd : (((F.flatMap dl).filter fun p => decide (p.1 = i)).map fun p => φ p.2).Nodup := by
    refine List.Nodup.map_on (fun p hp p' hp' k => ?_) ((P.nodup1 r).filter _)
    obtain ⟨a, b⟩ := List.mem_filter.mp hp
    obtain ⟨a', b'⟩ := List.mem_filter.mp hp'
    have b := of_decide_eq_true b
    have b' := of_decide_eq_true b'
    have c := P.ids a
    have c' := P.ids a'
    exact Prod.ext (b.trans b'.symm) (P.inj _ _ c.2.1 c.2.2 c'.2.1 c'.2.2 k)
  rw [e, ← List.length_map (f := fun p : ℕ × ℕ => φ p.2), ← List.toFinset_card_of_nodup nd]
  refine card_le_card fun v hv => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  obtain ⟨a, b⟩ := List.mem_filter.mp hp
  have b := of_decide_eq_true b
  have := List.mem_map_of_mem (f := Prod.map φ φ) a
  rw [← Part.dl_mp] at this
  obtain ⟨f, hf, k⟩ := List.mem_flatMap.mp this
  have t := P.tri' f hf
  rw [mem_nbr, ← b]
  simp only [dl, List.mem_cons, List.not_mem_nil, or_false, Prod.map] at k
  rcases k with k | k | k
  · have k1 : φ p.1 = _ := congrArg Prod.fst k
    have k2 : φ p.2 = _ := congrArg Prod.snd k
    rw [k1, k2]; exact t.a.edge
  · have k1 : φ p.1 = _ := congrArg Prod.fst k
    have k2 : φ p.2 = _ := congrArg Prod.snd k
    rw [k1, k2]; exact t.b.edge
  · have k1 : φ p.1 = _ := congrArg Prod.fst k
    have k2 : φ p.2 = _ := congrArg Prod.snd k
    rw [k1, k2]; exact t.c.edge

theorem pow_list (l : List ℕ) (h : ∀ a ∈ l, a < 32) : (l.map fun a => 2 ^ (8 * a)).sum = packSum 8 32 fun k => l.count k := by
  induction l with
  | nil => simp [packSum]
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have e : packSum 8 32 (fun k => (a :: l).count k) = packSum 8 32 (fun k => l.count k) + packSum 8 32 fun k => if k = a then 1 else 0 := by
      rw [← packSum_add]
      refine packSum_congr _ _ fun k _ => ?_
      by_cases c : k = a
      · subst c; rw [List.count_cons_self, if_pos rfl]
      · rw [List.count_cons_of_ne (Ne.symm c), if_neg c, add_zero]
    have e2 : packSum 8 32 (fun k => if k = a then 1 else 0) = 2 ^ (8 * a) := by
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
theorem cnt_ok (E : Enc S V) (P : Part T V.n φ (Fs S FL st nf) V.lab V.q) (r : T.Regular) {x : ℕ} (x1 : 1 ≤ x) (x2 : x ≤ V.n) : bt (cnt S FL st nf) x = fc (Fs S FL st nf) x := by
  have n31 := E.n28
  have mem : ∀ a ∈ (Fs S FL st nf).flatMap ve, 1 ≤ a ∧ a ≤ V.n := fun a ha => by
    obtain ⟨f, hf, k⟩ := List.mem_flatMap.mp ha
    have l := P.lab f hf
    have t := P.lt f hf
    simp only [ve, List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with rfl | rfl | rfl <;> omega
  have small : ∀ k < 32, ((Fs S FL st nf).flatMap ve).count k < 2 ^ 8 := fun k _ => by
    by_cases c : 1 ≤ k ∧ k ≤ V.n
    · have a := fc_le P r c.1 c.2
      have b := (P.reg (φ k)).2
      unfold fc at a; omega
    · rw [List.count_eq_zero.mpr fun h => c (mem k h)]; norm_num
  have e := slot_packSum 8 32 (fun k => ((Fs S FL st nf).flatMap ve).count k) small x (by omega)
  rw [bt_eq, cnt_eq, pow_list _ fun a ha => by have := mem a ha; omega]
  rw [slot_eq, pow_mul] at e
  exact e
theorem drt_ok (E : Enc S V) (P : Part T V.n φ (Fs S FL st nf) V.lab V.q) {x y : ℕ} (hx : x ≤ 31) (hy : y ≤ 31) :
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
theorem cl_ok (E : Enc S V) (P : Part T V.n φ (Fs S FL st nf) V.lab V.q) (r : T.Regular) {x : ℕ} (x1 : 1 ≤ x) (x2 : x ≤ V.n) :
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
end Tammes.Big.C
