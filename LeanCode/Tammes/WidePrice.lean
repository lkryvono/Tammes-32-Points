import Tammes.WidePriceK
import Tammes.WideInterface
import Tammes.GeoCount

/-! # From prices of tiles to slacks of stars

`Prices T V M`: three times the sum of `V (degree)` over the vertices is at most the sum of `M (degrees)` over the darts. With integers `t d` and fees that the vertices of a tile
pay, the star of `v` pays `pay T R v`, and all stars together pay at most `6 Σ (d t d - V d)`. Divided by `den` this is the input of the search. -/

noncomputable section
open Finset
namespace Tammes.Wide
variable {nv : ℕ}
open Hull27 Hull27.Atlas

def Prices (T : Atlas nv) (V : ℕ → ℤ) (M : ℕ → ℕ → ℕ → ℤ) : Prop :=
  3 * ∑ v, V (T.nbr v).card ≤ ∑ x, ∑ u ∈ T.nbr x, M (T.nbr x).card (T.nbr u).card (T.nbr (T.turn x u)).card

variable {T : Atlas nv} {V : ℕ → ℤ} {M : ℕ → ℕ → ℕ → ℤ} {R : ℕ → ℕ → ℕ → ℕ}

/-- what the star of `v` pays -/
def pay (T : Atlas nv) (R : ℕ → ℕ → ℕ → ℕ) (v : Fin nv) : ℕ := ∑ u ∈ T.nbr v, R (T.nbr v).card (T.nbr u).card (T.nbr (T.turn v u)).card

open scoped Classical in
theorem sum_darts {A : Type*} [AddCommMonoid A] (T : Atlas nv) (f : Fin nv → Fin nv → A) : ∑ e : Ends T, f e.val.1 e.val.2 = ∑ x, ∑ u ∈ T.nbr x, f x u := by
  rw [Finset.sum_sigma']
  exact Finset.sum_bij' (fun e _ => ⟨e.val.1, e.val.2⟩) (fun e he => ⟨(e.1, e.2), mem_nbr.mp (mem_sigma.mp he).2⟩) (fun e _ => mem_sigma.mpr ⟨mem_univ _, mem_nbr.mpr e.property⟩)
    (fun _ _ => mem_univ _) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

open scoped Classical in
/-- a sum over the darts does not change if the darts of the faces are turned -/
theorem sum_turn {A : Type*} [AddCommMonoid A] (r : T.Regular) (f : Fin nv → Fin nv → A) : ∑ x, ∑ u ∈ T.nbr x, f u (T.turn x u) = ∑ x, ∑ u ∈ T.nbr x, f x u := by
  rw [← sum_darts T f, ← sum_darts T fun x u => f u (T.turn x u)]
  exact Equiv.sum_comp (r.step r.pure) fun e : Ends T => f e.val.1 e.val.2

theorem pay_le (r : T.Regular) (P : Prices T V M) {t : ℕ → ℤ}
    (h : ∀ x u, T.edge x u → ((R (T.nbr x).card (T.nbr u).card (T.nbr (T.turn x u)).card + R (T.nbr u).card (T.nbr (T.turn x u)).card (T.nbr x).card +
      R (T.nbr (T.turn x u)).card (T.nbr x).card (T.nbr u).card : ℕ) : ℤ) ≤
        6 * (t (T.nbr x).card + t (T.nbr u).card + t (T.nbr (T.turn x u)).card - M (T.nbr x).card (T.nbr u).card (T.nbr (T.turn x u)).card)) :
    ((∑ v, pay T R v : ℕ) : ℤ) ≤ 6 * ∑ v, ((T.nbr v).card * t (T.nbr v).card - V (T.nbr v).card) := by
  let d := fun v => (T.nbr v).card
  have tw {A : Type} [AddCommMonoid A] (f : Fin nv → Fin nv → A) := sum_turn r f
  -- three times the payments, as a sum over the darts
  have a1 : ∑ x, ∑ u ∈ T.nbr x, (R (d u) (d (T.turn x u)) (d x) : ℤ) = ∑ x, ∑ u ∈ T.nbr x, (R (d x) (d u) (d (T.turn x u)) : ℤ) := by
    rw [← tw fun x u => (R (d x) (d u) (d (T.turn x u)) : ℤ)]
    refine sum_congr rfl fun x _ => sum_congr rfl fun u hu => ?_
    rw [(r.corner (mem_nbr.mp hu)).b.next]
  have a2 : ∑ x, ∑ u ∈ T.nbr x, (R (d (T.turn x u)) (d x) (d u) : ℤ) = ∑ x, ∑ u ∈ T.nbr x, (R (d x) (d u) (d (T.turn x u)) : ℤ) := by
    rw [← a1, ← tw fun x u => (R (d u) (d (T.turn x u)) (d x) : ℤ)]
    refine sum_congr rfl fun x _ => sum_congr rfl fun u hu => ?_
    rw [(r.corner (mem_nbr.mp hu)).b.next]
  have b1 : ∑ x, ∑ u ∈ T.nbr x, t (d u) = ∑ x, ∑ u ∈ T.nbr x, t (d x) := tw fun x _ => t (d x)
  have b2 : ∑ x, ∑ u ∈ T.nbr x, t (d (T.turn x u)) = ∑ x, ∑ u ∈ T.nbr x, t (d x) := by rw [← b1]; exact tw fun _ u => t (d u)
  have b0 : ∑ x, ∑ u ∈ T.nbr x, t (d x) = ∑ x, (d x : ℤ) * t (d x) := sum_congr rfl fun x _ => by rw [sum_const, nsmul_eq_mul]
  have key : ∑ x, ∑ u ∈ T.nbr x, ((R (d x) (d u) (d (T.turn x u)) : ℤ) + R (d u) (d (T.turn x u)) (d x) + R (d (T.turn x u)) (d x) (d u)) ≤
      ∑ x, ∑ u ∈ T.nbr x, 6 * (t (d x) + t (d u) + t (d (T.turn x u)) - M (d x) (d u) (d (T.turn x u))) :=
    sum_le_sum fun x _ => sum_le_sum fun u hu => by have := h x u (mem_nbr.mp hu); push_cast at this; exact this
  simp only [← mul_sum, sum_add_distrib, sum_sub_distrib] at key
  rw [a1, a2, b1, b2, b0] at key
  have P : 3 * ∑ v, V (d v) ≤ ∑ x, ∑ u ∈ T.nbr x, M (d x) (d u) (d (T.turn x u)) := P
  have e : ((∑ v, pay T R v : ℕ) : ℤ) = ∑ x, ∑ u ∈ T.nbr x, (R (d x) (d u) (d (T.turn x u)) : ℤ) := by unfold pay; push_cast; rfl
  rw [e, sum_sub_distrib]
  linarith

/-! ## The words of the stars -/

theorem pres_iff {P d : ℕ} {f : Bool} (h : @Bool.rec (fun _ => Bool) true f (pres P d) = true) (hd : pres P d = true) : f = true := by rwa [hd] at h

/-- the letter `p` is the degree of a vertex -/
def Letter (P p : ℕ) : Prop := 4 ≤ p ∧ p ≤ 7 ∧ pres P (p - 4) = true

theorem ent0_eq (t : Tr) {h : ℕ} (h4 : 4 ≤ h) (h7 : h ≤ 7) (i : ℕ) : ent0 t h i = tabVal t 3 h i := by
  unfold ent0 tabVal
  rw [land65535, show Nat.land h 3 = h % 4 from Nat.and_two_pow_sub_one_eq_mod h 2]
  show Nat.shiftRight (t.get (h % 4 + 12 + 16 * (i / 3125))) (16 * (i % 3125)) % 65536 = _
  rw [show ∀ a b, Nat.shiftRight a b = a / 2 ^ b from fun a b => Nat.shiftRight_eq_div_pow a b, show 256 ^ (2 * (i % 3125)) = 2 ^ (16 * (i % 3125)) by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]; congr 1; ring]

/-- fees along a word; `a` the letter before, `f` the letter after the end -/
def path (W : ℕ → ℕ → ℕ) (f : ℕ) : ℕ → List ℕ → ℕ
  | a, [] => W a f
  | a, d :: l => W a d + path W f d l

variable {t : Tr} {den h F P : ℕ}

theorem walk_ok {f : ℕ} : ∀ {l : List ℕ} {a s b : ℕ}, walk t den h F P f l.length a s b = true → (∀ p ∈ l, Letter P p) →
    den * ent0 t h (l.foldl (fun a p => p - 3 + 5 * a) b) ≤ s + path (fee F (h - 4)) f a (l.map (· - 4))
  | [], _, _, _, H, _ => Nat.le_of_ble_eq_true H
  | p :: l, a, s, b, H, hl => by
    obtain ⟨h4, h7, hp⟩ := hl p (by simp)
    obtain ⟨h0, H⟩ := and_iff.mp H
    obtain ⟨h1, H⟩ := and_iff.mp H
    obtain ⟨h2, h3⟩ := and_iff.mp H
    have key : walk t den h F P f l.length (p - 4) (s + fee F (h - 4) a (p - 4)) (5 * b + (p - 4 + 1)) = true := by
      obtain rfl | rfl | rfl | rfl : p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
      exacts [pres_iff h0 hp, pres_iff h1 hp, pres_iff h2 hp, pres_iff h3 hp]
    have := walk_ok key fun x hx => hl x (by simp [hx])
    rw [List.foldl_cons, List.map_cons, path, ← Nat.add_assoc, show p - 3 + 5 * b = 5 * b + (p - 4 + 1) by omega]
    exact this

theorem starChk_ok (ok : starChk t den F P = true) (h4 : 4 ≤ h) (h7 : h ≤ 7) (hh : pres P (h - 4) = true) {p : ℕ} {l : List ℕ} (len : l.length + 1 = h) (hp : Letter P p)
    (hl : ∀ q ∈ l, Letter P q) : den * tabVal t 3 h (wnum (p :: l)) ≤ path (fee F (h - 4)) (p - 4) (p - 4) (l.map (· - 4)) := by
  have w : walks t den h F P = true := by
    obtain ⟨h0, H⟩ := and_iff.mp ok
    obtain ⟨h1, H⟩ := and_iff.mp H
    obtain ⟨h2, h3⟩ := and_iff.mp H
    obtain rfl | rfl | rfl | rfl : h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 := by omega
    exacts [pres_iff h0 hh, pres_iff h1 hh, pres_iff h2 hh, pres_iff h3 hh]
  obtain ⟨p4, p7, hp⟩ := hp
  have w : walk t den h F P (p - 4) l.length (p - 4) 0 (p - 4 + 1) = true := by
    obtain ⟨h0, H⟩ := and_iff.mp w
    obtain ⟨h1, H⟩ := and_iff.mp H
    obtain ⟨h2, h3⟩ := and_iff.mp H
    rw [show l.length = h - 1 by omega]
    obtain rfl | rfl | rfl | rfl : p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
    exacts [pres_iff h0 hp, pres_iff h1 hp, pres_iff h2 hp, pres_iff h3 hp]
  have := walk_ok w hl
  rw [Nat.zero_add, ent0_eq t h4 h7] at this
  rwa [show wnum (p :: l) = l.foldl (fun a p => p - 3 + 5 * a) (p - 4 + 1) by
    show l.foldl (fun a p => p - 3 + 5 * a) (p - 3 + 5 * 0) = _; rw [show p - 3 + 5 * 0 = p - 4 + 1 by omega]]

theorem path_map (W : ℕ → ℕ → ℕ) (f : ℕ) (c : ℕ → ℕ) : ∀ m k, path W f (c k) ((List.range m).map fun i => c (k + 1 + i)) = ∑ i ∈ range m, W (c (k + i)) (c (k + i + 1)) + W (c (k + m)) f
  | 0, k => by simp [path]
  | m + 1, k => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, path, sum_range_succ']
    have := path_map W f c m (k + 1)
    rw [show ((fun i => c (k + 1 + i)) ∘ Nat.succ) = fun i => c (k + 1 + 1 + i) from funext fun i => by simp only [Function.comp]; congr 1; omega]
    rw [Nat.add_zero, this, show k + 1 + m = k + (m + 1) by omega, Nat.add_zero, Nat.add_comm (W (c k) _), Nat.add_right_comm]
    congr 2
    exact sum_congr rfl fun i _ => by rw [show k + 1 + i = k + (i + 1) by omega]

/-- **The entry of a star in the table is at most what the star pays**, in the direction of `turn`. -/
theorem star_pay (r : T.Regular) (reg : ∀ v, Letter P (T.nbr v).card) (ok : starChk t den F P = true) {v u : Fin nv} (e : T.edge v u) :
    den * tabVal t 3 (T.nbr v).card (wnum (T.word v u)) ≤ ∑ x ∈ T.nbr v, fee F ((T.nbr v).card - 4) ((T.nbr x).card - 4) ((T.nbr (T.turn x v)).card - 4) := by
  obtain ⟨h4, h7, hh⟩ := reg v
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ (T.nbr v).card by omega)
  let c := fun i => (T.nbr (T.ringAt v u i)).card - 4
  have w : T.word v u = (T.nbr (T.ringAt v u 0)).card :: (List.range n).map fun i => (T.nbr (T.ringAt v u (i + 1))).card := by
    unfold Atlas.word; rw [hn, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
  rw [w]
  refine (starChk_ok ok h4 h7 hh (by simp [hn]) (reg _) (fun q hq => ?_)).trans (le_of_eq ?_)
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq; exact reg _
  have per : c 0 = c (0 + n + 1) := by
    show (T.nbr (T.ringAt v u 0)).card - 4 = (T.nbr (T.ringAt v u (0 + n + 1))).card - 4
    rw [show 0 + n + 1 = 0 + (T.nbr v).card by omega, ringAt_add_card r e]
  rw [List.map_map, show ((fun x => x - 4) ∘ fun i => (T.nbr (T.ringAt v u (i + 1))).card) = fun i => c (0 + 1 + i) from funext fun i => by
    show _ = (T.nbr (T.ringAt v u (0 + 1 + i))).card - 4; rw [show 0 + 1 + i = i + 1 by omega]; rfl]
  rw [path_map _ _ c n 0, show (T.nbr (T.ringAt v u 0)).card - 4 = c 0 from rfl, per]
  have := sum_range_succ (fun i => fee F ((T.nbr v).card - 4) (c (0 + i)) (c (0 + i + 1))) n
  rw [show 0 + n + 1 = 0 + n + 1 from rfl]
  refine this.symm.trans ?_
  rw [← hn, ← ringAt_image r e, sum_image (ringAt_injOn r e), ringAt_image r e]
  exact sum_congr rfl fun i _ => by rw [← ringAt_succ, Nat.zero_add]

/-- the fee as a function of the degrees -/
def feeF (F h i j : ℕ) : ℕ := fee F (h - 4) (i - 4) (j - 4)

theorem around (r : T.Regular) (sym : ∀ v u y, feeF F (T.nbr v).card (T.nbr u).card (T.nbr y).card = feeF F (T.nbr v).card (T.nbr y).card (T.nbr u).card) (v : Fin nv) :
    ∑ x ∈ T.nbr v, fee F ((T.nbr v).card - 4) ((T.nbr x).card - 4) ((T.nbr (T.turn x v)).card - 4) = pay T (feeF F) v := by
  refine sum_bij' (fun x _ => T.turn x v) (fun y _ => T.turn v y) (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_) (fun y hy => ?_) fun x hx => ?_
  · exact mem_nbr.mpr (r.post (r.rev (mem_nbr.mp hx)))
  · exact mem_nbr.mpr (r.corner (mem_nbr.mp hy)).c.edge |> fun h => mem_nbr.mpr (r.rev (mem_nbr.mp h))
  · exact (r.corner (r.rev (mem_nbr.mp hx))).b.next
  · exact (r.corner (mem_nbr.mp hy)).c.next
  · rw [(r.corner (r.rev (mem_nbr.mp hx))).b.next]; exact sym v x (T.turn x v)

/-! ## The input of a class -/

variable {N : List ℕ} {C : Cls} {ts : List ℤ}

/-- the numbers of the vertices of degree `4 .. 7` -/
def Counts (T : Atlas nv) (N : List ℕ) : Prop := ∀ k, 4 ≤ k → k ≤ 7 → (univ.filter fun v => (T.nbr v).card = k).card = N.getD (k - 4) 0

theorem Counts.sum (n : Counts T N) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (f : ℕ → ℤ) :
    ∑ v, f (T.nbr v).card = N.getD 0 0 * f 4 + N.getD 1 0 * f 5 + N.getD 2 0 * f 6 + N.getD 3 0 * f 7 := by
  have h := sum_fiberwise_of_maps_to (s := univ) (t := Icc 4 7) (g := fun v => (T.nbr v).card) (fun v _ => mem_Icc.mpr (reg v)) fun v => f (T.nbr v).card
  rw [← h]
  have k : ∀ d ∈ Icc 4 7, (∑ v ∈ univ.filter fun v => (T.nbr v).card = d, f (T.nbr v).card) = (N.getD (d - 4) 0 : ℤ) * f d := fun d hd => by
    have hd := mem_Icc.mp hd
    rw [sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2], sum_const, nsmul_eq_mul, n d hd.1 hd.2]
  rw [sum_congr rfl k, show Icc 4 7 = {4, 5, 6, 7} from rfl, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  show _ + (_ + (_ + _)) = _; ring

theorem four_ok {f : ℕ → Bool} (h : four f = true) {d : ℕ} (h4 : 4 ≤ d) (h7 : d ≤ 7) : f d = true := by
  obtain ⟨a4, h⟩ := and_iff.mp h
  obtain ⟨a5, h⟩ := and_iff.mp h
  obtain ⟨a6, a7⟩ := and_iff.mp h
  obtain rfl | rfl | rfl | rfl : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  exacts [a4, a5, a6, a7]

theorem Counts.has (n : Counts T N) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (v : Fin nv) : has N (T.nbr v).card = true := by
  have : 0 < (univ.filter fun u => (T.nbr u).card = (T.nbr v).card).card := card_pos.mpr ⟨v, by simp⟩
  rw [n _ (reg v).1 (reg v).2] at this
  exact Nat.ble_eq.mpr this

variable (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Counts T N) (fc : feeChk M (ts) F P N = true)
include reg n fc

theorem fee_letter (v : Fin nv) : Letter P (T.nbr v).card := by
  refine ⟨(reg v).1, (reg v).2, ?_⟩
  have := four_ok (and_iff.mp fc).1 (reg v).1 (reg v).2
  rw [n.has reg v] at this
  exact (beq_iff_eq.mp this).symm

theorem fee_tile (x u y : Fin nv) : feeF F (T.nbr x).card (T.nbr u).card (T.nbr y).card = feeF F (T.nbr x).card (T.nbr y).card (T.nbr u).card ∧
    ((feeF F (T.nbr x).card (T.nbr u).card (T.nbr y).card + feeF F (T.nbr u).card (T.nbr y).card (T.nbr x).card + feeF F (T.nbr y).card (T.nbr x).card (T.nbr u).card : ℕ) : ℤ) ≤
      6 * (lt ts (T.nbr x).card + lt ts (T.nbr u).card + lt ts (T.nbr y).card - M (T.nbr x).card (T.nbr u).card (T.nbr y).card) := by
  have h := four_ok (four_ok (four_ok (and_iff.mp fc).2 (reg x).1 (reg x).2) (reg u).1 (reg u).2) (reg y).1 (reg y).2
  rw [n.has reg x, n.has reg u, n.has reg y] at h
  obtain ⟨h1, h2⟩ := and_iff.mp h
  exact ⟨Nat.eq_of_beq_eq_true h1, of_decide_eq_true h2⟩

/-- all payments together -/
theorem pay_sum (r : T.Regular) (pr : Prices T V M) : ((∑ v, pay T (feeF F) v : ℕ) : ℤ) ≤ 6 * bud V ts N := by
  refine (pay_le (t := lt ts) r pr fun x u _ => (fee_tile reg n fc x u _).2).trans (le_of_eq ?_)
  rw [n.sum reg fun d => (d : ℤ) * lt ts d - V d]
  unfold bud; push_cast; ring

/-- **A class with negative budget is empty.** -/
theorem no_budget (r : T.Regular) (pr : Prices T V M) (h : bud V ts N < 0) : False := by
  have := pay_sum reg n fc r pr
  have : (0 : ℤ) ≤ ((∑ v, pay T (feeF F) v : ℕ) : ℤ) := Int.natCast_nonneg _
  omega

/-- **The input of the search from the prices of the tiles.** -/
theorem input_of (sph : T.Sphere) (conn : Linked (relation T) (support (relation T)))
    (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (pr : Prices T V M)
    (sc : starChk C.t den F P = true) (hb : 6 * bud V ts N < den * (C.B + 1)) (m : C.m = 8 * nv) (n28 : nv ≤ 28) :
    Input T (fun v => pay T (feeF F) v / den) C N := by
  have r := sph.toRegular
  have sm := pay_sum reg n fc r pr
  have lets := fee_letter reg n fc
  have sym := fun v u y => (fee_tile reg n fc v u y).1
  have d0 : 0 < den := by
    rcases Nat.eq_zero_or_pos den with h | h
    · subst h
      have : (0 : ℤ) ≤ ((∑ v, pay T (feeF F) v : ℕ) : ℤ) := Int.natCast_nonneg _
      simp at hb; omega
    · exact h
  have fw : ∀ v u, T.edge v u → C.sl (T.nbr v).card (T.word v u) ≤ pay T (feeF F) v / den := fun v u e =>
    (Nat.le_div_iff_mul_le d0).mpr (by rw [Nat.mul_comm, ← around r sym v]; exact star_pay r lets sc e)
  have rf : (flip T).Regular := flip_regular r r.pure
  have pf : ∀ v, pay T (feeF F) v = ∑ x ∈ T.nbr v, fee F ((T.nbr v).card - 4) ((T.nbr x).card - 4) ((T.nbr (T.turn v x)).card - 4) := fun v => rfl
  have bw : ∀ v u, T.edge v u → C.sl (T.nbr v).card (T.word v u).reverse ≤ pay T (feeF F) v / den := fun v u e => by
    obtain ⟨y, a⟩ := r.pre e
    have h := word_flip r.pure r (r.rev a.edge)
    rw [a.next] at h
    rw [← h]
    exact (Nat.le_div_iff_mul_le d0).mpr (by rw [Nat.mul_comm, pf]; exact star_pay (T := flip T) rf lets sc (r.rev a.edge))
  refine ⟨sph, r.pure, conn, reg, n, ?_, cl, m, n28, fw, bw⟩
  have h1 : (∑ v, pay T (feeF F) v / den) * den ≤ ∑ v, pay T (feeF F) v := by rw [sum_mul]; exact sum_le_sum fun v _ => Nat.div_mul_le_self _ _
  have h2 : (∑ v, pay T (feeF F) v / den) * den < (C.B + 1) * den := by
    zify at h1 ⊢; push_cast at sm; rw [mul_comm ((C.B : ℤ) + 1)]; linarith
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right h2)

end Tammes.Wide
