import Tammes.WideColK
import Tammes.WidePrice
import Tammes.WideShape
import Tammes.FaceCol

/-! # Finished maps are excluded by stored colours

`Prices4 T V M` holds for every colouring of the vertices. The test `colT` computes both sides for the colours that are stored with a finished map; if it says `true`, the map is not `T`. -/

noncomputable section
open Finset
namespace Tammes.Wide
variable {nv : ℕ}
open Hull27 Hull27.Atlas CertK
open scoped Classical

@[simp] theorem fN_eq (e : ℕ) (f : ℕ → ℕ) : fN e f = f e := rfl
theorem bsel (b : Bool) (t e : ℕ) : Bool.rec (motive := fun _ => ℕ) e t b = if b = true then t else e := by cases b <;> rfl
theorem col_lt (c x : ℕ) : col c x < 4 := by
  unfold col; rw [show Nat.land (Nat.shiftRight c x) 3 = _ % 4 from Nat.and_two_pow_sub_one_eq_mod _ 2]; exact Nat.mod_lt _ (by norm_num)

/-! ## The numbers of the tiles -/

theorem gM4_eq (Q : ℕ) {a a' b b' c c' : ℕ} (h : a < 4 ∧ a' < 4 ∧ b < 4 ∧ b' < 4 ∧ c < 4 ∧ c' < 4) :
    gM4 Q (4 + a) (4 + a') (4 + b) (4 + b') (4 + c) (4 + c') = -(qf Q (key a a' b b' c c') : ℤ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have m : ∀ {x}, x < 4 → (4 + x) % 4 = x := fun h => by omega
  unfold gM4 colP cFee qf key
  simp only [m h1, m h2, m h3, m h4, m h5, m h6]
  rw [show ∀ x, Nat.land x 4294967295 = x % 4294967296 from fun x => Nat.and_two_pow_sub_one_eq_mod x 32]
  rfl

theorem al_ok {f : ℕ → Bool} : ∀ {n : ℕ}, al n f = true → ∀ i < n, f i = true
  | 0, _, _, h => absurd h (by omega)
  | n + 1, h, i, hi => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact al_ok h2 i h
    · exact h1

theorem symQ_ok {Q : ℕ} (h : symQ Q = true) {a a' b b' c c' : ℕ} (k : a < 4 ∧ a' < 4 ∧ b < 4 ∧ b' < 4 ∧ c < 4 ∧ c' < 4) :
    qf Q (key b b' c c' a a') = qf Q (key a a' b b' c c') ∧ qf Q (key b b' a a' c c') = qf Q (key a a' b b' c c') := by
  have h := al_ok h (4 * a + a') (by omega)
  have h := al_ok h (4 * b + b') (by omega)
  have h := al_ok h (4 * c + c') (by omega)
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2⟩

variable {T : Atlas nv}

/-- the tile at the dart `v u`, for the colours `κ` -/
def dartQ (T : Atlas nv) (Q : ℕ) (κ : Fin nv → ℕ) (v u : Fin nv) : ℕ :=
  qf Q (key (κ v) (κ (T.turn (T.turn v u) u)) (κ u) (κ (T.turn v (T.turn v u))) (κ (T.turn v u)) (κ (T.turn u v)))

theorem dartQ_turn {Q : ℕ} (sy : symQ Q = true) {κ : Fin nv → ℕ} (hκ : ∀ v, κ v < 4) (r : T.Regular) {v u : Fin nv} (e : T.edge v u) :
    dartQ T Q κ u (T.turn v u) = dartQ T Q κ v u := by
  have k := r.corner e
  unfold dartQ
  rw [k.b.next]
  exact (symQ_ok sy ⟨hκ _, hκ _, hκ _, hκ _, hκ _, hκ _⟩).1

/-- every tile is counted once, at its least vertex -/
theorem least {Q : ℕ} (sy : symQ Q = true) {κ : Fin nv → ℕ} (hκ : ∀ v, κ v < 4) (r : T.Regular) (L : Fin nv → ℕ) (inj : Function.Injective L) :
    ∑ v, ∑ u ∈ T.nbr v, dartQ T Q κ v u = 3 * ∑ v, ∑ u ∈ T.nbr v, if L v < L u ∧ L v < L (T.turn v u) then dartQ T Q κ v u else 0 := by
  let A : Fin nv → Fin nv → ℕ := fun v u => if L v < L u ∧ L v < L (T.turn v u) then dartQ T Q κ v u else 0
  have t1 : ∑ v, ∑ u ∈ T.nbr v, A u (T.turn v u) = ∑ v, ∑ u ∈ T.nbr v, A v u := sum_turn r A
  have t2 : ∑ v, ∑ u ∈ T.nbr v, A (T.turn v u) (T.turn u (T.turn v u)) = ∑ v, ∑ u ∈ T.nbr v, A v u := by
    rw [← t1]; exact sum_turn r fun x u => A u (T.turn x u)
  have one : ∀ v, ∀ u ∈ T.nbr v, dartQ T Q κ v u = A v u + A u (T.turn v u) + A (T.turn v u) (T.turn u (T.turn v u)) := by
    intro v u hu
    have e := mem_nbr.mp hu
    have k := r.corner e
    have e2 : T.edge u (T.turn v u) := k.b.edge
    have n1 : L v ≠ L u := fun h => r.ne e (inj h)
    have n2 : L u ≠ L (T.turn v u) := fun h => r.ne e2 (inj h)
    have n3 : L (T.turn v u) ≠ L v := fun h => r.ne k.c.edge (inj h)
    have d1 := dartQ_turn sy hκ r e
    have d2 := dartQ_turn sy hκ r e2
    show _ = (if _ then _ else 0) + (if _ then _ else 0) + (if _ then _ else 0)
    rw [k.b.next] at d2 ⊢
    rw [k.c.next, d2, d1]
    split_ifs <;> omega
  rw [sum_congr rfl fun v _ => sum_congr rfl (one v)]
  simp only [sum_add_distrib]
  rw [t1, t2]; ring

/-! ## The sums of the checker -/

variable {Q VN c w : ℕ} {φ : ℕ → Fin nv}

theorem row1_eq (x : ℕ) : ∀ n y, row1 Q c w (8 * x) n (8 * y) = ∑ j ∈ range n, term Q c w (8 * x) (8 * (y + j))
  | 0, _ => rfl
  | n + 1, y => by
    show Nat.add (term Q c w (8 * x) (8 * y)) (row1 Q c w (8 * x) n (8 * y + 8)) = _
    rw [show 8 * y + 8 = 8 * (y + 1) by ring, row1_eq x n (y + 1), sum_range_succ']
    rw [show ∀ a b, Nat.add a b = a + b from fun _ _ => rfl, Nat.add_comm]; congr 1
    exact sum_congr rfl fun j _ => by rw [show y + 1 + j = y + (j + 1) by ring]
theorem rows1_eq : ∀ n x, rows1 Q c w n (8 * x) = ∑ i ∈ range n, ∑ j ∈ range (n - 1 - i), term Q c w (8 * (x + i)) (8 * (x + i + 1 + j))
  | 0, _ => rfl
  | n + 1, x => by
    show Nat.add (row1 Q c w (8 * x) n (8 * x + 8)) (rows1 Q c w n (8 * x + 8)) = _
    rw [show 8 * x + 8 = 8 * (x + 1) by ring, rows1_eq n (x + 1), row1_eq, sum_range_succ']
    rw [show ∀ a b, Nat.add a b = a + b from fun _ _ => rfl, Nat.add_comm]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.add_zero]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show n - 1 - i = n - (i + 1) by omega, show x + 1 + i = x + (i + 1) by ring]
theorem vsum_eq : ∀ n x, vsum VN c n (8 * x) = ∑ i ∈ range n, qf VN (col c (8 * (x + i)))
  | 0, _ => rfl
  | n + 1, x => by
    show Nat.add (qf VN (col c (8 * x))) (vsum VN c n (8 * x + 8)) = _
    rw [show 8 * x + 8 = 8 * (x + 1) by ring, vsum_eq n (x + 1), sum_range_succ']
    rw [show ∀ a b, Nat.add a b = a + b from fun _ _ => rfl, Nat.add_comm]; congr 1
    exact sum_congr rfl fun j _ => by rw [show x + 1 + j = x + (j + 1) by ring]

/-- the labels of the vertices -/
theorem Shape.labels (F : Shape T w φ) : ∃ L : Fin nv → ℕ, (∀ v, lb nv (L v) ∧ φ (L v) = v) ∧ ∀ x, lb nv x → L (φ x) = x := by
  choose L hL using F.onto
  exact ⟨L, hL, fun x hx => F.inj _ _ (hL _).1 hx (hL _).2⟩

/-- **The colours exclude a finished map.** -/
theorem colT_ok {V : ℕ → ℤ} (pr : Prices4 T V (gM4 Q)) (r : T.Regular) (sy : symQ Q = true) (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (F : Shape T w φ) :
    colT nv Q VN c w = false := by
  obtain ⟨L, hL, Lφ⟩ := F.labels
  have inj : Function.Injective L := fun a b h => by rw [← (hL a).2, h, (hL b).2]
  set κ : Fin nv → ℕ := fun v => col c (8 * L v) with hκ
  have k4 : ∀ v, κ v < 4 := fun v => col_lt _ _
  -- the bytes of the state
  have third : ∀ x y, lb nv x → lb nv y → T.edge (φ x) (φ y) → Nat.land (Nat.shiftRight w (Nat.add (Nat.mul 32 (8 * y)) (8 * x))) 255 = 8 * L (T.turn (φ x) (φ y)) := by
    intro x y hx hy e
    obtain ⟨z, hz, e1, t⟩ := F.tri x y hx hy ((F.edge x y hx hy).mp e)
    rw [show Nat.add (Nat.mul 32 (8 * y)) (8 * x) = 8 * (32 * y + x) by show 32 * (8 * y) + 8 * x = _; ring, by_eq, e1, t.a.next, Lφ z hz]
  have val : ∀ x y, lb nv x → lb nv y → term Q c w (8 * x) (8 * y) =
      if T.edge (φ x) (φ y) ∧ x < L (T.turn (φ x) (φ y)) then dartQ T Q κ (φ x) (φ y) else 0 := by
    intro x y hx hy
    unfold term
    rw [fN_eq]
    by_cases e : T.edge (φ x) (φ y)
    swap
    · rw [if_neg (by tauto), show Nat.add (Nat.mul 32 (8 * y)) (8 * x) = 8 * (32 * y + x) by show 32 * (8 * y) + 8 * x = _; ring, by_eq,
        not_not.mp fun h => e ((F.edge x y hx hy).mpr h), bsel, if_neg (by rw [show Nat.blt (8 * x) 0 = Nat.ble (8 * x + 1) 0 from rfl]; simp)]
    have k := r.corner e
    obtain ⟨hz, ez⟩ := hL (T.turn (φ x) (φ y))
    set z := L (T.turn (φ x) (φ y)) with hz'
    rw [third x y hx hy e, ← hz', bsel]
    have b : (Nat.blt (8 * x) (8 * z) = true) = (x < z) := by
      rw [show Nat.blt (8 * x) (8 * z) = Nat.ble (8 * x + 1) (8 * z) from rfl, Nat.ble_eq]; exact propext ⟨fun h => by omega, fun h => by omega⟩
    simp only [b, e, true_and]
    split_ifs with lt
    swap; · rfl
    unfold tileQ dartQ
    have e1 : T.edge (φ z) (φ y) := by rw [ez]; exact r.rev k.b.edge
    have e2 : T.edge (φ x) (φ z) := by rw [ez]; exact r.rev k.c.edge
    rw [third z y hz hy e1, third x z hx hz e2, third y x hy hx (r.rev e), ez]
    show qf Q (key (col c (8 * x)) _ (col c (8 * y)) _ (col c (8 * z)) _) = _
    rw [hκ]; simp only [Lφ x hx, Lφ y hy]; rfl
  -- the sum over the tiles
  have s1 : rows1 Q c w nv (8 * 1) = ∑ v, ∑ u ∈ T.nbr v, if L v < L u ∧ L v < L (T.turn v u) then dartQ T Q κ v u else 0 := by
    rw [rows1_eq, F.sum]
    have a : ∀ f : ℕ → ℕ, ∑ x ∈ Icc 1 nv, f x = ∑ i ∈ range nv, f (1 + i) := fun f => by
      rw [show Icc 1 nv = Ico 1 (nv + 1) from by ext; simp [Nat.lt_succ_iff], sum_Ico_eq_sum_range]; rfl
    rw [a]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    have hx : lb nv (1 + i) := ⟨by omega, by omega⟩
    have b : ∑ u ∈ T.nbr (φ (1 + i)), (if L (φ (1 + i)) < L u ∧ L (φ (1 + i)) < L (T.turn (φ (1 + i)) u) then dartQ T Q κ (φ (1 + i)) u else 0) =
        ∑ y ∈ Icc 1 nv, if 1 + i < y then term Q c w (8 * (1 + i)) (8 * y) else 0 := by
      rw [show T.nbr (φ (1 + i)) = univ.filter (T.edge (φ (1 + i))) by ext; simp [mem_nbr], sum_filter, F.sum]
      refine sum_congr rfl fun y hy => ?_
      have hy : lb nv y := mem_Icc.mp hy
      rw [val _ y hx hy, Lφ _ hx, Lφ y hy]
      by_cases e : T.edge (φ (1 + i)) (φ y) <;> by_cases l : 1 + i < y <;> simp [e, l]
    rw [b, ← sum_filter]
    rw [show (Icc 1 nv).filter (1 + i < ·) = Ico (1 + i + 1) (nv + 1) by ext y; simp only [mem_filter, mem_Icc, mem_Ico]; omega, sum_Ico_eq_sum_range]
    rw [show nv + 1 - (1 + i + 1) = nv - 1 - i by omega]
  have s2 : vsum VN c nv (8 * 1) = ∑ v, qf VN (κ v) := by
    rw [vsum_eq, F.sum]
    rw [show Icc 1 nv = Ico 1 (nv + 1) from by ext; simp [Nat.lt_succ_iff], sum_Ico_eq_sum_range]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    rw [hκ]; simp only [Lφ (1 + i) ⟨by omega, by omega⟩]
  -- the prices
  have P := pr (fun v => 4 + κ v) fun v => ⟨by omega, by have := k4 v; show 4 + κ v ≤ 7; omega⟩
  have g : ∀ v u, gM4 Q (4 + κ v) (4 + κ (T.turn (T.turn v u) u)) (4 + κ u) (4 + κ (T.turn v (T.turn v u))) (4 + κ (T.turn v u)) (4 + κ (T.turn u v)) = -(dartQ T Q κ v u : ℤ) :=
    fun v u => gM4_eq Q ⟨k4 _, k4 _, k4 _, k4 _, k4 _, k4 _⟩
  simp only [g, hV _ (k4 _), sum_neg_distrib] at P
  have l := least sy k4 r L inj
  rw [← s1] at l
  have P : (3 * ∑ v, (qf VN (κ v) : ℤ)) ≥ ∑ v, ∑ u ∈ T.nbr v, (dartQ T Q κ v u : ℤ) := by linarith
  have P : ∑ v, ∑ u ∈ T.nbr v, dartQ T Q κ v u ≤ 3 * ∑ v, qf VN (κ v) := by exact_mod_cast P
  rw [l, ← s2] at P
  unfold colT
  rw [force_eq]
  rw [Bool.eq_false_iff]
  intro h
  have h : Nat.ble (vsum VN c nv 8 + 1) (rows1 Q c w nv 8) = true := h
  have h := Nat.ble_eq.mp h
  have P : 3 * rows1 Q c w nv 8 ≤ 3 * vsum VN c nv 8 := P
  omega

end Tammes.Wide
