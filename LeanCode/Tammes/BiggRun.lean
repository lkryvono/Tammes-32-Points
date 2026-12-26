import Tammes.BiggStep
import Tammes.BigTab

/-! # Soundness of the bank and of the loop -/

noncomputable section
namespace Tammes.Bigg.W
open Tammes.Wide hiding Cls ent
open Tammes.Packed
open Tammes.Big (Cls M4 H4 ent)
open Tammes.Big.W (z0 free0 pk pk_zero Inv tabVal4 TabOk Slk land_M4 lanes_ok stat3)
open Hull27 Hull27.Atlas Finset
open scoped Classical


variable {nv : ℕ} {T : Atlas nv} {s : ℕ → Fin nv → ℕ} {v0 : Fin nv} {C0 : Wide.Cls} {C : Cls} {V : View} {φ : ℕ → Fin nv} {G : ℕ → ℕ → List ℕ → Prop}
  {w b x v h B a c d : ℕ} {hs os : List ℕ} {Hs Os : List (List ℕ)} {r e : Ag} {ok : ℕ → ℕ → ℕ → List ℕ → Bool}

theorem sts_eq (E : Enc w V) : sts w = 4 * stat V := by
  have q4 := E.q28 4; have q7 := E.q28 7
  have b4 : Nat.land (Nat.shiftRight w 9480) 2040 = 504 - 8 * V.q 4 := (fl_eq w 1185).trans (E.q 4 le_rfl (by norm_num))
  have b7 : Nat.land (Nat.shiftRight w 9504) 2040 = 504 - 8 * V.q 7 := (fl_eq w 1188).trans (E.q 7 (by norm_num) le_rfl)
  unfold sts stat
  rw [b4, b7, sel_eq, sel_eq, nbeq, nbeq]
  show (if _ then 0 else 4) + (if _ then 0 else 8) = _
  simp only [decide_eq_true_eq]; split_ifs <;> omega

theorem ent_eq (E : Enc w V) (t : Tr) (h4 : 4 ≤ h) (h7 : h ≤ 7) (i : ℕ) :
    ent t (sts w) (192 + 8 * h) (8 * i) = pk fun j => tabVal4 t (stat V) h i j := by
  have eh : Nat.land (Nat.shiftRight (192 + 8 * h) 3) 3 = h % 4 := by interval_cases h <;> rfl
  unfold ent
  rw [sts_eq E, eh, land_M4]
  refine packSum_congr _ _ fun j _ => ?_
  unfold tabVal4
  show Nat.shiftRight (t.get (h % 4 + 4 * stat V + 16 * (8 * i / 25000))) (8 * (8 * i % 25000)) / _ % _ = _
  rw [show 8 * i / 25000 = i / 3125 by omega, show 8 * (8 * i % 25000) = 64 * (i % 3125) by omega,
    show ∀ a k, Nat.shiftRight a k = a / 2 ^ k from fun a k => Nat.shiftRight_eq_div_pow a k, Nat.div_div_eq_div_mul, ← pow_add]

/-! ## The bank -/

theorem bank_tail {t : Tr} {u : ℕ} (hr : r.has G) : (bank t c v u w b hs r).has G :=
  has_sel (has_sel (Or.inr hr) (has_sel (Or.inr hr) hr)) (Or.inr hr)
theorem bankT_tail {u : ℕ} (hr : r.has G) : (bankT C v u w b hs r).has G :=
  has_sel (bank_tail hr) (has_sel (bank_tail hr) (bank_tail hr))

theorem bank_ok (t : Tr) (X : Ctx T z0 C0) (R : Wide.Real T z0 V 0 (fun _ => False) Hs φ) (E : Enc w V) (hz : Inv s v0 b V φ)
    (hB : ∃ B : ℕ → ℕ, c = pk (fun j => 32767 - B j) ∧ (∀ j < 4, B j ≤ 32767) ∧ ∀ j < 4, ∑ v, s j v ≤ B j)
    {i u : ℕ} (i1 : 1 ≤ i) (hi : i ≤ 32) (hu : u ≤ 32) (tab : V.id i → TabOk t (deg T (φ i)))
    (le : V.id i → ∀ j < 4, ∀ u, T.edge (φ i) u → tabVal4 t 3 (deg T (φ i)) (wnum (letters T (φ i) (deg T (φ i)) u)) j ≤ s j (φ i)) (r : Ag) :
    (bank t c (8 * i) (8 * u) w b (Hs.map hole) r).has (St T s v0) := by
  have S : St T s v0 w b (Hs.map hole) := ⟨V, φ, Hs, R, E, rfl, hz⟩
  have n28 := E.n28
  unfold bank
  rw [at_mk, fl_eq, fl_eq, sel_eq, nbeq, sel_eq, nbeq]
  by_cases h1 : fld w (1120 + i) = 0
  swap
  · rw [if_neg (by simpa using h1)]; exact S.keep r
  rw [if_pos (by simpa using h1)]
  by_cases h2 : fld w i = 0
  · rw [if_pos (by simpa using h2)]; exact S.keep r
  rw [if_neg (by simpa using h2)]
  have i28 : i ≤ 32 := hi
  rw [E.lab i i1 i28, code] at h2
  have l0 : V.lab i ≠ 0 := fun h => h2 (by rw [if_pos h])
  have ii : V.id i := ⟨i1, by by_contra k; exact l0 (E.blank i (by omega)).1⟩
  have i23 : i ≤ 32 := ii.2.trans E.n28
  have m0 : V.mark i = 0 := by have := E.mark i i1 i28; omega
  have hl := R.lab i ii l0
  have tab := tab ii
  have le := le ii
  obtain ⟨d4, d7⟩ := X.reg (φ i)
  have le28 : ∀ a b, V.τ a b ≤ 32 := fun a b => by
    by_cases k : V.τ a b = 0
    · omega
    · have := (R.map.dom _ _ k).2.2.2; omega
  have t0 : ∀ b, V.τ 0 b = 0 := fun b => by by_contra k; have := (R.map.dom _ _ k).1.1; omega
  obtain ⟨ε, ev, hv⟩ : ∃ ε : ℕ → ℕ, val t (sts w) (Nat.land w low) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * i))) low) (fld w i) (8 * u) = pk ε ∧
      ∀ j < 4, ε j ≤ s j (φ i) := by
    rw [E.lab i i1 i28, code, if_neg l0, hl]
    obtain ⟨n, hn⟩ : ∃ n, deg T (φ i) = n + 4 := ⟨deg T (φ i) - 4, by omega⟩
    have en : Nat.sub (Nat.shiftRight (192 + 8 * deg T (φ i)) 3) 25 = n + 3 := by
      rw [show 192 + 8 * deg T (φ i) = 8 * (24 + deg T (φ i)) by ring, shr3]; show 24 + _ - 25 = _; omega
    unfold val
    rw [en]
    rcases Nat.lt_or_ge 32 u with u29 | u28
    · omega
    · have := E.word_val le28 t0 i1 i23 (ent t (sts w) (192 + 8 * deg T (φ i))) (n + 3) u 0 u28
      rw [mul_zero] at this
      rw [this]
      by_cases wz : V.walk i (n + 3) u = 0
      · rw [if_pos wz]; exact ⟨fun _ => 0, pk_zero.symm, fun _ _ => Nat.zero_le _⟩
      rw [if_neg wz, ent_eq E _ d4 d7]
      refine ⟨_, rfl, fun j hj => ?_⟩
      have u0 : V.τ u i ≠ 0 := fun h => wz (by rw [View.walk, h, R.walk_zero])
      have iu := (R.map.dom _ _ u0).1
      have F := R.word (x := i) X.reg (n + 3) u iu wz
      have e : T.edge (φ i) (φ u) := X.ht.rev (R.map.edge _ _ u0).1
      refine le_trans ?_ (le j hj _ e)
      have := tab j hj (stat V) (stat3 V) (V.word i (n + 3 + 1) u) (letters T (φ i) (n + 3 + 1) (φ u))
        (by rw [letters_len]; omega) (F.imp fun p d ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.imp_right fun ⟨h4, h5⟩ => ⟨h4, fun k => by
          subst k; unfold stat; rw [if_neg (by omega)]; split_ifs <;> omega, fun k => by
          subst k; unfold stat; rw [if_neg (show ¬V.q 7 = 0 by omega)]; split_ifs <;> omega⟩⟩)
      rw [hn] at this ⊢
      exact this
  obtain ⟨R2, hz2⟩ := hz.marked R ii m0 hv
  obtain ⟨B, hc, hB1, hB2⟩ := hB
  obtain ⟨β, e, bd⟩ := hz2.budget R2 hB2
  unfold bank1
  rw [ev, e, lanes_ok bd hB1 hc, sel_eq, if_pos (by rfl), ← e]
  refine Or.inl ⟨_, φ, Hs, R2, ?_, rfl, hz2⟩
  have := E.one_mark ii.1 ii.2 m0
  convert this using 1
  show w + Nat.shiftLeft 8 (Nat.add 8960 (8 * i)) = _
  rw [at_mk, shl]

theorem bankT_ok (X : Ctx T z0 C0) (K : Slk T s v0 C) (S : St T s v0 w b hs) {i u : ℕ} (i1 : 1 ≤ i) (hi : i ≤ 32) (hu : u ≤ 32) (r : Ag) :
    (bankT C (8 * i) (8 * u) w b hs r).has (St T s v0) := by
  obtain ⟨V, φ, Hs, R, E, rfl, hz⟩ := S
  have go := fun t => bank_ok t X R E hz K.bud i1 hi hu
  unfold bankT
  rw [sel_eq, nbeq, sel_eq, nbeq]
  by_cases h1 : i = 1
  · subst h1
    rw [if_pos (by simp)]
    refine go _ (fun _ => by rw [hz.1, K.d0]; exact K.tab0) (fun _ => ?_) r
    rw [hz.1, K.d0]; exact K.le0
  rw [if_neg (by simp; omega)]
  have reg := X.reg (φ i)
  split_ifs with h2
  · exact go _ (fun _ => K.tab2 _ reg.1 reg.2) (fun _ j hj u e => K.le2 j hj _ u e) r
  · refine go _ (fun _ => K.tab1 _ reg.1 reg.2) (fun _ j hj u e => K.le1 j hj _ u ?_ e) r
    have h2 : ¬fld w (32 * 1 + i) = 0 := fun h => h2 (by
      rw [show Nat.add 256 (8 * i) = 8 * (32 * 1 + i) by show 256 + 8 * i = _; ring, fl_eq, h]; rfl)
    rw [E.third i 1 i1 hi le_rfl (by norm_num)] at h2
    have := (R.map.edge i 1 (by omega)).1
    rwa [hz.1] at this

/-! ## The loop -/

theorem land_mid (x k m : ℕ) : Nat.land x (2 ^ k * (2 ^ m - 1)) = 2 ^ k * (x / 2 ^ k % 2 ^ m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show ∀ a b, Nat.land a b = a &&& b from fun _ _ => rfl, Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_two_pow_sub_one]
  by_cases h3 : k ≤ i
  · simp [h3, Nat.sub_add_cancel h3, Bool.and_comm]
  · simp [h3]
theorem land496 (t : ℕ) : ∃ j, Nat.land t 496 = 16 * j := ⟨_, land_mid t 4 5⟩

theorem step_ok (X : Ctx T z0 C0) (K : Slk T s v0 C) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s v0 w b hs) (S : St T s v0 w b hs) (t : ℕ) (r : Ag) :
    (step C ok t w b hs r).has (St T s v0) := by
  obtain ⟨i, hi, e1⟩ := land248 t
  obtain ⟨j, hj, e2⟩ := land248 (Nat.shiftRight t 5)
  obtain ⟨p, e3⟩ := land496 (Nat.shiftRight t 4)
  have a8 : ∀ x, Nat.add (8 * x) 8 = 8 * (x + 1) := fun x => by show 8 * x + 8 = _; ring
  refine has_sel (has_sel ?_ ?_) (has_sel ?_ (by rw [K.m]; exact fin_ok X hok S _ _))
  · show (thr C.m (nth _ hs) (Nat.land (Nat.shiftRight t 4) 496) (del _ hs) w b r (Ag.cons w b hs r)).has _
    rw [e3, K.m]; exact thr_ok X S _ _ _
  · rw [e1, a8]; exact split_ok X S (by omega) (by omega) r
  · rw [e1, e2, a8, a8]; exact bankT_ok X K S (by omega) (by omega) (by omega) r

theorem step_tail (hr : r.has G) (t : ℕ) : (step C ok t w b hs r).has G :=
  has_sel (has_sel (thr2_tail hr (Or.inr hr)) (split_tail hr)) (has_sel (bankT_tail hr) (fin_tail hr _))

theorem go_ok (X : Ctx T z0 C0) (K : Slk T s v0 C) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s v0 w b hs) (f : ℕ) :
    ∀ t A, A.has (St T s v0) → (go C ok f t A).has (St T s v0) := by
  induction f with
  | zero => intro t A h; exact h
  | succ f ih =>
    intro t A h
    cases A with
    | nil => exact h.elim
    | cons w b hs r => exact ih _ _ (h.elim (fun S => step_ok X K hok S t r) fun hr => step_tail hr t)

theorem runs_ok (X : Ctx T z0 C0) (K : Slk T s v0 C) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s v0 w b hs) (L : List ℕ) :
    ∀ A, A.has (St T s v0) → (runs C ok L A).has (St T s v0) := by
  induction L with
  | nil => intro A h; exact h
  | cons t L ih =>
    intro A h
    cases A with
    | nil => exact h.elim
    | cons w b hs r => exact ih _ (go_ok X K hok _ _ _ h)

/-- If the checker ends with an empty agenda, no state of the first agenda is a part of `T`. -/
theorem runs_sound (X : Ctx T z0 C0) (K : Slk T s v0 C) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s v0 w b hs) {L : List ℕ} {A : Ag}
    (h : (runs C ok L A).done = true) : ¬A.has (St T s v0) := by
  intro hA
  have := runs_ok X K hok L A hA
  cases hr : runs C ok L A with
  | nil => rw [hr] at this; exact this
  | cons w b hs r => rw [hr] at h; exact Bool.false_ne_true h

end Tammes.Bigg.W
