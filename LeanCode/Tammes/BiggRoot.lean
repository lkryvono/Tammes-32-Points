import Tammes.BiggUnit
import Tammes.BigRoot
import Tammes.WideWRoot

/-! # The choice of the root, and the tables of the checker from the plain tables -/

noncomputable section
namespace Tammes.Bigg.W
open Tammes.Wide hiding Cls ent End hook isEnd
open Tammes.Packed
open Tammes.Big (Cls M4 H4 ent End hook isEnd)
open Tammes.Big (tabChk4 der4 cover4 ent4)
open Tammes.Big.W (z0 free0 pk pk_zero Slk tabVal4 tabVal4_lt tabChk4_ok der_ok lanes_ok vec vec_le Entry ent4_eq)
open Hull27 Hull27.Atlas Finset
open scoped Classical


variable {nv : ℕ}
variable {T : Atlas nv} {N : List ℕ} {X Y Z : Wide.Cls} {C : Cls} {d : ℕ}

/-! ## The slacks of the checker -/

theorem slk_of {b : ℕ} {v0 : Fin nv} {s sy sz : Fin nv → ℕ} (I : Ctx T z0 (free0 nv)) (cap : Wide.Cap T) (m : C.m = 8 * nv) (r4 : 4 ≤ C.rd) (r7 : C.rd ≤ 7)
    (d0 : deg T v0 = C.rd) (tab : tabChk4 C = true) (der : der4 C b X Y Z = true) (hX : Both T s X.sl) (sumX : ∑ v, s v ≤ X.B)
    (hY : Both T sy Y.sl) (sumY : ∑ v, sy v ≤ Y.B) (hZ : Both T sz Z.sl) (sumZ : ∑ v, sz v ≤ Z.B)
    (sumW : ∑ v, WideW.sW T C.rd s b v0 v ≤ X.B) : Slk T (fun j v => vec (WideW.sW T C.rd s b v0 v) (s v) (sy v) (sz v) j) v0 C := by
  obtain ⟨t0, t1, t2⟩ := tabChk4_ok r4 r7 tab
  obtain ⟨hc, ⟨hBX, hBY, hBZ⟩, en⟩ := der_ok r4 der
  have r := I.ht.toRegular
  have one : ∀ v, s v ≤ X.B := fun v => (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)).trans sumX
  have oneY : ∀ v, sy v ≤ Y.B := fun v => (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)).trans sumY
  have oneZ : ∀ v, sz v ≤ Z.B := fun v => (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)).trans sumZ
  have key : ∀ v u, T.edge v u →
      (deg T v = C.rd → ∀ j < 4, tabVal4 C.t0 3 (deg T v) (wnum (T.word v u)) j ≤ vec (b * s v) (s v) (sy v) (sz v) j) ∧
      (∀ j < 4, 0 < WideW.kd T C.rd v → tabVal4 C.t1 3 (deg T v) (wnum (T.word v u)) j ≤ vec (if deg T v = C.rd then 0 else b * s v / WideW.kd T C.rd v) (s v) (sy v) (sz v) j) ∧
      ∀ j < 4, tabVal4 C.t2 3 (deg T v) (wnum (T.word v u)) j ≤ vec (if deg T v = C.rd ∨ WideW.kd T C.rd v ≠ 0 then 0 else s v) (s v) (sy v) (sz v) j := by
    intro v u e
    have fX : tabVal X.t 3 (deg T v) (wnum (T.word v u)) ≤ s v := by rw [cap.deg]; exact hX.fw v u e
    have fY : tabVal Y.t 3 (deg T v) (wnum (T.word v u)) ≤ sy v := by rw [cap.deg]; exact hY.fw v u e
    have fZ : tabVal Z.t 3 (deg T v) (wnum (T.word v u)) ≤ sz v := by rw [cap.deg]; exact hZ.fw v u e
    have E := en (T.word v u) (by rw [word_length cap]; exact (I.reg v).1) (by rw [word_length cap]; exact (I.reg v).2) (word_deg I cap v u)
    unfold Entry at E
    rw [word_length cap, WideW.word_count cap r e] at E
    dsimp only at E
    have := one v
    have := oneY v
    have := oneZ v
    rcases E with E | E | E | ⟨E0, E1, E2⟩
    · omega
    · omega
    · omega
    refine ⟨fun d j hj => vec_le (E0 d j hj) (Nat.mul_le_mul_left _ fX) fX fY fZ, fun j hj k => vec_le (E1 j hj k) ?_ fX fY fZ, fun j hj => vec_le (E2 j hj) ?_ fX fY fZ⟩
    · split_ifs
      · exact le_rfl
      · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ fX)
    · split_ifs
      · exact le_rfl
      · exact fX
  refine ⟨m, r4, r7, d0, t0, t1, t2, ⟨vec X.B X.B Y.B Z.B, hc, fun j _ => ?_, fun j hj => ?_⟩, fun j hj u e => ?_, fun j hj v u e0 e => ?_, fun j hj v u e => ?_⟩
  · unfold vec; split_ifs <;> assumption
  · unfold vec
    by_cases h0 : j = 0
    · simp only [h0, if_true]; exact sumW
    by_cases h1 : j = 1
    · simp only [h1, if_true, one_ne_zero, if_false]; exact sumX
    by_cases h2 : j = 2
    · subst h2; simpa using sumY
    · simp only [h0, h1, h2, if_false]; exact sumZ
  · have := (key v0 u e).1 d0 j hj
    rw [d0] at this
    have w := letters_word cap v0 u
    rw [d0] at w
    rw [w]
    refine vec_le this ?_ le_rfl le_rfl le_rfl
    unfold WideW.sW; rw [if_pos rfl]
  · have pos : 0 < WideW.kd T C.rd v := card_pos.mpr ⟨v0, mem_filter.mpr ⟨mem_nbr.mpr e0, d0⟩⟩
    rw [letters_word cap]
    refine vec_le ((key v u e).2.1 j hj pos) ?_ le_rfl le_rfl le_rfl
    unfold WideW.sW
    split_ifs
    all_goals first | exact Nat.zero_le _ | exact le_rfl | exact Nat.div_le_self _ _
  · rw [letters_word cap]
    refine vec_le ((key v u e).2.2 j hj) ?_ le_rfl le_rfl le_rfl
    by_cases c : deg T v = C.rd ∨ WideW.kd T C.rd v ≠ 0
    · rw [if_pos c]; exact Nat.zero_le _
    · rw [if_neg c]
      rw [not_or, not_not] at c
      have ne : v ≠ v0 := fun h => c.1 (h ▸ d0)
      have ed : ¬T.edge v v0 := fun e0 => (card_pos.mpr ⟨v0, mem_filter.mpr ⟨mem_nbr.mpr e0, d0⟩⟩ : 0 < WideW.kd T C.rd v).ne' c.2
      unfold WideW.sW; rw [if_neg ne, if_neg c.1, if_neg ed, if_pos c.2]

/-! ## The roots -/

theorem cover4_ok {s : ℕ → Fin nv → ℕ} {v0 u : Fin nv} {R : List (List ℕ)} (ok : cover4 C N R = true) (I : Ctx T z0 (free0 nv)) (cap : Wide.Cap T) (K : Slk T s v0 C)
    (e : T.edge v0 u) (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k) : ∃ r ∈ R, T.word v0 u ∈ imgs r := by
  set l := T.word v0 u with hl
  have len : l.length = C.rd := (word_length cap v0 u).trans K.d0
  have hd := word_deg I cap v0 u
  unfold cover4 at ok
  simp only [force_eq] at ok
  have r4 := K.r4
  obtain ⟨h, hh⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ C.rd by omega)
  obtain ⟨g, m⟩ := and_iff.mp ok
  have gr (r) (hr : r ∈ R) : r.length = h + 1 ∧ ∀ p ∈ r, 4 ≤ p ∧ p ≤ 7 := by
    obtain ⟨g1, g2⟩ := and_iff.mp (List.all_eq_true.mp g r hr)
    refine ⟨(Nat.eq_of_beq_eq_true g1).trans hh, fun p hp => ?_⟩
    have := and_iff.mp (List.all_eq_true.mp g2 p hp)
    exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2⟩
  have m : marks (h + 1) (4 ^ h) R 0 (fun M => allw (fun l' a b => or (Nat.beq (Nat.land (Nat.shiftRight M a) 1) 1)
    (or (not (Nat.beq (Nat.land (Nat.add (ent4 C.t0 (192 + 8 * C.rd) (Nat.mul 8 b)) C.c) H4) 0)) (excess N l'))) (h + 1) [] 0 0) = true := by
    rw [hh] at m; rw [hh]; exact m
  obtain ⟨M, H, hM⟩ := marks_sound (h := h) (P := fun i => ∃ r ∈ R, ∃ x ∈ imgs r, nm4 x = i) m
    (fun r hr => ⟨(gr r hr).1, (gr r hr).2, fun x hx => ⟨r, hr, x, hx, rfl⟩⟩) (by simp)
  have k := allw_sound l [] 0 0 (by rw [len, hh]; exact H) hd
  rw [List.append_nil, excess_reverse, Bool.or_eq_true, Bool.or_eq_true] at k
  rcases k with k | k | k
  · have b : M.testBit (nm4 l) = true := by
      have := Nat.eq_of_beq_eq_true k
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod]; exact this
    obtain ⟨r, hr, x, hx, e⟩ := hM _ b
    obtain ⟨x1, x2⟩ := mem_imgs hx
    have xl : ∀ p ∈ x, 4 ≤ p ∧ p ≤ 7 := fun p hp => (gr r hr).2 p (x2 p hp)
    obtain ⟨-, e⟩ := nm4_inj x l 0 0 (by rw [x1, len, hh]; exact (gr r hr).1) xl hd e
    exact ⟨r, hr, e ▸ hx⟩
  · exfalso
    obtain ⟨B, hc, hB, sum⟩ := K.bud
    have w := letters_word cap v0 u
    rw [K.d0] at w
    have z := lanes_ok (β := fun j => tabVal4 C.t0 3 C.rd (wnum l) j) (fun j hj => by
      have := K.le0 j hj u e
      rw [w] at this
      exact this.trans ((single_le_sum (f := s j) (fun _ _ => Nat.zero_le _) (mem_univ v0)).trans (sum j hj))) hB hc
    rw [← ent4_eq C.t0 r4 K.r7] at z
    have k : (!Nat.beq (Nat.land (Nat.add (ent4 C.t0 (192 + 8 * C.rd) (8 * wnum l)) C.c) H4) 0) = true := k
    rw [z] at k; exact absurd k (by decide)
  · have : excess N l = false := by
      rw [Bool.eq_false_iff]
      intro k
      exact absurd (not_excess I cap hN ⟨v0, u, e, rfl⟩) (by rw [← hl, k]; simp)
    rw [this] at k; exact absurd k (by simp)

/-- **The search of a class.** `X`, `Y`, `Z`: three systems of prices for the stars, each with its own budget. -/
def Search (nv : ℕ) (J K : List ℕ → ℕ → Bool) (X Y Z : Wide.Cls) (N : List ℕ) : Prop :=
  ∀ (T : Atlas nv) (s sy sz : Fin nv → ℕ), Input T s X N → Both T sy Y.sl → ∑ v, sy v ≤ Y.B → Both T sz Z.sl → ∑ v, sz v ≤ Z.B →
    Never J T → Never J (Wide.flip T) → NoCut K T → NoCut K (Wide.flip T) → False

/-- **The search of a class from a vertex of the degree `C.rd`** -/
theorem roots_ok {J K : List ℕ → ℕ → Bool} {R : List (List ℕ)} (r4 : 4 ≤ C.rd) (r7 : C.rd ≤ 7) (tab : tabChk4 C = true) (der : der4 C (cn N C.rd) X Y Z = true)
    (m : C.m = 8 * nv) (cl : Shuts nv C J K N R) (cm : cover4 C N R = true) (n0 : 0 < cn N C.rd) : Search nv J K X Y Z N := by
  intro T s sy sz I hY sumY hZ sumZ no no2 nc nc2
  have cap := I.cap
  have I0 : Ctx T z0 (free0 nv) := ⟨I.sphere, I.pure, I.clique, I.conn, I.ctx.reg, by simp [z0], rfl, I.n28⟩
  obtain ⟨v0, d0, sumW⟩ := WideW.pick (T := T) s (I.cnt C.rd r4 r7) n0
  have S := slk_of I0 cap m r4 r7 d0 tab der I.both I.sum hY sumY hZ sumZ (sumW.trans I.sum)
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (T.nbr v0).card by rw [← cap.deg]; omega)
  have e : T.edge v0 u := mem_nbr.mp hu
  obtain ⟨r, hr, h⟩ := cover4_ok cm I0 cap S e I.cnt
  rcases Has.imgs I0 h ⟨u, e, rfl⟩ with h | h
  · exact cl r hr T _ v0 I0 cap S I.cnt no nc h
  · have I1 : Ctx T sy ⟨8 * nv, Y.B, Y.t⟩ := ⟨I.sphere, I.pure, I.clique, I.conn, I.ctx.reg, sumY, rfl, I.n28⟩
    have I2 : Ctx T sz ⟨8 * nv, Z.B, Z.t⟩ := ⟨I.sphere, I.pure, I.clique, I.conn, I.ctx.reg, sumZ, rfl, I.n28⟩
    have S2 := slk_of (T := Wide.flip T) I0.flip I.flip.cap m r4 r7 d0 tab der (Bigg.Both.flip I.ctx I.both) I.sum (Bigg.Both.flip I1 hY) sumY (Bigg.Both.flip I2 hZ) sumZ
      (show ∑ v, WideW.sW T C.rd s (cn N C.rd) v0 v ≤ X.B from sumW.trans I.sum)
    exact cl r hr (Wide.flip T) _ v0 I0.flip I.flip.cap S2 I.flip.cnt no2 nc2 h

end Tammes.Bigg.W
