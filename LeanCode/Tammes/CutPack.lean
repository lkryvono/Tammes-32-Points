import Tammes.CutAngle
import Tammes.StarSlack

/-! # The step PACK of the search (worker E; method of X4 and X1, cert/work/x1/turbo/cuts/CHECK.md)

A part of the triangulation is known. Patches (a star, two adjacent stars, a star with its second ring) get amounts such that no face is charged more than `3 m` times; then the sum of the
prices of the patches is at most `3 m` times the budget. `patch_le`: the cost of a patch counts only faces that touch it, each at most once. `pack_core`: the inequality.
`pack`: the test for a part with labels (`Part` of Tammes/CutAngle.lean), with the numbers of the vertices of each degree for the vertices whose degree is not known. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Cut
open Hull27 Hull27.Atlas
open _root_.Tammes.Star
open StarK (Vl f64 f40 cod)
variable {nv : ℕ} {T : Atlas nv} {p : Fin nv → Fin nv → ℝ}

/-- two adjacent stars: no face counts twice -/
theorem Ds_le (r : T.Regular) (c : Cost T p) {v x : Fin nv} (e : T.edge v x) : 3 * Ds T p v x ≤ ds T p := by
  have t := r.corner e
  have n1 : v ≠ T.turn v x := (r.ne t.yx).symm
  have nx : v ≠ x := r.ne e
  refine le_trans (le_of_eq ?_) (once r c (A := fun a b => a = v ∨ (a = x ∧ b ≠ v ∧ b ≠ T.turn v x)) ?_)
  · congr 1
    have h0 : ds T (fun a b => if a = v ∨ (a = x ∧ b ≠ v ∧ b ≠ T.turn v x) then p a b else 0)
        = ds T (fun a b => if a = v then p a b else 0) + ds T fun a b => if a = x then (if b ≠ v ∧ b ≠ T.turn v x then p a b else 0) else 0 := by
      rw [← ds_add]
      refine ds_congr fun a b _ => ?_
      by_cases h : a = v
      · subst h; simp [nx]
      · simp [h, ite_and]
    rw [h0, ds_at, ds_at (p := fun a b => if b ≠ v ∧ b ≠ T.turn v x then p a b else 0)]
    have sub : ({v, T.turn v x} : Finset (Fin nv)) ⊆ T.nbr x := by
      intro b hb
      simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact mem_nbr.mpr (r.rev e)
      · exact mem_nbr.mpr t.uy
    have k : st T p x = st T (fun a b => if b ≠ v ∧ b ≠ T.turn v x then p a b else 0) x + (p x v + p v x) := by
      rw [← c.rot _ _ e, ← sum_pair (f := fun b => p x b) n1]
      unfold st
      rw [← sum_sdiff sub]
      congr 1
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext b; simp only [mem_sdiff, mem_filter, mem_insert, mem_singleton, not_or]
    unfold Ds; rw [k]; ring
  · rintro a b k (rfl | ⟨rfl, h1, h2⟩) (h3 | ⟨h3, h4, h5⟩)
    · exact r.ne k h3.symm
    · subst h3; exact h5 rfl
    · exact h1 h3
    · exact r.ne k h3.symm

/-- a patch: one star, two adjacent stars, a star with its second ring -/
inductive Patch (nv : ℕ) where
  | one (v : Fin nv)
  | two (v x : Fin nv)
  | ring (v : Fin nv)

namespace Patch
/-- the vertices whose stars belong to the patch -/
def marks (T : Atlas nv) : Patch nv → Fin nv → Prop
  | one v, y => y = v
  | two v x, y => y = v ∨ y = x
  | ring v, y => y = v ∨ T.edge v y
/-- the cost of its faces -/
def val (T : Atlas nv) (p : Fin nv → Fin nv → ℝ) : Patch nv → ℝ
  | one v => st T p v
  | two v x => Ds T p v x
  | ring v => Rs T p v
def ok (T : Atlas nv) : Patch nv → Prop
  | two v x => T.edge v x
  | _ => True
/-- the face on the left of `x → u` touches the patch -/
def touch (T : Atlas nv) (P : Patch nv) (x u : Fin nv) : Prop := P.marks T x ∨ P.marks T u ∨ P.marks T (T.turn x u)
end Patch

/-- **The cost of a patch counts only faces that touch it, each at most once.** -/
theorem patch_le (r : T.Regular) (c : Cost T p) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (P : Patch nv) (k : P.ok T) :
    3 * P.val T p ≤ ds T fun x u => if P.touch T x u then p x u else 0 := by
  set p' := fun x u => if P.touch T x u then p x u else 0 with hp
  have c' : Cost T p' := by
    refine ⟨fun x u e => ?_, fun x u e => ?_⟩
    · have k : P.touch T u (T.turn x u) ↔ P.touch T x u := by unfold Patch.touch; rw [(r.corner e).b.next]; tauto
      simp only [hp, k, c.rot x u e]
    · simp only [hp]; split_ifs
      · exact c.pos x u e
      · exact le_rfl
  have s {v : Fin nv} (h : P.marks T v) : st T p' v = st T p v := sum_congr rfl fun x _ => if_pos (.inl h)
  have e : P.val T p' = P.val T p := by
    cases P with
    | one v => exact s rfl
    | two v x =>
      have a : p' v x = p v x := if_pos (.inl (.inl rfl))
      have b : p' x v = p x v := if_pos (.inl (.inr rfl))
      simp only [Patch.val, Ds, s (v := v) (.inl rfl), s (v := x) (.inr rfl), a, b]
    | ring v =>
      simp only [Patch.val, Rs, s (v := v) (.inl rfl)]
      refine congrArg (· - _) (sum_congr rfl fun x hx => ?_)
      have a : p' (T.turn v x) x = p (T.turn v x) x := if_pos (.inr (.inl (.inr (mem_nbr.mp hx))))
      rw [s (v := x) (.inr (mem_nbr.mp hx)), a]
  rw [← e]
  cases P with
  | one v => exact st_le r c' v
  | two v x => exact Ds_le r c' k
  | ring v => exact Rs_le r c' cl v

theorem ds_list {α : Type} (L : List α) (G : α → Fin nv → Fin nv → ℝ) : ds T (fun x u => (L.map fun a => G a x u).sum) = (L.map fun a => ds T (G a)).sum := by
  induction L with
  | nil => simp [ds]
  | cons a L ih => simp only [List.map_cons, List.sum_cons]; rw [ds_add, ih]

/-- **Patches with amounts**: if no face is charged more than `K` times, the prices are at most `K` times the budget. -/
theorem pack_core (r : T.Regular) (c : Cost T p) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) {L : List (ℕ × Patch nv)} (ok : ∀ a ∈ L, a.2.ok T)
    {K : ℝ} (load : ∀ x u, T.edge x u → (L.map fun a => if a.2.touch T x u then (a.1 : ℝ) else 0).sum ≤ K) : 3 * (L.map fun a => (a.1 : ℝ) * a.2.val T p).sum ≤ K * ds T p := by
  calc 3 * (L.map fun a => (a.1 : ℝ) * a.2.val T p).sum = (L.map fun a => (a.1 : ℝ) * (3 * a.2.val T p)).sum := by
        rw [← List.sum_map_mul_left]; exact congrArg _ (List.map_congr_left fun a _ => by ring)
    _ ≤ (L.map fun a => ds T fun x u => (if a.2.touch T x u then (a.1 : ℝ) else 0) * p x u).sum := by
        refine List.sum_le_sum fun a ha => ?_
        refine (mul_le_mul_of_nonneg_left (patch_le r c cl a.2 (ok a ha)) (Nat.cast_nonneg _)).trans (le_of_eq ?_)
        rw [← ds_mul]; exact ds_congr fun x u _ => by split_ifs <;> ring
    _ = ds T fun x u => (L.map fun a => (if a.2.touch T x u then (a.1 : ℝ) else 0) * p x u).sum := (ds_list L _).symm
    _ ≤ ds T fun x u => K * p x u := ds_le fun x u e => by rw [List.sum_map_mul_right]; exact mul_le_mul_of_nonneg_right (load x u e) (c.pos x u e)
    _ = _ := ds_mul _ _

/-! ### Rows with labels -/
/-- a row of the certificate: amount `a` and a star, two adjacent stars, or a star with its second ring (`L`: the labels of the neighbours in the order of `turn`) -/
inductive Row where
  | one (a x : ℕ)
  | two (a x y : ℕ)
  | ring (a x : ℕ) (L : List ℕ)
namespace Row
def amt : Row → ℕ
  | one a _ => a
  | two a _ _ => a
  | ring a _ _ => a
def marks : Row → List ℕ
  | one _ x => [x]
  | two _ x y => [x, y]
  | ring _ x L => x :: L
/-- the price: `V` the table of the lower bounds, `h` the known degrees, `z` for a star whose degree is not known -/
def pr (V : Vl) (h : ℕ → ℕ) (z : ℕ) : Row → ℕ
  | one _ x => if h x = 0 then z else f64 V.L (h x - 4)
  | two _ x y => f64 V.D (4 * (h x - 4) + (h y - 4))
  | ring _ x L => f40 (V.R (h x - 4)) (cod (L.map fun i => h i - 4))
/-- the conditions on the labels -/
def Good (T : Atlas nv) (n : ℕ) (φ : ℕ → Fin nv) (h : ℕ → ℕ) : Row → Prop
  | one _ x => 1 ≤ x ∧ x ≤ n
  | two _ x y => (1 ≤ x ∧ x ≤ n ∧ h x ≠ 0) ∧ (1 ≤ y ∧ y ≤ n ∧ h y ≠ 0) ∧ T.edge (φ x) (φ y)
  | ring _ x L => (1 ≤ x ∧ x ≤ n ∧ h x ≠ 0) ∧ (∀ y ∈ L, 1 ≤ y ∧ y ≤ n ∧ h y ≠ 0) ∧ L.length = h x ∧ (∀ i, i < h x → T.edge (φ x) (φ (L.getD i 0)))
      ∧ ∀ i, i + 1 < h x → T.turn (φ x) (φ (L.getD i 0)) = φ (L.getD (i + 1) 0)
def patch (φ : ℕ → Fin nv) : Row → Patch nv
  | one _ x => .one (φ x)
  | two _ x y => .two (φ x) (φ y)
  | ring _ x _ => .ring (φ x)
end Row

section
variable {n : ℕ} {φ : ℕ → Fin nv} {F : List (ℕ × ℕ × ℕ)} {h q : ℕ → ℕ} {V : Vl}
/-- the word of a closed star -/
theorem ring_word (P : Part T n φ F h q) {x : ℕ} {L : List ℕ} {a : ℕ} (g : (Row.ring a x L).Good T n φ h) :
    wd T (φ x) (φ (L.getD 0 0)) = L.map fun i => h i - 4 := by
  obtain ⟨⟨x1, x2, x3⟩, gL, len, -, tn⟩ := g
  have it : ∀ i, i < h x → lk T (φ x) (φ (L.getD 0 0)) i = φ (L.getD i 0) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; rw [← tn i hi, ← ih (by omega), lk_succ]
  refine List.ext_getElem (by rw [wd_len, P.deg x x1 x2 x3, List.length_map, len]) fun i hi hi' => ?_
  rw [wd_len, P.deg x x1 x2 x3] at hi
  have iL : i < L.length := by omega
  obtain ⟨y1, y2, y3⟩ := gL _ (List.getElem_mem iL)
  simp only [wd, List.getElem_map, List.getElem_range]
  rw [it i hi, List.getD_eq_getElem _ _ iL, cd, P.deg _ y1 y2 y3]

/-- every neighbour of the centre is in the list -/
theorem ring_all (P : Part T n φ F h q) (r : T.Regular) {x : ℕ} {L : List ℕ} {a : ℕ} (g : (Row.ring a x L).Good T n φ h) {u : Fin nv} (e : T.edge (φ x) u) : ∃ i ∈ L, φ i = u := by
  have w := ring_word P g
  obtain ⟨⟨x1, x2, x3⟩, gL, len, ed, tn⟩ := g
  have d := P.deg x x1 x2 x3
  have h4 := (P.reg (φ x)).1
  have it : ∀ i, i < h x → lk T (φ x) (φ (L.getD 0 0)) i = φ (L.getD i 0) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; rw [← tn i hi, ← ih (by omega), lk_succ]
  have im : u ∈ (range (T.nbr (φ x)).card).image (lk T (φ x) (φ (L.getD 0 0))) := by
    rw [show (range (T.nbr (φ x)).card).image (lk T (φ x) (φ (L.getD 0 0))) = T.nbr (φ x) from ringAt_image (T := Wide.flip T) (Wide.flip_regular r r.pure) (ed 0 (by omega))]
    exact mem_nbr.mpr e
  obtain ⟨i, hi, k⟩ := mem_image.mp im
  rw [mem_range, d] at hi
  exact ⟨L.getD i 0, by rw [List.getD_eq_getElem _ _ (by omega : i < L.length)]; exact List.getElem_mem _, (it i hi).symm.trans k⟩

/-- the charge of a face or a vertex, `D`: the rows that count -/
def chg (rows : List Row) (D : Row → Prop) : ℕ := (rows.map fun R => if D R then R.amt else 0).sum
theorem chg_mono {rows : List Row} {D E : Row → Prop} (k : ∀ R ∈ rows, D R → E R) : chg rows D ≤ chg rows E :=
  List.sum_le_sum fun R hR => by
    by_cases d : D R
    · rw [if_pos d, if_pos (k R hR d)]
    · rw [if_neg d]; exact Nat.zero_le _
theorem chg_or (rows : List Row) (D E : Row → Prop) : chg rows (fun R => D R ∨ E R) ≤ chg rows D + chg rows E := by
  unfold chg; rw [← List.sum_map_add]
  exact List.sum_le_sum fun R _ => by split_ifs <;> first | omega | tauto
theorem chg_zero {rows : List Row} {D : Row → Prop} (k : ∀ R ∈ rows, ¬ D R) : chg rows D = 0 := by
  have := chg_mono (E := fun _ => False) k
  simpa [chg] using this

/-- **The step PACK.** No triangulation with the known part `Part T n φ F h q` has a cost with the lower bounds `V` and the budget `B`.
`rows`: patches with amounts; no known face is charged more than `3 m` times (each row once), no vertex that is not closed more than `m` times; `z` stands for the price of the stars whose degree is not known. -/
theorem pack (P : Part T n φ F h q) (r : T.Regular) (c : Cost T p) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (H : VOk V T p) {B : ℕ}
    (hB : ds T p ≤ 3 * B) {rows : List Row} (good : ∀ R ∈ rows, R.Good T n φ h) {m z : ℕ}
    (mf : ∀ f ∈ F, chg rows (fun R => f.1 ∈ R.marks ∨ f.2.1 ∈ R.marks ∨ f.2.2 ∈ R.marks) ≤ 3 * m)
    (mv : ∀ i, 1 ≤ i → i ≤ n → ¬ (h i ≠ 0 ∧ fc F i = h i) → chg rows (fun R => i ∈ R.marks) ≤ m)
    (fin : 3 * m * B + m * (((Icc 1 n).filter (h · = 0)).card * z) < (rows.map fun R => R.amt * R.pr V h z).sum + m * ∑ j ∈ Icc 4 7, q j * min (f64 V.L (j - 4)) z) : False := by
  -- the marks
  have mk : ∀ R ∈ rows, ∀ v, (R.patch φ).marks T v → ∃ i ∈ R.marks, 1 ≤ i ∧ i ≤ n ∧ φ i = v := by
    intro R hR v k
    have g := good R hR
    cases R with
    | one a x => exact ⟨x, by simp [Row.marks], g.1, g.2, k.symm⟩
    | two a x y =>
      rcases k with k | k
      · exact ⟨x, by simp [Row.marks], g.1.1, g.1.2.1, k.symm⟩
      · exact ⟨y, by simp [Row.marks], g.2.1.1, g.2.1.2.1, k.symm⟩
    | ring a x L =>
      rcases k with k | k
      · exact ⟨x, by simp [Row.marks], g.1.1, g.1.2.1, k.symm⟩
      · obtain ⟨i, hi, e⟩ := ring_all P r g k
        have := g.2.1 i hi
        exact ⟨i, by simp [Row.marks, hi], this.1, this.2.1, e⟩
  let L : List (ℕ × Patch nv) := rows.map (fun R => (R.amt, R.patch φ)) ++ (Part.un n φ).toList.map fun v => (m, Patch.one v)
  -- the charge of a face
  have load : ∀ x u, T.edge x u → (L.map fun a => if a.2.touch T x u then (a.1 : ℝ) else 0).sum ≤ (3 * m : ℕ) := by
    intro x u e
    set y := T.turn x u with hy
    have t := r.corner e
    have s1 : (L.map fun a => if a.2.touch T x u then (a.1 : ℝ) else 0).sum
        = (chg rows fun R => (R.patch φ).touch T x u : ℕ) + ∑ v ∈ Part.un n φ, if x = v ∨ u = v ∨ y = v then (m : ℝ) else 0 := by
      simp only [L, List.map_append, List.sum_append, List.map_map]
      congr 1
      · unfold chg
        rw [Nat.cast_list_sum, List.map_map]
        exact congrArg _ (List.map_congr_left fun R _ => by simp only [Function.comp]; split_ifs <;> simp)
      · rw [← sum_map_toList]
        exact congrArg _ (List.map_congr_left fun v _ => if_congr Iff.rfl rfl rfl)
    rw [s1]
    by_cases i : (x, u) ∈ (F.map (Part.mp φ)).flatMap dl
    · -- a known face
      have i1 := known_rot P.tri' t i
      have i2 := known_rot P.tri' t.rot i1
      have ph : ∀ {a b : Fin nv}, (a, b) ∈ (F.map (Part.mp φ)).flatMap dl → ∃ j, 1 ≤ j ∧ j ≤ n ∧ φ j = a := by
        intro a b k
        rw [Part.dl_mp] at k
        obtain ⟨d, hd, e⟩ := List.mem_map.mp k
        have := P.ids hd
        exact ⟨d.1, this.1.1, this.1.2, congrArg Prod.fst e⟩
      have z0 : ∑ v ∈ Part.un n φ, (if x = v ∨ u = v ∨ y = v then (m : ℝ) else 0) = 0 := by
        refine sum_eq_zero fun v hv => if_neg ?_
        rintro (rfl | rfl | k)
        · obtain ⟨j, j1, j2, e⟩ := ph i; exact Part.mem_un.mp hv j j1 j2 e
        · obtain ⟨j, j1, j2, e⟩ := ph i1; exact Part.mem_un.mp hv j j1 j2 e
        · obtain ⟨j, j1, j2, e⟩ := ph i2; exact Part.mem_un.mp hv j j1 j2 (e.trans k)
      rw [z0, add_zero, Nat.cast_le]
      obtain ⟨f', hf', k⟩ := List.mem_flatMap.mp i
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
      refine le_trans (chg_mono fun R hR k' => ?_) (mf f hf)
      have a := P.lt f hf
      have b := P.lab f hf
      have tf := P.tri f hf
      -- the three vertices of the face
      have mem : ∀ v, (v = x ∨ v = u ∨ v = y) → v = φ f.1 ∨ v = φ f.2.1 ∨ v = φ f.2.2 := by
        simp only [dl, Part.mp, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at k
        rcases k with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
        · have k3 : y = φ f.2.2 := by rw [hy, k1, k2]; exact tf.a.next
          rw [k1, k2, k3]; tauto
        · have k3 : y = φ f.1 := by rw [hy, k1, k2]; exact tf.b.next
          rw [k1, k2, k3]; tauto
        · have k3 : y = φ f.2.1 := by rw [hy, k1, k2]; exact tf.c.next
          rw [k1, k2, k3]; tauto
      have go : ∀ v, (v = x ∨ v = u ∨ v = y) → (R.patch φ).marks T v → f.1 ∈ R.marks ∨ f.2.1 ∈ R.marks ∨ f.2.2 ∈ R.marks := by
        intro v hv k
        obtain ⟨i, hi, i1, i2, e⟩ := mk R hR v k
        rcases mem v hv with w | w | w <;> rw [w] at e
        · exact .inl (P.inj _ _ i1 i2 b.1 (by omega) e ▸ hi)
        · exact .inr (.inl (P.inj _ _ i1 i2 (by omega) b.2.1 e ▸ hi))
        · exact .inr (.inr (P.inj _ _ i1 i2 (by omega) b.2.2 e ▸ hi))
      rcases k' with k' | k' | k'
      · exact go x (.inl rfl) k'
      · exact go u (.inr (.inl rfl)) k'
      · exact go y (.inr (.inr rfl)) k'
    · -- an unknown face: every corner is charged at most `m` times
      have i1 : (u, y) ∉ (F.map (Part.mp φ)).flatMap dl := fun h => i (known_rot P.tri' t.rot.rot (known_rot P.tri' t.rot h))
      have i2 : (y, x) ∉ (F.map (Part.mp φ)).flatMap dl := fun h => i (known_rot P.tri' t.rot.rot h)
      have co : ∀ v w, T.edge v w → (v, w) ∉ (F.map (Part.mp φ)).flatMap dl → ((chg rows fun R => (R.patch φ).marks T v : ℕ) : ℝ) + (∑ v' ∈ Part.un n φ, if v = v' then (m : ℝ) else 0) ≤ m := by
        intro v w e no
        rw [sum_ite_eq]
        rcases Part.cases (n := n) (φ := φ) v with ⟨j, j1, j2, rfl⟩ | hv
        · rw [if_neg (Part.not_un j1 j2), add_zero, Nat.cast_le]
          refine le_trans (chg_mono fun R hR k => ?_) (mv j j1 j2 fun c => no (P.full r j1 j2 c.1 c.2 e))
          obtain ⟨i, hi, i1, i2, e⟩ := mk R hR _ k
          exact P.inj _ _ i1 i2 j1 j2 e ▸ hi
        · rw [if_pos hv, chg_zero fun R hR k => by obtain ⟨i, -, i1, i2, e⟩ := mk R hR _ k; exact Part.mem_un.mp hv i i1 i2 e]; simp
      have a := co x u t.xu i
      have b := co u y t.uy i1
      have d := co y x t.yx i2
      have ch : chg rows (fun R => (R.patch φ).touch T x u) ≤ chg rows (fun R => (R.patch φ).marks T x) + (chg rows (fun R => (R.patch φ).marks T u) + chg rows (fun R => (R.patch φ).marks T y)) :=
        (chg_or _ _ _).trans (Nat.add_le_add_left (chg_or _ _ _) _)
      have ch : ((chg rows fun R => (R.patch φ).touch T x u : ℕ) : ℝ) ≤ (chg rows fun R => (R.patch φ).marks T x : ℕ) + ((chg rows fun R => (R.patch φ).marks T u : ℕ) + (chg rows fun R => (R.patch φ).marks T y : ℕ)) := by
        exact_mod_cast ch
      have su : ∑ v ∈ Part.un n φ, (if x = v ∨ u = v ∨ y = v then (m : ℝ) else 0) ≤ (∑ v ∈ Part.un n φ, if x = v then (m : ℝ) else 0) + ((∑ v ∈ Part.un n φ, if u = v then (m : ℝ) else 0)
          + ∑ v ∈ Part.un n φ, if y = v then (m : ℝ) else 0) := by
        rw [← sum_add_distrib, ← sum_add_distrib]
        have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        exact sum_le_sum fun v _ => by split_ifs <;> first | linarith | tauto
      push_cast; linarith
  have key := pack_core r c cl (L := L) (fun a ha => by
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨R, hR, rfl⟩ := List.mem_map.mp ha
      have g := good R hR
      cases R with
      | two a x y => exact g.2.2
      | _ => trivial
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha; trivial) load
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have key : (L.map fun a => (a.1 : ℝ) * a.2.val T p).sum ≤ 3 * m * B := by
    have := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α := ℝ) (3 * m))
    push_cast at this key; linarith
  -- the prices
  let mi : ℕ → ℝ := fun j => ((min (f64 V.L (j - 4)) z : ℕ) : ℝ)
  have miz : ∀ j, mi j ≤ z := fun j => by simp only [mi]; exact_mod_cast min_le_right _ _
  have miL : ∀ v, mi (T.nbr v).card ≤ st T p v := fun v => le_trans (by simp only [mi]; exact_mod_cast min_le_left _ _) (H.L v)
  let fr := (Icc 1 n).filter (h · = 0)
  have row : ∀ R ∈ rows, (R.amt * R.pr V h z : ℕ) ≤ (R.amt : ℝ) * (R.patch φ).val T p + ∑ i ∈ fr, (z - mi (T.nbr (φ i)).card) * ((if i ∈ R.marks then R.amt else 0 : ℕ) : ℝ) := by
    intro R hR
    have g := good R hR
    have pos : 0 ≤ ∑ i ∈ fr, (z - mi (T.nbr (φ i)).card) * ((if i ∈ R.marks then R.amt else 0 : ℕ) : ℝ) :=
      sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (miz _)) (Nat.cast_nonneg _)
    have am : (0 : ℝ) ≤ R.amt := Nat.cast_nonneg _
    have done : ((R.pr V h z : ℕ) : ℝ) ≤ (R.patch φ).val T p →
        ((R.amt * R.pr V h z : ℕ) : ℝ) ≤ (R.amt : ℝ) * (R.patch φ).val T p + ∑ i ∈ fr, (z - mi (T.nbr (φ i)).card) * ((if i ∈ R.marks then R.amt else 0 : ℕ) : ℝ) := fun k => by
      have := mul_le_mul_of_nonneg_left k am
      rw [Nat.cast_mul]; linarith
    cases R with
    | one a x =>
      by_cases h0 : h x = 0
      · have xf : x ∈ fr := mem_filter.mpr ⟨mem_Icc.mpr g, h0⟩
        have o := single_le_sum (f := fun i => (z - mi (T.nbr (φ i)).card) * ((if i ∈ (Row.one a x).marks then (Row.one a x).amt else 0 : ℕ) : ℝ))
          (fun i _ => mul_nonneg (sub_nonneg.mpr (miz _)) (Nat.cast_nonneg _)) xf
        refine le_trans ?_ (add_le_add_right o _)
        have s := mul_le_mul_of_nonneg_left (miL (φ x)) am
        have e : x ∈ (Row.one a x).marks := by simp [Row.marks]
        simp only [Row.pr, if_pos h0, if_pos e, Row.patch, Patch.val, Row.amt] at s ⊢
        push_cast; linarith
      · refine done ?_
        have := H.L (φ x)
        rw [cd, P.deg x g.1 g.2 h0] at this
        simp only [Row.pr, if_neg h0]; exact this
    | two a x y =>
      refine done ?_
      have := H.D (φ x) (φ y) g.2.2
      rw [cd, cd, P.deg x g.1.1 g.1.2.1 g.1.2.2, P.deg y g.2.1.1 g.2.1.2.1 g.2.1.2.2] at this
      exact this
    | ring a x L =>
      refine done ?_
      have hx := P.deg x g.1.1 g.1.2.1 g.1.2.2
      have := H.R (φ x) (φ (L.getD 0 0)) (g.2.2.2.1 0 (by have := (P.reg (φ x)).1; omega))
      rw [ring_word P g, cd, hx] at this
      exact this
  have rs : (((rows.map fun R => R.amt * R.pr V h z).sum : ℕ) : ℝ) ≤ (rows.map fun R => (R.amt : ℝ) * (R.patch φ).val T p).sum + ∑ i ∈ fr, (z - mi (T.nbr (φ i)).card) * m := by
    have a : (((rows.map fun R => R.amt * R.pr V h z).sum : ℕ) : ℝ) ≤ (rows.map fun R => (R.amt : ℝ) * (R.patch φ).val T p).sum
        + ∑ i ∈ fr, (z - mi (T.nbr (φ i)).card) * ((chg rows fun R => i ∈ R.marks : ℕ) : ℝ) := by
      have e : ∀ K : List Row, ∑ i ∈ fr, (z - mi (T.nbr (φ i)).card) * ((chg K fun R => i ∈ R.marks : ℕ) : ℝ)
          = (K.map fun R => ∑ i ∈ fr, (z - mi (T.nbr (φ i)).card) * ((if i ∈ R.marks then R.amt else 0 : ℕ) : ℝ)).sum := by
        intro K
        induction K with
        | nil => simp [chg]
        | cons R K ih =>
          rw [List.map_cons, List.sum_cons, ← ih, ← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          unfold chg; rw [List.map_cons, List.sum_cons]; push_cast; ring
      rw [e, ← List.sum_map_add, Nat.cast_list_sum, List.map_map]
      exact List.sum_le_sum row
    refine a.trans (add_le_add_right (sum_le_sum fun i hi => ?_) _)
    obtain ⟨hi, h0⟩ := mem_filter.mp hi
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mv i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 fun c => c.1 h0)) (sub_nonneg.mpr (miz _))
  have us : (m : ℝ) * ∑ v ∈ Part.un n φ, mi (T.nbr v).card ≤ ((Part.un n φ).toList.map fun v => (m : ℝ) * st T p v).sum := by
    rw [sum_map_toList, mul_sum]
    exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (miL v) m0
  have qu := P.quota mi
  rw [← sum_filter] at qu
  have ls : (L.map fun a => (a.1 : ℝ) * a.2.val T p).sum = (rows.map fun R => (R.amt : ℝ) * (R.patch φ).val T p).sum + ((Part.un n φ).toList.map fun v => (m : ℝ) * st T p v).sum := by
    simp only [L, List.map_append, List.sum_append, List.map_map]; rfl
  rw [ls] at key
  have e1 : ∑ i ∈ fr, (z - mi (T.nbr (φ i)).card) * (m : ℝ) = m * (fr.card * z) - m * ∑ i ∈ fr, mi (T.nbr (φ i)).card := by
    rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
  rw [e1] at rs
  have fin : (3 * m * B + m * (fr.card * z) : ℝ) < ((rows.map fun R => R.amt * R.pr V h z).sum : ℕ) + m * ∑ j ∈ Icc 4 7, (q j : ℝ) * mi j := by
    have := (Nat.cast_lt (α := ℝ)).mpr fin
    push_cast at this ⊢; simpa only [mi, fr, Nat.cast_min] using this
  rw [qu, mul_add] at fin
  linarith

/-- the cost with the lower bounds `V` and its budget, for a hull -/
theorem full_cost {c0 : ℝ} (c1 : c0 < 1) {P : StarK.Pm} (F0 : RowsOk c0 nv P V) {n0 n1 n2 n3 B : ℕ} (b : StarK.bud P nv n0 n1 B = true) (G : Geo c0 T)
    (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (k : Wide.Counts T [n0, n1, n2, n3]) : ∃ p, Cost T p ∧ VOk V T p ∧ ds T p ≤ 3 * B := by
  obtain ⟨Y, R, g, H, I⟩ := G.data c1
  obtain ⟨a, v⟩ := F0 T Y R g (H P) reg
  exact ⟨_, a, v, bud_ok (H P) I.degsum reg k b⟩

/-- **The step PACK for a hull**: `bud`: the budget of the class. -/
theorem pack_geo {c0 : ℝ} (c1 : c0 < 1) {Q : StarK.Pm} (F0 : RowsOk c0 nv Q V) {n0 n1 n2 n3 B : ℕ} (b : StarK.bud Q nv n0 n1 B = true) (G : Geo c0 T) (k : Wide.Counts T [n0, n1, n2, n3])
    (P : Part T n φ F h q) {rows : List Row} (good : ∀ R ∈ rows, R.Good T n φ h) {m z : ℕ}
    (mf : ∀ f ∈ F, chg rows (fun R => f.1 ∈ R.marks ∨ f.2.1 ∈ R.marks ∨ f.2.2 ∈ R.marks) ≤ 3 * m)
    (mv : ∀ i, 1 ≤ i → i ≤ n → ¬ (h i ≠ 0 ∧ fc F i = h i) → chg rows (fun R => i ∈ R.marks) ≤ m)
    (fin : 3 * m * B + m * (((Icc 1 n).filter (h · = 0)).card * z) < (rows.map fun R => R.amt * R.pr V h z).sum + m * ∑ j ∈ Icc 4 7, q j * min (f64 V.L (j - 4)) z) : False := by
  obtain ⟨p, c, v, hB⟩ := full_cost c1 F0 b G P.reg k
  obtain ⟨_, _, _, _, H⟩ := G.met
  exact pack P H.sphere.toRegular c G.clique v hB good mf mv fin
end
end Tammes.Cut
