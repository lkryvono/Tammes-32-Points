import Tammes.WideWRoot
import Tammes.WideFoundW

/-! # A root of degree 8

At most one vertex `h` of the triangulation has degree 8, all others have degrees 4 to 7. The search starts with the star of `h`; its degree is stored as 7 (`Wide.deg`) and `h` counts as a
vertex of degree 7 in the list `N`. There is no slack condition: all tables of `cls8` are zero, and the streams have no bank step. The words of the root are given (the gate of worker B,
`Tammes/GenGate.lean`). -/

noncomputable section
namespace Tammes.WideW
open Finset Hull27 Hull27.Atlas
open Tammes.Wide
variable {nv : ℕ} {T : Atlas nv} {J : List ℕ → ℕ → Bool} {N : List ℕ} {h : Fin nv}

/-- zero tables -/
def cls8 (nv : ℕ) : Cls := ⟨8 * nv, 7, pk fun _ => 2147483647, .row 0, .row 0, .row 0⟩

theorem pk_full : pk (fun _ => 2147483647) = 9223372034707292159 := by
  simp only [pk, Packed.packSum, sum_range_succ, range_zero, sum_empty]; norm_num

theorem slk8 (h8 : (T.nbr h).card = 8) : Slk T (fun _ _ => 0) h (cls8 nv) := by
  have z : ∀ st k i j, tabVal2 (.row 0) st k i j = 0 := fun st k i j => by unfold tabVal2; simp [Tr.get]
  have tb : ∀ k, TabOk (.row 0) k := fun k j _ st _ ps ds _ _ => by rw [z]; exact Nat.zero_le _
  exact ⟨rfl, (by decide : 4 ≤ 7), le_refl 7, by show min _ 7 = 7; omega, tb _, fun k _ _ => tb k, fun k _ _ => tb k, ⟨fun _ => 0, rfl, fun _ _ => Nat.zero_le _, fun _ _ => by simp⟩,
    fun j _ u _ => (z _ _ _ _).le, fun j _ v u _ _ => (z _ _ _ _).le, fun j _ v u _ => (z _ _ _ _).le⟩

/-- No triangulation to which the test never applies has a vertex of degree 8 with the word `r`. -/
def Closed8 (nv : ℕ) (J : List ℕ → ℕ → Bool) (N : List ℕ) (r : List ℕ) : Prop := ∀ (T : Atlas nv) (h : Fin nv), Ctx T z0 (free0 nv) → Lone T h → (T.nbr h).card = 8 →
  (∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k) → Never J T → ¬Has T h r

theorem closed8_shut {r : List ℕ} {w : ℕ} (hw : encB w (stV r (cn N)) = true) (h28 : ∀ k, cn N k ≤ 28)
    (c : Closes nv (cls8 nv) J w 0 [hole (List.range' 2 r.length)]) : Closed8 nv J N r := by
  intro T h X lone h8 hN no ⟨u, e, hd⟩
  exact c T _ h X (slk8 h8) no (star_st X lone hN e hd hw h28)

def Shuts8 (nv : ℕ) (J : List ℕ → ℕ → Bool) (N : List ℕ) (R : List (List ℕ)) : Prop := ∀ r ∈ R, Closed8 nv J N r
theorem Shuts8.nil : Shuts8 nv J N [] := fun _ h => absurd h (by simp)
theorem Shuts8.cons {r : List ℕ} {R : List (List ℕ)} (h : Closed8 nv J N r) (H : Shuts8 nv J N R) : Shuts8 nv J N (r :: R) := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact H x hx
theorem Shuts8.append {R S : List (List ℕ)} (h : Shuts8 nv J N R) (k : Shuts8 nv J N S) : Shuts8 nv J N (R ++ S) := fun x hx =>
  (List.mem_append.mp hx).elim (h x) (k x)

/-- **The search from a vertex of degree 8.** `R`: words, one of which occurs at `h` up to rotation and reflection. -/
theorem root8 {R : List (List ℕ)} (X : Ctx T z0 (free0 nv)) (lone : Lone T h) (h8 : (T.nbr h).card = 8) (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k)
    (cl : Shuts8 nv J N R) (no : Never J T) (no2 : Never J (Wide.flip T)) (g : ∃ u, T.edge h u ∧ ∃ r ∈ R, T.word h u ∈ imgs r) : False := by
  obtain ⟨u, e, r, hr, hu⟩ := g
  rcases Has.imgs X hu ⟨u, e, rfl⟩ with k | k
  · exact cl r hr T h X lone h8 hN no k
  · exact cl r hr (Wide.flip T) h X.flip lone h8 hN no2 k

end Tammes.WideW

namespace Tammes.Wide
open Finset Hull27 Hull27.Atlas
variable {nv : ℕ} [NeZero nv] {T : Atlas nv} {h : Fin nv} {HH nH n0 n1 n2 n3 : ℕ} {J : List ℕ → ℕ → Bool}

theorem capped (h8 : (T.nbr h).card = 8) (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Counts T [n0, n1, n2, n3]) :
    ∀ k, 4 ≤ k → k ≤ 7 → num T k = cn [n0, n1, n2, n3 + 1] k := by
  classical
  have c : ∀ k, 4 ≤ k → k ≤ 7 → (univ.filter fun v => (T.nbr v).card = k).card = [n0, n1, n2, n3].getD (k - 4) 0 := n
  have dg : ∀ v, v ≠ h → deg T v = (T.nbr v).card := fun v hv => min_eq_left (reg v hv).2
  have dh : deg T h = 7 := by show min _ 7 = 7; omega
  intro k h4 h7
  unfold num
  by_cases k7 : k = 7
  · subst k7
    have : (univ.filter fun v => deg T v = 7) = insert h (univ.filter fun v => (T.nbr v).card = 7) := by
      ext v; simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases hv : v = h
      · subst hv; simp [dh]
      · rw [dg v hv]; simp [hv]
    rw [this, card_insert_of_notMem (by simp [h8]), c 7 (by omega) le_rfl]; rfl
  · have : (univ.filter fun v => deg T v = k) = univ.filter fun v => (T.nbr v).card = k := by
      ext v; simp only [mem_filter, mem_univ, true_and]
      by_cases hv : v = h
      · subst hv; rw [dh, h8]; omega
      · rw [dg v hv]
    rw [this, c k h4 h7]
    obtain rfl | rfl | rfl : k = 4 ∨ k = 5 ∨ k = 6 := by omega
    all_goals rfl

/-- **Triangulations with one vertex of degree 8**: the map is in the list if the test does not apply. `t8`: the test besides the list (`Tammes/WideColK.lean` for the shape). -/
theorem found8 {R : List (List ℕ)} (good : goodHulls nv HH nH 0 = true) (n28 : nv ≤ 28) (n4 : 4 ≤ nv) (cl8 : WideW.Shuts8 nv J [n0, n1, n2, n3 + 1] R)
    (sph : T.Sphere) (conn : Linked (relation T) (support (relation T))) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x)
    (dt : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (h8 : (T.nbr h).card = 8) (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Counts T [n0, n1, n2, n3])
    (no : Never (hullJ nv HH nH) T → Never J T) (no2 : Never (hullJ nv HH nH) (flip T) → Never J (flip T))
    (g : ∃ u, T.edge h u ∧ ∃ r ∈ R, T.word h u ∈ imgs r) : ∃ l ∈ mapsFrom nv HH 0 nH, ∃ σ, Shows T σ l ∨ Shows T.flip σ l := by
  have r := sph.toRegular
  have X : Ctx T WideW.z0 (WideW.free0 nv) := ⟨sph, r.pure, cl, conn, fun v => by
    by_cases hv : v = h
    · subst hv; show 4 ≤ min _ 7 ∧ min _ 7 ≤ 7; omega
    · have := reg v hv; show 4 ≤ min _ 7 ∧ min _ 7 ≤ 7; omega, by simp [WideW.z0], rfl, n28⟩
  have lone : Lone T h := fun z hz => by
    by_cases hv : z = h
    · exact ⟨hv, hv ▸ h8⟩
    · have := reg z hv; omega
  have rf : (flip T).Regular := flip_regular r r.pure
  obtain ⟨k, hk, f⟩ := list_ok good X fun a b => WideW.root8 X lone h8 (capped h8 reg n) cl8 (no a) (no2 b) g
  refine ⟨mapOf nv (hullAt (24 * fc nv) HH k), mem_mapsFrom.mpr ⟨k, hk, by rw [Nat.zero_add]⟩, ?_⟩
  have lb := goodHulls_labs good k hk
  have d := goodHulls_ok good k (Nat.zero_le _) (by omega)
  rcases f with f | f
  · obtain ⟨σ, f⟩ := shows_of r dt n4 lb d f
    exact ⟨σ, Or.inl f⟩
  · obtain ⟨σ, f⟩ := shows_of rf dt n4 lb d f
    exact ⟨σ, Or.inr (by rwa [← flip_eq r])⟩

end Tammes.Wide

namespace Tammes.Wide
open Finset Hull27 Hull27.Atlas
variable {nv : ℕ} [NeZero nv] {T : Atlas nv} {HH nH : ℕ} {N : List ℕ} {C : Cls}

/-- **A search without prices**: all entries of the table are zero. -/
theorem found_free (good : goodHulls nv HH nH 0 = true) (h : Search nv (hullJ nv HH nH) C N) (z : C.t = .row 0) (m : C.m = 8 * nv) (n28 : nv ≤ 28) (n4 : 4 ≤ nv)
    (sph : T.Sphere) (conn : Linked (relation T) (support (relation T))) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x)
    (dt : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Counts T N) :
    ∃ l ∈ mapsFrom nv HH 0 nH, ∃ σ, Shows T σ l ∨ Shows T.flip σ l := by
  have r := sph.toRegular
  have s0 : ∀ k w, C.sl k w = 0 := fun k w => by unfold Cls.sl tabVal; rw [z]; simp [Tr.get]
  have I : Input T (fun _ => 0) C N := ⟨sph, r.pure, conn, reg, n, by simp, cl, m, n28, fun v u _ => (s0 _ _).le, fun v u _ => (s0 _ _).le⟩
  have rf : (flip T).Regular := flip_regular r r.pure
  obtain ⟨k, hk, f⟩ := list_ok good I.ctx fun a b => h T _ I a b
  refine ⟨mapOf nv (hullAt (24 * fc nv) HH k), mem_mapsFrom.mpr ⟨k, hk, by rw [Nat.zero_add]⟩, ?_⟩
  have lb := goodHulls_labs good k hk
  have d := goodHulls_ok good k (Nat.zero_le _) (by omega)
  rcases f with f | f
  · obtain ⟨σ, f⟩ := shows_of r dt n4 lb d f
    exact ⟨σ, Or.inl f⟩
  · obtain ⟨σ, f⟩ := shows_of rf dt n4 lb d f
    exact ⟨σ, Or.inr (by rwa [← flip_eq r])⟩

end Tammes.Wide
