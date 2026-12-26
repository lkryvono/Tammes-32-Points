import Tammes.BigUnit
import Tammes.BigCutAng
import Tammes.BigCutPac
import Tammes.WideFound
import Tammes.MainHull

/-! # The cuts of the search are sound (worker E)

`cutK` is the test of a cut in the kernel (Tammes/BigCutK.lean): PACK with the lower bounds `U` of the stars, or ANGLE with one of two grids. `nocut`: for the triangulation of a hull the test
never applies to a part of it, that is `Tammes.Big.W.NoCut`, the hypothesis of the units and roots of the search. `nocuts`: the same for the triangulation and its mirror image. -/

noncomputable section
namespace Tammes.Big.C
open Hull27 Hull27.Atlas Finset
open Tammes.Star (Geo RowsOk Cost VOk ds bud_ok Hyp)
open StarK (Vl Pm bud)
open Tammes.Big.W (NoCut)

theorem pop_ok {L : List ℕ} {k : ℕ → List ℕ → Bool} (h : pop L k = true) : ∃ a t, k a t = true := by
  cases L with
  | nil => exact absurd h (by simp [pop])
  | cons a t => exact ⟨a, t, h⟩

/-- an accepted cut is an accepted PACK or an accepted ANGLE -/
theorem cutK_ok {U : Vl} {N B : ℕ} {G G' : Gr} {d : List ℕ} {S : ℕ} (h : cutK U N B G G' d S = true) :
    (∃ nf FL r RW m z, pack U B S nf FL r RW m z = true) ∨ ∃ Gg, (Gg = G ∨ Gg = G') ∧ ∃ nf FL R EN WL UL ET s LN CC H, angle Gg N S nf FL R EN WL UL ET s LN CC H = true := by
  unfold cutK at h
  obtain ⟨k, d, h⟩ := pop_ok h
  obtain ⟨nf, d, h⟩ := pop_ok h
  obtain ⟨FL, d, h⟩ := pop_ok h
  obtain ⟨r, d, h⟩ := pop_ok h
  obtain ⟨e, d, h⟩ := pop_ok h
  obtain ⟨a, d, h⟩ := pop_ok h
  obtain ⟨b, d, h⟩ := pop_ok h
  cases k with
  | zero => exact .inl ⟨_, _, _, _, _, _, h⟩
  | succ k =>
    obtain ⟨ET, d, h⟩ := pop_ok h
    obtain ⟨s, d, h⟩ := pop_ok h
    obtain ⟨LN, d, h⟩ := pop_ok h
    obtain ⟨CC, d, h⟩ := pop_ok h
    obtain ⟨H, d, h⟩ := pop_ok h
    cases k with
    | zero => exact .inr ⟨G, .inl rfl, _, _, _, _, _, _, _, _, _, _, _, h⟩
    | succ k => exact .inr ⟨G', .inr rfl, _, _, _, _, _, _, _, _, _, _, _, h⟩

variable {nv : ℕ} {T : Atlas nv} {c0 : ℝ} {U : Vl} {Q : Pm} {B : ℕ} {G G' : Gr} {m m' : ℕ} {l l' : List ℕ} {J J' : List Nd} {Y : Fin nv → Tammes.V} {R g : Fin nv → Fin nv → ℝ}

/-- **The test of a cut never applies to a part of the triangulation of a hull.** -/
theorem nocut (h0 : 0 ≤ c0) (h1 : c0 < 1) (F0 : RowsOk c0 nv Q U) (hB : ∀ n0 n1, bud Q nv n0 n1 B = true) (O : GrOk G c0 m l J) (O' : GrOk G' c0 m' l' J')
    (ht : T.Sphere) (clq : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y R g) (s : Sep c0 Y) : NoCut (cutK U nv B G G') T := by
  classical
  intro d w V φ Hs hK E Re
  rcases cutK_ok hK with ⟨nf, FL, r, RW, m, z, h⟩ | ⟨Gg, e, nf, FL, r, EN, WL, UL, ET, s', LN, CC, H, h⟩
  · have hy : Hyp T c0 Y R g Q.q Q.e (Star.mark T) :=
      ⟨ht.toRegular, M, s, h1, Int.natCast_nonneg _, Int.natCast_nonneg _, fun v => by unfold Star.mark; split_ifs <;> norm_num, fun v => by unfold Star.mark; split_ifs <;> norm_num⟩
    obtain ⟨c, v⟩ := F0 T Y R g hy reg
    let n := fun k => (univ.filter fun v => (T.nbr v).card = k).card
    have cn : Wide.Counts T [n 4, n 5, n 6, n 7] := fun k k4 k7 => by interval_cases k <;> rfl
    exact pack_ok E Re ht.toRegular reg c clq v (bud_ok hy deg reg cn (hB _ _)) h
  · rcases e with rfl | rfl
    · exact angle_ok O E Re ht reg deg M s h0 h1 h
    · exact angle_ok O' E Re ht reg deg M s h0 h1 h

/-- **… and not to a part of its mirror image.** -/
theorem nocuts (h0 : 0 ≤ c0) (h1 : c0 < 1) (F0 : RowsOk c0 nv Q U) (hB : ∀ n0 n1, bud Q nv n0 n1 B = true) (O : GrOk G c0 m l J) (O' : GrOk G' c0 m' l' J')
    (I : Geo c0 T) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) : NoCut (cutK U nv B G G') T ∧ NoCut (cutK U nv B G G') (Wide.flip T) := by
  obtain ⟨Y, R, g, s, H⟩ := I.met
  have r := H.sphere.toRegular
  have e := Wide.flip_eq r
  refine ⟨nocut h0 h1 F0 hB O O' H.sphere I.clique reg H.degsum H.toMetric s, ?_⟩
  refine nocut h0 h1 F0 hB O O' (Wide.flip_sphere H.sphere r.pure) (fun x u y a b c => ?_) (fun v => reg v) H.degsum (e ▸ H.toMetric.flip r) s
  rcases I.clique x u y a b c with t | t
  · exact .inr (Wide.tri_flip r t).rot.rot
  · exact .inl (Wide.tri_flip r t).rot.rot
end Tammes.Big.C
