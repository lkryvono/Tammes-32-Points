import Mathlib
import Tammes.LeastDistance
import N32.Proof

/-!
# The Tammes problem for 32 points

The Tammes problem asks how `N` points have to be placed on the unit sphere of `ℝ³` so that the
least distance between two of the points is as large as possible. The distance is measured on the
sphere: it is the angle between the position vectors of the two points. This file states its
solution for `N = 32`: there is a best configuration, it is unique up to orthogonal
transformations and relabelling of the points, and its least distance is the angle
`37.4752139748…°` (`tammes_32_points`).

The definitions and the statement are the same as in `Showcase32.lean`. The proof uses the theorem
`N32.tammes32` of the library, which says the same in terms of inner products;
`Tammes.LeastDistance` translates it into angular distances.
-/

noncomputable section

namespace Tammes32

/-! ## Configurations and their least distance -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Thirty-two points on the unit sphere. The points have the labels `0, …, 31`, and `Y i` is the
point with the label `i`. -/
def IsConfiguration (Y : Fin 32 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The distance of two points of the unit sphere, measured on the sphere: the angle between the
vectors `x` and `y`, in radians. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

/-- The least distance of a configuration: the smallest of the distances of two points with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastDistance (Y : Fin 32 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

/-- The points `Y i` and `Y j` touch each other: their distance is the least distance of the
configuration. -/
def IsContact (Y : Fin 32 → Point) (i j : Fin 32) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels. Here
`Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of the
orthogonal transformations, and `Equiv.Perm (Fin 32)` is the type of the permutations of the
labels `0, …, 31`. -/
def Congruent (Y Z : Fin 32 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 32)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration with the greatest possible least distance, and the configurations with
the same least distance are exactly its congruent copies. -/
def IsUniqueMaximizer (Z : Fin 32 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧ (leastDistance Y = leastDistance Z ↔ Congruent Y Z)

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The maximizer in decimals -/

/-- Thirty-two points with explicit decimal coordinates, which approximate the maximizer. The
coordinates are exact rational numbers, not floating-point numbers. Here `!₂[x, y, z]` is the
Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …, x₃₁]` is the family with the entries
`x₀, …, x₃₁`. -/
def X₀ : Fin 32 → Point :=
  ![!₂[-0.670120750733,  0.465591754424,  0.578067900553],
    !₂[-0.577184082507,  0.585456269869, -0.569297366032],
    !₂[ 0.008027721285,  0.378202156986, -0.925688221888],
    !₂[ 0.933473249276,  0.102451702118, -0.343702402696],
    !₂[ 0.273953342252,  0.959350172560,  0.067799798510],
    !₂[-0.431907282339,  0.901448356893, -0.029102565494],
    !₂[ 0.476357264305, -0.878793662300, -0.028380553992],
    !₂[ 0.093408802735, -0.834926001755, -0.542377513513],
    !₂[-0.154689143821,  0.322415423741,  0.933873419323],
    !₂[ 0.802529076937,  0.594690201023,  0.047860688241],
    !₂[-0.492790004620, -0.590446756307, -0.639164015972],
    !₂[-0.495956383031, -0.700673154939,  0.512917533409],
    !₂[ 0.657951528351, -0.528289979536, -0.536665150595],
    !₂[-0.001546679367,  0.863347541623, -0.504607402003],
    !₂[ 0.128996326726, -0.849664010116,  0.511303254053],
    !₂[ 0.439626650118,  0.081577842427,  0.894468257755],
    !₂[-0.516514254219,  0.013799439923, -0.856167390553],
    !₂[ 0.893259236908,  0.093673999664,  0.439673876259],
    !₂[ 0.632732970083, -0.465638982089,  0.618732031601],
    !₂[-0.587735775818, -0.132356379005,  0.798153147435],
    !₂[-0.891433087240,  0.452465667000, -0.024937344694],
    !₂[ 0.580427274650,  0.595888981020, -0.554995946960],
    !₂[-0.773114340118, -0.631178497045, -0.062513374351],
    !₂[-0.955616042395, -0.113763467395,  0.271764333574],
    !₂[ 0.910776506935, -0.410742489716,  0.042151649522],
    !₂[-0.142166959250,  0.829691120492,  0.539815894795],
    !₂[-0.008027721285, -0.378202156986,  0.925688221888],
    !₂[ 0.537173732559,  0.023295565147, -0.843149866686],
    !₂[ 0.471979255263,  0.649604112600,  0.596028589494],
    !₂[-0.924625347775, -0.088107175929, -0.370547016991],
    !₂[ 0.014669364627, -0.337448537602, -0.941229671341],
    !₂[-0.231914448494, -0.972719056791, -0.005772792652]]

/-- The 66 pairs of labels of points that touch each other in the maximizer, each with the smaller
label first. -/
def contacts : List (Fin 32 × Fin 32) :=
  [(0, 8), (0, 19), (0, 20), (0, 25), (1, 5), (1, 13), (1, 16), (1, 20), (2, 13), (2, 16),
   (2, 27), (3, 9), (3, 21), (3, 24), (3, 27), (4, 9), (4, 13), (4, 25), (5, 13), (5, 20),
   (5, 25), (6, 7), (6, 14), (6, 24), (7, 10), (7, 12), (7, 30), (7, 31), (8, 15), (8, 19),
   (8, 25), (9, 17), (9, 21), (9, 28), (10, 16), (10, 22), (10, 30), (11, 14), (11, 19), (11, 22),
   (11, 31), (12, 24), (12, 27), (13, 21), (14, 18), (14, 26), (14, 31), (15, 17), (15, 18),
   (15, 26), (15, 28), (16, 29), (16, 30), (17, 18), (17, 24), (18, 24), (19, 23), (19, 26),
   (20, 23), (20, 29), (21, 27), (22, 23), (22, 29), (22, 31), (25, 28), (27, 30)]

/-! ## Preparations for the proof -/

open Tammes.LeastDistance (degrees_between dist_eq_iff greatest least_congruent least_eq
  mem_list_of_card tableInner)

set_option maxHeartbeats 1000000 in
/-- The table of the library contains the same numbers, as integers with the unit `10⁻¹²`. -/
theorem X₀_eq (i : Fin 32) (k : Fin 3) : X₀ i k = (N32.table i k : ℝ) / 10 ^ 12 := by
  fin_cases i <;> fin_cases k <;> norm_num [X₀, N32.table]

/-- All pairs that are not in the list `contacts` have an inner product in the table that is
clearly smaller than the cosine of the least distance (integers with the unit `10⁻²⁴`). -/
theorem far : ∀ i j : Fin 32, i < j → (i, j) ∉ contacts →
    tableInner N32.table i j + 10 ^ 14 < 793616614871172 * 10 ^ 9 := by
  decide +kernel

/-! ## The main theorem -/

/-- **The Tammes problem for 32 points.** There is a configuration `X` with the following
properties.

* `X` is a configuration of 32 points on the unit sphere. No such configuration has a greater
  least distance, and a configuration `Y` has the same least distance exactly when it arises from
  `X` by an orthogonal transformation and a relabelling of the points.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹¹`. Here
  `i` runs through the labels `0, …, 31` of the points and `k` through the coordinates `0, 1, 2`.
* The least distance is `37.4752139748…` degrees, and its cosine is equal to `0.793616614871262`
  up to `9 · 10⁻¹⁴`.
* Two points of `X` have the least distance exactly when their pair of labels is in the list
  `contacts` of 66 pairs. -/
theorem tammes_32_points :
    ∃ X : Fin 32 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      37.4752139748 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 37.4752139749 ∧
      |Real.cos (leastDistance X) - 0.793616614871262| ≤ 9 / 10 ^ 14 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  obtain ⟨c, X, lo, hi, sep, coord, card, unique⟩ := N32.tammes32
  -- the pairs with inner product `c` are those of the list
  have mem : ∀ i j, i < j → (inner ℝ (X i) (X j) = c ↔ (i, j) ∈ contacts) := fun i j h =>
    mem_list_of_card sep.1 coord (a := 793616614871172) (by push_cast; exact lo) card far h
  -- the least distance of `X` is `arccos c`
  have least : leastDistance X = Real.arccos c :=
    least_eq sep (a := 0) (b := 8) (by decide) ((mem 0 8 (by decide)).mpr (by decide))
  have h0 : -1 ≤ c := by linarith
  have h1 : c ≤ 1 := by linarith
  have cosine : Real.cos (leastDistance X) = c := by rw [least, Real.cos_arccos h0 h1]
  have degrees := degrees_between (d₁ := 37.4752139748) (d₂ := 37.4752139749)
    (r₁ := 0.6540658717502020) (r₂ := 0.6540658717512226) lo hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num [Tammes.LeastDistance.cosSum]) (by norm_num [Tammes.LeastDistance.cosSum])
  refine ⟨X, ⟨sep.1, fun Y hY => ?_⟩, fun i k => ?_, ?_, ?_, ?_, fun i j h => ?_⟩
  · exact greatest h0 h1 least unique
      (fun Y _ h => least_congruent h) (a := 0) (b := 8) (by decide) hY
  · rw [X₀_eq]; exact coord i k
  · rw [least]; exact degrees.1
  · rw [least]; exact degrees.2
  · rw [cosine]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [IsContact, least, ← mem i j h]
    exact dist_eq_iff h0 h1 (sep.1 i) (sep.1 j)

end Tammes32

end

#print axioms Tammes32.tammes_32_points
