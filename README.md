# The Tammes problem for 32 points

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution of the Tammes problem for $N=32$
points on the sphere $S^2$. The Tammes problem asks how $N$ points have to be placed on the sphere
so that the least distance between two of the points is as large as possible. The main theorem
says that 32 points have a best configuration, that this configuration is unique up to orthogonal
transformations and relabelling of the points, and where it lies: its coordinates are given up to
$10^{-11}$, its least distance is the angle $37.4752139748\ldots^\circ$, and the 66 pairs of
points at this distance are listed.

The problem has a second form. Around each point draw the spherical cap whose angular radius is
half the least distance. These 32 caps have the same size, and no two of them overlap. So the
theorem also determines the largest size of 32 equal caps that do not overlap: their angular
diameter is then $37.4752139748\ldots^\circ$. Two of the caps touch each other exactly when their
centres are one of the 66 pairs. In the best configuration twelve caps touch five others, twelve
touch four, and eight touch three. The arcs that join the centres of touching caps divide the
sphere into 12 triangles and 24 quadrilaterals. The best configuration is similar to a more
symmetric one: if 12 points are placed at the vertices of a regular icosahedron and 20 points in
the directions of the centres of its faces, the least distance is $37.377^\circ$, which is only
$0.1^\circ$ smaller. The best configuration arises from it by a motion of each point by at most
$4.1^\circ$. It has six symmetries, all of them rotations, and is not the same as its mirror image
up to a rotation. These last statements are not part of the theorem; they follow from the table
and the list of the pairs below.

![The best configuration of 32 points on the unit sphere, rotating: 32 equal caps around the points, and 66 arcs that join the centres of caps that touch.](Visualization/tammes-32-points.svg)

## Preliminaries

A *configuration* is a family $Y=(y_0,\ldots,y_{31})$ of 32 points of the unit sphere
$S^2=\lbrace x\in\mathbb{R}^3:\lVert x\rVert=1\rbrace$. The distance of two points $x,y\in S^2$ is
measured on the sphere: it is the angle

```math
\angle(x,y)=\arccos\,\langle x,y\rangle\in[0,\pi].
```

The *least distance* of the configuration $Y$ is

```math
d(Y)=\min_{0\le i\lt j\le 31}\angle(y_i,y_j),
```

and two points $y_i,y_j$ with $i\ne j$ *touch* each other if $\angle(y_i,y_j)=d(Y)$. A
configuration $Y$ is *congruent* to a configuration $Z$ if it arises from $Z$ by an orthogonal
transformation and a relabelling of the points, that is, if there are an orthogonal transformation
$U$ of $\mathbb{R}^3$ and a permutation $\sigma$ of the labels $0,\ldots,31$ with
$y_i=U z_{\sigma(i)}$ for all $i$.

Let $X^0=(x^0_0,\ldots,x^0_{31})$ be the following 32 points of $\mathbb{R}^3$: the rows of the
table contain the three coordinates $x^0_{i,0},x^0_{i,1},x^0_{i,2}$ of the points $x^0_i$ for
$i=0,\ldots,31$.

```math
X^0=\left(\begin{array}{rrr}
-0.670120750733 & 0.465591754424 & 0.578067900553\\
-0.577184082507 & 0.585456269869 & -0.569297366032\\
0.008027721285 & 0.378202156986 & -0.925688221888\\
0.933473249276 & 0.102451702118 & -0.343702402696\\
0.273953342252 & 0.959350172560 & 0.067799798510\\
-0.431907282339 & 0.901448356893 & -0.029102565494\\
0.476357264305 & -0.878793662300 & -0.028380553992\\
0.093408802735 & -0.834926001755 & -0.542377513513\\
-0.154689143821 & 0.322415423741 & 0.933873419323\\
0.802529076937 & 0.594690201023 & 0.047860688241\\
-0.492790004620 & -0.590446756307 & -0.639164015972\\
-0.495956383031 & -0.700673154939 & 0.512917533409\\
0.657951528351 & -0.528289979536 & -0.536665150595\\
-0.001546679367 & 0.863347541623 & -0.504607402003\\
0.128996326726 & -0.849664010116 & 0.511303254053\\
0.439626650118 & 0.081577842427 & 0.894468257755\\
-0.516514254219 & 0.013799439923 & -0.856167390553\\
0.893259236908 & 0.093673999664 & 0.439673876259\\
0.632732970083 & -0.465638982089 & 0.618732031601\\
-0.587735775818 & -0.132356379005 & 0.798153147435\\
-0.891433087240 & 0.452465667000 & -0.024937344694\\
0.580427274650 & 0.595888981020 & -0.554995946960\\
-0.773114340118 & -0.631178497045 & -0.062513374351\\
-0.955616042395 & -0.113763467395 & 0.271764333574\\
0.910776506935 & -0.410742489716 & 0.042151649522\\
-0.142166959250 & 0.829691120492 & 0.539815894795\\
-0.008027721285 & -0.378202156986 & 0.925688221888\\
0.537173732559 & 0.023295565147 & -0.843149866686\\
0.471979255263 & 0.649604112600 & 0.596028589494\\
-0.924625347775 & -0.088107175929 & -0.370547016991\\
0.014669364627 & -0.337448537602 & -0.941229671341\\
-0.231914448494 & -0.972719056791 & -0.005772792652
\end{array}\right)
```

Let $K$ be the set of the following 66 pairs $(i,j)$ of labels:

```math
\begin{gathered}
(0,8),\ (0,19),\ (0,20),\ (0,25),\ (1,5),\ (1,13),\ (1,16),\ (1,20),\ (2,13),\\
(2,16),\ (2,27),\ (3,9),\ (3,21),\ (3,24),\ (3,27),\ (4,9),\ (4,13),\ (4,25),\\
(5,13),\ (5,20),\ (5,25),\ (6,7),\ (6,14),\ (6,24),\ (7,10),\ (7,12),\ (7,30),\\
(7,31),\ (8,15),\ (8,19),\ (8,25),\ (9,17),\ (9,21),\ (9,28),\ (10,16),\ (10,22),\\
(10,30),\ (11,14),\ (11,19),\ (11,22),\ (11,31),\ (12,24),\ (12,27),\ (13,21),\ (14,18),\\
(14,26),\ (14,31),\ (15,17),\ (15,18),\ (15,26),\ (15,28),\ (16,29),\ (16,30),\ (17,18),\\
(17,24),\ (18,24),\ (19,23),\ (19,26),\ (20,23),\ (20,29),\ (21,27),\ (22,23),\ (22,29),\\
(22,31),\ (25,28),\ (27,30).
\end{gathered}
```

## Formalized theorem

**Theorem.** There exists a configuration $X=(x_0,\ldots,x_{31})$ of 32 points of $S^2$ with the
following properties:

1. Every configuration $Y$ of 32 points of $S^2$ satisfies $d(Y)\le d(X)$, with equality if and
   only if $Y$ is congruent to $X$.
2. If $x_{i,k}$ denotes the coordinate number $k$ of the point $x_i$, then
   $|x_{i,k}-x^0_{i,k}|\lt10^{-11}$ for all $i=0,\ldots,31$ and $k=0,1,2$.
3. The least distance satisfies $37.4752139748^\circ\lt d(X)\lt37.4752139749^\circ$ and
   $|\cos d(X)-0.793616614871262|\le9\cdot10^{-14}$.
4. For $0\le i\lt j\le31$ the points $x_i$ and $x_j$ touch each other if and only if $(i,j)\in K$.

By the first property the best configurations are exactly the configurations congruent to $X$. So
the theorem describes all of them: after a relabelling every best configuration is the image of
$X$ under an orthogonal transformation, and the same 66 pairs of its points touch each other.

`tammes_32_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase32.lean](Showcase32.lean), which contains all definitions that the statement uses and
imports only Mathlib. In it `X₀` is the table $X^0$, `contacts` is the list of the 66 pairs of
$K$, `leastDistance X` is $d(X)$ in radians, and `inDegrees` converts an angle from radians into
degrees.

```lean
theorem tammes_32_points :
    ∃ X : Fin 32 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      37.4752139748 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 37.4752139749 ∧
      |Real.cos (leastDistance X) - 0.793616614871262| ≤ 9 / 10 ^ 14 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

The other definitions of the statement are the following. `Point` is the Euclidean space
$\mathbb{R}^3$, a family `Y : Fin 32 → Point` has the members `Y 0`, …, `Y 31`, `‖x‖` is the
length and `inner ℝ x y` the inner product. `sInf S` is the greatest lower bound of a set `S` of
real numbers, here the smallest element of a finite set. `Point ≃ₗᵢ[ℝ] Point` is the type of the
orthogonal transformations of $\mathbb{R}^3$, and `Equiv.Perm (Fin 32)` that of the permutations
of the labels.

```lean
def IsConfiguration (Y : Fin 32 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

def leastDistance (Y : Fin 32 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

def IsContact (Y : Fin 32 → Point) (i j : Fin 32) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

def Congruent (Y Z : Fin 32 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 32)),
    ∀ i, Y i = U (Z (σ i))

def IsUniqueMaximizer (Z : Fin 32 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧ (leastDistance Y = leastDistance Z ↔ Congruent Y Z)
```

<table><tr><td>

**Dependencies:** The proof of `tammes_32_points` in
[Showcase32_WithProofs.lean](Showcase32_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

## The ideas of the proof

Let $c_0=0.793617$ and $d_0=\arccos c_0$. The number $c_0$ is slightly larger than $\cos d(X)$, so
that $d_0$ is slightly smaller than $d(X)$. Let $Y$ be a configuration of 32 points with
$d(Y)\ge d(X)$. Then any two points of $Y$ have a distance of more than $d_0$. The proof shows
that $Y$ is congruent to $X$.

* **Existence.** The pairs of $K$ give equations for the coordinates of the points. An interval
  form of Newton's method shows that they have a solution near the table $X^0$. This solution is
  the configuration $X$; it has the properties 2 to 4.
* **No further point.** There are no 33 points on the sphere with distances of at least $d_0$. So
  every point of the sphere has a distance of less than $d_0$ from a point of $Y$, and the circle
  through the corners of a face of the convex hull of $Y$ has an angular radius of less than
  $d_0$. The convex hull, with its faces cut into triangles where necessary, is a triangulation of
  the sphere with 32 vertices, 90 edges and 60 triangles.
* **One inequality for a triangulation.** The angles at every vertex add up to $2\pi$, and the
  hull is convex at every edge. Weights for the vertices and for the edges combine these
  conditions into one inequality for a sum over the triangles, in which the term of a triangle
  depends only on its three sides. If the upper bounds of the terms are too small together, then
  no configuration has this triangulation. The terms consist of a few functions of one side.
  Tables of integers bound these functions on a grid, and so the upper bound for a triangle is a
  finite computation.
* **The numbers of neighbours.** With weights that depend only on the numbers of neighbours of the
  vertices, the inequality shows that there are no 33 points with distances of at least $d_0$, and
  it leaves two kinds of triangulations: every vertex has between four and seven neighbours; or
  one vertex has eight and all others have between four and seven.
* **Closed paths of three edges.** Three vertices that are joined to each other by edges are
  always the corners of one of the triangles. If this is wrong, one considers three such vertices
  for which the angles between the three edges have the smallest possible sum. Then at each of
  them at least three triangles lie between the two edges, and the angle between these edges is
  larger than a right angle. All edges are shorter than $90^\circ$. So by the law of cosines each
  of the three edges is longer than the other two, which is impossible.
* **The costs of the triangles.** The proof assigns a cost to every triangle. The costs are not
  negative, and their sum over all triangles is the same number for all configurations. The
  inequality, applied to a part of the triangulation, gives lower bounds for the cost of all
  triangles at one vertex, at two neighbouring vertices, and at a vertex and all its neighbours.
  These bounds depend only on the numbers of neighbours of the vertices. For example, the
  triangles at a vertex with seven neighbours need almost a quarter of the whole cost. A second
  cost is made for triangulations with many vertices that have four or seven neighbours. The
  numbers of the vertices with four, five, six and seven neighbours satisfy two linear equations,
  which have 142 solutions. Combinations of the bounds show that 117 of the solutions do not
  occur.
* **The search.** For each of the other 25 solutions a search builds the triangulations triangle
  by triangle. Every vertex has three prices, which depend on the numbers of neighbours of the
  vertex and of its neighbours. The first one comes from the bounds for the costs, the other two
  from prices for the single triangles. For each of the three prices the sum over all vertices has
  a budget, and a partial triangulation whose prices exceed one of the budgets is not continued.
* **Two arguments for a part of a triangulation.** The search also stops when one of two other
  arguments shows that the known part cannot be completed. The first one uses many bounds for the
  costs at the same time: groups of triangles that may overlap get multiples such that no triangle
  is counted too often. The second one is the inequality for a triangulation, applied when only a
  part of the triangles is known. Every known triangle has its own bound, and all unknown
  triangles share one bound, which is corrected by a term for each corner. Neither argument needs
  to know the rest of the triangulation. They end the search in 1,275,329 places.
* **The result of the search.** The finished triangulations are tested once more, with prices for
  the single triangles that depend on the numbers of neighbours of six vertices, the corners of
  the triangle and the vertices opposite to its sides. The inequality remains true if these
  numbers are replaced by any other numbers between four and seven, and most of the finished
  triangulations are excluded by such a replacement. Lean does not trust the program that found
  the steps of the search: the kernel repeats all 302,209,034 steps. Every triangulation that it
  leaves is in a list of 35,465 triangulations, one of which is that of $X$.
* **A vertex with eight neighbours.** For the second kind of triangulations the costs of the
  triangles at this vertex, at its neighbours and at the vertices far away from it leave 16
  possibilities for the numbers of neighbours. The search for these possibilities has 1,678,281
  steps and leaves 857 triangulations. For each of them one inequality with weights made for the
  triangulation shows that no configuration has it.
* **The other triangulations.** For 35,416 triangulations of the first list one inequality with
  weights made for the triangulation shows that no configuration has it. For the 48 others besides
  that of $X$ several inequalities and case distinctions shorten the possible intervals for the
  lengths of the edges step by step until nothing is left. Together these are 4,633 inequalities;
  a single triangulation needs 2,707 of them. By a numerical computation it belongs to
  configurations whose least distance is only $0.16^\circ$ smaller than that of $X$.
* **The triangulation of $X$.** This is the longest part of the proof. The triangulation of $X$ is
  also that of the symmetric configuration described above, and therefore it has 120 symmetries.
  The points of $X$ can be numbered in 20 essentially different ways that lead to this
  triangulation, and the symmetric configuration, whose least distance is almost as large, lies
  between them. If $Y$ has the triangulation of $X$, then 668,312 inequalities and 65,276 case
  distinctions on the length of an edge show that the inner products of $Y$ at the 90 edges lie in
  one of 40 boxes, that is, in one of 40 lists of intervals. In a box the angles at the vertices,
  which add up to $2\pi$, and bounds for their derivatives restrict the inner products at the
  edges further. It turns out that 36 of the boxes are impossible. In the other four, after a
  relabelling of the points, the inner products of $Y$ at the edges differ from those of $X$ by at
  most $11953/1000000$.
* **Uniqueness.** The angles at the vertices add up to $2\pi$ in $X$ and in $Y$. Twenty-five
  combinations of these equations are linear relations between the differences of the inner
  products at the edges. Since no inner product of $Y$ exceeds $\cos d(X)$, the relations force
  all differences to be zero. So $X$ and $Y$ have the same lengths of the edges, and $Y$ is
  congruent to $X$.

The finite parts of the proof are certificates: exact data on which the Lean kernel evaluates a
checker, with a theorem that derives the mathematical statement from an accepted check.
[AnalyticArguments](AnalyticArguments) contains the complete proof.

## Lean entry points

- [Showcase32.lean](Showcase32.lean): the definitions and the statement of the theorem, with
  `sorry` in place of the proof. Mathlib is its only import.
- [Showcase32_WithProofs.lean](Showcase32_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/N32/Statement.lean](LeanCode/N32/Statement.lean): the theorem in the form of the
  library, `N32.Tammes32`, with inner products in place of distances.
  [LeanCode/Tammes/LeastDistance.lean](LeanCode/Tammes/LeastDistance.lean) translates it into the
  statement of the showcase file.
- [LeanCode/N32/Proof.lean](LeanCode/N32/Proof.lean): the end of the proof, `N32.tammes32`.
- [LeanCode/N32/Ref.lean](LeanCode/N32/Ref.lean): the existence of the configuration $X$,
  `N32.exists_X`, from the general theorem `Tammes.RefK.Data.exists_ref` in
  [LeanCode/Tammes/Ref.lean](LeanCode/Tammes/Ref.lean).
- [LeanCode/Tammes/GeoMain.lean](LeanCode/Tammes/GeoMain.lean): the convex hull as a
  triangulation, `Tammes.exists_hull`.
- [LeanCode/Tammes/MainHull.lean](LeanCode/Tammes/MainHull.lean): the inequality for a
  triangulation, `Tammes.Shows.basic`.
  [LeanCode/Tammes/FaceCov.lean](LeanCode/Tammes/FaceCov.lean): the tables bound the functions of
  a side on the grid, `Tammes.FaceK.Tab.cov`.
- [LeanCode/N32/More.lean](LeanCode/N32/More.lean): no 33 points (`N32.none33`).
  [LeanCode/N32/Degrees.lean](LeanCode/N32/Degrees.lean): the two kinds of triangulations
  (`N32.degrees`).
- [LeanCode/Tammes/GeoCliqueP.lean](LeanCode/Tammes/GeoCliqueP.lean): three vertices that are
  joined to each other are the corners of a triangle, `Tammes.IsHull.cliqueP`.
  [LeanCode/N32/Clique.lean](LeanCode/N32/Clique.lean): this theorem for 32 points, `N32.clique`.
- [LeanCode/Tammes/StarPatch.lean](LeanCode/Tammes/StarPatch.lean): the lower bounds for the costs
  of the triangles at one vertex, at two neighbouring vertices, and at a vertex and its
  neighbours, `Tammes.Star.Hyp.L_ge`, `Tammes.Star.Hyp.D_ge` and `Tammes.Star.Hyp.R_ge`.
  [LeanCode/Tammes/StarSum.lean](LeanCode/Tammes/StarSum.lean): the combination of the bounds for
  all vertices (`Tammes.Star.sum_Ev`).
  [LeanCode/N32/StarPrices.lean](LeanCode/N32/StarPrices.lean): the three prices of the vertices
  for the 25 solutions that are searched (`N32.Star.C00.s1`, `N32.Star.C00.s2`, `N32.Star.C00.s3`
  and so on), and the 117 solutions that do not occur (`N32.none`).
- [LeanCode/Tammes/CutPack.lean](LeanCode/Tammes/CutPack.lean) and
  [LeanCode/Tammes/CutAngle.lean](LeanCode/Tammes/CutAngle.lean): the two arguments for a part of
  a triangulation, `Tammes.Cut.pack` and `Tammes.Cut.angle`.
  [LeanCode/N32/Cuts.lean](LeanCode/N32/Cuts.lean): they never apply to a part of a triangulation
  that belongs to a configuration (`N32.nocuts`).
- [LeanCode/Tammes/BigUnit.lean](LeanCode/Tammes/BigUnit.lean): the search is sound
  (`Tammes.Big.W.unit_shut`). `N32.search` and `N32.search8`: its results for the two kinds. The
  data of the searches are in the folder `LeanCode/N32/B`, which `unpack.py` writes.
- [LeanCode/Tammes/StarHub.lean](LeanCode/Tammes/StarHub.lean): the possible numbers of neighbours
  around a vertex with eight neighbours, `Tammes.Star.hub_words`.
- [LeanCode/Tammes/Cert.lean](LeanCode/Tammes/Cert.lean): a triangulation is excluded by one
  inequality (`Tammes.SOut.of_cert`).
  [LeanCode/Tammes/MainRun.lean](LeanCode/Tammes/MainRun.lean): the steps that shorten the
  intervals for the lengths of the edges (`Tammes.CertK.run_sound`).
  [LeanCode/Tammes/CertSplit.lean](LeanCode/Tammes/CertSplit.lean): the case distinctions
  (`Tammes.CertK.split_sound`). [LeanCode/Tammes/LocQuick.lean](LeanCode/Tammes/LocQuick.lean):
  the restrictions from the angle sums in a box (`Tammes.Loc.K.Frame.goes_quick7`).
- `LeanCode/N32/C0.lean` (written by `unpack.py`): the other triangulations are excluded
  (`N32.out`). [LeanCode/N32/Near.lean](LeanCode/N32/Near.lean): the triangulation of $X$ leads to
  the neighbourhood of $X$ (`N32.near`).
- [LeanCode/N32/Loc.lean](LeanCode/N32/Loc.lean): uniqueness in this neighbourhood,
  `N32.local_unique`, from the general theorem `Tammes.Loc.K.Inst.unique` in
  [LeanCode/Tammes/LocUnique.lean](LeanCode/Tammes/LocUnique.lean).
- [comparator.json](comparator.json): Comparator configuration for the theorem and its definitions
  in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase32.lean](Showcase32.lean) | The statement of the theorem, self-contained on the basis of Mathlib. |
| [Showcase32_WithProofs.lean](Showcase32_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the plan of the proof, the complete arguments, and the names of their Lean theorems. |
| [LeanCode](LeanCode) | The Lean code: the library `Tammes` with the definitions, the checkers and the theorems that do not depend on the number of points (255 modules), and the 25 readable modules of the proof for 32 points. |
| [Certificates](Certificates) | The data of the certificates: 4,453 further Lean modules in 38 compressed archives, 1098 MB together, for the tables of the functions of a side, the numbers of neighbours, the costs of the triangles, the search, the inequalities for single triangulations and the neighbourhood of the best configuration. |
| [unpack.py](unpack.py) | Writes the data of the certificates into `LeanCode/N32` and compares all modules with their SHA-256 values. |
| [Visualization](Visualization) | The animation above, an SVG file of 515 kB, and the program that writes it. |
| [comparator.json](comparator.json) | Comparator configuration for the theorem and its definitions. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.0 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To unpack the data of the certificates and to compile
both showcase files with everything that they import, run

```sh
python3 unpack.py
lake exe cache get
LEAN_NUM_THREADS=4 lake build
```

`Showcase32.lean` produces one expected `sorry` warning. `unpack.py` compares all modules with the
SHA-256 values of [Certificates/MANIFEST.sha256](Certificates/MANIFEST.sha256); it needs Python 3
only. `LEAN_NUM_THREADS` is the number of modules that are compiled at a time.

A complete build on Linux compiles the 4,735 modules of this repository on top of Mathlib in 107.1
hours of CPU time, in about four and a quarter hours on a changing number of processors, and no
module needs more than 33.7 GB of memory. The program `leanchecker` of Lean has sent the compiled
modules through the kernel once more, in 104.6 hours of CPU time, and accepted all of them. These
figures were measured on a computer cluster that ran other jobs. The unpacked and compiled
repository needs 20.6 GB of disk space, without Mathlib.

## The reference proof

The Lean proof follows a computer-assisted proof of Lukas Liehr, which is in the folder `32` of
his repository [Tammes](https://github.com/lukasliehr/Tammes), together with the programs that
verify its certificates (revision `ecb97b2`). The plan of the proof is taken from there: the
inequality for a triangulation, with weights that take the convexity at the edges into account,
the reduction to finitely many triangulations, and the comparison near the best configuration. So
are the coordinates of the best configuration.

The computations were made anew for the kernel of Lean, and none of the programs of the reference
proof is used. The largest difference is the way to the triangulations. The reference proof
excludes most of its 355,905 patterns of the numbers of neighbours, and a program for the
generation of graphs lists all 11,004,357,515 triangulations that belong to the others. Here
prices and the two arguments for a part of a triangulation exclude most triangulations before they
are complete, and no list of all triangulations is needed. The separate search for the largest
term of every triangle is replaced by tables that are common to all triangles, and the steps in
the neighbourhood of the best configuration, with a Taylor expansion at the end, by comparisons of
the angle sums. All weights are new.
