# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the plan of the proof, all arguments, the exact statements that the finite computations establish, and the names of the Lean theorems. |

The text is written for readers who know neither Lean nor this repository. It covers the case of 32
points from the beginning to the end.

* Section 1 states the theorem, which is the statement of [Showcase32.lean](../Showcase32.lean), and
  describes the shape of the configuration. Section 2 explains the plan of the proof in six steps
  and gives the size of the computations.
* Section 3 shows that the convex hull of a configuration to which no point can be added defines a
  triangulation of the sphere into small triangles, and writes every angle of a triangle as a sum of
  two simple terms. The Lean files are those of the library with names `Geo…`.
* Section 4 reduces an inequality for all triangles that can occur to finitely many sums of integers
  from a table. Lean files: `Face…`, `MainGrid`.
* Section 5 proves the basic inequality and derives its first consequences: no configuration of 33
  points with this distance, bounds for the degrees of the vertices, and that every closed path of
  three edges is a triangle. Lean files: `MainHull`, `Deg…`, `GeoClique…`.
* Section 6 assigns three payments to every vertex, which come from lower bounds for the cost of all
  triangles near the vertex and from prices of single triangles, and describes the complete search
  for the triangulations that stay within the budgets. Every triangulation that it leaves is in a
  list of 35,465 triangulations. Lean files: `Star…`, `Wide…`, `FaceStar…`, `Big…`.
* Section 7 proves the two arguments that show that a known part of a triangulation cannot be
  completed, and that end many branches of the search early. Lean files: `CutPack`, `CutAngle`,
  `BigCut…`.
* Section 8 defines the certificates for a single triangulation and the subdivision into boxes of
  edge lengths. Lean files: `Cert…`, `MainRun`, `MainTree`, `MainEnds`.
* Section 9 excludes the exceptional case of a vertex of degree 8.
* Sections 10 and 11 report on the triangulations for which one certificate is not enough, and show
  that a best configuration with the triangulation of $X^\ast$ is close to $X^\ast$.
* Section 12 proves the uniqueness of $X^\ast$ in its neighbourhood from the sums of the angles at
  the vertices. Lean files: `Loc…`.
* Section 13 shows that the configuration $X^\ast$ of the theorem exists, as an exact solution of a
  system of equations near the decimal numbers, and completes the proof of the theorem. Lean files:
  `Ref…`, `Main`.
* Section 14 explains which parts are general theorems and which are computations, lists the
  statements with their Lean theorems, and compares the proof with the computer-assisted proof of
  Lukas Liehr, on which it is based.

The Lean files are in the folders [LeanCode](../LeanCode/README.md) and
[Certificates](../Certificates/README.md) of the repository. To compile the note:

```sh
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
```
