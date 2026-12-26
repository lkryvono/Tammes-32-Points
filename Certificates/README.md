# Certificates

The computational part of the proof: exact data on which the Lean kernel evaluates the checkers of
[LeanCode](../LeanCode). This folder holds the data, 4,453 Lean modules in 38 compressed archives.

| Archive | What it establishes | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| [AngleTables](AngleTables.tar.xz) | Tables of bounds for the angles of a spherical triangle, at the nodes of ten grids with 16 to 128 levels and 16 to 64 parts (files `T…`), and the same numbers in the packed forms that the certificates use (files `CT…`, `PT…`, `BT…`, `LB…`, `CG…`) (Section 4) | 79 | 0.9 | `N32.T64.cov`, `N32.CG16.ok` |
| [Degrees](Degrees.tar.xz) | Prices of the triangles for the degrees of their vertices and of the opposite vertices (`Opp`), and the bounds for a vertex of degree 8 with its second ring, for all possible words of the degrees of its neighbours (files `Hub8/…`, `Gate8`) (Sections 5 and 9) | 148 | 1.5 | `N32.Opp.prices`, `N32.words8` |
| [VertexStars](VertexStars.tar.xz) | Bounds for the cost of single stars, pairs of adjacent stars and stars with the stars of the neighbours, for all possible degrees (files `Star/F…` and `Star/G…` for two costs), and the check of the three prices for the 25 searched classes and of the 17 classes that the prices exclude (files `Star/C…`) (Section 6) | 232 | 1.2 | `N32.Star.rowsF`, `N32.Star.rowsG` |
| [Search-1](Search-1.tar.xz) to [Search-21](Search-21.tar.xz) | The stored search. Each file `B/C…` treats a part of the search of one class of degrees; the files whose names end with `T` contain the tables of the prices of a class, those that end with `S` the states from which the parts start. Every triangulation that the search leaves is in the list of 35,465 triangulations with degrees 4 to 7, or in the list of 857 with a vertex of degree 8 (Sections 6, 7 and 9) | 2,285 | 674.9 | `N32.search`, `N32.search8` |
| [Exclusion-1](Exclusion-1.tar.xz) to [Exclusion-13](Exclusion-13.tar.xz) | The certificates for the triangulations of the lists, and the lists themselves (files `M…`). In the first list 35,416 are excluded by one certificate each and 48 by trees of boxes; those of the second list are excluded by one certificate each. For the first triangulation, that of the best configuration, the boxes lead to the neighbourhood of the configuration (Sections 8 and 10) | 1,665 | 415.7 | `N32.out`, `N32.outE`, `N32.into0` |
| [Neighbourhood](Neighbourhood.tar.xz) | The local certificate (`LocData`), and the last $40$ boxes: $36$ are impossible and four lie in the neighbourhood (files `Lr…`) (Sections 11 and 12) | 44 | 4.0 | `N32.local_unique`, `N32.near` |

The third column gives the number of modules, the fourth the size of the archives. The modules have
1588.5 MB in unpacked form. The theorems are in the modules of the archives or in the modules of
[LeanCode/N32](../LeanCode/N32) that import them.

A data module contains natural numbers, in decimal or hexadecimal notation or as text over an
alphabet of 64 characters (`packed "…"`, `packedB "…"`), definitions that arrange them, and theorems
of the form `check data = true := by decide +kernel`, which the Lean kernel proves by evaluating a
checker on the data. Almost all of these modules were written by programs. Their headers often name
the program; the programs are not part of this repository, and nothing in the verification depends
on them: Lean checks the modules as they are.

## Unpacking

Lean needs the data modules as `.lean` files in [LeanCode/N32](../LeanCode/N32). From the root of
the repository:

```sh
python3 unpack.py
```

This writes the modules and then compares every Lean module below `LeanCode` with
[MANIFEST.sha256](MANIFEST.sha256). The manifest lists the SHA-256 of the 4,733 modules of both
libraries, of a data module in its unpacked form. `python3 unpack.py --check` only compares the
modules, and `python3 unpack.py --clean` removes the unpacked modules again.
