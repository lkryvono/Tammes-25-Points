# Certificates

The computational part of the proof: exact data on which the Lean kernel evaluates the checkers of
[LeanCode](../LeanCode). This folder holds the data, 24,753 Lean modules in 148 compressed files,
together 4,677 MB.

## Files

| Files | What they establish | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| [AngleTables](AngleTables.tar.xz) | Tables of bounds for the angles of a spherical triangle, at the nodes of the grids with 16 to 96 levels and 16 to 64 parts (files `T…`), and the same numbers in the packed forms that the certificates use (files `CT…`, `PT…`, `BT…`, `LB…`, `CG…`) (Section 4) | 67 | 1.0 | `N25.T64.cov`, `N25.CG16.ok` |
| [Degrees](Degrees.tar.xz) | Weights that depend on the degrees and on the position beside a few chosen vertices: there are not two vertices of degree 3 (`Two33_0`), and a vertex of degree 3 has neighbours of large degree (files `Two…`, `Link…`); prices of the triangles for the degrees of their vertices and of the opposite vertices (`Opp`); the possible words of degrees around a vertex of degree 8 (files `Hub8/…`, `Gate8`), of degree 9 (`Nine/…`, `Gate9`), around two vertices of degree 8 (`Adj/…`, `Two8/…`, `GateA`, `Gate88`) and around a neighbour of a vertex of degree 3 (`Three6/…`, `Three7/…`, `Gate3`) (Sections 5, 9 and 10) | 253 | 3.3 | `N25.Opp.prices`, `N25.words8`, `N25.words9`, `N25.wordsA`, `N25.words88`, `N25.words3` |
| [VertexStars](VertexStars.tar.xz) | Bounds for the cost of single stars, pairs of adjacent stars and stars with the stars of the neighbours, for all possible degrees (files `Star/F…` and `Star/G…` for two costs), and the check of the three prices for the 70 searched classes and of the 6 classes that the prices exclude (files `Star/C…`) (Section 6) | 311 | 1.7 | `N25.Star.rowsF`, `N25.Star.rowsG` |
| [Search-01](Search-01.units) to [Search-44](Search-44.units) | The stored search. Each file `B/C…` treats a part of the search of one class of degrees, each file `B/E…` a part of the search from a vertex of degree 8; the files whose names end with `S` contain the states from which the parts start. Every triangulation that the search leaves is in the list of 340,150 triangulations with degrees 4 to 7, or in the list of 70,390 with a vertex of degree 8 (Sections 6, 7 and 9) | 4,649 | 636.7 | `N25.search`, `N25.search8` |
| [SearchTables](SearchTables.tar.xz) | The tables of the prices for each class (files `B/C…T`), the lists of the triangulations (files `B/M…`), and the modules that put the parts of the search together (`B/All`, `B/Search8`) (Sections 6 and 9) | 481 | 4.4 | `N25.search`, `N25.search8` |
| [NoFurtherPoint](NoFurtherPoint.tar.xz) | The proof that there are no 26 points at this distance: bounds for the costs of the stars and the prices for the classes of degrees of 26 points (files `None/…`, `Star26/…`), and the search for the classes that are left (files `B26/…`) (Section 10) | 91 | 1.9 | `N25.none26` |
| [ExceptionalDegrees-1](ExceptionalDegrees-1.tar.xz), [ExceptionalDegrees-2](ExceptionalDegrees-2.tar.xz) | The searches from a vertex of degree 9 or from one of two vertices of degree 8 (files `Oct/…`) and from a neighbour of a vertex of degree 3 (files `Oct3/…`), with the lists of the triangulations that they find and one certificate for each of these (Section 10) | 277 | 27.8 | `N25.Oct.search`, `N25.Oct3.search`, `N25.Oct.out`, `N25.Oct3.out` |
| [Exclusion-1](Exclusion-1.tar.xz), [Exclusion-2](Exclusion-2.tar.xz), [Exclusion-3](Exclusion-3.tar.xz) | The certificates of the triangulations of the two long lists that are excluded by one certificate each with a table with 16 or 32 parts (Sections 8 and 9) | 582 | 59.3 | `N25.out`, `N25.outE` |
| [Trees-01](Trees-01.trees) to [Trees-91](Trees-91.trees) | The trees of boxes with their certificates (files `KB…`, `KG…`, `KT…`) for the other triangulations. For the first triangulation, that of the best configuration, the boxes lead to the neighbourhood of the configuration (Sections 9, 11 and 12) | 16,764 | 3916.4 | `N25.into0` |
| [Neighbourhood-1](Neighbourhood-1.tar.xz), [Neighbourhood-2](Neighbourhood-2.tar.xz), [Neighbourhood-3](Neighbourhood-3.tar.xz) | The local certificate (`LocData`); the last boxes of the triangulation of the best configuration, which are impossible or lie in the neighbourhood (files `Lr…`, `Lx0…`, `Le0…`); the last boxes of other triangulations, which are impossible because of the angle sums (files `Lx…`) or because a hull would not be convex (files `Lf…`) (Sections 11, 12 and 13) | 1,278 | 24.7 | `N25.local_unique`, `N25.near` |

The third column gives the number of modules, the fourth the size of the files. The modules have
14,910 MB in unpacked form. The theorems are in the modules of the archives or in the modules of
[LeanCode/N25](../LeanCode/N25) that import them.

## The modules

A data module contains natural numbers, in decimal or hexadecimal notation or as text over an
alphabet of 64 characters (`packed "…"`, `packedB "…"`), definitions that arrange them, and theorems
of the form `check data = true := by decide +kernel`, which the Lean kernel proves by evaluating a
checker on the data. Almost all of these modules were written by programs. Their headers often name
the program; the programs are not part of this repository, and nothing in the verification depends
on them: Lean checks the modules as they are.

## The form of the files

Most files are archives of modules (`tar.xz`). Two kinds of files have a form of their own, because
the modules contain many numbers that can be computed from the others.

The files `Search-….units` hold the modules of the search. Such a module contains the steps of the
search, the states that they lead to, the prices, and the numbers for the arguments that end the
search early. The file holds only the steps and those numbers that do not follow from them, in an
arithmetic code. `unpack.py` repeats the search and computes the rest.

The files `Trees-….trees` hold the modules of the trees of boxes. A certificate consists of the
weights, of the numbers for the edges, and of an upper bound for each face. The bound is the maximum
of a sum of entries of the tables. The file leaves out the bounds, and `unpack.py` computes them
again.

The programs are in the folder [programs](programs): `unitdata.py` and `units.c` for the search,
`treedata.py` and `bounds.c` for the trees, `native.py`, which compiles the C programs, and
`zpack.c`, a part of the library zlib 1.2.11, which compresses the numbers in the modules in exactly
the same way on every computer. Nothing has to be trusted here: `unpack.py` writes a module only if
its SHA-256 is that of the manifest, and Lean checks every module.

## Unpacking

Lean needs the data modules as `.lean` files in [LeanCode/N25](../LeanCode/N25). From the root of
the repository:

```sh
python3 unpack.py
```

This writes the modules and then compares every Lean module below `LeanCode` with
[MANIFEST.sha256](MANIFEST.sha256). The manifest lists the SHA-256 of the 25,094 modules of the two
libraries, of a data module in its unpacked form. `python3 unpack.py --check` only compares the
modules, and `python3 unpack.py --clean` removes the unpacked modules again. It needs Python 3 and a
C compiler and takes about an hour on twelve processors.
