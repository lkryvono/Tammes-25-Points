# LeanCode

The Lean proof consists of two libraries. `Tammes` holds the parts that do not depend on the number
of points: 318 modules with 66,269 lines. `N25` is the proof for 25 points: 23 modules with 1,267
lines, which are described below, and 24,753 data modules of the certificates. The data modules are
stored in [Certificates](../Certificates), and [unpack.py](../unpack.py) writes them into the folder
`N25`. This folder is the source directory of the two libraries: the module `N25.Main` is the file
[N25/Main.lean](N25/Main.lean). The proof ends in
[Showcase25_WithProofs.lean](../Showcase25_WithProofs.lean), which derives the theorem
`Tammes25.tammes_25_points` from `N25.tammes25`.

## The proof for 25 points

| Modules | Contents and main theorems |
| --- | --- |
| `Statement` | The theorem in terms of inner products (`N25.Tammes25`), with the coordinates of the points to twelve decimal places. (Section 1) |
| `Base` | The cutoff `N25.c0`, the triangulation `N25.faces` of the convex hull of the best configuration and its edges. |
| `RefData`, `Ref` | The best configuration exists: an exact solution of the equations of the 48 contacts near the decimal table (`N25.exists_X`). (Section 14) |
| `None` | There are no 26 points at this distance (`N25.none26`), from a search of its own for the triangulations with 26 vertices. (Section 5) |
| `More`, `Marks`, `Cases` | The degrees of the vertices of the hull: no degree is larger than 9 (`N25.lt_high`), and there are five cases (`N25.cases`): all degrees from 4 to 7; one vertex of degree 8; one of degree 9; two of degree 8; one of degree 3, whose neighbours have large degrees. (Section 5) |
| `StarPrices` | The three prices of the stars for each of the 70 classes of degrees that are searched (`N25.Star.C00.s1`, `N25.Star.C00.s2`, `N25.Star.C00.s3` and so on), and the result that the other 21 classes do not occur (`N25.none`). (Section 6) |
| `Cuts` | The two arguments that end the search early, the packing of the stars and the inequality for the angles, never apply to a part of a triangulation that belongs to a configuration at this distance (`N25.nocuts`). The search from a vertex of degree 8 uses only the inequality for the angles (`N25.B.nocuts8`, in the file `B/Cuts8` that `unpack.py` writes). (Section 7) |
| `Maps`, `Left`, `Left8` | Two lists of triangulations that contain everything the first two searches leave: 340,150 with degrees 4 to 7 (`N25.left` without the first one, which is the hull of the best configuration), and 70,390 with a vertex of degree 8 (`N25.left8`). (Sections 6 and 9) |
| `Exc`, `Exc3` | The searches for the last three cases (`N25.search9`, `N25.search88`, `N25.search3`): the words around an exceptional vertex, and the triangulations that contain them, which are the two lists `N25.Oct.left` and `N25.Oct3.left`. (Section 10) |
| `CBase` | Definitions for the certificates of single triangulations. The certificates themselves are data modules. (Sections 8, 9 and 11) |
| `Near` | A configuration with the first triangulation lies in the neighbourhood of the best configuration (`N25.near`). (Section 12) |
| `LocK`, `Loc` | Local uniqueness: in this neighbourhood there is no other configuration (`N25.local_unique`). (Section 13) |
| `Main`, `Last`, `Final`, `Proof` | The assembly of the proof (`N25.tammes25`). |

The points have the numbers 0 to 24, as in the statement. *At this distance* means: with pairwise
inner products at most `N25.c0`, a rational number slightly above the largest inner product of the
best configuration; every configuration at least as good as the best one has this property. A
*class* is the list of the numbers of vertices of degree 4, 5, 6 and 7. The sections are those of
[analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf).

## The library Tammes

| Topic | Modules | Number | Contents |
| --- | --- | ---: | --- |
| Definitions | `Model`, `LeastDistance`, `Lib` | 3 | Configurations with inner products at most $c$ (`Tammes.Sep`) and congruent configurations; the translation between inner products and angular distances. `Lib` lists the modules of Mathlib that the library imports. |
| Convex hull | `Geo…` | 11 | The convex hull of a configuration that admits no further point: its faces, cut into triangles, form a triangulation of the sphere (`Tammes.IsHull`, `Tammes.exists_hull`). The half angles of a spherical triangle and the sums of the angles at a vertex. |
| One triangle | `Face…` (without `FaceCol…`, `FaceStar…`) | 17 | The angle functions of one side of a spherical triangle, bounds of their second derivatives, and tables of bounds on a grid. A table that passes the checks bounds the functions for all triangles that occur (`Tammes.FaceK.Tab.cov`). |
| Basic inequality | `MainHull`, `MainGrid`, `MainRow`, `MainCol`, `FaceCol…` | 6 | The sum over all triangles of a hull with weights at the vertices and multipliers at the edges (`Tammes.Metric.basic`), and bounds for one triangle from the tables (`Tammes.Grid.Cov.grid`, `Tammes.sum_colours`). |
| Degrees | `Deg…`, `GeoClique…` | 19 | Conditions on weights which show that a larger number of points is impossible (here 27 points, `N25.No26.none27`; the proof for 26 points needs a search, `N25.none26`), that the degrees of the vertices are bounded (`Tammes.mark_hub`, `Tammes.no_pair`), and that every cycle of three edges is a triangle of the hull (`Tammes.IsHull.cliqueP`). |
| Prices of the stars | `Star…` | 34 | The star of a vertex consists of the triangles at this vertex. Lower bounds for the cost of one star, of the stars of two neighbours and of a star with the stars of all neighbours, in terms of the degrees; from them a price for every vertex, and the theorems that the prices exclude a class of degrees or bound its search (`Tammes.Star.slack`, `Tammes.Star.none`, `Tammes.Star.none_sing`). `StarHub` treats a vertex of degree 8 (`Tammes.Star.hub_words`), `StarOut`, `StarRound`, `StarTwo` and `StarThree` the words around a vertex of degree 9, around two vertices of degree 8 and around a neighbour of a vertex of degree 3 (`Tammes.Star.hub_round`, `Tammes.Star.hub_adj`, `Tammes.Star.hub_words2`, `Tammes.Star.hub_three`). |
| Search over triangulations | `Gen…`, `Wide…`, `FaceStar…` | 76 | Definitions and theorems for the search over all triangulations with given numbers of vertices of each degree: states with holes, the tables of prices, the lists of triangulations. |
| Early ends of the search | `Cut…`, `Joint…` | 10 | The arguments for a part of a triangulation: the packing of stars, pairs and stars with a second ring (`Tammes.Cut.pack`), the inequality for the angles with one bound for all unknown triangles (`Tammes.Cut.angle`), and both together (`Tammes.Cut.joint`), which is used only in the search with 26 points. |
| Faster forms of the checkers | `Fast…`, `WriteOut` | 12 | The checkers of the search written in a way that costs the kernel less time, and the proofs that they give the same results (`Tammes.Fast.unit_shut0`). |
| Search from an exceptional vertex | `Bigg…`, `Oct…` | 19 | The checker for a search with degrees up to 8 that starts at a vertex of degree 8 or 9 or at a neighbour of a vertex of degree 3, and its soundness theorems (`Tammes.Bigg.Oct.found`, `Tammes.Bigg.Oct.found3`). |
| Search with four accounts | `Big…` | 31 | The checker that replays the stored search, with three systems of prices and with early ends, and its soundness theorem (`Tammes.Big.W.unit_shut`, `Tammes.Big.W.found_all`). |
| Certificates for one triangulation | `Cert…`, `Code…`, `MainRun`, `MainTree`, `MainEnds`, `MainBlk…` | 37 | A certificate consists of integer weights and shows that a triangulation, or a box of edge lengths of a triangulation, does not occur (`Tammes.SOut.of_cert`, `Tammes.CertK.oneB_sound`, `Tammes.CertK.Row.one_sound`). Chains and trees of boxes lead to a contradiction or to a neighbourhood of the best configuration (`Tammes.CertK.run_sound`, `Tammes.CertK.split_sound`, `Tammes.CertK.near_of_into`). |
| Local uniqueness | `Loc…` | 34 | Weighted angle sums at the vertices along a path between two configurations: in a neighbourhood of the best configuration there is no other one (`Tammes.Loc.K.Inst.unique`), and in a larger box the edge lengths are improved step by step (`Tammes.Loc.K.Frame.goes_fast`). |
| Existence | `Ref…` | 4 | The best configuration as an exact zero of a system of equations near its decimal approximation (`Tammes.RefK.Data.exists_ref`). |
| Assembly | `Main`, `MainCase`, `MainCases`, `MainDeg`, `MainExc` | 5 | Optimality and uniqueness from the parts of the proof (`Tammes.Open.congruent`, `Tammes.OpenCase.end`). |

## Checkers and soundness theorems

A checker is a function with values in `Bool` that computes with natural numbers and integers. A
certificate is accepted by a theorem `check data = true := by decide +kernel`, which the Lean kernel
proves by evaluating the checker; the soundness theorem of the checker turns this into a
mathematical statement. The files that define checkers import only the core of Lean, and most of
them have names that end with `K` or `Kernel`. The commands `packed`, `packedB`, `star_table4`,
`blk_steps` and similar ones write number literals and definitions, which the kernel checks like
every other term. No file uses `native_decide` or an additional axiom, and `sorry` occurs only in
[Showcase25.lean](../Showcase25.lean), which states the theorem without its proof.

## Names in the comments

Triangles of the hull are called tiles, triangulations are also called maps, and the best
configuration is called the reference. Some comments name programs and files in `work/…` and
`cert/…`, or a worker with a letter. They tell how a module was written. These programs and files
are not part of the repository, and nothing in the verification depends on them: the kernel checks
everything that the modules state.
