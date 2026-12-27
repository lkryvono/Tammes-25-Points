# The Tammes problem for 25 points

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution of the Tammes problem for $N=25$
points on the sphere $S^2$. The Tammes problem asks how $N$ points have to be placed on the sphere
so that the least distance between two of the points is as large as possible. The main theorem
says that 25 points have a best configuration, that this configuration is unique up to orthogonal
transformations and relabelling of the points, and where it lies: its coordinates are given up to
$10^{-11}$, its least distance is the angle $41.634461259\ldots^\circ$, and the 48 pairs of points
at this distance are listed.

The problem has a second form. Around each point draw the spherical cap whose angular radius is
half the least distance. These 25 caps have the same size, and no two of them overlap. So the
theorem also determines the largest size of 25 equal caps that do not overlap: their angular
diameter is then $41.634461259\ldots^\circ$. Two of the caps touch each other exactly when their
centres are one of the 48 pairs. In the best configuration three caps touch five others, fifteen
touch four, and seven touch three. The arcs that join the centres of touching caps divide the
sphere into ten triangles, nine quadrilaterals and six pentagons. The rotations by $120^\circ$
about one axis map the best configuration to itself. No reflection does this, and therefore its
mirror image cannot be rotated into it; the theorem regards the two as the same configuration up
to isometry. Three of the quadrilaterals are almost squares, and their corners lie almost in a
plane. This makes the proof longer, because a small movement of the points changes the convex hull
there. These last statements are not part of the theorem; they follow from the table and the list
of the pairs below.

![The best configuration of 25 points on the unit sphere, rotating: 25 equal caps around the points, and 48 arcs that join the centres of caps that touch.](Visualization/tammes-25-points.svg)

## Preliminaries

A *configuration* is a family $Y=(y_0,\ldots,y_{24})$ of 25 points of the unit sphere
$S^2=\lbrace x\in\mathbb{R}^3:\lVert x\rVert=1\rbrace$. The distance of two points $x,y\in S^2$ is
measured on the sphere: it is the angle

```math
\angle(x,y)=\arccos\,\langle x,y\rangle\in[0,\pi].
```

The *least distance* of the configuration $Y$ is

```math
d(Y)=\min_{0\le i\lt j\le 24}\angle(y_i,y_j),
```

and two points $y_i,y_j$ with $i\ne j$ *touch* each other if $\angle(y_i,y_j)=d(Y)$. A
configuration $Y$ is *congruent* to a configuration $Z$ if it arises from $Z$ by an orthogonal
transformation and a relabelling of the points, that is, if there are an orthogonal transformation
$U$ of $\mathbb{R}^3$ and a permutation $\sigma$ of the labels $0,\ldots,24$ with
$y_i=U z_{\sigma(i)}$ for all $i$.

Let $X^0=(x^0_0,\ldots,x^0_{24})$ be the following 25 points of $\mathbb{R}^3$: the rows of the
table contain the three coordinates $x^0_{i,0},x^0_{i,1},x^0_{i,2}$ of the points $x^0_i$ for
$i=0,\ldots,24$.

```math
X^0=\left(\begin{array}{rrr}
-0.771703521428 & 0.442720499132 & -0.456587598019\\
0.502560062330 & -0.135652508927 & 0.853833578968\\
0.337449919075 & 0.678314464481 & -0.652699808023\\
0.533210720129 & 0.836160607433 & 0.128537023917\\
-0.147369943256 & 0.255812137215 & -0.955427783916\\
0.870962225964 & 0.275947348641 & 0.406543800497\\
-0.251540998564 & 0.910094215149 & -0.329326047548\\
-0.129750589721 & 0.919574541225 & 0.370873897164\\
-0.685177496585 & -0.699813966643 & 0.201970815379\\
-0.796184414864 & -0.117145456318 & 0.593605356774\\
-0.194125979542 & -0.236606576053 & 0.952014932780\\
-0.987719348780 & -0.127141598663 & -0.090804746214\\
0.324661196589 & 0.547526055038 & 0.771239474148\\
0.540322158484 & 0.023683582239 & -0.841124873597\\
-0.826940545017 & 0.503959328387 & 0.249387911372\\
0.875804448403 & 0.380921321975 & -0.296421177754\\
0.002065512936 & -0.436826807055 & -0.899543258712\\
-0.397429124470 & 0.429677360252 & 0.810819003915\\
0.177092555353 & -0.981132029989 & -0.077576842988\\
-0.085434988931 & -0.821741450157 & 0.563419782898\\
-0.404680583822 & -0.799754766417 & -0.443425234589\\
0.596498649282 & -0.686927365867 & 0.415114629262\\
-0.647405427298 & -0.199035079728 & -0.735697797837\\
0.961045937186 & -0.274247904120 & -0.034333565281\\
0.583368021445 & -0.614479231894 & -0.531128068479
\end{array}\right)
```

Let $K$ be the set of the following 48 pairs $(i,j)$ of labels:

```math
\begin{gathered}
(0,6),\ (0,11),\ (0,14),\ (0,22),\ (1,5),\ (1,10),\ (1,12),\ (1,21),\ (2,4),\\
(2,6),\ (2,13),\ (2,15),\ (3,5),\ (3,7),\ (3,15),\ (4,16),\ (4,22),\ (5,12),\\
(5,15),\ (5,23),\ (6,7),\ (7,12),\ (7,17),\ (8,9),\ (8,11),\ (8,19),\ (8,20),\\
(9,10),\ (9,11),\ (9,14),\ (9,17),\ (10,17),\ (10,19),\ (13,16),\ (13,24),\ (14,17),\\
(15,23),\ (16,20),\ (16,22),\ (16,24),\ (18,19),\ (18,20),\ (18,21),\ (18,24),\ (19,21),\\
(20,22),\ (21,23),\ (23,24).
\end{gathered}
```

## Formalized theorem

**Theorem.** There exists a configuration $X=(x_0,\ldots,x_{24})$ of 25 points of $S^2$ with the
following properties:

1. Every configuration $Y$ of 25 points of $S^2$ satisfies $d(Y)\le d(X)$, with equality if and
   only if $Y$ is congruent to $X$.
2. If $x_{i,k}$ denotes the coordinate number $k$ of the point $x_i$, then
   $|x_{i,k}-x^0_{i,k}|\lt10^{-11}$ for all $i=0,\ldots,24$ and $k=0,1,2$.
3. The least distance satisfies $41.634461259^\circ\lt d(X)\lt41.634461260^\circ$ and
   $|\cos d(X)-0.747398628577993|\le10^{-13}$.
4. For $0\le i\lt j\le24$ the points $x_i$ and $x_j$ touch each other if and only if $(i,j)\in K$.

By the first property the best configurations are exactly the configurations congruent to $X$. So
the theorem describes all of them: after a relabelling every best configuration is the image of
$X$ under an orthogonal transformation, and the same 48 pairs of its points touch each other.

`tammes_25_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase25.lean](Showcase25.lean), which contains all definitions that the statement uses and
imports only Mathlib. In it `X₀` is the table $X^0$, `contacts` is the list of the 48 pairs of
$K$, `leastDistance X` is $d(X)$ in radians, and `inDegrees` converts an angle from radians into
degrees.

```lean
theorem tammes_25_points :
    ∃ X : Fin 25 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      41.634461259 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 41.634461260 ∧
      |Real.cos (leastDistance X) - 0.747398628577993| ≤ 1 / 10 ^ 13 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

The other definitions of the statement are the following. `Point` is the Euclidean space
$\mathbb{R}^3$, a family `Y : Fin 25 → Point` has the members `Y 0`, …, `Y 24`, `‖x‖` is the
length and `inner ℝ x y` the inner product. `sInf S` is the greatest lower bound of a set `S` of
real numbers, here the smallest element of a finite set. `Point ≃ₗᵢ[ℝ] Point` is the type of the
orthogonal transformations of $\mathbb{R}^3$, and `Equiv.Perm (Fin 25)` that of the permutations
of the labels.

```lean
def IsConfiguration (Y : Fin 25 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

def leastDistance (Y : Fin 25 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

def IsContact (Y : Fin 25 → Point) (i j : Fin 25) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

def Congruent (Y Z : Fin 25 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 25)),
    ∀ i, Y i = U (Z (σ i))

def IsUniqueMaximizer (Z : Fin 25 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧ (leastDistance Y = leastDistance Z ↔ Congruent Y Z)
```

<table><tr><td>

**Dependencies:** The proof of `tammes_25_points` in
[Showcase25_WithProofs.lean](Showcase25_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

## The ideas of the proof

Let $c_0=0.7474$ and $d_0=\arccos c_0$. The number $c_0$ is slightly larger than $\cos d(X)$, so
that $d_0$ is slightly smaller than $d(X)$. Let $Y$ be a configuration of 25 points with
$d(Y)\ge d(X)$. Then any two points of $Y$ have a distance of more than $d_0$. The proof shows
that $Y$ is congruent to $X$.

* **Existence.** The pairs of $K$ give equations for the coordinates of the points. An interval
  form of Newton's method shows that they have a solution near the table $X^0$. This solution is
  the configuration $X$; it has the properties 2 to 4.
* **No further point.** There are no 26 points on the sphere with distances of at least $d_0$.
  This follows from a search of the same kind as the one described below, for triangulations with
  26 vertices. So every point of the sphere has a distance of less than $d_0$ from a point of $Y$,
  and the circle through the corners of a face of the convex hull of $Y$ has an angular radius of
  less than $d_0$. The convex hull, with its faces cut into triangles where necessary, is a
  triangulation of the sphere with 25 vertices, 69 edges and 46 triangles.
* **One inequality for a triangulation.** The angles at every vertex add up to $2\pi$, and the
  hull is convex at every edge. Weights for the vertices and for the edges combine these
  conditions into one inequality for a sum over the triangles, in which the term of a triangle
  depends only on its three sides. If the upper bounds of the terms are too small together, then
  no configuration has this triangulation. The terms consist of a few functions of one side.
  Tables of integers bound these functions on a grid, and so the upper bound for a triangle is a
  finite computation.
* **The numbers of neighbours.** With weights that depend only on the numbers of neighbours of the
  vertices, the inequality shows that no vertex has more than nine neighbours. More precise
  weights, which also distinguish a few chosen vertices and their neighbours, exclude most of the
  triangulations in which a vertex has three, eight or nine neighbours. Five kinds of
  triangulations are left: every vertex has between four and seven neighbours; one vertex has
  eight neighbours; one vertex has nine; two vertices have eight; or one vertex has three, and its
  neighbours have six, seven or eight. All the other vertices have between four and seven
  neighbours.
* **Closed paths of three edges.** Three vertices that are joined to each other by edges are
  always the corners of one of the triangles, except the three neighbours of a vertex with three
  neighbours. If this is wrong, one considers three such vertices for which the angles between the
  three edges have the smallest possible sum. Then at each of them at least three triangles lie
  between the two edges, and the angle between these edges is larger than a right angle. All edges
  are shorter than $90^\circ$. So by the law of cosines each of the three edges is longer than the
  other two, which is impossible.
* **The costs of the triangles.** The proof assigns a cost to every triangle. The costs are not
  negative, and their sum over all triangles is the same number for all configurations. The
  inequality, applied to a part of the triangulation, gives lower bounds for the cost of all
  triangles at one vertex, at two neighbouring vertices, and at a vertex and all its neighbours.
  These bounds depend only on the numbers of neighbours of the vertices. A second cost is made for
  triangulations with many vertices that have four or seven neighbours. The numbers of the
  vertices with four, five, six and seven neighbours satisfy two linear equations, which have 91
  solutions. Combinations of the bounds show that 21 of the solutions do not occur.
* **The search.** For each of the other 70 solutions a search builds the triangulations triangle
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
  to know the rest of the triangulation. They end the search in 1,990,824 places.
* **The result of the search.** The finished triangulations are tested once more, with prices for
  the single triangles that depend on the numbers of neighbours of six vertices, the corners of
  the triangle and the vertices opposite to its sides. The inequality remains true if these
  numbers are replaced by any other numbers between four and seven, and most of the finished
  triangulations are excluded by such a replacement. Lean does not trust the program that found
  the steps of the search: the kernel repeats all 1,002,324,690 steps. Every triangulation that it
  leaves is in a list of 340,150 triangulations, one of which is that of $X$.
* **A vertex with eight neighbours.** For the second kind of triangulations the costs of the
  triangles at this vertex, at its neighbours and at the vertices far away from it leave 5,099
  possibilities for the numbers of neighbours. The search for these possibilities has 178,503,244
  steps and leaves 70,390 triangulations. For each of them, except for 215, one inequality with
  weights made for the triangulation shows that no configuration has it; the 215 others need 4549
  inequalities together.
* **The other exceptional vertices.** In the last three kinds of triangulations the proof looks at
  the vertex with nine neighbours, at one of the two vertices with eight, or at a neighbour of the
  vertex with three. Here the inequality is used with weights that are made for the numbers of
  neighbours around this vertex. It leaves only 4, 396 and 54 possibilities. A search for these
  possibilities finds 3,474 triangulations, and one inequality excludes each of them.
* **The other triangulations.** For 331,414 triangulations of the first list one inequality with
  weights made for the triangulation shows that no configuration has it. For the 8,735 others
  besides that of $X$ several inequalities and case distinctions shorten the possible intervals
  for the lengths of the edges step by step until nothing is left. Together these are 16,043,531
  inequalities. Twenty-two triangulations need 81 per cent of them. By a numerical computation
  these belong to configurations whose least distance is only a little smaller than that of $X$,
  by between $0.002^\circ$ and $0.138^\circ$. In 8,239 small boxes of some of these triangulations
  the last step uses the angle sums, as in the next paragraph.
* **Three flat quadrilaterals.** Three of the triangulations arise from that of $X$ if one
  replaces the shorter diagonal by the longer one in one, two or three of the quadrilaterals that
  are nearly squares. The triangulation with three exchanges is excluded by inequalities. For the
  other two, the inequalities do not reach the configurations very close to $X$. But at the longer
  diagonal the hull of such a configuration would not be convex, and so these configurations do
  not have these triangulations either.
* **The triangulation of $X$.** If $Y$ has the triangulation of $X$, then 784,054 inequalities and
  2,363 case distinctions on the length of an edge show that the inner products of $Y$ at the 69
  edges lie in one of 9457 boxes, that is, in one of 9457 lists of intervals. In a box the angles
  at the vertices, which add up to $2\pi$, and bounds for their derivatives restrict the inner
  products at the edges further. It turns out that 9,454 of the boxes are impossible. In the other
  three, after a relabelling of the points, the inner products of $Y$ at these edges differ from
  those of $X$ by at most $3913/1000000$.
* **Uniqueness.** The angles at the vertices add up to $2\pi$ in $X$ and in $Y$. Twenty-two
  combinations of these equations are linear relations between the differences of the inner
  products at the edges. Since no inner product of $Y$ exceeds $\cos d(X)$, the relations force
  all differences to be zero. So $X$ and $Y$ have the same lengths of the edges, and $Y$ is
  congruent to $X$.

The finite parts of the proof are certificates: exact data on which the Lean kernel evaluates a
checker, with a theorem that derives the mathematical statement from an accepted check.
[AnalyticArguments](AnalyticArguments) contains the complete proof.

## Lean entry points

- [Showcase25.lean](Showcase25.lean): the definitions and the statement of the theorem, with
  `sorry` in place of the proof. Mathlib is its only import.
- [Showcase25_WithProofs.lean](Showcase25_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/N25/Statement.lean](LeanCode/N25/Statement.lean): the theorem in the form of the
  library, `N25.Tammes25`, with inner products in place of distances.
  [LeanCode/Tammes/LeastDistance.lean](LeanCode/Tammes/LeastDistance.lean) translates it into the
  statement of the showcase file.
- [LeanCode/N25/Proof.lean](LeanCode/N25/Proof.lean): the end of the proof, `N25.tammes25`.
- [LeanCode/N25/Ref.lean](LeanCode/N25/Ref.lean): the existence of the configuration $X$,
  `N25.exists_X`, from the general theorem `Tammes.RefK.Data.exists_ref` in
  [LeanCode/Tammes/Ref.lean](LeanCode/Tammes/Ref.lean).
- [LeanCode/Tammes/GeoMain.lean](LeanCode/Tammes/GeoMain.lean): the convex hull as a
  triangulation, `Tammes.exists_hull`.
- [LeanCode/Tammes/MainHull.lean](LeanCode/Tammes/MainHull.lean): the inequality for a
  triangulation, `Tammes.Shows.basic`.
  [LeanCode/Tammes/FaceCov.lean](LeanCode/Tammes/FaceCov.lean): the tables bound the functions of
  a side on the grid, `Tammes.FaceK.Tab.cov`.
- [LeanCode/N25/None.lean](LeanCode/N25/None.lean): no 26 points have distances of at least $d_0$
  (`N25.none26`). [LeanCode/N25/More.lean](LeanCode/N25/More.lean): every vertex has at most nine
  neighbours (`N25.lt_high`). [LeanCode/N25/Cases.lean](LeanCode/N25/Cases.lean): the five kinds
  of triangulations (`N25.cases`).
- [LeanCode/Tammes/GeoCliqueP.lean](LeanCode/Tammes/GeoCliqueP.lean): three vertices that are
  joined to each other are the corners of a triangle, `Tammes.IsHull.cliqueP`.
- [LeanCode/Tammes/StarPatch.lean](LeanCode/Tammes/StarPatch.lean): the lower bounds for the costs
  of the triangles at one vertex, at two neighbouring vertices, and at a vertex and its
  neighbours, `Tammes.Star.Hyp.L_ge`, `Tammes.Star.Hyp.D_ge` and `Tammes.Star.Hyp.R_ge`.
  [LeanCode/Tammes/StarSum.lean](LeanCode/Tammes/StarSum.lean): the combination of the bounds for
  all vertices (`Tammes.Star.sum_Ev`). `LeanCode/N25/Star26.lean` (written by `unpack.py`): the
  three prices of the vertices for the 70 solutions that are searched (`N25.Star.C00.s1`,
  `N25.Star.C00.s2`, `N25.Star.C00.s3` and so on), and the 21 solutions that do not occur
  (`N25.none`).
- [LeanCode/Tammes/CutPack.lean](LeanCode/Tammes/CutPack.lean) and
  [LeanCode/Tammes/CutAngle.lean](LeanCode/Tammes/CutAngle.lean): the two arguments for a part of
  a triangulation, `Tammes.Cut.pack` and `Tammes.Cut.angle`.
  [LeanCode/N25/Cuts.lean](LeanCode/N25/Cuts.lean): they never apply to a part of a triangulation
  that belongs to a configuration (`N25.nocuts`).
- [LeanCode/Tammes/BigUnit.lean](LeanCode/Tammes/BigUnit.lean): the search is sound
  (`Tammes.Big.W.unit_shut`). `N25.search` and `N25.search8`: its results for the first two kinds.
  [LeanCode/N25/Exc.lean](LeanCode/N25/Exc.lean) and
  [LeanCode/N25/Exc3.lean](LeanCode/N25/Exc3.lean): the results for the other three
  (`N25.search9`, `N25.search88`, `N25.search3`). The data of the searches are in the folder
  `LeanCode/N25/B`, which `unpack.py` writes.
- [LeanCode/Tammes/StarHub.lean](LeanCode/Tammes/StarHub.lean): the possible numbers of neighbours
  around a vertex with eight neighbours, `Tammes.Star.hub_words`.
  [LeanCode/Tammes/StarHubs.lean](LeanCode/Tammes/StarHubs.lean) and
  [LeanCode/Tammes/StarThreeGate.lean](LeanCode/Tammes/StarThreeGate.lean): the same for a vertex
  with nine neighbours and for a neighbour of a vertex with three (`Tammes.Star.hub_round`,
  `Tammes.Star.hub_three`).
- [LeanCode/Tammes/Cert.lean](LeanCode/Tammes/Cert.lean): a triangulation is excluded by one
  inequality (`Tammes.SOut.of_cert`).
  [LeanCode/Tammes/MainRun.lean](LeanCode/Tammes/MainRun.lean): the steps that shorten the
  intervals for the lengths of the edges (`Tammes.CertK.run_sound`).
  [LeanCode/Tammes/CertSplit.lean](LeanCode/Tammes/CertSplit.lean): the case distinctions
  (`Tammes.CertK.split_sound`). [LeanCode/Tammes/LocQuick.lean](LeanCode/Tammes/LocQuick.lean):
  the restrictions from the angle sums in a box (`Tammes.Loc.K.Frame.goes_quick7`).
  [LeanCode/Tammes/LocFlip.lean](LeanCode/Tammes/LocFlip.lean): the convexity at the diagonal of a
  flat quadrilateral (`Tammes.Loc.K.Frame.Is7.flat`).
- `LeanCode/N25/COut.lean` (written by `unpack.py`): the other triangulations are excluded
  (`N25.out`). [LeanCode/N25/Near.lean](LeanCode/N25/Near.lean): the triangulation of $X$ leads to
  the neighbourhood of $X$ (`N25.near`).
- [LeanCode/N25/Loc.lean](LeanCode/N25/Loc.lean): uniqueness in this neighbourhood,
  `N25.local_unique`, from the general theorem `Tammes.Loc.K.Inst.unique` in
  [LeanCode/Tammes/LocUnique.lean](LeanCode/Tammes/LocUnique.lean).
- [comparator.json](comparator.json): Comparator configuration for the theorem and its definitions
  in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase25.lean](Showcase25.lean) | The statement of the theorem, self-contained on the basis of Mathlib. |
| [Showcase25_WithProofs.lean](Showcase25_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the plan of the proof, the complete arguments, and the names of their Lean theorems. |
| [LeanCode](LeanCode) | The Lean code: the library `Tammes` with the definitions, the checkers and the theorems that do not depend on the number of points (318 modules), and the library `N25` with the 23 readable modules of the proof for 25 points. |
| [Certificates](Certificates) | The data of the certificates: 24,753 further Lean modules in 148 compressed files, 4677 MB together, for the tables of the functions of a side, the numbers of neighbours, the costs of the triangles, the search, the inequalities for single triangulations and the neighbourhood of the best configuration. |
| [unpack.py](unpack.py) | Writes the data of the certificates into `LeanCode/N25` and compares all modules with their SHA-256 values. |
| [Visualization](Visualization) | The animation above, an SVG file of 384 kB, and the program that writes it. |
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

`Showcase25.lean` produces one expected `sorry` warning. `Showcase25_WithProofs.lean` imports only
the parts of Mathlib that the library uses, because all of Mathlib and the modules of the proof
together are more files than Linux lets one process map by default (65,530, the value of
`vm.max_map_count`). `unpack.py` compares all modules with the SHA-256 values of
[Certificates/MANIFEST.sha256](Certificates/MANIFEST.sha256); it needs Python 3 and a C compiler
(`cc`, `gcc` or `clang`) and takes about an hour on twelve processors. `LEAN_NUM_THREADS` is the
number of modules that are compiled at a time.

A complete build on Linux compiles the 25,096 modules of this repository on top of Mathlib in
554.2 hours of CPU time, in 9.2 hours on a changing number of processors, and no process uses more
than 87.3 GB of memory; the largest part of this belongs to the compiled files of the other
modules, which the last modules of the proof map into memory. All modules were compiled from the
beginning in this way. The kernel of Lean, which checks every proof, is a part of this. After
that, `lake build` as given above ran to its end, the test of the axioms in
`Showcase25_WithProofs.lean` gave only the three standard axioms of Lean (`propext`,
`Classical.choice` and `Quot.sound`), and every compiled definition and theorem was the same term
as in the files with which the proof was first completed. The SHA-256 values of the modules were
equal to those of these files, with one exception: in `Tammes/GenText.lean`, which makes
definitions from stored texts, two lines were added, by which Lean writes no program code for
these definitions. A second pass of the compiled modules through the kernel with the program
`leanchecker` was not made for this case. These figures were measured on a computer cluster that
ran other jobs. The unpacked and compiled repository needs 133.0 GB of disk space, without
Mathlib.

## The reference proof

The Lean proof follows a computer-assisted proof of Lukas Liehr, which is in the folder `25` of
his repository [Tammes](https://github.com/lukasliehr/Tammes), together with the programs that
verify its certificates (revision `ecb97b2`). The plan of the proof is taken from there: the
inequality for a triangulation, with weights that take the convexity at the edges into account,
the reduction to finitely many triangulations, and the comparison near the best configuration. So
are the coordinates of the best configuration.

The computations were made anew for the kernel of Lean, and none of the programs of the reference
proof is used. The largest difference is the way to the triangulations. The reference proof
excludes most of its 72,367 patterns of the numbers of neighbours, and a program for the
generation of graphs lists all 11,363,085,156 triangulations that belong to the others. Here
prices and the two arguments for a part of a triangulation exclude most triangulations before they
are complete, and no list of all triangulations is needed. The separate search for the largest
term of every triangle is replaced by tables that are common to all triangles, and the steps in
the neighbourhood of the best configuration, with a Taylor expansion at the end, by comparisons of
the angle sums. All weights are new.
