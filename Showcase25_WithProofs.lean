import Tammes.LeastDistance
import N25.Proof

/-!
# The Tammes problem for 25 points

The Tammes problem asks how `N` points have to be placed on the unit sphere of `ℝ³` so that the
least distance between two of the points is as large as possible. The distance is measured on the
sphere: it is the angle between the position vectors of the two points. This file states its
solution for `N = 25`: there is a best configuration, it is unique up to orthogonal
transformations and relabelling of the points, and its least distance is the angle
`41.634461259…°` (`tammes_25_points`).

The definitions and the statement are the same as in `Showcase25.lean`. The proof uses the theorem
`N25.tammes25` of the library, which says the same in terms of inner products;
`Tammes.LeastDistance` translates it into angular distances.

This file imports only those parts of Mathlib that the library uses. All of Mathlib and the more
than 25,000 modules of the proof for 25 points together would be more files than Linux lets one
process map by default (`vm.max_map_count`).
-/

noncomputable section

namespace Tammes25

/-! ## Configurations and their least distance -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Twenty-five points on the unit sphere. The points have the labels `0, …, 24`, and `Y i` is the
point with the label `i`. -/
def IsConfiguration (Y : Fin 25 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The distance of two points of the unit sphere, measured on the sphere: the angle between the
vectors `x` and `y`, in radians. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

/-- The least distance of a configuration: the smallest of the distances of two points with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastDistance (Y : Fin 25 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

/-- The points `Y i` and `Y j` touch each other: their distance is the least distance of the
configuration. -/
def IsContact (Y : Fin 25 → Point) (i j : Fin 25) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels. Here
`Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of the
orthogonal transformations, and `Equiv.Perm (Fin 25)` is the type of the permutations of the
labels `0, …, 24`. -/
def Congruent (Y Z : Fin 25 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 25)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration with the greatest possible least distance, and the configurations with
the same least distance are exactly its congruent copies. -/
def IsUniqueMaximizer (Z : Fin 25 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧ (leastDistance Y = leastDistance Z ↔ Congruent Y Z)

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The maximizer in decimals -/

/-- Twenty-five points with explicit decimal coordinates, which approximate the maximizer. The
coordinates are exact rational numbers, not floating-point numbers. Here `!₂[x, y, z]` is the
Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …, x₂₄]` is the family with the entries
`x₀, …, x₂₄`. -/
def X₀ : Fin 25 → Point :=
  ![!₂[-0.771703521428,  0.442720499132, -0.456587598019],
    !₂[ 0.502560062330, -0.135652508927,  0.853833578968],
    !₂[ 0.337449919075,  0.678314464481, -0.652699808023],
    !₂[ 0.533210720129,  0.836160607433,  0.128537023917],
    !₂[-0.147369943256,  0.255812137215, -0.955427783916],
    !₂[ 0.870962225964,  0.275947348641,  0.406543800497],
    !₂[-0.251540998564,  0.910094215149, -0.329326047548],
    !₂[-0.129750589721,  0.919574541225,  0.370873897164],
    !₂[-0.685177496585, -0.699813966643,  0.201970815379],
    !₂[-0.796184414864, -0.117145456318,  0.593605356774],
    !₂[-0.194125979542, -0.236606576053,  0.952014932780],
    !₂[-0.987719348780, -0.127141598663, -0.090804746214],
    !₂[ 0.324661196589,  0.547526055038,  0.771239474148],
    !₂[ 0.540322158484,  0.023683582239, -0.841124873597],
    !₂[-0.826940545017,  0.503959328387,  0.249387911372],
    !₂[ 0.875804448403,  0.380921321975, -0.296421177754],
    !₂[ 0.002065512936, -0.436826807055, -0.899543258712],
    !₂[-0.397429124470,  0.429677360252,  0.810819003915],
    !₂[ 0.177092555353, -0.981132029989, -0.077576842988],
    !₂[-0.085434988931, -0.821741450157,  0.563419782898],
    !₂[-0.404680583822, -0.799754766417, -0.443425234589],
    !₂[ 0.596498649282, -0.686927365867,  0.415114629262],
    !₂[-0.647405427298, -0.199035079728, -0.735697797837],
    !₂[ 0.961045937186, -0.274247904120, -0.034333565281],
    !₂[ 0.583368021445, -0.614479231894, -0.531128068479]]

/-- The 48 pairs of labels of points that touch each other in the maximizer, each with the smaller
label first. -/
def contacts : List (Fin 25 × Fin 25) :=
  [(0, 6), (0, 11), (0, 14), (0, 22), (1, 5), (1, 10), (1, 12), (1, 21), (2, 4), (2, 6), (2, 13),
   (2, 15), (3, 5), (3, 7), (3, 15), (4, 16), (4, 22), (5, 12), (5, 15), (5, 23), (6, 7), (7, 12),
   (7, 17), (8, 9), (8, 11), (8, 19), (8, 20), (9, 10), (9, 11), (9, 14), (9, 17), (10, 17),
   (10, 19), (13, 16), (13, 24), (14, 17), (15, 23), (16, 20), (16, 22), (16, 24), (18, 19),
   (18, 20), (18, 21), (18, 24), (19, 21), (20, 22), (21, 23), (23, 24)]

/-! ## Preparations for the proof -/

open Tammes.LeastDistance (degrees_between dist_eq_iff greatest least_congruent least_eq
  mem_list_of_card tableInner)

set_option maxHeartbeats 1000000 in
/-- The table of the library contains the same numbers, as integers with the unit `10⁻¹²`. -/
theorem X₀_eq (i : Fin 25) (k : Fin 3) : X₀ i k = (N25.table i k : ℝ) / 10 ^ 12 := by
  fin_cases i <;> fin_cases k <;> norm_num [X₀, N25.table]

/-- All pairs that are not in the list `contacts` have an inner product in the table that is
clearly smaller than the cosine of the least distance (integers with the unit `10⁻²⁴`). -/
theorem far : ∀ i j : Fin 25, i < j → (i, j) ∉ contacts →
    tableInner N25.table i j + 10 ^ 14 < 747398628577893 * 10 ^ 9 := by
  decide +kernel

/-! ## The main theorem -/

/-- **The Tammes problem for 25 points.** There is a configuration `X` with the following
properties.

* `X` is a configuration of 25 points on the unit sphere. No such configuration has a greater
  least distance, and a configuration `Y` has the same least distance exactly when it arises from
  `X` by an orthogonal transformation and a relabelling of the points.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹¹`. Here
  `i` runs through the labels `0, …, 24` of the points and `k` through the coordinates `0, 1, 2`.
* The least distance is `41.634461259…` degrees, and its cosine is equal to `0.747398628577993` up
  to `10⁻¹³`.
* Two points of `X` have the least distance exactly when their pair of labels is in the list
  `contacts` of 48 pairs. -/
theorem tammes_25_points :
    ∃ X : Fin 25 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      41.634461259 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 41.634461260 ∧
      |Real.cos (leastDistance X) - 0.747398628577993| ≤ 1 / 10 ^ 13 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  obtain ⟨c, X, lo, hi, sep, coord, card, unique⟩ := N25.tammes25
  -- the pairs with inner product `c` are those of the list
  have mem : ∀ i j, i < j → (inner ℝ (X i) (X j) = c ↔ (i, j) ∈ contacts) := fun i j h =>
    mem_list_of_card sep.1 coord (a := 747398628577893) (by push_cast; exact lo) card far h
  -- the least distance of `X` is `arccos c`
  have least : leastDistance X = Real.arccos c :=
    least_eq sep (a := 0) (b := 6) (by decide) ((mem 0 6 (by decide)).mpr (by decide))
  have h0 : -1 ≤ c := by linarith
  have h1 : c ≤ 1 := by linarith
  have cosine : Real.cos (leastDistance X) = c := by rw [least, Real.cos_arccos h0 h1]
  have degrees := degrees_between (d₁ := 41.634461259) (d₂ := 41.634461260)
    (r₁ := 0.7266584312696597) (r₂ := 0.7266584312785369) lo hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num [Tammes.LeastDistance.cosSum]) (by norm_num [Tammes.LeastDistance.cosSum])
  refine ⟨X, ⟨sep.1, fun Y hY => ?_⟩, fun i k => ?_, ?_, ?_, ?_, fun i j h => ?_⟩
  · exact greatest h0 h1 least unique
      (fun Y _ h => least_congruent h) (a := 0) (b := 6) (by decide) hY
  · rw [X₀_eq]; exact coord i k
  · rw [least]; exact degrees.1
  · rw [least]; exact degrees.2
  · rw [cosine]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [IsContact, least, ← mem i j h]
    exact dist_eq_iff h0 h1 (sep.1 i) (sep.1 j)

end Tammes25

end

#print axioms Tammes25.tammes_25_points
