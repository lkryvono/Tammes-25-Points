import Tammes.MainHull
import Tammes.RefCase
import N25.Statement

/-! # 25 points: the constants that all parts use

The number `c0`, the triangulation of the hull of the reference (positively oriented, in the numbering of the table) and its edges. Written by
work/d/next/first.py from the table of N25/Statement.lean. -/

namespace N25
open Tammes

/-- a rational number slightly above the interval of `c` -/
noncomputable def c0 : ℝ := 747400 / 1000000

theorem c0_nonneg : (0 : ℝ) ≤ c0 := by unfold c0; norm_num
theorem c0_lt_one : c0 < 1 := by unfold c0; norm_num
theorem c_le_c0 {c : ℝ} (h : c ≤ 747398628578093 / 10 ^ 15) : c ≤ c0 := h.trans (by unfold c0; norm_num)

/-- the 46 triangles of the hull of the reference -/
def faces : List (Triple 25) := [(0, 4, 22), (0, 6, 4), (0, 11, 14), (0, 14, 6), (0, 22, 11), (1, 5, 12), (1, 10, 19), (1, 12, 10), (1, 19, 21), (1, 21, 5),
  (2, 3, 15), (2, 4, 6), (2, 6, 3), (2, 13, 4), (2, 15, 13), (3, 5, 15), (3, 6, 7), (3, 7, 12), (3, 12, 5), (4, 13, 16),
  (4, 16, 22), (5, 21, 23), (5, 23, 15), (6, 14, 7), (7, 14, 17), (7, 17, 12), (8, 9, 11), (8, 11, 20), (8, 18, 19), (8, 19, 9),
  (8, 20, 18), (9, 10, 17), (9, 14, 11), (9, 17, 14), (9, 19, 10), (10, 12, 17), (11, 22, 20), (13, 15, 23), (13, 23, 24), (13, 24, 16),
  (16, 18, 20), (16, 20, 22), (16, 24, 18), (18, 21, 19), (18, 24, 21), (21, 24, 23)]

/-- its 69 edges -/
def edges : List (Fin 25 × Fin 25) := [(0, 4), (0, 6), (0, 11), (0, 14), (0, 22), (1, 5), (1, 10), (1, 12), (1, 19), (1, 21), (2, 3), (2, 4), (2, 6), (2, 13), (2, 15), (3, 5), (3, 6), (3, 7),
  (3, 12), (3, 15), (4, 6), (4, 13), (4, 16), (4, 22), (5, 12), (5, 15), (5, 21), (5, 23), (6, 7), (6, 14), (7, 12), (7, 14), (7, 17), (8, 9), (8, 11), (8, 18),
  (8, 19), (8, 20), (9, 10), (9, 11), (9, 14), (9, 17), (9, 19), (10, 12), (10, 17), (10, 19), (11, 14), (11, 20), (11, 22), (12, 17), (13, 15), (13, 16), (13, 23), (13, 24),
  (14, 17), (15, 23), (16, 18), (16, 20), (16, 22), (16, 24), (18, 19), (18, 20), (18, 21), (18, 24), (19, 21), (20, 22), (21, 23), (21, 24), (23, 24)]

/-- the inner products of the rounded table -/
noncomputable def prod (i j : Fin 25) : ℝ := (RefK.tp table i j : ℝ) / 10 ^ 24

end N25
