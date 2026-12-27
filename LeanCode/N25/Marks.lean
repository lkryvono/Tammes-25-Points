import Tammes.DegCls
import N25.More

/-! # 25 points: not two vertices of degree 9, not 9 and 8, not three vertices of degree 8

Weights and prices by worker X1; written by work/d/next/two/cls.py (worker D). Labels: degree at most 5 | higher | marked. -/

namespace N25
open Tammes Tammes.CertK Hull27
set_option maxRecDepth 100000
variable {T : Atlas 25} {Y : Fin 25 → V} {R g : Fin 25 → Fin 25 → ℝ}

def m98 : TagData := .of [-127, -137, -192, -179] [-9392748, -10134703, -13050462, -12473948] [[0, 0, 9, 1], [0, 0, 25, 25], [0, 0, 0, 14], [0, 0, 0, 0]] [[0, 3, 6, 9], [0, 7, 0, 0], [0, 0, 0, 20], [0, 0, 0, 0]] 0 0
theorem m98_rows : ∀ r ∈ m98.rowsL true, Holds c0 r := rows_hold (by decide +kernel)
theorem m98_num : m98.NumL (9726728) (4395058) 4 9 := by decide +kernel

theorem no98 (H : IsHull T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 9) {a b : Fin 25} (ha : (T.nbr a).card = 9) (hb : (T.nbr b).card = 8) : a = b :=
  TagData.no_two m98 (TagData.of_sym ..) c0_lt_one m98_rows m98_num (by decide +kernel) H s deg ha hb

def m99 : TagData := .of [-43, -46, -64, -64] [-3180220, -3402892, -4382494, -4382494] [[0, 0, 3, 3], [0, 0, 8, 8], [0, 0, 5, 5], [0, 0, 0, 5]] [[0, 1, 2, 2], [0, 2, 0, 0], [0, 0, 8, 8], [0, 0, 0, 8]] 0 0
theorem m99_rows : ∀ r ∈ m99.rowsL true, Holds c0 r := rows_hold (by decide +kernel)
theorem m99_num : m99.NumL (3280926) (1475706) 4 9 := by decide +kernel

theorem no99 (H : IsHull T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 9) {a b : Fin 25} (ha : (T.nbr a).card = 9) (hb : (T.nbr b).card = 9) : a = b :=
  TagData.no_two m99 (TagData.of_sym ..) c0_lt_one m99_rows m99_num (by decide +kernel) H s deg ha hb

def m888 : TagData := .of [-276, -293, -400, 0] [-20412590, -21656020, -27738698, 0] [[0, 0, 15, 0], [0, 0, 52, 0], [0, 0, 96, 0], [0, 0, 0, 0]] [[0, 5, 14, 0], [0, 10, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] 0 0
theorem m888_rows : ∀ r ∈ m888.rowsL false, Holds c0 r := rows_hold (by decide +kernel)
theorem m888_num : m888.NumL (20873000) (9286080) 4 8 := by decide +kernel

theorem no888 (H : IsHull T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 8) {a b c : Fin 25} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ha : (T.nbr a).card = 8) (hb : (T.nbr b).card = 8)
    (hc : (T.nbr c).card = 8) : False :=
  TagData.no_three_big m888 (TagData.of_sym ..) c0_lt_one m888_rows m888_num (by decide +kernel) H s deg ab ac bc ha hb hc

end N25
#print axioms N25.no98
#print axioms N25.no99
#print axioms N25.no888
