import Tammes.GenBlocks
import N25.B.MapsE3
import N25.Base

/-! # The 70390 triangulations with 25 vertices that the search from a vertex of degree 8 leaves (written by work/C/n25/mkall25.py) -/

noncomputable section
namespace N25
open Tammes Tammes.Gen
/-- the number of triangulations with a vertex of degree 8 -/
abbrev nH8 : Nat := 70390
/-- the block `b` -/
abbrev HB8 : Nat → Nat := HBe3
/-- the triangulations with a vertex of degree 8 -/
def left8 : List (List (Triple 25)) := mapsB 25 HB8 0 nH8
end N25
end
