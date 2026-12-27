import Tammes.GenBlocks
import N25.Maps
import N25.Base

/-! # The 340150 triangulations with 25 vertices that the search leaves (written by work/C/n25/mkall25.py)

Number 0 is the triangulation `N25.faces` of the reference. The others are to be excluded one by one. -/

set_option maxRecDepth 100000
noncomputable section
namespace N25
open Tammes Tammes.Gen

/-- the triangulations 1 to 340149 -/
def left : List (List (Triple 25)) := mapsB 25 HB 1 (nH - 1)
theorem map0 : mapOf 25 (hullB 25 HB 0) = faces := by decide +kernel
theorem all_maps : mapsB 25 HB 0 nH = faces :: left := mapsB_cons map0

end N25
end
