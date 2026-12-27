import N25.Last
import N25.B.All
import N25.B.Search8

/-! # 25 points: the theorem

`tammes25_searches` (N25/Last.lean) contains everything except the two searches; `search` (N25/B/All.lean) and `search8` (N25/B/Search8.lean) are these. -/

namespace N25

/-- **Tammes' problem for 25 points** -/
theorem tammes25 : Tammes25 := tammes25_searches search search8

end N25
#print axioms N25.tammes25
