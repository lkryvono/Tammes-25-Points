import N25.None.All

/-! # 25 points: no 26 points at this cutoff

Proved directly (N25/None/*): 27 points do not fit, a hull of 26 points has degrees 4 to 7, and prices together with a small search exclude it. The theorem for 26 points is not used. -/

namespace N25
open Tammes

theorem none26 : SNone 26 c0 := No26.none26

end N25
#print axioms N25.none26
