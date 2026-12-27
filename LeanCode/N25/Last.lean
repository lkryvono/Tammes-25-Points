import N25.Final
import N25.Near
import N25.Left
import N25.Left8
import N25.COut
import N25.CE

/-! # 25 points: what is open after the certificates (worker D)

The certificates exclude the triangulations of `left` and `left8`, and the triangulation of the reference leads to its neighbourhood, where the reference is the only configuration.
Open are only the two searches. -/

namespace N25
open Tammes Hull27

theorem tammes25_searches (search : SSearchD c0 4 7 (faces :: left)) (search8 : SSearch8 c0 left8) : Tammes25 :=
  tammes25_rest search search8 near out outE

end N25
#print axioms N25.tammes25_searches
