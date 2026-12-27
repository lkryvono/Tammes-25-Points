import N25.Main
import N25.None
import N25.Loc
import N25.Exc
import N25.Exc3
import N25.Oct.Out
import N25.Oct3.Out

/-! # 25 points: the last step

Open are the two searches (degrees 4 to 7; one vertex of degree 8), the exclusion of the triangulations that they leave, and `near`: the triangulation of the best configuration leads to its neighbourhood.
"No 26 points" (N25/None.lean), the searches for the exceptional degrees (one 9, two 8s, one 3) and local uniqueness are proved. -/

namespace N25
open Tammes Hull27

theorem tammes25_rest {L L8 : List (List (Triple 25))} (search : SSearchD c0 4 7 (faces :: L)) (search8 : SSearch8 c0 L8)
    (near : ∀ c : ℝ, c ≤ 747398628578093 / 10 ^ 15 → SNear c0 c edges faces prod (3913 / 1000000)) (out : ∀ l ∈ L, SOut c0 l) (out8 : ∀ l ∈ L8, SOut c0 l) : Tammes25 :=
  Rest25.tammes25 (left := L ++ (L8 ++ (Oct.left ++ (Oct.left ++ Oct3.left)))) (del := 3913 / 1000000)
    { none := none26
      search := all_searches search search8 search9 search88 search3
      out := fun l hl => by
        rcases List.mem_append.mp hl with h | h
        · exact out l h
        rcases List.mem_append.mp h with h | h
        · exact out8 l h
        rcases List.mem_append.mp h with h | h
        · exact Oct.out l h
        rcases List.mem_append.mp h with h | h
        · exact Oct.out l h
        · exact Oct3.out l h
      near := near
      unique := local_unique }

end N25
#print axioms N25.tammes25_rest
