import Tammes.MainCases
import Tammes.GeoMain
import N25.Ref
import N25.Base

/-! # 25 points: the main theorem from the open statements

`Rest25`: what has to be proved. The existence of the reference is in N25/Ref.lean. -/

namespace N25
open Tammes Hull27
open scoped RealInnerProductSpace

/-- The open statements. `left`: the triangulations that the search leaves besides `faces`; `del`: size of the neighbourhood, in inner products of `edges`. -/
structure Rest25 (left : List (List (Triple 25))) (del : ℝ) : Prop where
  /-- no 26 points -/
  none : SNone 26 c0
  /-- C: the search -/
  search : SSearch c0 (faces :: left)
  /-- F: certificates of the triangulations that are left -/
  out : ∀ l ∈ left, SOut c0 l
  /-- F: from the triangulation of the reference to its neighbourhood -/
  near : ∀ c : ℝ, c ≤ 747398628578093 / 10 ^ 15 → SNear c0 c edges faces prod del
  /-- D: local uniqueness -/
  unique : ∀ (c : ℝ) (X : Fin 25 → V), IsX c X → SUnique c X edges faces prod del

/-- **The main theorem from the open statements.** -/
theorem Rest25.tammes25 {left : List (List (Triple 25))} {del : ℝ} (H : Rest25 left del) : Tammes25 := by
  refine tammes25_of_unique fun c X h Y hY => ?_
  have hi : c ≤ 747398628578093 / 10 ^ 15 := by exact_mod_cast h.hi
  refine end_of_cases (G := fun Y => Congruent Y X) H.none (exists_hull.hull c0_nonneg c0_lt_one) H.search (fun M hM => ?_) (c_le_c0 hi) hY
  rcases List.mem_cons.mp hM with rfl | hM
  · exact (H.near c hi).nears.toEnd (fun p hp Y s n => by
        obtain rfl := List.mem_singleton.mp hp
        exact H.unique c X h Y s n) fun _ _ h => h.of_comp
  · exact (H.out M hM).toEnd (c_le_c0 hi)

end N25
#print axioms N25.Rest25.tammes25
