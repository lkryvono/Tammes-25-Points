import N25.Le0E
import N25.KB0

/-! # 25 points: the triangulation of the reference leads to its neighbourhood (worker D; tree of worker F) -/

namespace N25
open Tammes Tammes.CertK

theorem faces0 : triples 25 K0.F = faces := by decide +kernel
theorem near : ∀ c : ℝ, c ≤ 747398628578093 / 10 ^ 15 → SNear c0 c edges faces prod (3913 / 1000000) := fun c hc =>
  have cc : c ≤ Le0.chi := hc.trans (by unfold Le0.chi; norm_num)
  Tammes.Loc.K.near_of_into' c0_lt_one (CertK.Same.refl _) K0.root (faces0 ▸ into0) (c_le_c0 hc) fun B hB Y σ s r => Le0.leaves_good (by decide +kernel) B hB Y σ r (s.mono cc)

end N25
#print axioms N25.near
