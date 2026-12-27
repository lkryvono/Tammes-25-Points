import Tammes.LocCase
import N25.LocK
import N25.Main

/-! # 25 points: local uniqueness

A configuration with inner products at most `c` whose inner products on `edges` differ by at most `3913 / 1000000` from those of the reference (and with the same orientation of
the faces) is congruent to the reference. This is the field `unique` of `Rest25`. -/

namespace N25
open Tammes

theorem local_unique (c : ℝ) (X : Fin 25 → V) (H : IsX c X) : SUnique c X edges faces prod (3913 / 1000000) :=
  LocData.inst.unique_ref loc1 loc2 loc3 rfl H id (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocData.inst])

end N25
#print axioms N25.local_unique
