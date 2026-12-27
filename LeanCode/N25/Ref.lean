import Tammes.RefCase
import N25.RefData
import N25.Statement

/-! # 25 points: the reference configuration exists

Everything in `Tammes25` except the uniqueness. -/

namespace N25
open Tammes Tammes.RefK
open scoped RealInnerProductSpace

/-- `c`, `X` is the reference: near the table, inner product `c` exactly on the 48 contacts `refData.K`, less on all other pairs. -/
abbrev IsX (c : ℝ) (X : Fin 25 → V) : Prop := IsRef table refData.K [] 747398628577893 747398628578093 c X

theorem table_eq : ∀ (i : Fin 25) (m : Fin 3), table i m = at2 refData.T i m := by decide +kernel

theorem exists_X : ∃ (c : ℝ) (X : Fin 25 → V), IsX c X := refData.exists_ref refData_ok (N := 25) rfl table_eq

variable {c : ℝ} {X : Fin 25 → V}

theorem IsX.sepc (H : IsX c X) : Sep c X := IsRef.sepc H id (by decide)
theorem IsX.contacts (H : IsX c X) : {p : Fin 25 × Fin 25 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 48 :=
  IsRef.card H id (by decide) (by decide +kernel)

/-- the theorem follows from the uniqueness -/
theorem tammes25_of_unique (u : ∀ (c : ℝ) (X : Fin 25 → V), IsX c X → ∀ Y : Fin 25 → V, Sep c Y → Congruent Y X) : Tammes25 := by
  obtain ⟨c, X, H⟩ := exists_X
  exact ⟨c, X, by exact_mod_cast H.lo, by exact_mod_cast H.hi, H.sepc, H.tab, H.contacts, u c X H⟩

end N25
#print axioms N25.tammes25_of_unique
