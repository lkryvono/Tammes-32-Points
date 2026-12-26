import Tammes.RefCase
import N32.RefData
import N32.Statement

/-! # 32 points: the reference configuration exists

Everything in `Tammes32` except the uniqueness. -/

namespace N32
open Tammes Tammes.RefK
open scoped RealInnerProductSpace

/-- `c`, `X` is the reference: near the table, inner product `c` exactly on the 66 contacts `refData.K`, less on all other pairs. -/
abbrev IsX (c : ℝ) (X : Fin 32 → V) : Prop := IsRef table refData.K [] 793616614871172 793616614871352 c X

theorem table_eq : ∀ (i : Fin 32) (m : Fin 3), table i m = at2 refData.T i m := by decide +kernel

theorem exists_X : ∃ (c : ℝ) (X : Fin 32 → V), IsX c X := refData.exists_ref refData_ok (N := 32) rfl table_eq

variable {c : ℝ} {X : Fin 32 → V}

theorem IsX.sepc (H : IsX c X) : Sep c X := IsRef.sepc H id (by decide)
theorem IsX.contacts (H : IsX c X) : {p : Fin 32 × Fin 32 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 66 :=
  IsRef.card H id (by decide) (by decide +kernel)

/-- the theorem follows from the uniqueness -/
theorem tammes32_of_unique (u : ∀ (c : ℝ) (X : Fin 32 → V), IsX c X → ∀ Y : Fin 32 → V, Sep c Y → Congruent Y X) : Tammes32 := by
  obtain ⟨c, X, H⟩ := exists_X
  exact ⟨c, X, by exact_mod_cast H.lo, by exact_mod_cast H.hi, H.sepc, H.tab, H.contacts, u c X H⟩

end N32
#print axioms N32.tammes32_of_unique
