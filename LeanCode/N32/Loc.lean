import Tammes.LocCase
import N32.LocK
import N32.Main

/-! # 32 points: local uniqueness

A configuration with inner products at most `c` whose inner products on `edges` differ by at most `11953 / 1000000` from those of the reference (and with the same orientation of
the faces) is congruent to the reference. This is the field `unique` of `Rest32`. -/

namespace N32
open Tammes

theorem local_unique (c : ℝ) (X : Fin 32 → V) (H : IsX c X) : SUnique c X edges faces prod (11953 / 1000000) :=
  LocData.inst.unique_ref loc1 loc2 loc3 rfl H id (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocData.inst])

end N32
#print axioms N32.local_unique
