import Tammes.BiggCuts
import N32.CG16
import N32.CG32
import N32.Star.Rows
import N32.Star.Bud

/-! # The cuts of the search of 32 are sound (worker E)

`N32.K`: the test of a cut in the kernel with the tables of 32: PACK with the lower bounds `Star.VF` and the budget 5408741333 of the first cost, ANGLE with the grids of 16 and 32 parts.
It never applies to a part of the triangulation of a hull or of its mirror image. -/

noncomputable section
namespace N32
open Tammes Tammes.Big.C.L32 Hull27.Atlas

abbrev K : List ℕ → ℕ → Bool := cutK Star.VF 32 5408741333 CG16.G CG32.G

theorem nocuts {T : Hull27.Atlas 32} (I : Tammes.Star.Geo c0 T) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) :
    Tammes.Bigg.W.NoCut K T ∧ Tammes.Bigg.W.NoCut K (Tammes.Wide.flip T) :=
  Tammes.Big.C.L32.nocuts (by unfold c0; norm_num) (by unfold c0; norm_num) Star.rowsF Star.budF CG16.ok CG32.ok I reg
end N32
end
