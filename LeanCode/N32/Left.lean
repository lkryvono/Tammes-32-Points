import Tammes.CodeBlocks
import N32.Maps
import N32.Base

/-! # The 35465 triangulations with 32 vertices that the search leaves, and 857 with a vertex of degree 8 (worker F, written by work/F/n32/genc.py)

Number 0 is the triangulation `N32.faces` of the reference. The others are to be excluded one by one. -/

set_option maxRecDepth 100000
noncomputable section
namespace N32
open Tammes Tammes.CertK

/-- the triangulations 1 to 35464 -/
def left : List (List (Triple 32)) := codesB 32 HB 1 (nH - 1)
theorem map0 : triples 32 (codeB 32 HB 0) = faces := by decide +kernel
theorem all_maps : codesB 32 HB 0 nH = faces :: left := codesB_cons map0

end N32
end
