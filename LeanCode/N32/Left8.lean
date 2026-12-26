import Tammes.CodeBlocks
import N32.Maps8
import N32.Base

/-! # The 857 triangulations with 32 vertices, one of degree 8, that the search leaves (worker F, written by work/F/n32/genc.py) -/

noncomputable section
namespace N32
open Tammes Tammes.CertK
/-- the triangulations with a vertex of degree 8 -/
def left8 : List (List (Triple 32)) := codesB 32 HB8 0 (nH8 - 0)
end N32
end
