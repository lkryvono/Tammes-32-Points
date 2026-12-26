import N32.Main
import N32.Loc
import N32.Near
import N32.COut
import N32.CE

/-! # 32 points: what is open after the certificates (worker D)

The certificates exclude the triangulations of `left` and `left8`, the triangulation of the reference leads to its neighbourhood, and there the reference is the only configuration. Open are only
"no 33 points" and the search. -/

namespace N32
open Tammes

theorem rest32 (none : SNone 33 c0) (search : SSearch c0 ((faces :: left) ++ left8)) : Rest32 (left ++ left8) (11953 / 1000000) where
  none := none
  search := search
  out l h := (List.mem_append.mp h).elim (out l) (outE l)
  near := near
  unique := local_unique

theorem tammes32_open (none : SNone 33 c0) (search : SSearch c0 ((faces :: left) ++ left8)) : Tammes32 := (rest32 none search).tammes32

end N32
#print axioms N32.tammes32_open
