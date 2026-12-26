import N32.Last
import N32.More
import N32.Search

/-! # 32 points: the theorem from the two searches (worker D)

"No 33 points", the degrees and "every 3-cycle is a tile" are in N32/More, Pair, Degrees and Clique, everything behind the search in N32/Last.lean. -/

namespace N32
open Tammes

theorem tammes32_searches (search : SSearchD c0 4 7 (faces :: left)) (search8 : SSearch8 c0 left8) : Tammes32 :=
  tammes32_open none33 (both_searches search search8)

end N32
#print axioms N32.tammes32_searches
