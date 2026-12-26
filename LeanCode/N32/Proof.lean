import N32.Final
import N32.B.All
import N32.B.Search8

/-! # 32 points: the theorem

`tammes32_searches` (N32/Final.lean) contains everything except the two searches; `search` (N32/B/All.lean) and `search8` (N32/B/Search8.lean) are these. -/

namespace N32

/-- **Tammes' problem for 32 points** -/
theorem tammes32 : Tammes32 := tammes32_searches search search8

end N32
#print axioms N32.tammes32
