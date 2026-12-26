import Tammes.LocBoxK

/-! A leaf in several parts: the state after a part is inside the start of the next one (Init only). -/

namespace Tammes.Loc.K
def within (next st : List Iv) : Bool := subs next st
end Tammes.Loc.K
