import Tammes.GenShow
import Tammes.GenPrice
import Tammes.WideShow
import Tammes.WidePrice

/-! # The names of the two search engines

`Tammes.Gen` (rows of 16 bytes, at most 21 points: 15 to 18 and 20) and `Tammes.Wide` (rows of 32 bytes, at most 28 points: 19, 21, 22, 23) have equal definitions of the lists of maps, of the numbers of
the degrees, and of the images of a word. -/

namespace Tammes.Wide
open Hull27

theorem maps_eq (nv : ℕ) [NeZero nv] (HH k n : ℕ) : Gen.mapsFrom nv HH k n = Wide.mapsFrom nv HH k n := rfl
theorem counts_iff {nv : ℕ} (T : Atlas nv) (n : List ℕ) : Gen.Counts T n ↔ Wide.Counts T n := Iff.rfl
theorem imgs_eq (r : List ℕ) : Gen.imgs r = Wide.imgs r := rfl

end Tammes.Wide
