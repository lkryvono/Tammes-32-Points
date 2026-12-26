import Tammes.GenCheck

/-! # A long list of triangulations in blocks of 128 maps: definitions for the kernel (worker F), Init only

One number for 60,000 maps with 30 vertices has 10 MB, and `hullAt` shifts it once for every map. Here the list is a function `HB`: the number `HB b` holds the
maps `128 b, …, 128 b + 127`, in the same bytes as before. `HB` should be a definition by comparisons, so that `HB b` costs a few steps only. -/

namespace Tammes.Gen

/-- the hull with the number `k` of a list in blocks -/
def hullB (nv : Nat) (HB : Nat → Nat) (k : Nat) : Nat := hullAt (Nat.mul 24 (fc nv)) (HB (Nat.shiftRight k 7)) (Nat.land k 127)

end Tammes.Gen
