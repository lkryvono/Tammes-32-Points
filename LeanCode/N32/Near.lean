import N32.Ends
import N32.KB0

/-! # 32 points: the neighbourhood of the reference (worker D, written by work/d/next/last.py)

The tree of boxes `into0` (worker F, from worker X5's tree) ends in boxes of N32/Ends.lean. -/

namespace N32
open Tammes Tammes.CertK

theorem faces0 : triples 32 K0.F = faces := by decide +kernel
theorem near : ∀ c : ℝ, c ≤ 793616614871352 / 10 ^ 15 → SNear c0 c edges faces prod (11953 / 1000000) :=
  near_of K0.root (faces0 ▸ into0) (by decide +kernel)

end N32
#print axioms N32.near
