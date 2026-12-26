import Tammes.CodeBlocks
import Tammes.MainGrid
import N32.Base
import N32.CT16
import N32.PT32

/-! # The two tables of the single certificates (worker F, written by work/F/n32/genc.py) -/

namespace N32
open Tammes Tammes.CertK
theorem gr16 : Grid c0 17 T16.rows := T16.cov.grid (by norm_num)
theorem gr32 : Grid c0 33 T32.rows := T32.cov.grid (by norm_num)
end N32
