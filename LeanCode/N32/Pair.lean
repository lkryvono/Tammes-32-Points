import Tammes.DegPair
import N32.More

/-! # 32 points: at most one vertex of degree 8

Written by work/E/mkpair.py from the integers of worker X4 (work/d/next/stage/cert/work/x4/n32/marks88.json). -/

namespace N32
open Tammes Tammes.CertK Hull27
set_option maxRecDepth 100000

/-- two vertices of degree 8 (label 0), other vertices of degree at most 5 (label 1) or at least 6 (label 2) -/
def pair : TagData := .of [-350, -269, -286] [-24352566, -19607408, -20850525] [[42, 0, 40], [0, 0, 0], [0, 0, 0]] [[18, 15, 0], [0, 0, 5], [0, 0, 17]] 0 0

theorem pair_ok : rowsOK (tbOf 33 T32.rows) pair.rows2 = true := by decide +kernel
theorem pair_holds : ∀ r ∈ pair.rows2, Holds c0 r := rows_sound grid32 (small_sound small32) (tbOf_ok idx33 (small_sound small32)) pair_ok

variable {T : Atlas 32} {Y : Fin 32 → V} {R g : Fin 32 → Fin 32 → ℝ}

theorem one_eight (H : IsHull T c0 Y R g) (s : Sep c0 Y) {a b : Fin 32} (ha : (T.nbr a).card = 8) (hb : (T.nbr b).card = 8) : a = b :=
  no_pair pair (TagData.of_sym ..) c0_lt_one pair_holds (lam := 20065940) (m := 7335534) (by decide +kernel) H s (le_eight H s) ha hb

end N32
