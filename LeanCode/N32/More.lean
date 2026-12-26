import Tammes.DegSat
import N32.T32
import N32.Base

/-! # 32 points: no 33 points, all degrees between 4 and 8

Written by work/E/mkcase2.py from the integers of worker X4 (work/d/next/stage/cert/work/x4/n32/pre.json). -/

namespace N32
open Tammes Tammes.CertK Hull27
set_option maxRecDepth 100000

/-- weights for "no 33 points" -/
def sat : SatQ := ⟨-241, -256, 16, 0, -17559939, -18663261, 18003248, 6565197⟩
/-- a vertex of degree 3 -/
def low : TagData := .of [-158, -246, -241, -256] [-8866074, -17941042, -17566487, -18658349] [[0, 0], [0, 33, 3, 11], [0, 0, 0, 8], [0, 0, 0, 16]] [[0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] (-21) (1064607)
/-- a vertex of degree at least 9 -/
def high : TagData := .of [-256, -199, -195, -207] [-18036903, -14496277, -14213547, -15084218] [[0, 21], [0, 5, 2, 9], [0, 0, 0, 7], [0, 0, 0, 13]] [[0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] (0) (0)
/-- sum of the angles, two bounds for one angle -/
def geoRows : List Row := [((-1, 0, 0, 0), (-1, 0, 0, 0), (-1, 0, 0, 0), -109335), ((-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), -36436),
  ((-1000, 0, 0, 242), (-1000, 0, 0, 0), (0, 0, 0, 0), -1682542)]

theorem small32 : small 33 T32.rows = true := by decide +kernel
theorem idx33 : (idx 33).length = lanes 33 := by decide +kernel
theorem grid32 : Grid c0 33 T32.rows := fun f0 f1 f2 M a b c d e f h => Tammes.Grid.Cov.grid T32.cov (by norm_num) f0 f1 f2 M a b c d e f h
theorem rows_ok : rowsOK (tbOf 33 T32.rows) (sat.rows ++ (low.rows ++ (high.rows1 ++ geoRows))) = true := by decide +kernel
theorem holds : ∀ r ∈ sat.rows ++ (low.rows ++ (high.rows1 ++ geoRows)), Holds c0 r := rows_sound grid32 (small_sound small32) (tbOf_ok idx33 (small_sound small32)) rows_ok

/-- **`T(33) < d₀`** -/
theorem none33 : ∀ X : Fin 33 → V, ¬ Sep c0 X :=
  sat.none c0_nonneg c0_lt_one (fun r h => holds r (List.mem_append_left _ h)) (by decide +kernel)

variable {T : Atlas 32} {Y : Fin 32 → V} {R g : Fin 32 → Fin 32 → ℝ}

theorem four_le (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 32) : 4 ≤ (T.nbr v).card :=
  four_le_of_data low (TagData.of_sym ..) c0_lt_one (fun r h => holds r (List.mem_append_right _ (List.mem_append_left _ h))) (lam := 17941042) (mU := 6349632) (m := 6535725)
    (by norm_num) (by decide +kernel) H s v

theorem le_eight (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 32) : (T.nbr v).card ≤ 8 :=
  Nat.lt_succ_iff.mp (lt_of_data high (TagData.of_sym ..) c0_lt_one (fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))))
    (lam := 14496277) (mU := 5034461) (m := 5267908) (k0 := 9) (by decide +kernel) H s v)

theorem geo_ok : ∀ r ∈ geoRows, Holds c0 r := fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h)))

end N32
