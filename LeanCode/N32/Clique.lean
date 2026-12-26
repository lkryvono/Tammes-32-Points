import Tammes.GeoCliqueP
import N32.More

/-! # 32 points: every 3-cycle of edges is a tile (worker D; with the version of the criterion for `1 / 2 ≤ c0 ^ 2`) -/

namespace N32
open Tammes Tammes.CertK Hull27

theorem cliqueNum : CliqueNumP c0 (((36436 : ℤ) : ℝ) / (65536 * ((1 : ℤ) : ℝ))) := by
  constructor <;> norm_num [c0]

variable {T : Atlas 32} {Y : Fin 32 → V} {R g : Fin 32 → Fin 32 → ℝ}

/-- no separating triangles -/
theorem clique (H : IsHull T c0 Y R g) (s : Sep c0 Y) : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x := by
  have h := geo_ok
  simp only [geoRows, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Holds] at h
  exact H.cliqueP s (four_le H s) (CliqueTiles.of (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1 h.2.1 h.2.2) cliqueNum

end N32
#print axioms N32.clique
