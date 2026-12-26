import N32.Star.Rows
import N32.Star.OppH
import N32.Opp
import Tammes.StarPrice4
import N32.Star.C00
import N32.Star.C01
import N32.Star.C02
import N32.Star.C03
import N32.Star.C04
import N32.Star.C05
import N32.Star.C06
import N32.Star.C11
import N32.Star.C12
import N32.Star.C13
import N32.Star.C14
import N32.Star.C15
import N32.Star.C16
import N32.Star.C17
import N32.Star.C22
import N32.Star.C23
import N32.Star.C24
import N32.Star.C25
import N32.Star.C26
import N32.Star.C27
import N32.Star.C34
import N32.Star.C35
import N32.Star.C36
import N32.Star.C37
import N32.Star.C38
import N32.Star.C39
import N32.Star.C46
import N32.Star.C47
import N32.Star.C48
import N32.Star.C49
import N32.Star.C50
import N32.Star.C59
import N32.Star.C60
import N32.Star.C61
import N32.Star.C62
import N32.Star.C63
import N32.Star.C72
import N32.Star.C73
import N32.Star.C74
import N32.Star.C75
import N32.Star.C86
import N32.Star.C87

/-! # The prices of the stars for 32 points (written by work/face/star/genglue.py)

For each class of numbers of degrees that is searched, `N32.Star.C<i>.s1`, `s2`, `s3`: the three tables `X1`, `X2`, `X3` of N32/Star/T<i>.lean are prices of stars (`StarsP`) for every hull.
`X1`: prices with parts of neighbouring stars (data of X4), `X2`, `X3`: shares of the tiles (data of X1). `none`: the prices exclude the other classes. -/

set_option maxRecDepth 100000
noncomputable section
namespace N32
open Tammes Tammes.Wide Tammes.Hull27 Tammes.Hull27.Atlas Tammes.CertK

theorem geo (Y : Fin 32 → V) (T : Atlas 32) (R g : Fin 32 → Fin 32 → ℝ) (s : Sep c0 Y) (H : IsHull T c0 Y R g) (cl : Clique T) : Tammes.Star.Geo c0 T := ⟨⟨Y, R, g, s, H⟩, cl⟩

namespace Star
theorem prices2 (T : Atlas 32) (G : Tammes.Star.Geo c0 T) : Prices4 T Opp.V (gM4 Q2) := by
  obtain ⟨⟨Y, R, g, s, H⟩, -⟩ := G
  have e : Opp.Q = Q2 := by decide +kernel
  rw [← e]; exact Opp.prices H s
def W3 (d : ℕ) : ℤ := 3 * OppH.V d
theorem prices3 (T : Atlas 32) (G : Tammes.Star.Geo c0 T) : Prices4 T W3 (gM4 Q3) := by
  obtain ⟨⟨Y, R, g, s, H⟩, -⟩ := G
  exact scale4 3 (OppH.prices H s) (fun i _ => by unfold W3; norm_num) (by decide +kernel)

theorem C00.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C00.X1 [0, 12, 20, 0] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C00.fin C00.words
theorem C00.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C00.X2 [0, 12, 20, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C00.sy2 C00.fc2 C00.sc2 (by decide +kernel)
theorem C00.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C00.X3 [0, 12, 20, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C00.sy3 C00.fc3 C00.sc3 (by decide +kernel)
theorem C01.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C01.X1 [0, 13, 18, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C01.fin C01.words
theorem C01.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C01.X2 [0, 13, 18, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C01.sy2 C01.fc2 C01.sc2 (by decide +kernel)
theorem C01.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C01.X3 [0, 13, 18, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C01.sy3 C01.fc3 C01.sc3 (by decide +kernel)
theorem C02.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C02.X1 [0, 14, 16, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C02.fin C02.words
theorem C02.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C02.X2 [0, 14, 16, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C02.sy2 C02.fc2 C02.sc2 (by decide +kernel)
theorem C02.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C02.X3 [0, 14, 16, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C02.sy3 C02.fc3 C02.sc3 (by decide +kernel)
theorem C03.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C03.X1 [0, 15, 14, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C03.fin C03.words
theorem C03.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C03.X2 [0, 15, 14, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C03.sy2 C03.fc2 C03.sc2 (by decide +kernel)
theorem C03.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C03.X3 [0, 15, 14, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C03.sy3 C03.fc3 C03.sc3 (by decide +kernel)
theorem C04.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C04.X1 [0, 16, 12, 4] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C04.fin C04.words
theorem C04.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C04.X2 [0, 16, 12, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C04.sy2 C04.fc2 C04.sc2 (by decide +kernel)
theorem C04.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C04.X3 [0, 16, 12, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C04.sy3 C04.fc3 C04.sc3 (by decide +kernel)
theorem C05.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C05.X1 [0, 17, 10, 5] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C05.fin C05.words
theorem C05.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C05.X2 [0, 17, 10, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C05.sy2 C05.fc2 C05.sc2 (by decide +kernel)
theorem C05.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C05.X3 [0, 17, 10, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C05.sy3 C05.fc3 C05.sc3 (by decide +kernel)
theorem C11.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C11.X1 [1, 10, 21, 0] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C11.fin C11.words
theorem C11.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C11.X2 [1, 10, 21, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C11.sy2 C11.fc2 C11.sc2 (by decide +kernel)
theorem C11.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C11.X3 [1, 10, 21, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C11.sy3 C11.fc3 C11.sc3 (by decide +kernel)
theorem C12.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C12.X1 [1, 11, 19, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C12.fin C12.words
theorem C12.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C12.X2 [1, 11, 19, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C12.sy2 C12.fc2 C12.sc2 (by decide +kernel)
theorem C12.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C12.X3 [1, 11, 19, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C12.sy3 C12.fc3 C12.sc3 (by decide +kernel)
theorem C13.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C13.X1 [1, 12, 17, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C13.fin C13.words
theorem C13.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C13.X2 [1, 12, 17, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C13.sy2 C13.fc2 C13.sc2 (by decide +kernel)
theorem C13.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C13.X3 [1, 12, 17, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C13.sy3 C13.fc3 C13.sc3 (by decide +kernel)
theorem C14.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C14.X1 [1, 13, 15, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C14.fin C14.words
theorem C14.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C14.X2 [1, 13, 15, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C14.sy2 C14.fc2 C14.sc2 (by decide +kernel)
theorem C14.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C14.X3 [1, 13, 15, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C14.sy3 C14.fc3 C14.sc3 (by decide +kernel)
theorem C15.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C15.X1 [1, 14, 13, 4] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C15.fin C15.words
theorem C15.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C15.X2 [1, 14, 13, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C15.sy2 C15.fc2 C15.sc2 (by decide +kernel)
theorem C15.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C15.X3 [1, 14, 13, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C15.sy3 C15.fc3 C15.sc3 (by decide +kernel)
theorem C16.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C16.X1 [1, 15, 11, 5] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C16.fin C16.words
theorem C16.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C16.X2 [1, 15, 11, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C16.sy2 C16.fc2 C16.sc2 (by decide +kernel)
theorem C16.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C16.X3 [1, 15, 11, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C16.sy3 C16.fc3 C16.sc3 (by decide +kernel)
theorem C22.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C22.X1 [2, 8, 22, 0] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C22.fin C22.words
theorem C22.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C22.X2 [2, 8, 22, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C22.sy2 C22.fc2 C22.sc2 (by decide +kernel)
theorem C22.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C22.X3 [2, 8, 22, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C22.sy3 C22.fc3 C22.sc3 (by decide +kernel)
theorem C23.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C23.X1 [2, 9, 20, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C23.fin C23.words
theorem C23.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C23.X2 [2, 9, 20, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C23.sy2 C23.fc2 C23.sc2 (by decide +kernel)
theorem C23.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C23.X3 [2, 9, 20, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C23.sy3 C23.fc3 C23.sc3 (by decide +kernel)
theorem C24.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C24.X1 [2, 10, 18, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C24.fin C24.words
theorem C24.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C24.X2 [2, 10, 18, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C24.sy2 C24.fc2 C24.sc2 (by decide +kernel)
theorem C24.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C24.X3 [2, 10, 18, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C24.sy3 C24.fc3 C24.sc3 (by decide +kernel)
theorem C25.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C25.X1 [2, 11, 16, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C25.fin C25.words
theorem C25.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C25.X2 [2, 11, 16, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C25.sy2 C25.fc2 C25.sc2 (by decide +kernel)
theorem C25.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C25.X3 [2, 11, 16, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C25.sy3 C25.fc3 C25.sc3 (by decide +kernel)
theorem C26.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C26.X1 [2, 12, 14, 4] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C26.fin C26.words
theorem C26.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C26.X2 [2, 12, 14, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C26.sy2 C26.fc2 C26.sc2 (by decide +kernel)
theorem C26.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C26.X3 [2, 12, 14, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C26.sy3 C26.fc3 C26.sc3 (by decide +kernel)
theorem C27.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C27.X1 [2, 13, 12, 5] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C27.fin C27.words
theorem C27.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C27.X2 [2, 13, 12, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C27.sy2 C27.fc2 C27.sc2 (by decide +kernel)
theorem C27.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C27.X3 [2, 13, 12, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C27.sy3 C27.fc3 C27.sc3 (by decide +kernel)
theorem C34.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C34.X1 [3, 6, 23, 0] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C34.fin C34.words
theorem C34.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C34.X2 [3, 6, 23, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C34.sy2 C34.fc2 C34.sc2 (by decide +kernel)
theorem C34.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C34.X3 [3, 6, 23, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C34.sy3 C34.fc3 C34.sc3 (by decide +kernel)
theorem C35.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C35.X1 [3, 7, 21, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C35.fin C35.words
theorem C35.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C35.X2 [3, 7, 21, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C35.sy2 C35.fc2 C35.sc2 (by decide +kernel)
theorem C35.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C35.X3 [3, 7, 21, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C35.sy3 C35.fc3 C35.sc3 (by decide +kernel)
theorem C36.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C36.X1 [3, 8, 19, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C36.fin C36.words
theorem C36.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C36.X2 [3, 8, 19, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C36.sy2 C36.fc2 C36.sc2 (by decide +kernel)
theorem C36.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C36.X3 [3, 8, 19, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C36.sy3 C36.fc3 C36.sc3 (by decide +kernel)
theorem C37.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C37.X1 [3, 9, 17, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C37.fin C37.words
theorem C37.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C37.X2 [3, 9, 17, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C37.sy2 C37.fc2 C37.sc2 (by decide +kernel)
theorem C37.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C37.X3 [3, 9, 17, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C37.sy3 C37.fc3 C37.sc3 (by decide +kernel)
theorem C38.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C38.X1 [3, 10, 15, 4] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C38.fin C38.words
theorem C38.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C38.X2 [3, 10, 15, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C38.sy2 C38.fc2 C38.sc2 (by decide +kernel)
theorem C38.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C38.X3 [3, 10, 15, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C38.sy3 C38.fc3 C38.sc3 (by decide +kernel)
theorem C48.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C48.X1 [4, 6, 20, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C48.fin C48.words
theorem C48.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C48.X2 [4, 6, 20, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C48.sy2 C48.fc2 C48.sc2 (by decide +kernel)
theorem C48.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C48.X3 [4, 6, 20, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C48.sy3 C48.fc3 C48.sc3 (by decide +kernel)
theorem C49.s1 : StarsP (Tammes.Star.Geo (nv := 32) c0) C49.X1 [4, 7, 18, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C49.fin C49.words
theorem C49.s2 : StarsP (Tammes.Star.Geo (nv := 32) c0) C49.X2 [4, 7, 18, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C49.sy2 C49.fc2 C49.sc2 (by decide +kernel)
theorem C49.s3 : StarsP (Tammes.Star.Geo (nv := 32) c0) C49.X3 [4, 7, 18, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C49.sy3 C49.fc3 C49.sc3 (by decide +kernel)
end Star

/-- the classes that are searched -/
def searched : List (List ℕ) := [[0, 12, 20, 0], [0, 13, 18, 1], [0, 14, 16, 2], [0, 15, 14, 3], [0, 16, 12, 4], [0, 17, 10, 5], [1, 10, 21, 0], [1, 11, 19, 1], [1, 12, 17, 2], [1, 13, 15, 3], [1, 14, 13, 4], [1, 15, 11, 5], [2, 8, 22, 0], [2, 9, 20, 1], [2, 10, 18, 2], [2, 11, 16, 3], [2, 12, 14, 4], [2, 13, 12, 5], [3, 6, 23, 0], [3, 7, 21, 1], [3, 8, 19, 2], [3, 9, 17, 3], [3, 10, 15, 4], [4, 6, 20, 2], [4, 7, 18, 3]]
/-- the classes that the prices of the stars exclude -/
def rest : List (List ℕ) := [[0, 18, 8, 6], [0, 19, 6, 7], [0, 20, 4, 8], [0, 21, 2, 9], [0, 22, 0, 10], [1, 16, 9, 6], [1, 17, 7, 7], [1, 18, 5, 8], [1, 19, 3, 9], [1, 20, 1, 10], [2, 14, 10, 6], [2, 15, 8, 7], [2, 16, 6, 8], [2, 17, 4, 9], [2, 18, 2, 10], [2, 19, 0, 11], [3, 11, 13, 5], [3, 12, 11, 6], [3, 13, 9, 7], [3, 14, 7, 8], [3, 15, 5, 9], [3, 16, 3, 10], [3, 17, 1, 11], [4, 4, 24, 0], [4, 5, 22, 1], [4, 8, 16, 4], [4, 9, 14, 5], [4, 10, 12, 6], [4, 11, 10, 7], [4, 12, 8, 8], [4, 13, 6, 9], [4, 14, 4, 10], [4, 15, 2, 11], [4, 16, 0, 12], [5, 2, 25, 0], [5, 3, 23, 1], [5, 4, 21, 2], [5, 5, 19, 3], [5, 6, 17, 4], [5, 7, 15, 5], [5, 8, 13, 6], [5, 9, 11, 7], [5, 10, 9, 8], [5, 11, 7, 9], [5, 12, 5, 10], [5, 13, 3, 11], [5, 14, 1, 12], [6, 0, 26, 0], [6, 1, 24, 1], [6, 2, 22, 2], [6, 3, 20, 3], [6, 4, 18, 4], [6, 5, 16, 5], [6, 6, 14, 6], [6, 7, 12, 7], [6, 8, 10, 8], [6, 9, 8, 9], [6, 10, 6, 10], [6, 11, 4, 11], [6, 12, 2, 12], [6, 13, 0, 13], [7, 0, 23, 2], [7, 1, 21, 3], [7, 2, 19, 4], [7, 3, 17, 5], [7, 4, 15, 6], [7, 5, 13, 7], [7, 6, 11, 8], [7, 7, 9, 9], [7, 8, 7, 10], [7, 9, 5, 11], [7, 10, 3, 12], [7, 11, 1, 13], [8, 0, 20, 4], [8, 1, 18, 5], [8, 2, 16, 6], [8, 3, 14, 7], [8, 4, 12, 8], [8, 5, 10, 9], [8, 6, 8, 10], [8, 7, 6, 11], [8, 8, 4, 12], [8, 9, 2, 13], [8, 10, 0, 14], [9, 0, 17, 6], [9, 1, 15, 7], [9, 2, 13, 8], [9, 3, 11, 9], [9, 4, 9, 10], [9, 5, 7, 11], [9, 6, 5, 12], [9, 7, 3, 13], [9, 8, 1, 14], [10, 0, 14, 8], [10, 1, 12, 9], [10, 2, 10, 10], [10, 3, 8, 11], [10, 4, 6, 12], [10, 5, 4, 13], [10, 6, 2, 14], [10, 7, 0, 15], [11, 0, 11, 10], [11, 1, 9, 11], [11, 2, 7, 12], [11, 3, 5, 13], [11, 4, 3, 14], [11, 5, 1, 15], [12, 0, 8, 12], [12, 1, 6, 13], [12, 2, 4, 14], [12, 3, 2, 15], [12, 4, 0, 16], [13, 0, 5, 14], [13, 1, 3, 15], [13, 2, 1, 16], [14, 0, 2, 16], [14, 1, 0, 17]]

theorem classes_all : ∀ a b c d, a + b + c + d = 32 → 2 * a + b = 12 + d → [a, b, c, d] ∈ searched ++ rest := by
  intro a b c d h1 h2
  have ha : a ≤ 14 := by omega
  have hd : d ≤ 17 := by omega
  obtain rfl : b = 12 + d - 2 * a := by omega
  obtain rfl : c = 32 - a - (12 + d - 2 * a) - d := by omega
  interval_cases a <;> interval_cases d <;> first | (exfalso; omega) | decide

/-- the prices of the stars exclude the other classes -/
theorem none : ∀ N ∈ rest, ∀ T : Atlas 32, T.Regular → (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → Counts T N → Tammes.Star.Geo c0 T → False := by
  intro N hN T r reg n G
  simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C06.fin rfl Star.C06.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 293353121) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 24142341) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C17.fin rfl Star.C17.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 147229813) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 270317284) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 1106504) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C39.fin rfl Star.C39.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 124193975) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C46.fin rfl Star.C46.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C47.fin rfl Star.C47.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C50.fin rfl Star.C50.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 247281446) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C59.fin rfl Star.C59.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C60.fin rfl Star.C60.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C61.fin rfl Star.C61.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C62.fin rfl Star.C62.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C63.fin rfl Star.C63.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 101158138) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C72.fin rfl Star.C72.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C73.fin rfl Star.C73.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C74.fin rfl Star.C74.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C75.fin rfl Star.C75.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 224245609) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C86.fin rfl Star.C86.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C87.fin rfl Star.C87.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 78122301) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G

end N32
end
