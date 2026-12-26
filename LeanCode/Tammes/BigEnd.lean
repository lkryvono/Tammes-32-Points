import Tammes.BigEndK
import Tammes.BigCol
import Tammes.BigState
import Tammes.GenBlocks
import Tammes.WideShow

/-! # The tests of the finished states are correct, up to 31 labels

`never_JB`: if the prices hold for `T` and if neither `T` nor its mirror image is one of the maps of the list `HB`, then no finished state that the test `JB` accepts is `T`. -/

noncomputable section
open Finset
namespace Tammes.Big.W
open Hull27 Hull27.Atlas CertK
open Tammes.Wide (lb symQ qf and_iff fc hullAt mapOf Fit Labs colF)
variable {nv : ℕ} {T : Atlas nv} {w : ℕ} {φ : ℕ → Fin nv}

theorem _root_.Tammes.Big.Shape.map3 (F : Shape T w φ) : FinCol.Map3 T (fun p => Nat.land (Nat.shiftRight w p) 255) φ where
  inj := F.inj
  onto := F.onto
  edge x y hx hy := by
    show _ ↔ Nat.land (Nat.shiftRight w (32 * (8 * y) + 8 * x)) 255 ≠ 0
    rw [show 32 * (8 * y) + 8 * x = 8 * (32 * y + x) by ring, Wide.by_eq]; exact F.edge x y hx hy
  tri x y hx hy h := by
    have h : Nat.land (Nat.shiftRight w (32 * (8 * y) + 8 * x)) 255 ≠ 0 := h
    show ∃ z, lb nv z ∧ Nat.land (Nat.shiftRight w (32 * (8 * y) + 8 * x)) 255 = 8 * z ∧ _
    rw [show 32 * (8 * y) + 8 * x = 8 * (32 * y + x) by ring, Wide.by_eq] at h ⊢; exact F.tri x y hx hy h

theorem faceF_eq (Q c w : ℕ) : Wide.faceF Q c w = FinCol.faceG (fun p => Nat.land (Nat.shiftRight w p) 255) (fun F => 8 * (Nat.land F 31 + 1)) (fun F => Nat.land (Nat.shiftRight F 2) 248) Q c := by
  funext k F m s
  unfold Wide.faceF Wide.faceF1 Wide.faceF2 FinCol.faceG
  rw [Wide.bsel, Wide.bsel]
  simp only [show ∀ a b, (Nat.blt a b = true) = (a < b) from fun a b => Nat.ble_eq]
  unfold Wide.tileF
  rw [Wide.bsel]
  simp only [show ∀ a b, (Nat.blt a b = true) = (a < b) from fun a b => Nat.ble_eq]
  rfl

/-- the colour test never accepts `T` -/
theorem colF_no {Q VN c F : ℕ} {V : ℕ → ℤ} (n28 : nv ≤ 31) (r : T.Regular) (sy : symQ Q = true) (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (pr : Prices4 T V (gM4 Q))
    (h : colF nv Q VN c F w = true) (S : Shape T w φ) : False := by
  unfold Wide.colF Wide.facesF at h
  rw [faceF_eq] at h
  exact FinCol.no_col (c := c) (by omega) S.map3 pr r sy hV (fun F => ⟨_, Nat.le_add_left 1 _, rfl⟩) (fun F => ⟨_, Wide.fld248 F⟩) FinCol.ltV_false h

variable [NeZero nv] {HB : ℕ → ℕ} {nH : ℕ}
/-- the maps of the list are good: labels and different darts -/
def GoodB (nv : ℕ) (HB : ℕ → ℕ) (nH : ℕ) : Prop := ∀ k < nH, Labs nv (Gen.hullB nv HB k) ∧ Wide.darts (8 * nv) (fc nv) (Gen.hullB nv HB k) 0 = true

/-- **The test of the ends for the class.** -/
theorem never_JB {Q VN : ℕ} {V : ℕ → ℤ} (n28 : nv ≤ 31) (n4 : 4 ≤ nv) (r : T.Regular) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (sy : symQ Q = true)
    (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (pr : Prices4 T V (gM4 Q)) (good : GoodB nv HB nH)
    (no : ∀ k < nH, ∀ σ, ¬Shows T σ (mapOf nv (Gen.hullB nv HB k)) ∧ ¬Shows T.flip σ (mapOf nv (Gen.hullB nv HB k))) : Never (JB nv Q VN HB nH) T := by
  intro d w φ h S
  match d, h with
  | [], h => exact absurd h (by simp [JB])
  | [_], h => exact absurd h (by simp [JB])
  | [c, F], h => exact colF_no n28 r sy hV pr h S
  | [_, _, _], h => exact absurd h (by simp [JB, hullJB])
  | [m, P, Q', k], h =>
    obtain ⟨h1, h2⟩ := and_iff.mp h
    obtain ⟨h2, h3⟩ := and_iff.mp h2
    have hk : k < nH := Nat.ble_eq.mp h1
    obtain ⟨lb, dt⟩ := good k hk
    cases c : Nat.beq m 0 <;> rw [c] at h3
    · obtain ⟨σ, h⟩ := Wide.shows_of (Wide.flip_regular r r.pure) deg n4 lb dt (mir_ok r S lb h2 h3)
      exact (no k hk σ).2 (Wide.flip_eq r ▸ h)
    · obtain ⟨σ, h⟩ := Wide.shows_of r deg n4 lb dt (hull_ok S lb h2 h3)
      exact (no k hk σ).1 h
  | _ :: _ :: _ :: _ :: _ :: _, h => exact absurd h (by simp [JB, hullJB])

/-- **The test of the ends for the class, for `T` and for its mirror image.** -/
theorem never_JB2 {Q VN : ℕ} {V : ℕ → ℤ} (n28 : nv ≤ 31) (n4 : 4 ≤ nv) (r : T.Regular) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (sy : symQ Q = true)
    (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (pr : Prices4 T V (gM4 Q)) (good : GoodB nv HB nH)
    (no : ∀ k < nH, ∀ σ, ¬Shows T σ (mapOf nv (Gen.hullB nv HB k)) ∧ ¬Shows T.flip σ (mapOf nv (Gen.hullB nv HB k))) :
    Never (JB nv Q VN HB nH) T ∧ Never (JB nv Q VN HB nH) (Wide.flip T) :=
  ⟨never_JB n28 n4 r deg sy hV pr good no, never_JB n28 n4 (Wide.flip_regular r r.pure) deg sy hV (Wide.prices_flip r sy pr) good fun k hk σ => by
    rw [Wide.flip_eq r]; exact ⟨(no k hk σ).2, (no k hk σ).1⟩⟩

end Tammes.Big.W
