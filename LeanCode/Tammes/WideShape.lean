import Tammes.WideStar
import Tammes.WideTab

/-! # Finished states: the triangulation in terms of the number of the state

`Shape T w φ`: under the labelling `φ` the number `w` of a finished state is the whole triangulation `T`. The bytes of `w`:
`w[32 y + x] = 8 z` if `x y z` is a face of `T` (0 if `x y` is no edge), `w[928 + x] = 192 + 8 h` where `h` is the degree of `x`,
and `w[x]` is the same number, or 0. -/

noncomputable section
open Finset
namespace Tammes.Wide
variable {nv : ℕ}
open Hull27 Hull27.Atlas

variable {T : Atlas nv} {s : Fin nv → ℕ} {C : Cls} {w b : ℕ} {φ : ℕ → Fin nv} {x y z : ℕ}

def lb (nv x : ℕ) : Prop := 1 ≤ x ∧ x ≤ nv

structure Shape (T : Atlas nv) (w : ℕ) (φ : ℕ → Fin nv) : Prop where
  inj : ∀ x y, lb nv x → lb nv y → φ x = φ y → x = y
  onto : ∀ v, ∃ x, lb nv x ∧ φ x = v
  edge : ∀ x y, lb nv x → lb nv y → (T.edge (φ x) (φ y) ↔ byt w (32 * y + x) ≠ 0)
  tri : ∀ x y, lb nv x → lb nv y → byt w (32 * y + x) ≠ 0 → ∃ z, lb nv z ∧ byt w (32 * y + x) = 8 * z ∧ T.Tri (φ x) (φ y) (φ z)
  out : ∀ x y, x ≤ 31 → ¬lb nv x → lb nv y → byt w (32 * y + x) = 0
  deg : ∀ x, lb nv x → byt w (928 + x) = 192 + 8 * deg T (φ x)
  lab : ∀ x, lb nv x → byt w x = 0 ∨ byt w x = 192 + 8 * Wide.deg T (φ x)

/-- A finished state is the whole triangulation. -/
theorem St.shape (X : Ctx T s C) (S : St T s w b []) : ∃ φ, Shape T w φ := by
  obtain ⟨V, φ, Hs, R, En, h⟩ := S
  obtain rfl : Hs = [] := by simpa using h.symm
  obtain ⟨n27, on, ed, tn⟩ := R.done X.ht X.conn En.n1
  have id : ∀ x, lb nv x → V.id x := fun x h => ⟨h.1, by have := h.2; omega⟩
  have n28 := X.n28
  have third : ∀ x y, lb nv x → lb nv y → byt w (32 * y + x) = 8 * V.τ x y := fun x y hx hy => En.third x y (by have := hx.2; omega) hy.1 (hy.2.trans n28)
  refine ⟨φ, fun x y hx hy => R.map.inj x y (id x hx) (id y hy), fun v => ?_, fun x y hx hy => ?_, fun x y hx hy h => ?_, fun x y hx nx hy => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨x, i, h⟩ := on v
    exact ⟨x, ⟨i.1, by have := i.2; omega⟩, h⟩
  · rw [ed x y (id x hx) (id y hy), third x y hx hy]; omega
  · rw [third x y hx hy] at h ⊢
    have nz : V.τ x y ≠ 0 := by omega
    have i := (R.map.dom x y nz).2.2
    obtain ⟨z, t⟩ := X.pure _ _ (R.map.edge x y nz).1
    rw [← t.a.next, tn x y nz] at t
    exact ⟨V.τ x y, ⟨i.1, by have := i.2; omega⟩, rfl, t⟩
  · rw [En.third x y hx hy.1 (hy.2.trans n28)]
    have : V.τ x y = 0 := by
      by_contra k
      have i := (R.map.dom x y k).1
      exact nx ⟨i.1, by have := i.2; omega⟩
    rw [this]
  · rw [En.kn x hx.1 (hx.2.trans (n28.trans (by norm_num))), if_pos (show x ≤ V.n from (id x hx).2), R.kn x (id x hx), R.map.closed X.ht (R.cover x (id x hx)) (by simp)]
  · rw [En.lab x hx.1 (hx.2.trans (n28.trans (by norm_num))), code]
    split_ifs with l
    · exact Or.inl rfl
    · rw [R.lab x (id x hx) l]; exact Or.inr rfl

theorem Shape.turn (F : Shape T w φ) (hx : lb nv x) (hy : lb nv y) (h : byt w (32 * y + x) = 8 * z) (z0 : z ≠ 0) :
    lb nv z ∧ T.turn (φ x) (φ y) = φ z := by
  obtain ⟨z', hz, e, t⟩ := F.tri x y hx hy (by omega)
  obtain rfl : z = z' := by omega
  exact ⟨hz, t.a.next⟩

/-- The word of `x` from its neighbour `y` on, read from the number of a finished state -/
def swd (w x : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, y => (byt w (928 + y) - 192) / 8 :: swd w x n (byt w (32 * x + y) / 8)

theorem Shape.letters (F : Shape T w φ) (r : T.Regular) (hx : lb nv x) : ∀ n y, lb nv y → T.edge (φ x) (φ y) →
    letters T (φ x) n (φ y) = swd w x n y
  | 0, _, _, _ => rfl
  | n + 1, y, hy, e => by
    obtain ⟨z, hz, e1, t⟩ := F.tri y x hy hx ((F.edge y x hy hx).mp (r.rev e))
    have e2 : 8 * z / 8 = z := Nat.mul_div_cancel_left _ (by norm_num)
    rw [Wide.letters, swd, e1, F.deg y hy, t.a.next, e2, ← Shape.letters F r hx n z hz t.b.edge, Nat.add_sub_cancel_left,
      Nat.mul_div_cancel_left _ (by norm_num)]

/-- The words of the stars of `T` -/
theorem Shape.word (F : Shape T w φ) (cap : Cap T) (r : T.Regular) (hx : lb nv x) (hy : lb nv y) (e : byt w (32 * y + x) ≠ 0) :
    T.word (φ x) (φ y) = swd w x (Wide.deg T (φ x)) y := by
  rw [← letters_word cap]; exact F.letters r hx _ y hy ((F.edge x y hx hy).mpr e)

/-- Sums over the vertices of `T` -/
theorem Shape.sum {M : Type*} [AddCommMonoid M] (F : Shape T w φ) (f : Fin nv → M) : ∑ v, f v = ∑ x ∈ Icc 1 nv, f (φ x) := by
  symm
  refine sum_nbij φ (fun _ _ => mem_univ _) (fun x hx y hy e => F.inj x y (mem_Icc.mp hx) (mem_Icc.mp hy) e) (fun v _ => ?_) fun _ _ => rfl
  obtain ⟨x, hx, e⟩ := F.onto v
  exact ⟨x, mem_Icc.mpr hx, e⟩

/-- The test `J` never applies to `T`: this is what a class needs from the test. -/
def Never (J : List ℕ → ℕ → Bool) (T : Atlas nv) : Prop := ∀ d w φ, J d w = true → ¬Shape T w φ

end Tammes.Wide
