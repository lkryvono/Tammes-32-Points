import Tammes.LocUnique
import Tammes.RefCase

/-! # Local uniqueness, part 9: for a reference given by `RefK.IsRef`

`s`: numbers of the points in the table (for 15 points there are two references in one table, for 20 points the reference is a part of the table). -/

noncomputable section
namespace Tammes
open RefK
open scoped RealInnerProductSpace

theorem SUnique.mono {N : ℕ} {c : ℝ} {X : Fin N → V} {E : List (Fin N × Fin N)} {M : List (Triple N)} {p : Fin N → Fin N → ℝ} {d d' : ℝ} (h : SUnique c X E M p d)
    (hd : d' ≤ d) : SUnique c X E M p d' := fun Y s n => h Y s ⟨fun e he => (n.1 e he).trans hd, n.2⟩

theorem Loc.K.Inst.unique_ref (D : Loc.K.Inst) (h1 : D.ok1 = true) (h2 : D.ok2 = true) (h3 : D.ok3 = true) {N N' : ℕ} (hN : D.N = N)
    {table : Fin N' → Fin 3 → ℤ} {K Z : List (ℕ × ℕ)} {lo hi : ℕ} {c : ℝ} {X : Fin N' → V} (H : IsRef table K Z lo hi c X) (s : Fin N → Fin N')
    (hs : ∀ i m, table (s i) m = Loc.K.co D.T i m)
    (hK : ∀ i j : Fin N, ((i : ℕ), (j : ℕ)) ∈ D.C → (((s i : ℕ), (s j : ℕ)) ∈ K ∨ ((s j : ℕ), (s i : ℕ)) ∈ K) ∧ i ≠ j)
    {E : List (Fin N × Fin N)} (hE : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = D.E)
    {M : List (Triple N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M) {del : ℝ} (hdel : del = (D.p : ℝ) / D.q)
    (hD : D.Dg = [] := by rfl) :
    SUnique c (fun i => X (s i)) E M (fun i j => (tp table (s i) (s j) : ℝ) / 10 ^ 24) del := by
  refine D.unique h1 h2 h3 hN hE hM (fun i j => ?_) hdel (fun i => H.sph _) (fun i m => ?_) (fun i j h => ⟨?_, (hK i j h).2⟩) hD
  · unfold tp Loc.K.gr
    rw [hs, hs, hs, hs, hs, hs]; rfl
  · have h := H.tab (s i) m
    rw [hs] at h; exact h.le
  · rcases (hK i j h).1 with h | h
    · exact H.con _ _ h
    · rw [real_inner_comm]; exact H.con _ _ h

end Tammes
