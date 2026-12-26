import Tammes.BiggFound
import Tammes.BigEight

/-! # A root of degree 8, up to 32 labels (worker E, after BigEight of worker C)

At most one vertex `h` of the triangulation has degree 8, all others have degrees 4 to 7. The search starts with the star of `h`; its degree is stored as 7 (`Wide.deg`) and `h` counts as a
vertex of degree 7 in the list `N`. There is no slack condition: all tables of `cls8` are zero, and the streams have no bank step. The words of the root are given (the gate of worker D). -/

noncomputable section
namespace Tammes.Bigg.W
open Finset Hull27 Hull27.Atlas
open Tammes.Wide hiding Cls ent End hook isEnd Never Shape
open Tammes.CertK
open Tammes.Big (Cls cls8 K8 End hook isEnd)
open Tammes.Big.W (z0 free0 pk pk_zero Slk slk8)
open scoped Classical
variable {nv : ℕ} {T : Atlas nv} {J K : List ℕ → ℕ → Bool} {N : List ℕ} {h : Fin nv}

theorem noCut8 (T : Atlas nv) : NoCut K8 T := fun _ _ _ _ _ h => absurd h (by simp [K8])

/-- No triangulation to which the test never applies has a vertex of degree 8 with the word `r`. -/
def Closed8 (nv : ℕ) (J K : List ℕ → ℕ → Bool) (N : List ℕ) (r : List ℕ) : Prop := ∀ (T : Atlas nv) (h : Fin nv), Ctx T z0 (free0 nv) → Lone T h → (T.nbr h).card = 8 →
  (∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k) → Never J T → NoCut K T → ¬Has T h r

theorem closed8_shut {r : List ℕ} {w : ℕ} (hw : encB w (stV r (cn N)) = true) (h28 : ∀ k, cn N k ≤ 32)
    (c : Closes nv (cls8 nv) J K w 0 [hole (List.range' 2 r.length)]) : Closed8 nv J K N r := by
  intro T h X lone h8 hN no nc ⟨u, e, hd⟩
  exact c T _ h X (slk8 h8) no nc (star_st X lone hN e hd hw h28)

def Shuts8 (nv : ℕ) (J K : List ℕ → ℕ → Bool) (N : List ℕ) (R : List (List ℕ)) : Prop := ∀ r ∈ R, Closed8 nv J K N r
theorem Shuts8.nil : Shuts8 nv J K N [] := fun _ h => absurd h (by simp)
theorem Shuts8.cons {r : List ℕ} {R : List (List ℕ)} (h : Closed8 nv J K N r) (H : Shuts8 nv J K N R) : Shuts8 nv J K N (r :: R) := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact H x hx
theorem Shuts8.append {R S : List (List ℕ)} (h : Shuts8 nv J K N R) (k : Shuts8 nv J K N S) : Shuts8 nv J K N (R ++ S) := fun x hx =>
  (List.mem_append.mp hx).elim (h x) (k x)

/-- **The search from a vertex of degree 8.** `R`: words, one of which occurs at `h` up to rotation and reflection. -/
theorem root8 {R : List (List ℕ)} (X : Ctx T z0 (free0 nv)) (lone : Lone T h) (h8 : (T.nbr h).card = 8) (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k)
    (cl : Shuts8 nv J K N R) (no : Never J T) (no2 : Never J (Wide.flip T)) (nc : NoCut K T) (nc2 : NoCut K (Wide.flip T)) (g : ∃ u, T.edge h u ∧ ∃ r ∈ R, T.word h u ∈ imgs r) : False := by
  obtain ⟨u, e, r, hr, hu⟩ := g
  rcases Has.imgs X hu ⟨u, e, rfl⟩ with k | k
  · exact cl r hr T h X lone h8 hN no nc k
  · exact cl r hr (Wide.flip T) h X.flip lone h8 hN no2 nc2 k


section
variable {nv : ℕ} [NeZero nv] {T : Atlas nv} {h : Fin nv} {HC : ℕ → ℕ} {nH Q VN n0 n1 n2 n3 : ℕ} {V : ℕ → ℤ}

/-- **Triangulations with one vertex of degree 8**: the map or its mirror image is in the list. -/
theorem found8 {R : List (List ℕ)} (good : GoodC nv HC nH) (n32 : nv ≤ 32) (n4 : 4 ≤ nv) (sy : symQ Q = true) (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (pr : Prices4 T V (gM4 Q))
    (cl8 : Shuts8 nv (JC nv Q VN HC nH) K8 [n0, n1, n2, n3 + 1] R)
    (sph : T.Sphere) (conn : Linked (relation T) (support (relation T))) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x)
    (dt : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (h8 : (T.nbr h).card = 8) (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Counts T [n0, n1, n2, n3])
    (g : ∃ u, T.edge h u ∧ ∃ r ∈ R, T.word h u ∈ imgs r) : ∃ l ∈ codesB nv HC 0 nH, ∃ σ, Shows T σ l ∨ Shows T.flip σ l := by
  have r := sph.toRegular
  have X : Ctx T z0 (free0 nv) := ⟨sph, r.pure, cl, conn, fun v => by
    by_cases hv : v = h
    · subst hv; show 4 ≤ min _ 7 ∧ min _ 7 ≤ 7; omega
    · have := reg v hv; show 4 ≤ min _ 7 ∧ min _ 7 ≤ 7; omega, by simp [z0], rfl, n32⟩
  have lone : Lone T h := fun z hz => by
    by_cases hv : z = h
    · exact ⟨hv, hv ▸ h8⟩
    · have := reg z hv; omega
  by_contra k
  have no : ∀ k < nH, ∀ σ, ¬Shows T σ (triples nv (codeB nv HC k)) ∧ ¬Shows T.flip σ (triples nv (codeB nv HC k)) := fun j hj σ =>
    have m : triples nv (codeB nv HC j) ∈ codesB nv HC 0 nH := mem_codesB.mpr ⟨j, hj, by rw [Nat.zero_add]⟩
    ⟨fun h => k ⟨_, m, σ, Or.inl h⟩, fun h => k ⟨_, m, σ, Or.inr h⟩⟩
  have N := never_JC2 n32 n4 r dt sy hV pr good no
  exact root8 X lone h8 (capped h8 reg n) cl8 N.1 N.2 (noCut8 T) (noCut8 _) g
end

end Tammes.Bigg.W
