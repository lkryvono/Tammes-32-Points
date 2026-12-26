import Tammes.BiggRoot
import Tammes.WideColF
import Tammes.BiggEnd
import Tammes.WideBridge
import Tammes.CodeBlocks

/-! # The result of a class, for the engine with up to 32 labels and three systems of star prices (worker E, after BigFound of worker C)

`ShutP nv J P N`: a triangulation with the property `P` and the numbers `N` of vertices of the degrees 4, 5, 6, 7 is one to which the test `J` of the finished states applies
(or its mirror image is). `shutP_of`: a searched class; `shutP_empty`: a class that the prices exclude; `found_all`: all classes together give a triangulation of the list. -/

noncomputable section
open Finset
namespace Tammes.Bigg.W
open Tammes.Wide hiding Cls ent End hook isEnd Never Shape
open Tammes.CertK Hull27 Hull27.Atlas

section
variable {nv : ℕ} [NeZero nv] {J K : List ℕ → ℕ → Bool} {P : Atlas nv → Prop} {X Y Z : Wide.Cls} {N : List ℕ}

def ShutP (nv : ℕ) [NeZero nv] (J : List ℕ → ℕ → Bool) (P : Atlas nv → Prop) (N : List ℕ) : Prop := ∀ T : Atlas nv, T.Sphere → Linked (relation T) (support (relation T)) →
  (∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) → (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → Counts T N → P T →
  Bigg.Never J T → Bigg.Never J (Wide.flip T) → False

/-- the cuts never apply to a triangulation with the property `P` -/
def Cuts (K : List ℕ → ℕ → Bool) (P : Atlas nv → Prop) : Prop :=
  ∀ T : Atlas nv, P T → (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → NoCut K T ∧ NoCut K (Wide.flip T)

/-- **A searched class** -/
theorem shutP_of (nc : Cuts K P) (m : X.m = 8 * nv) (n32 : nv ≤ 32) (h : Search nv J K X Y Z N) (s1 : StarsP P X N) (s2 : StarsP P Y N) (s3 : StarsP P Z N) : ShutP nv J P N := by
  intro T sph conn cl reg n pp no no2
  have r := sph.toRegular
  obtain ⟨s, hs, sv⟩ := s1 T r reg n pp
  obtain ⟨sy, hy, yv⟩ := s2 T r reg n pp
  obtain ⟨sz, hz, zv⟩ := s3 T r reg n pp
  have I : Bigg.Input T s X N := ⟨sph, r.pure, conn, reg, n, hs, cl, m, n32, fun v u e => (sv v u e).1, fun v u e => (sv v u e).2⟩
  exact h T s sy sz I ⟨fun v u e => (yv v u e).1, fun v u e => (yv v u e).2⟩ hy ⟨fun v u e => (zv v u e).1, fun v u e => (zv v u e).2⟩ hz no no2 (nc T pp reg).1 (nc T pp reg).2

/-- **A class that the prices exclude without a search** -/
theorem shutP_empty (h : ∀ T : Atlas nv, T.Regular → (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → Counts T N → P T → False) : ShutP nv J P N :=
  fun T sph _ _ reg n pr _ _ => h T sph.toRegular reg n pr

variable {HC : ℕ → ℕ} {nH Q VN : ℕ} {V : ℕ → ℤ}

/-- **All classes together**, with the test `JC` for the finished states -/
theorem found_all {L : List (List ℕ)} (n32 : nv ≤ 32) (n4 : 4 ≤ nv) (all : ∀ N ∈ L, ShutP nv (JC nv Q VN HC nH) P N) (cov : ∀ a b c d, a + b + c + d = nv → 2 * a + b = 12 + d → [a, b, c, d] ∈ L)
    (good : GoodC nv HC nH) (sy : symQ Q = true) (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (hP : ∀ T, P T → Prices4 T V (gM4 Q))
    (T : Atlas nv) (sph : T.Sphere) (conn : Linked (relation T) (support (relation T)))
    (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv)
    (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (pp : P T) : ∃ l ∈ codesB nv HC 0 nH, ∃ σ, Shows T σ l ∨ Shows T.flip σ l := by
  obtain ⟨a, b, c, d, e, h1, h2⟩ := cnts_eq deg reg
  have S := all _ (e ▸ cov a b c d h1 h2) T sph conn cl reg (cnts_ok T) pp
  by_contra k
  have no : ∀ k < nH, ∀ σ, ¬Shows T σ (triples nv (codeB nv HC k)) ∧ ¬Shows T.flip σ (triples nv (codeB nv HC k)) := fun j hj σ =>
    have m : triples nv (codeB nv HC j) ∈ codesB nv HC 0 nH := mem_codesB.mpr ⟨j, hj, by rw [Nat.zero_add]⟩
    ⟨fun h => k ⟨_, m, σ, Or.inl h⟩, fun h => k ⟨_, m, σ, Or.inr h⟩⟩
  have N := never_JC2 n32 n4 sph.toRegular deg sy hV (hP T pp) good no
  exact S N.1 N.2
end

theorem cn_le {N : List ℕ} (h : (N.all fun x => decide (x ≤ 32)) = true) (k : ℕ) : cn N k ≤ 32 := by
  have h := List.all_eq_true.mp h
  unfold cn
  rcases Nat.lt_or_ge (k - 4) N.length with l | l
  · rw [List.getD_eq_getElem _ _ l]; exact of_decide_eq_true (h _ (List.getElem_mem l))
  · rw [List.getD_eq_default _ _ l]; exact Nat.zero_le _

end Tammes.Bigg.W
