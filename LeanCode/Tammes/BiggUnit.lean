import Tammes.BiggRun
import Tammes.BigCheck

/-! # Units and roots -/

noncomputable section
namespace Tammes.Bigg.W
open Tammes.Wide hiding Cls ent End hook isEnd
open Tammes.Packed
open Tammes.Big (Cls M4 H4 ent End hook isEnd)
open Tammes.Big.W (z0 free0 pk pk_zero Slk)
open Hull27 Hull27.Atlas Finset
open scoped Classical


variable {nv : ℕ} {T : Atlas nv} {s : ℕ → Fin nv → ℕ} {v0 : Fin nv} {C0 : Wide.Cls} {C : Cls} {w b : ℕ} {hs : List ℕ} {E : List End} {J K : List ℕ → ℕ → Bool} {N : List ℕ}

/-- The test `K` of a cut never applies to a part of `T`. -/
def NoCut (K : List ℕ → ℕ → Bool) (T : Atlas nv) : Prop :=
  ∀ d w V φ Hs, K d w = true → Enc w V → ¬Wide.Real T z0 V 0 (fun _ => False) Hs φ

/-- a pending state that is closed for all triangulations and all roots -/
def Closes (nv : ℕ) (C : Cls) (J K : List ℕ → ℕ → Bool) (w b : ℕ) (hs : List ℕ) : Prop :=
  ∀ (T : Atlas nv) (s : ℕ → Fin nv → ℕ) (v0 : Fin nv), Ctx T z0 (free0 nv) → Slk T s v0 C → Never J T → NoCut K T → ¬St T s v0 w b hs
/-- all ends of a unit are closed -/
def Closes.All (nv : ℕ) (C : Cls) (J K : List ℕ → ℕ → Bool) (E : List End) : Prop :=
  List.rec (motive := fun _ => Prop) True (fun e _ ih => End.rec (motive := fun _ => Prop) (fun w b hs => Closes nv C J K w b hs ∧ ih) (fun _ => ih) (fun _ => ih) e) E

def EndOk (T : Atlas nv) (s : ℕ → Fin nv → ℕ) (v0 : Fin nv) : End → Prop
  | .st w b hs => ¬St T s v0 w b hs
  | _ => True

theorem Closes.All.ok (X : Ctx T z0 (free0 nv)) (S : Slk T s v0 C) (no : Never J T) (nc : NoCut K T) : ∀ {E : List End}, Closes.All nv C J K E → ∀ e ∈ E, EndOk T s v0 e
  | [], _, _, h => absurd h (by simp)
  | .st _ _ _ :: _, h, _, he => (List.mem_cons.mp he).elim (fun e => e ▸ h.1 T s v0 X S no nc) fun he => Closes.All.ok X S no nc h.2 _ he
  | .fin _ :: E, h, _, he => (List.mem_cons.mp he).elim (fun e => e ▸ trivial) fun he => Closes.All.ok (E := E) X S no nc h _ he
  | .cut _ :: E, h, _, he => (List.mem_cons.mp he).elim (fun e => e ▸ trivial) fun he => Closes.All.ok (E := E) X S no nc h _ he

theorem St.shape {φ0 : ℕ → Fin nv} (X : Ctx T z0 C0) (S : St T s v0 w b []) : ∃ φ, Shape T w φ := by
  obtain ⟨V, φ, Hs, R, En, h, -⟩ := S
  exact Bigg.St.shape X ⟨V, φ, Hs, R, En, h⟩

theorem hook_ok (X : Ctx T z0 C0) (no : Never J T) (nc : NoCut K T) (hE : ∀ e ∈ E, EndOk T s v0 e) :
    ∀ i w b hs, hook J K E i w b hs = true → ¬St T s v0 w b hs := by
  intro i w b hs h
  have sub : ∀ e ∈ List.drop i E, EndOk T s v0 e := fun e he => hE e (List.mem_of_mem_drop he)
  unfold hook at h
  generalize List.drop i E = D at h sub
  cases D with
  | nil => exact absurd h (by simp)
  | cons e D =>
    have ok := sub e (by simp)
    cases e with
    | st w' b' hs' =>
      obtain ⟨h1, h2⟩ := and_iff.mp h
      obtain ⟨h2, h3⟩ := and_iff.mp h2
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, eqs_ok h3]; exact ok
    | fin d =>
      obtain ⟨h1, h2⟩ := and_iff.mp h
      cases hs with
      | nil => exact fun S => let ⟨φ, F⟩ := St.shape (φ0 := fun _ => v0) X S; no d w φ h2 F
      | cons _ _ => exact absurd h1 (by simp [isNil])
    | cut d => exact fun ⟨V, φ, Hs, R, En, _, _⟩ => nc d w V φ Hs h En R

/-- **A unit whose ends are closed is closed.** -/
theorem unit_shut {L : List ℕ} (h : (runs C (hook J K E) L (.cons w b hs .nil)).done = true) (hE : Closes.All nv C J K E) : Closes nv C J K w b hs :=
  fun _ _ _ X S no nc St => runs_sound X S (hook_ok X no nc (hE.ok X S no nc)) h (Or.inl St)

/-- `r` is the word of the star of `v0`. -/
def Has (T : Atlas nv) (v0 : Fin nv) (r : List ℕ) : Prop := ∃ u, T.edge v0 u ∧ T.word v0 u = r

/-- No triangulation to which the test never applies has a root with the word `r`. -/
def Closed (nv : ℕ) (C : Cls) (J K : List ℕ → ℕ → Bool) (N : List ℕ) (r : List ℕ) : Prop := ∀ (T : Atlas nv) (s : ℕ → Fin nv → ℕ) (v0 : Fin nv), Ctx T z0 (free0 nv) → Cap T → Slk T s v0 C →
  (∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k) → Never J T → NoCut K T → ¬Has T v0 r

/-- **A root is closed if its first state is closed.** -/
theorem closed_shut {r : List ℕ} {w : ℕ} (hw : encB w (stV r (cn N)) = true) (h28 : ∀ k, cn N k ≤ 32)
    (h : Closes nv C J K w 0 [hole (List.range' 2 r.length)]) : Closed nv C J K N r := by
  intro T s v0 X cap S hN no nc ⟨u, e, hd⟩
  exact h T s v0 X S no nc (star_st X (cap.lone v0) hN e hd hw h28)

def Shuts (nv : ℕ) (C : Cls) (J K : List ℕ → ℕ → Bool) (N : List ℕ) (R : List (List ℕ)) : Prop := ∀ r ∈ R, Closed nv C J K N r
theorem Shuts.nil : Shuts nv C J K N [] := fun _ h => absurd h (by simp)
theorem Shuts.cons {r : List ℕ} {R : List (List ℕ)} (h : Closed nv C J K N r) (H : Shuts nv C J K N R) : Shuts nv C J K N (r :: R) := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact H x hx
theorem Shuts.append {R S : List (List ℕ)} (h : Shuts nv C J K N R) (k : Shuts nv C J K N S) : Shuts nv C J K N (R ++ S) := fun x hx =>
  (List.mem_append.mp hx).elim (h x) (k x)

/-! ## Words of the root -/

theorem Has.turn (X : Ctx T z0 C0) {r : List ℕ} {k : ℕ} (h : Has T v0 (r.rotate k)) : Has T v0 r := by
  obtain ⟨u, e, h⟩ := h
  have reg := X.ht.toRegular
  by_cases r0 : r = []
  · subst r0; exact ⟨u, e, by simpa using h⟩
  have len : 0 < r.length := List.length_pos_iff.mpr r0
  refine ⟨T.ringAt v0 u (r.length - k % r.length), ringAt_edge reg e _, ?_⟩
  rw [word_rotate reg e, h, List.rotate_rotate]
  have m := Nat.mod_lt k len
  have d := Nat.div_add_mod k r.length
  rw [show k + (r.length - k % r.length) = r.length * (k / r.length + 1) by rw [Nat.mul_succ]; omega]
  exact List.rotate_length_mul r _

theorem Has.rev (X : Ctx T z0 C0) {r : List ℕ} (h : Has T v0 r.reverse) : Has (Wide.flip T) v0 r := by
  obtain ⟨u, e, h⟩ := h
  obtain ⟨x, a⟩ := X.ht.toRegular.pre e
  refine ⟨x, X.ht.toRegular.rev a.edge, ?_⟩
  rw [word_flip X.pure X.ht.toRegular (X.ht.toRegular.rev a.edge), a.next, h, List.reverse_reverse]

theorem Has.imgs (X : Ctx T z0 C0) {r l : List ℕ} (hl : l ∈ imgs r) (h : Has T v0 l) : Has T v0 r ∨ Has (Wide.flip T) v0 r := by
  unfold Wide.imgs at hl
  obtain ⟨k, hk, hl⟩ := List.mem_flatMap.mp hl
  have hk := List.mem_range.mp hk
  rcases List.mem_cons.mp hl with rfl | hl
  · rw [turned_eq _ hk.le] at h; exact Or.inl (h.turn X)
  · rw [List.mem_singleton.mp hl, turned_eq _ (by rw [List.length_reverse]; exact hk.le)] at h
    exact Or.inr ((h.turn X).rev X)

end Tammes.Bigg.W
