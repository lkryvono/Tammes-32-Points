import Tammes.WideClass

/-! # Units of a search as separate theorems

`Closes C J w b hs`: no triangulation that the test `J` does not exclude has the state `w, b, hs`. The files of the classes contain one theorem for each unit. -/

noncomputable section
open Finset
namespace Tammes.Wide
variable {nv : ℕ}
open Hull27 Hull27.Atlas

/-- a pending state that is closed for all triangulations -/
def Closes (nv : ℕ) (C : Cls) (J : List ℕ → ℕ → Bool) (w b : ℕ) (hs : List ℕ) : Prop :=
  ∀ (T : Atlas nv) (s : Fin nv → ℕ), Ctx T s C → Slk T s C → Never J T → ¬St T s w b hs

/-- all ends of a unit are closed -/
def Closes.All (nv : ℕ) (C : Cls) (J : List ℕ → ℕ → Bool) (E : List End) : Prop :=
  List.rec (motive := fun _ => Prop) True (fun e _ ih => End.rec (motive := fun _ => Prop) (fun w b hs => Closes nv C J w b hs ∧ ih) (fun _ => ih) e) E

theorem Closes.All.ok {C : Cls} {J : List ℕ → ℕ → Bool} {T : Atlas nv} {s : Fin nv → ℕ} (X : Ctx T s C) (K : Slk T s C) (no : Never J T) :
    ∀ {E : List End}, Closes.All nv C J E → AllOk T s E
  | [], _ => trivial
  | .st _ _ _ :: _, h => ⟨h.1 T s X K no, Closes.All.ok X K no h.2⟩
  | .fin _ :: E, h => Closes.All.ok (E := E) X K no h

/-- **A unit whose ends are closed is closed.** -/
theorem unit_shut {C : Cls} {J : List ℕ → ℕ → Bool} {L : List ℕ} {E : List End} {w b : ℕ} {hs : List ℕ}
    (h : (runs C (hook J E) L (.cons w b hs .nil)).done = true) (hE : Closes.All nv C J E) : Closes nv C J w b hs :=
  fun _ _ X K no => unit_ok X K no h (hE.ok X K no)

/-- **A stage is closed if its first state is closed.** -/
theorem closed_shut {J : List ℕ → ℕ → Bool} {N : List ℕ} {S : Stage} {w : ℕ} (hw : encB w (stV S.r (cn N)) = true) (h28 : ∀ k, cn N k ≤ 28)
    (h : Closes nv S.C J w 0 [hole (List.range' 2 S.r.length)]) : S.Closed nv J N := closed_of w hw h28 h

/-- the same for a root of degree 8 -/
theorem closed8_shut {J : List ℕ → ℕ → Bool} {N : List ℕ} {C : Cls} {b : ℕ} {r : List ℕ} {w : ℕ} (l8 : r.length = 8) (hw : encB w (stV r (cn N)) = true) (h28 : ∀ k, cn N k ≤ 28)
    (h : Closes nv C J w b [hole (List.range' 2 r.length)]) : Closed8 nv J N C b r := closed8_of l8 w hw h28 h

end Tammes.Wide
