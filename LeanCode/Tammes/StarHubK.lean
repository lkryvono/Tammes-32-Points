module

public import Tammes.StarClsK

/-! # The star of one vertex of high degree, the kernel part (worker D), Init only

One vertex has the degree `D > 7`, all others have the degrees 4 to 7. `HCls`: a class (numbers of the other vertices of degree 4, 5, 6, 7) with its budget `B`, with `B3 ≥ 3 B`, with four
thresholds `t0, ..., t3` and with the words that are left. `hubW`: one word `w` of the vertex with the bound `s` for its star with the second ring. A pair (class, word) is excluded if
`3 s > B3`, or if the class has too few vertices for the word, or if `3 s` plus the prices of the vertices that do not touch the star is larger than the budget: with the level `l` (one of
the four prices `s0, ..., s3`) every free vertex pays at least `l - (l - price)`. All other pairs must be in the list `W` of the class. -/

@[expose] public noncomputable section
namespace Tammes.StarK
open FaceK (force and2 all)
set_option linter.unusedVariables false

structure HCls where
  (n0 n1 n2 n3 B B3 t0 t1 t2 t3 : Nat) (W : List (List Nat))
structure HSet where
  (N D s0 s1 s2 s3 : Nat)
/-- the price of a single star with the code `i` -/
def HSet.s (S : HSet) (i : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) S.s0 (fun i _ => Nat.rec (motive := fun _ => Nat) S.s1 (fun i _ => Nat.rec (motive := fun _ => Nat) S.s2 (fun _ _ => S.s3) i) i) i
def or2 (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) b true a
def tK (S : HSet) (c : HCls) (l x : Nat) : Bool := Nat.ble (Nat.add c.B3 (tot (fun i => Nat.sub l (S.s i)) c.n0 c.n1 c.n2 c.n3)) x
/-- the numbers of one class -/
def clsOK (P : Pm) (S : HSet) (c : HCls) : Bool :=
  and2 (bud P S.N c.n0 c.n1 c.B) (and2 (Nat.ble (Nat.mul 3 c.B) c.B3) (and2 (and2 (tK S c S.s0 c.t0) (tK S c S.s1 c.t1)) (and2 (tK S c S.s2 c.t2) (tK S c S.s3 c.t3))))
/-- the classes are complete -/
def clsAll (S : HSet) (cl : List HCls) : Bool :=
  all S.N fun a => all S.N fun d => force (Nat.add (Nat.add S.D 6) d) fun x => or2 (Nat.blt x (Nat.mul 2 a)) (force (Nat.sub x (Nat.mul 2 a)) fun b => force (Nat.add (Nat.add a b) d) fun y =>
    or2 (Nat.ble S.N y) (exL (fun c => and2 (and2 (Nat.beq c.n0 a) (Nat.beq c.n1 b)) (and2 (Nat.beq c.n2 (Nat.sub (Nat.sub S.N 1) y)) (Nat.beq c.n3 d))) cl))
def one4 (i a : Nat) : Nat := Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq a i)
def gK (S : HSet) (s3 U c0 c1 c2 c3 l : Nat) : Nat := Nat.add (Nat.add s3 (Nat.mul l U)) (tot (fun i => Nat.sub l (S.s i)) c0 c1 c2 c3)
def eqW (D : Nat) (w x : List Nat) : Bool := and2 (Nat.beq (lng x) D) (and2 (small4 x) (Nat.beq (cod x) (cod w)))
/-- one word -/
def hubW (S : HSet) (cl : List HCls) (w : List Nat) (s : Nat) : Bool :=
  force (Nat.mul 3 s) fun s3 => force (cnt (one4 0) w) fun c0 => force (cnt (one4 1) w) fun c1 => force (cnt (one4 2) w) fun c2 => force (cnt (one4 3) w) fun c3 =>
  force (Nat.sub S.N (Nat.add (Nat.add 1 S.D) (sumL w))) fun U =>
  force (gK S s3 U c0 c1 c2 c3 S.s0) fun g0 => force (gK S s3 U c0 c1 c2 c3 S.s1) fun g1 => force (gK S s3 U c0 c1 c2 c3 S.s2) fun g2 => force (gK S s3 U c0 c1 c2 c3 S.s3) fun g3 =>
  allL (fun c => or2 (Nat.blt c.B3 s3) (or2 (or2 (or2 (Nat.blt c.n0 c0) (Nat.blt c.n1 c1)) (or2 (Nat.blt c.n2 c2) (Nat.blt c.n3 c3)))
    (or2 (or2 (or2 (Nat.blt c.t0 g0) (Nat.blt c.t1 g1)) (or2 (Nat.blt c.t2 g2) (Nat.blt c.t3 g3))) (exL (eqW S.D w) c.W)))) cl
def hubL (S : HSet) (cl : List HCls) (l : List Rw) : Bool := allL (fun r => hubW S cl r.w r.s) l
/-- a list of words as rows, for the check of the coverage -/
def wrow (w : List Nat) : Rw := ⟨w, 0, [], [], [], [], [], [], [], 0⟩
/-- every word of `D` letters (below 4) is a turn or a reflection of the word of a row -/
def full (q D : Nat) (m : Nat) : Bool := Nat.beq (Nat.add m 1) (Nat.pow 2 (Nat.mul 4 q))
def covW (q D : Nat) (l : List (List Rw)) : Bool := covLL 0 q D l 0 (full q D)

end Tammes.StarK
