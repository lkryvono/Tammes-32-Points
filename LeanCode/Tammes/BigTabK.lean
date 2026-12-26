module
public import Tammes.BigKernel
public import Tammes.WideWKernel

/-! # The checks of the tables of a class for the engine with four conditions

First: an entry with unknown letters is at most every entry that it stands for. A row of a table has 3125 entries of 64 bits; all rows of one degree and status are
compared as one number (`Tammes/WideWKernel.lean`, here with lanes of 16 bits and values of 15 bits). Second: the entries for known words come from three plain tables. -/

@[expose] public noncomputable section
namespace Tammes.Big
open Tammes.Wide Tammes.WideW
set_option linter.unusedVariables false

def tabH41 (t : Tr) (h n : Nat) (O : Nat) : Bool :=
  force (Nat.mul O 32767) fun E => force (Nat.mul O 32768) fun H => force (msk2 (fun _ => 30) h) fun K =>
  force (cat2 t.get (Nat.add (Nat.mod h 4) 12) n) fun A3 =>
    and (tabSt2 t h n 0 E H K A3) (and (tabSt2 t h n 1 E H K A3) (and (tabSt2 t h n 2 E H K A3) (tabSt2 t h n 3 E H K A3)))
/-- `m`: number of lanes -/
def tabH4 (t : Tr) (h n m : Nat) : Bool := force (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 m)) 1) 65535) fun O => tabH41 t h n O
def tabHs4 (t : Tr) (h : Nat) : Bool :=
  Bool.rec (Bool.rec (Bool.rec (tabH4 t 7 25 312500) (tabH4 t 6 5 62500) (Nat.beq h 6)) (tabH4 t 5 1 12500) (Nat.beq h 5)) (tabH4 t 4 1 2500) (Nat.beq h 4)
def tabChk4 (C : Cls) : Bool :=
  and (tabHs4 C.t0 C.rd) (and (and (tabHs4 C.t1 4) (and (tabHs4 C.t1 5) (and (tabHs4 C.t1 6) (tabHs4 C.t1 7))))
    (and (tabHs4 C.t2 4) (and (tabHs4 C.t2 5) (and (tabHs4 C.t2 6) (tabHs4 C.t2 7)))))

/-! ## The three tables from the plain tables `X`, `Y`, `Z` of the class

Lane 0: weighted condition of `X`; lanes 1, 2, 3: plain conditions of `X`, `Y`, `Z`. `b`: number of the vertices of the degree `rd`. -/

def ent4 (T : Tr) (l i : Nat) : Nat :=
  Nat.land (Nat.shiftRight (T.get (Nat.add (Nat.add (Nat.land (Nat.shiftRight l 3) 3) 12) (Nat.mul 16 (Nat.div i 25000)))) (Nat.mul 8 (Nat.mod i 25000))) M4
def cap15 (z : Nat) : Nat := Bool.rec (motive := fun _ => Nat) 32767 z (Nat.ble z 32767)
/-- `x` in the lane 0 and `p` in the other lanes (`p` is shifted already) -/
def leq4 (e x p : Nat) : Bool := half M4 H4 e (Nat.add x p)
/-- weight of a neighbour of the root with `k` neighbours of degree `rd` -/
def wring4 (b k x : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (cap15 (Nat.div (Nat.mul b x) k)) 32767 (Nat.beq k 0)
/-- the word with the number `i / 8` (digits 1 .. 4) of a star with the degree `rd` of the root; `l = 192 + 8 rd` -/
def wordR4 (C : Cls) (b x p l i : Nat) : Bool :=
  and (leq4 (ent4 C.t0 l i) (cap15 (Nat.mul b x)) p) (and (leq4 (ent4 C.t1 l i) 0 p) (leq4 (ent4 C.t2 l i) 0 p))
/-- the same for the other degrees; `k`: number of the letters `rd` -/
def wordS4 (C : Cls) (b x p l i k : Nat) : Bool := and (leq4 (ent4 C.t1 l i) (wring4 b k x) p) (leq4 (ent4 C.t2 l i) (woth k x) p)
def over (B x : Nat) (k : Bool) : Bool := Bool.rec (motive := fun _ => Bool) k true (Nat.blt B x)
def word4 (C : Cls) (b : Nat) (X Y Z : Wide.Cls) (lr l Q k : Nat) : Bool :=
  force (Nat.mul 8 Q) fun i => force (ent3 X.t l i) fun x => over X.B x (force (ent3 Y.t l i) fun y => over Y.B y (force (ent3 Z.t l i) fun z => over Z.B z
    (force (Nat.add (Nat.shiftLeft x 16) (Nat.add (Nat.shiftLeft y 32) (Nat.shiftLeft z 48))) fun p =>
      Bool.rec (motive := fun _ => Bool) (wordS4 C b x p l i k) (wordR4 C b x p l i) (Nat.beq l lr))))
def der4 (C : Cls) (b : Nat) (X Y Z : Wide.Cls) : Bool :=
  force (Nat.sub C.rd 3) fun r => force (Nat.add 192 (Nat.mul 8 C.rd)) fun lr =>
  and (and (Nat.ble X.B 32767) (and (Nat.ble Y.B 32767) (Nat.ble Z.B 32767)))
    (and (Nat.beq C.c (Nat.add (Nat.sub 32767 X.B) (Nat.add (Nat.shiftLeft (Nat.sub 32767 X.B) 16) (Nat.add (Nat.shiftLeft (Nat.sub 32767 Y.B) 32) (Nat.shiftLeft (Nat.sub 32767 Z.B) 48)))))
      (and (walk r (word4 C b X Y Z lr 224) 4 0 0) (and (walk r (word4 C b X Y Z lr 232) 5 0 0)
        (and (walk r (word4 C b X Y Z lr 240) 6 0 0) (walk r (word4 C b X Y Z lr 248) 7 0 0)))))

/-- every possible word with `rd` letters that no lane excludes as a root is a word of the list `R` -/
def cover4 (C : Cls) (N : List Nat) (R : List (List Nat)) : Bool :=
  force C.rd fun rd => force (Nat.add 192 (Nat.mul 8 rd)) fun l =>
  and (goodR R rd) (marks rd (Nat.pow 4 (Nat.sub rd 1)) R 0 fun M => allw (fun l' a b => or (Nat.beq (Nat.land (Nat.shiftRight M a) 1) 1)
    (or (not (Nat.beq (Nat.land (Nat.add (ent4 C.t0 l (Nat.mul 8 b)) C.c) H4) 0)) (excess N l'))) rd [] 0 0)

end Tammes.Big
