import Tammes.BigCutK

/-! # Kernel checks of the two cuts PACK and ANGLE for a state of the search with up to 32 labels

The same checks and the same formats as in Tammes/BigCutK.lean; only the reading of the state differs. The state number `w` of `BiggKernel` is divided by 8 first: `S = w / 8` has the third
vertex itself in the byte `32 y + x`, the label code `24 + h` (0: no label) in the byte `x`, the number of labels in the byte 0, 24 + the number of known neighbours in the byte `1056 + x` and
63 - number of the unassigned vertices of degree `h` in the byte `1181 + h`.
A list of known faces: codes `32 (y - 1) + x - 1` (10 bits, as in `Bigg.colF`) of the darts `x y` with `x < y`, `x <` third vertex, increasing; the records of the edges `u v`, `u < v`, have the code `32 (v - 1) + u - 1`;
a row of PACK has the numbers `x - 1` and `y - 1`.
The namespace lies inside `Tammes.Big.C`: everything that is not defined here is the definition of BigCutK. -/

noncomputable section
namespace Tammes.Big.C.L32

/-- the third vertex -/
def th (S x y : Nat) : Nat := bt S (Nat.add (Nat.mul 32 y) x)
/-- the degree of the vertex `x`, 0 if it is not assigned -/
def dg (S x : Nat) : Nat := Nat.sub (bt S x) 24
def nn (S : Nat) : Nat := bt S 0
/-- number of the unassigned vertices of degree `j + 4` -/
def qu (S j : Nat) : Nat := Nat.sub 63 (bt S (Nat.add 1185 j))

/-! ## The known faces -/
/-- the face `i` of the list `FL` with fields of `st` bits -/
def fa {α : Type} (S FL st i : Nat) (k : Nat → Nat → Nat → α) : α :=
  force (fd FL (Nat.mul st i) 1023) fun c => force (Nat.add (Nat.land c 31) 1) fun x => force (Nat.add (Nat.shiftRight c 5) 1) fun y => force (th S x y) fun z => k x y z
def ordK (S FL st nf : Nat) : Bool :=
  all nf fun i => an (Nat.blt (fd FL (Nat.mul st i) 1023) (fd FL (Nat.mul st (Nat.add i 1)) 1023)) (fa S FL st i fun x y z => an (Nat.blt x y) (Nat.blt x z))
/-- the darts of the known faces, bit `32 x + y` for the dart `x y` -/
def drt (S FL st nf : Nat) : Nat :=
  orr nf fun i => fa S FL st i fun x y z => Nat.lor (pw (Nat.add (Nat.mul 32 x) y)) (Nat.lor (pw (Nat.add (Nat.mul 32 y) z)) (pw (Nat.add (Nat.mul 32 z) x)))
/-- byte `x`: number of the known faces at the vertex `x` -/
def cnt (S FL st nf : Nat) : Nat := sm nf fun i => fa S FL st i fun x y z => Nat.add (pw (Nat.mul 8 x)) (Nat.add (pw (Nat.mul 8 y)) (pw (Nat.mul 8 z)))
/-- the three at once: the order is tested, `k` gets `drt` and `cnt` -/
def pas (S FL st nf : Nat) (k : Nat → Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun D c => k D c) (fun i ih D c => fa S FL st i fun x y z =>
    an (an (Nat.blt (fd FL (Nat.mul st i) 1023) (fd FL (Nat.mul st (Nat.add i 1)) 1023)) (an (Nat.blt x y) (Nat.blt x z)))
      (force (Nat.lor D (Nat.lor (pw (Nat.add (Nat.mul 32 x) y)) (Nat.lor (pw (Nat.add (Nat.mul 32 y) z)) (pw (Nat.add (Nat.mul 32 z) x))))) fun D =>
        force (Nat.add c (Nat.add (pw (Nat.mul 8 x)) (Nat.add (pw (Nat.mul 8 y)) (pw (Nat.mul 8 z))))) fun c => ih D c)) nf 0 0
/-- the vertex `x` is closed: assigned, and all its faces are known -/
def cl (S c x : Nat) : Bool := force (dg S x) fun d => an (Nat.blt 0 d) (Nat.beq (bt c x) d)

/-! ## ANGLE -/
/-- known neighbours of `x` -/
def kn (S x : Nat) : Nat := Nat.sub (bt S (Nat.add 1056 x)) 24
/-- the quota `j + 4` counts for a vertex with `k` known neighbours -/
def al (S k j : Nat) : Bool := an (Nat.blt 0 (qu S j)) (Nat.ble k (Nat.add j 4))
/-- an open vertex: its slot; its number of faces is at most its degree -/
def vok (G : Gr) (S c WL LN s x : Nat) : Bool :=
  force (dg S x) fun d => force (bt c x) fun f => oor (an (Nat.blt 0 d) (Nat.beq f d))
    (an (slotK G LN s (fd WL (Nat.mul 66 x) 73786976294838206463)) (ite (Nat.blt 0 d) (Nat.ble f d) (force (kn S x) fun k => four fun j => oor (ite (al S k j) false true) (Nat.ble f (Nat.add j 4)))))
/-- the term of a vertex plus `2^48`; `ET`: the prices of the quotas plus `2^47`, 48 bits each -/
def vb (S c WL ET x : Nat) : Nat :=
  force (dg S x) fun d => force (bt c x) fun f => force (lm WL x) fun L => ite (Nat.blt 0 d) (tl (Nat.sub d f) L 64)
    (force (kn S x) fun k => mx4 fun j => ite (al S k j) (Nat.sub (tl (Nat.sub (Nat.add j 4) f) L 96) (fd ET (Nat.mul 48 j) 281474976710655)) 0)
/-- the term of an unseen vertex plus `2^48` -/
def ub (S UL ET : Nat) : Nat :=
  mx4 fun j => ite (Nat.blt 0 (qu S j)) (Nat.sub (Nat.add (tl (Nat.add j 4) (lm UL j) 96) (tp (wt UL j))) (fd ET (Nat.mul 48 j) 281474976710655)) 0
/-- `N` vertices; `nf` faces `FL` (10 bits code, 48 bits bound); `R` records `EN` of 107 bits with the code in 10 bits; weights and prices `WL`, unseen `UL`; `ET`; lines `0 … s`; `CC`, `H` -/
def angle (G : Gr) (N S nf FL R EN WL UL ET s LN CC H : Nat) : Bool :=
  force (nn S) fun n => pas S FL 58 nf fun D c =>
  force (Nat.shiftLeft G.one 47) fun hi => force (Nat.add G.a.AL G.b.AL) fun K0 => force (Nat.add G.b.AL G.c.AL) fun K1 => force (Nat.add G.c.AL G.a.AL) fun K2 =>
  force (Nat.shiftLeft (sm R fun i => force (fd EN (Nat.mul 117 i) 166153499473114484112975882535043071) fun e => Nat.shiftLeft (Nat.land e 162259276829213363391578010288127) (Nat.mul 107 (Nat.shiftRight e 107))) 3531) fun EM =>
  an (all nf fun i => fa S FL 58 i fun x y z => face G hi K0 K1 K2 D EM CC WL (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655) x y z) <|
  an (out G hi K0 K1 K2 LN s CC H) <|
  an (oor (Nat.ble N n) (four fun j => oor (Nat.beq (qu S j) 0) (slotK G LN s (fd UL (Nat.mul 66 j) 73786976294838206463)))) <|
  an (all n fun i => vok G S c WL LN s (Nat.add i 1)) <|
  an (Nat.ble (Nat.add nf 4) (Nat.mul 2 N)) <|
  force (Nat.sub (Nat.mul 2 N) (Nat.add nf 4)) fun Rr => force (Nat.sub N n) fun u =>
  Nat.blt
    (Nat.add (sm nf fun i => fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655) (Nat.add (Nat.mul H Rr) (Nat.add (sm4 fun j => Nat.mul (qu S j) (fd ET (Nat.mul 48 j) 281474976710655))
      (Nat.add (sm n fun i => vb S c WL ET (Nat.add i 1)) (Nat.add (Nat.mul u (ub S UL ET)) (tp (sm n fun i => wt WL (Nat.add i 1))))))))
    (Nat.add (Nat.mul 70368744177664 nf) (Nat.add (Nat.mul 13194139533312 Rr) (Nat.add (Nat.mul 140737488355328 (sm4 fun j => qu S j)) (Nat.mul 281474976710656 (Nat.add n u)))))

/-! ## PACK -/
/-- the neighbours of `x` from `y` on, `d` of them -/
def ring (S x : Nat) (d : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun _ ih y => force y fun y => List.cons y (ih (th S x y))) d
/-- the row `R` of `RW`: 24 bits: kind 2, `x - 1` 5, `y - 1` 5, amount 12 -/
def row {α : Type} (S RW R : Nat) (one : Nat → Nat → α) (two : Nat → Nat → Nat → α) (rng : Nat → Nat → List Nat → α) : α :=
  force (fd RW (Nat.mul 24 R) 16777215) fun e => force (Nat.add (fd e 2 31) 1) fun x => force (Nat.add (fd e 7 31) 1) fun y => force (Nat.shiftRight e 12) fun a =>
  Nat.rec (motive := fun _ => α) (one a x) (fun k _ => Nat.rec (motive := fun _ => α) (two a x y) (fun _ _ => rng a x (ring S x (dg S x) y)) k) (Nat.land e 3)
/-- all labels in the list are assigned vertices, and the third vertices of `x` with them are known -/
def rngK (S n x : Nat) (L : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun y _ ih => an (an (an (idk n y) (Nat.blt 0 (dg S y))) (Nat.blt 0 (th S x y))) ih) L
def rowOK (S n RW R : Nat) : Bool :=
  row S RW R (fun _ x => idk n x) (fun _ x y => an (an (idk n x) (Nat.blt 0 (dg S x))) (an (an (idk n y) (Nat.blt 0 (dg S y))) (Nat.blt 0 (Nat.add (th S x y) (th S y x)))))
    fun _ x L => an (an (idk n x) (Nat.blt 0 (dg S x))) (rngK S n x L)
/-- lane `x` of `Wd = 16 r` bits: the amounts of the rows with the vertex `x`, 16 bits for each row -/
def chm (S RW r Wd : Nat) : Nat :=
  sm r fun R => row S RW R (fun a x => Nat.shiftLeft (Nat.mul a (ms Wd [x])) (Nat.mul 16 R)) (fun a x y => Nat.shiftLeft (Nat.mul a (ms Wd [x, y])) (Nat.mul 16 R))
    fun a x L => Nat.shiftLeft (Nat.mul a (ms Wd (List.cons x L))) (Nat.mul 16 R)
def amts (S RW r : Nat) : Nat := sm r fun R => row S RW R (fun a _ => a) (fun a _ _ => a) fun a _ _ => a
def codL (S : Nat) (L : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun y _ ih => Nat.add (Nat.sub (dg S y) 4) (Nat.mul 4 ih)) L
open Tammes.StarK (Vl f64 f40)
/-- amount times price -/
def prK (V : Vl) (S z RW R : Nat) : Nat :=
  row S RW R (fun a x => force (dg S x) fun d => Nat.mul a (ite (Nat.blt 0 d) (f64 V.L (Nat.sub d 4)) z))
    (fun a x y => Nat.mul a (f64 V.D (Nat.add (Nat.mul 4 (Nat.sub (dg S x) 4)) (Nat.sub (dg S y) 4)))) fun a x L => Nat.mul a (f40 (V.R (Nat.sub (dg S x) 4)) (codL S L))
/-- `nf` faces `FL` (codes of 10 bits), `r` rows `RW`, scale `m`, price `z` of a vertex whose degree is not known; `B` the budget -/
def pack (V : Vl) (B S nf FL r RW m z : Nat) : Bool :=
  force (nn S) fun n => pas S FL 10 nf fun _ c => an (all r fun R => rowOK S n RW R) <| an (Nat.blt (amts S RW r) 65535) <|
  force (Nat.mul 16 r) fun Wd => force (Nat.sub (pw Wd) 1) fun mk => force (chm S RW r Wd) fun A => force (Nat.mul 3 m) fun t =>
  an (all nf fun i => fa S FL 10 i fun x y w => Nat.ble (Nat.mod (Nat.lor (lane A Wd mk x) (Nat.lor (lane A Wd mk y) (lane A Wd mk w))) 65535) t) <|
  an (all n fun i => oor (cl S c (Nat.add i 1)) (Nat.ble (Nat.mod (lane A Wd mk (Nat.add i 1)) 65535) m)) <|
  Nat.blt (Nat.add (Nat.mul t B) (Nat.mul m (Nat.mul (sm n fun i => ite (Nat.blt 0 (dg S (Nat.add i 1))) 0 1) z)))
    (Nat.add (sm r fun R => prK V S z RW R) (Nat.mul m (sm4 fun j => Nat.mul (qu S j) (mn (f64 V.L j) z))))

/-! ## The test of a cut -/
/-- first number 0: PACK, 1: ANGLE with the grid `G`, else ANGLE with the grid `G'` -/
def cutK (V : Vl) (N B : Nat) (G G' : Gr) (d : List Nat) (w : Nat) : Bool :=
  force (Nat.shiftRight w 3) fun S =>
  pop d fun k d => pop d fun nf d => pop d fun FL d => pop d fun r d => pop d fun e d => pop d fun a d => pop d fun b d =>
  Nat.rec (motive := fun _ => Bool) (pack V B S nf FL r e a b)
    (fun k _ => pop d fun ET d => pop d fun s d => pop d fun LN d => pop d fun CC d => pop d fun H _ =>
      Nat.rec (motive := fun _ => Bool) (angle G N S nf FL r e a b ET s LN CC H) (fun _ _ => angle G' N S nf FL r e a b ET s LN CC H) k) k
end Tammes.Big.C.L32
