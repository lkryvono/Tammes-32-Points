import Tammes.StarClsK

/-! # Kernel checks of the two cuts PACK and ANGLE for a state of the search (up to 31 labels)

`S`: the state, layout of `BigKernel`: byte `32 y + x` = 8 times the third vertex, byte `x` = label code (0: no label), byte `1024` = 8 times the number of labels,
byte `1024 + x` = 192 + 8 times the number of known neighbours, byte `1148 + h` (`1152` for `h = 4`) = 255 - number of the unassigned vertices of degree `h`.
A list of known faces: codes `32 y + x` of the darts `x y` with `x < y`, `x <` third vertex, increasing. -/

noncomputable section
namespace Tammes.Big.C

def force {α : Type} (e : Nat) (f : Nat → α) : α := Nat.rec (motive := fun _ => α) (f 0) (fun n _ => f n) (Nat.add e 1)
def an (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a
def oor (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) b true a
def ite {α : Type} (c : Bool) (a b : α) : α := Bool.rec (motive := fun _ => α) b a c
/-- `p i` for all `i < n` -/
def all (n : Nat) (p : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) true (fun i r => an (p i) r) n
/-- `p i` for one `i ≤ n` -/
def ex (n : Nat) (p : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (p 0) (fun i r => oor (p (Nat.add i 1)) r) n
def sm (n : Nat) (f : Nat → Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun i r => Nat.add r (f i)) n
def orr (n : Nat) (f : Nat → Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun i r => Nat.lor r (f i)) n
def mx (a b : Nat) : Nat := force a fun a => force b fun b => ite (Nat.ble a b) b a
def mn (a b : Nat) : Nat := force a fun a => force b fun b => ite (Nat.ble a b) a b
/-- the field at the bit `p`, `m = 2^w - 1` -/
def fd (E p m : Nat) : Nat := Nat.land (Nat.shiftRight E p) m
def bt (S k : Nat) : Nat := Nat.land (Nat.shiftRight S (Nat.mul 8 k)) 255
/-- the third vertex -/
def th (S x y : Nat) : Nat := Nat.shiftRight (bt S (Nat.add (Nat.mul 32 y) x)) 3
/-- the degree of the vertex `x`, 0 if it is not assigned -/
def dg (S x : Nat) : Nat := Nat.sub (Nat.shiftRight (bt S x) 3) 24
def nn (S : Nat) : Nat := Nat.shiftRight (bt S 1024) 3
/-- number of the unassigned vertices of degree `j + 4` -/
def qu (S j : Nat) : Nat := Nat.sub 255 (bt S (Nat.add 1152 j))
def pw (k : Nat) : Nat := Nat.shiftLeft 1 k
def bit (D k : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight D k) 1) 1

/-! ## The known faces -/
/-- the face `i` of the list `FL` with fields of `st` bits -/
def fa {α : Type} (S FL st i : Nat) (k : Nat → Nat → Nat → α) : α :=
  force (fd FL (Nat.mul st i) 1023) fun c => force (Nat.land c 31) fun x => force (Nat.shiftRight c 5) fun y => force (th S x y) fun z => k x y z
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
/-- the packed tables of one side of a face: `2^18 + upper`, `2^18 - lower`, lanes of 48 bits -/
structure Sd where
  (AU AL NU NL QU QL XU XL : Nat)
/-- a grid: the three sides, 1 in every lane; `lo`, `hh`: extreme values of the sum of two `2^18 - lower` of the first function -/
structure Gr where
  (a b c : Sd) (one lo hh : Nat)

/-! numbers with a sign: `2^26` is the sign bit -/
def neg (v : Nat) : Nat := ite (Nat.ble 67108864 v) (Nat.sub v 67108864) 0
def pos (v : Nat) : Nat := ite (Nat.ble 67108864 v) 0 v
def sz (v : Nat) : Nat := ite (Nat.ble 67108864 v) (Nat.sub v 67108864) v
/-- `g + v T`, by the sign with the table `U` or `L` -/
def sg (v U L g : Nat) : Nat := ite (Nat.beq v 0) g (ite (Nat.ble 67108864 v) (Nat.add g (Nat.mul (Nat.sub v 67108864) L)) (Nat.add g (Nat.mul v U)))
/-- record of an edge, 107 bits: `a` 26 bits, `b`, `c`, `t` 27 bits with sign -/
def rec4 {α : Type} (E : Nat) (k : Nat → Nat → Nat → Nat → α) : α :=
  force (Nat.land E 67108863) fun a => force (fd E 26 134217727) fun b => force (fd E 53 134217727) fun c => force (fd E 80 134217727) fun t => k a b c t
/-- the multiplier `a + b x + c x²` is nonnegative on `0 ≤ x ≤ 3` -/
def nneg (a b c : Nat) : Bool :=
  an (Nat.ble (Nat.mul 3 (neg b)) (Nat.add (Nat.mul 2 a) (Nat.mul 3 (pos b)))) (Nat.ble (Nat.add (Nat.mul 3 (neg b)) (Nat.mul 9 (neg c))) (Nat.add a (Nat.add (Nat.mul 3 (pos b)) (Nat.mul 9 (pos c)))))
/-- one side: `g` the value, `s` the sum of the absolute values; `o`: from the smaller to the larger label, only there the sign of the multiplier is tested -/
def side (T : Sd) (o : Bool) (E g s : Nat) (k : Nat → Nat → Bool) : Bool :=
  rec4 E fun a b c t => an (oor (ite o false true) (nneg a b c)) (k (sg t (ite o T.XU T.XL) (ite o T.XL T.XU) (sg c T.QU T.QL (sg b T.NU T.NL (Nat.add g (Nat.mul a T.AU))))) (Nat.add s (Nat.add a (Nat.add (sz b) (Nat.add (sz c) (sz t))))))
/-- the record of the edge `u v`: that of the smaller and the larger label in `EM` if both darts are known, else the common one `CC` -/
def er (D EM CC u v : Nat) : Nat :=
  ite (an (bit D (Nat.add (Nat.mul 32 u) v)) (bit D (Nat.add (Nat.mul 32 v) u))) (fd EM (Nat.mul 107 (ite (Nat.blt u v) (Nat.add (Nat.mul 32 v) u) (Nat.add (Nat.mul 32 u) v))) 162259276829213363391578010288127) CC
/-- all lanes of `g` are at most `Z - 2^46`, `Z = M + 2^18 s` -/
def le (one hi g M s : Nat) : Bool :=
  force (Nat.add M (Nat.mul 262144 s)) fun Z => an (Nat.ble Z 211106232532991) (an (Nat.ble s 268435455) (Nat.beq (Nat.land (Nat.add g (Nat.mul (Nat.sub 211106232532991 Z) one)) hi) 0))
/-- the weights and the prices: 66 bits for each vertex: `m = -w` 23 bits, `n = λ + 2^42` 43 bits; a line has the same form -/
def wt (WL x : Nat) : Nat := fd WL (Nat.mul 66 x) 8388607
def lm (WL x : Nat) : Nat := fd WL (Nat.add (Nat.mul 66 x) 23) 8796093022207
/-- a known face; `K0 K1 K2`: the tables of the weights, sides `a b`, `b c`, `c a` -/
def face (G : Gr) (hi K0 K1 K2 D EM CC WL M x y z : Nat) : Bool :=
  force (wt WL x) fun u => force (wt WL y) fun v => force (wt WL z) fun w =>
  side G.a true (er D EM CC x y) (Nat.add (Nat.mul u K2) (Nat.add (Nat.mul v K0) (Nat.mul w K1))) (Nat.mul 2 (Nat.add u (Nat.add v w))) fun g s =>
  side G.b (Nat.blt y z) (er D EM CC y z) g s fun g s => side G.c false (er D EM CC z x) g s fun g s => force s fun s => le G.one hi g M s

/-- the larger one in every lane, all lanes below `2^47` -/
def lmax (hi a b : Nat) : Nat := force (Nat.sub (Nat.add a hi) b) fun d => force (Nat.land d hi) fun m => Nat.add b (Nat.land d (Nat.sub m (Nat.shiftRight m 47)))
/-- the line `(m, n)` in the lanes: `m T + 2^43 - n - 2^19 m` -/
def ln (one T m n : Nat) : Nat := Nat.add (Nat.mul m T) (Nat.mul (Nat.sub 8796093022208 (Nat.add n (Nat.mul 524288 m))) one)
/-- the largest one of the lines `0 … s` -/
def cor (one hi LN T s : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (ln one T (wt LN 0) (lm LN 0)) (fun i r => force (ln one T (wt LN (Nat.add i 1)) (lm LN (Nat.add i 1))) fun a => force r fun b => lmax hi a b) s
def linesOK (LN s : Nat) : Bool := all (Nat.add s 1) fun i => Nat.ble (Nat.add (lm LN i) (Nat.mul 524288 (wt LN i))) 8796093022208
/-- the unknown faces: the common record (transfer 0: below `2^80`), the corners -/
def out (G : Gr) (hi K0 K1 K2 LN s CC H : Nat) : Bool :=
  an (an (Nat.blt CC 1208925819614629174706176) (linesOK LN s)) (side G.a true CC (Nat.add (cor G.one hi LN K0 s) (Nat.add (cor G.one hi LN K1 s) (cor G.one hi LN K2 s))) 0 fun g s => side G.b true CC g s fun g s => side G.c true CC g s fun g s =>
    force (Nat.add H (Nat.mul 262144 s)) fun Z => an (Nat.ble Z 140737488355327) (an (Nat.ble s 67108864) (Nat.beq (Nat.land (Nat.add g (Nat.mul (Nat.sub 140737488355327 Z) G.one)) hi) 0)))
/-- the slot `v = m + 2^23 n` lies below one of the lines -/
def slotK (G : Gr) (LN s v : Nat) : Bool :=
  ex s fun i => force (fd LN (Nat.mul 66 i) 73786976294838206463) fun l => oor (Nat.beq v l)
    (force (Nat.land v 8388607) fun m => force (Nat.land l 8388607) fun p =>
      force (Nat.add (Nat.shiftRight l 23) (Nat.mul 524288 p)) fun a => force (Nat.add (Nat.shiftRight v 23) (Nat.mul 524288 m)) fun b =>
      an (Nat.ble (Nat.add (Nat.mul m G.lo) a) (Nat.add (Nat.mul p G.lo) b)) (Nat.ble (Nat.add (Nat.mul m G.hh) a) (Nat.add (Nat.mul p G.hh) b)))
/-- known neighbours of `x` -/
def kn (S x : Nat) : Nat := Nat.sub (Nat.shiftRight (bt S (Nat.add 1024 x)) 3) 24
/-- the quota `j + 4` counts for a vertex with `k` known neighbours -/
def al (S k j : Nat) : Bool := an (Nat.blt 0 (qu S j)) (Nat.ble k (Nat.add j 4))
def four (p : Nat → Bool) : Bool := an (p 0) (an (p 1) (an (p 2) (p 3)))
def mx4 (f : Nat → Nat) : Nat := mx (f 0) (mx (f 1) (mx (f 2) (f 3)))
def sm4 (f : Nat → Nat) : Nat := Nat.add (f 0) (Nat.add (f 1) (Nat.add (f 2) (f 3)))
/-- an open vertex: its slot; its number of faces is at most its degree -/
def vok (G : Gr) (S c WL LN s x : Nat) : Bool :=
  force (dg S x) fun d => force (bt c x) fun f => oor (an (Nat.blt 0 d) (Nat.beq f d))
    (an (slotK G LN s (fd WL (Nat.mul 66 x) 73786976294838206463)) (ite (Nat.blt 0 d) (Nat.ble f d) (force (kn S x) fun k => four fun j => oor (ite (al S k j) false true) (Nat.ble f (Nat.add j 4)))))
/-- `r λ + 2^42 b`, `λ = L - 2^42` -/
def tl (r L b : Nat) : Nat := Nat.add (Nat.mul r L) (Nat.mul 4398046511104 (Nat.sub b r))
/-- the term of a vertex plus `2^48`; `ET`: the prices of the quotas plus `2^47`, 48 bits each -/
def vb (S c WL ET x : Nat) : Nat :=
  force (dg S x) fun d => force (bt c x) fun f => force (lm WL x) fun L => ite (Nat.blt 0 d) (tl (Nat.sub d f) L 64)
    (force (kn S x) fun k => mx4 fun j => ite (al S k j) (Nat.sub (tl (Nat.sub (Nat.add j 4) f) L 96) (fd ET (Nat.mul 48 j) 281474976710655)) 0)
/-- `2 π 2^16 m`, rounded up -/
def tp (m : Nat) : Nat := Nat.add 1 (Nat.shiftRight (Nat.mul 105414358 m) 8)
/-- the term of an unseen vertex plus `2^48` -/
def ub (S UL ET : Nat) : Nat :=
  mx4 fun j => ite (Nat.blt 0 (qu S j)) (Nat.sub (Nat.add (tl (Nat.add j 4) (lm UL j) 96) (tp (wt UL j))) (fd ET (Nat.mul 48 j) 281474976710655)) 0
/-- `N` vertices; `nf` faces `FL` (10 bits code, 48 bits bound); `R` records `EN` of 107 bits with the code in 10 bits; weights and prices `WL`, unseen `UL`; `ET`; lines `0 … s`; `CC`, `H` -/
def angle (G : Gr) (N S nf FL R EN WL UL ET s LN CC H : Nat) : Bool :=
  force (nn S) fun n => pas S FL 58 nf fun D c =>
  force (Nat.shiftLeft G.one 47) fun hi => force (Nat.add G.a.AL G.b.AL) fun K0 => force (Nat.add G.b.AL G.c.AL) fun K1 => force (Nat.add G.c.AL G.a.AL) fun K2 =>
  force (sm R fun i => force (fd EN (Nat.mul 117 i) 166153499473114484112975882535043071) fun e => Nat.shiftLeft (Nat.land e 162259276829213363391578010288127) (Nat.mul 107 (Nat.shiftRight e 107))) fun EM =>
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
/-- the row `R` of `RW`: 24 bits: kind 2, `x` 5, `y` 5, amount 12 -/
def row {α : Type} (S RW R : Nat) (one : Nat → Nat → α) (two : Nat → Nat → Nat → α) (rng : Nat → Nat → List Nat → α) : α :=
  force (fd RW (Nat.mul 24 R) 16777215) fun e => force (fd e 2 31) fun x => force (fd e 7 31) fun y => force (Nat.shiftRight e 12) fun a =>
  Nat.rec (motive := fun _ => α) (one a x) (fun k _ => Nat.rec (motive := fun _ => α) (two a x y) (fun _ _ => rng a x (ring S x (dg S x) y)) k) (Nat.land e 3)
def idk (n x : Nat) : Bool := an (Nat.ble 1 x) (Nat.ble x n)
/-- all labels in the list are assigned vertices, and the third vertices of `x` with them are known -/
def rngK (S n x : Nat) (L : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun y _ ih => an (an (an (idk n y) (Nat.blt 0 (dg S y))) (Nat.blt 0 (th S x y))) ih) L
def rowOK (S n RW R : Nat) : Bool :=
  row S RW R (fun _ x => idk n x) (fun _ x y => an (an (idk n x) (Nat.blt 0 (dg S x))) (an (an (idk n y) (Nat.blt 0 (dg S y))) (Nat.blt 0 (Nat.add (th S x y) (th S y x)))))
    fun _ x L => an (an (idk n x) (Nat.blt 0 (dg S x))) (rngK S n x L)
/-- the vertices of a row, bit `Wd x` for the vertex `x` -/
def ms (Wd : Nat) (L : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun y _ ih => Nat.lor (pw (Nat.mul Wd y)) ih) L
/-- lane `x` of `Wd = 16 r` bits: the amounts of the rows with the vertex `x`, 16 bits for each row -/
def chm (S RW r Wd : Nat) : Nat :=
  sm r fun R => row S RW R (fun a x => Nat.shiftLeft (Nat.mul a (ms Wd [x])) (Nat.mul 16 R)) (fun a x y => Nat.shiftLeft (Nat.mul a (ms Wd [x, y])) (Nat.mul 16 R))
    fun a x L => Nat.shiftLeft (Nat.mul a (ms Wd (List.cons x L))) (Nat.mul 16 R)
def amts (S RW r : Nat) : Nat := sm r fun R => row S RW R (fun a _ => a) (fun a _ _ => a) fun a _ _ => a
def lane (A Wd mk x : Nat) : Nat := Nat.land (Nat.shiftRight A (Nat.mul Wd x)) mk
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
def pop (L : List Nat) (k : Nat → List Nat → Bool) : Bool := List.rec (motive := fun _ => Bool) false (fun a t _ => k a t) L
/-- first number 0: PACK, 1: ANGLE with the grid `G`, else ANGLE with the grid `G'` -/
def cutK (V : Vl) (N B : Nat) (G G' : Gr) (d : List Nat) (S : Nat) : Bool :=
  pop d fun k d => pop d fun nf d => pop d fun FL d => pop d fun r d => pop d fun e d => pop d fun a d => pop d fun b d =>
  Nat.rec (motive := fun _ => Bool) (pack V B S nf FL r e a b)
    (fun k _ => pop d fun ET d => pop d fun s d => pop d fun LN d => pop d fun CC d => pop d fun H _ =>
      Nat.rec (motive := fun _ => Bool) (angle G N S nf FL r e a b ET s LN CC H) (fun _ _ => angle G' N S nf FL r e a b ET s LN CC H) k) k
end Tammes.Big.C
