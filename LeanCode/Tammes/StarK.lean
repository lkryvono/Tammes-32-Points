module

public import Tammes.FaceTabK

/-! # Lower bounds for stars, the kernel part (worker E), Init only

Tables of the functions of a side in lanes of 42 bits (wide enough for the weights of X4, up to 5e5): `A = 2^18 - AL`, `X = 2^18 + XU`, `Y = 2^18 - XL`, `N = 2^18 + NU`,
`Q = 2^18 + QU` (names as in `Tammes/FaceTabK.lean`). A side has a weight `-a ≤ 0` and an edge number `E` with four fields of 16 bits: `n`, `q`, and the transfer `p - m`.
`fc`: three sides are at most `M`, stored as `M + 2^40`, at all nodes. `f2`, `f4`, `f8`: the same for all choices of the free corners that pay `e (θ - an)`. `Rw`: a star with its second
ring, `Pr`: two adjacent stars, `Sg`: one star. Data of X4 (cert/work/x4/large/full<N>.json, tilt<N>.json). -/

@[expose] public noncomputable section
namespace Tammes.StarK
open FaceK (force and2 all leI)
set_option linter.unusedVariables false

/-- the packed tables of one side in one block -/
structure Sb where
  (A X Y N Q : Nat)
structure Bk where
  (a b c : Sb) (one hi : Nat)

/-- `s + c t` -/
def ad (c t s : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (Nat.add s (Nat.mul c t)) s (Nat.beq c 0)
def fE (E i : Nat) : Nat := Nat.land (Nat.shiftRight E i) 65535
/-- one side -/
def sv (k : Sb) (a n q p m s : Nat) : Nat := ad m k.Y (ad p k.X (ad q k.Q (ad n k.N (ad a k.A s))))
def loop (g : Bk → Nat) (L : List Bk) : Bool := List.rec (motive := fun _ => Bool) true (fun k _ ih => and2 (Nat.beq (Nat.land (g k) k.hi) 0) ih) L
def sum5 (a b c d e : Nat) : Nat := Nat.add (Nat.add (Nat.add a b) (Nat.add c d)) e
/-- **three sides**: `a` minus the weight, `E` the edge, `M` the bound plus `2^40` -/
def fc (L : List Bk) (a0 E0 a1 E1 a2 E2 M : Nat) : Bool :=
  force (fE E0 0) fun n0 => force (fE E0 16) fun q0 => force (fE E0 32) fun p0 => force (fE E0 48) fun m0 =>
  force (fE E1 0) fun n1 => force (fE E1 16) fun q1 => force (fE E1 32) fun p1 => force (fE E1 48) fun m1 =>
  force (fE E2 0) fun n2 => force (fE E2 16) fun q2 => force (fE E2 32) fun p2 => force (fE E2 48) fun m2 =>
  force (Nat.add (sum5 a0 n0 q0 p0 m0) (Nat.add (sum5 a1 n1 q1 p1 m1) (sum5 a2 n2 q2 p2 m2))) fun A => force (Nat.add M (Nat.mul 262144 A)) fun T =>
  and2 (and2 (Nat.blt A 2097152) (Nat.beq (Nat.add (Nat.mul p0 m0) (Nat.add (Nat.mul p1 m1) (Nat.mul p2 m2))) 0)) (and2 (Nat.ble 1099511627776 T) (force (Nat.sub 3298534883327 T) fun D =>
    loop (fun k => sv k.c a2 n2 q2 p2 m2 (sv k.b a1 n1 q1 p1 m1 (sv k.a a0 n0 q0 p0 m0 (Nat.mul D k.one)))) L))

/-- parameters: `G = 2 S + 2^21`, the constant of the cost, the quadratic coefficient as an edge number, the correction for low degrees and its anchor -/
structure Pm where
  (L : List Bk) (S b q e an : Nat)
/-- the edge of the boundary -/
def Pm.bd (P : Pm) : Nat := Nat.mul 65536 P.q
/-- `k` corners pay at the sides with the numbers `k0, k1, k2` -/
def fk (P : Pm) (a0 E0 a1 E1 a2 E2 M k k0 k1 k2 : Nat) : Bool :=
  force (Nat.mul P.e k0) fun e0 => force (Nat.mul P.e k1) fun e1 => force (Nat.mul P.e k2) fun e2 =>
  and2 (and2 (Nat.ble e0 a0) (and2 (Nat.ble e1 a1) (Nat.ble e2 a2)))
    (force (Nat.sub a0 e0) fun a0 => force (Nat.sub a1 e1) fun a1 => force (Nat.sub a2 e2) fun a2 => force (Nat.add M (Nat.mul (Nat.mul P.e P.an) k)) fun M => fc P.L a0 E0 a1 E1 a2 E2 M)
/-- the test `f` only if `e > 0` -/
def ife (P : Pm) (f : Bool) : Bool := Nat.rec (motive := fun _ => Bool) true (fun _ _ => f) P.e
/-- the corner 1 is free -/
def f1 (P : Pm) (a0 E0 a1 E1 a2 E2 M : Nat) : Bool := and2 (fc P.L a0 E0 a1 E1 a2 E2 M) (ife P (fk P a0 E0 a1 E1 a2 E2 M 1 1 1 0))
/-- the corner 2 is free -/
def f2 (P : Pm) (a0 E0 a1 E1 a2 E2 M : Nat) : Bool := and2 (fc P.L a0 E0 a1 E1 a2 E2 M) (ife P (fk P a0 E0 a1 E1 a2 E2 M 1 0 1 1))
/-- the corners 1 and 2 are free -/
def f4 (P : Pm) (a0 E0 a1 E1 a2 E2 M : Nat) : Bool := and2 (fc P.L a0 E0 a1 E1 a2 E2 M) (ife P (and2 (fk P a0 E0 a1 E1 a2 E2 M 1 1 1 0) (and2 (fk P a0 E0 a1 E1 a2 E2 M 1 0 1 1) (fk P a0 E0 a1 E1 a2 E2 M 2 1 2 1))))
/-- all corners are free -/
def f8 (P : Pm) (a E M : Nat) : Bool := and2 (fc P.L a E a E a E M) (ife P (and2 (and2 (fk P a E a E a E M 1 1 0 1) (and2 (fk P a E a E a E M 1 1 1 0) (fk P a E a E a E M 1 0 1 1)))
  (and2 (and2 (fk P a E a E a E M 2 2 1 1) (and2 (fk P a E a E a E M 2 1 2 1) (fk P a E a E a E M 2 1 1 2))) (fk P a E a E a E M 3 2 2 2))))
/-- the cost of a face is nonnegative -/
def base (P : Pm) : Bool := and2 (Nat.ble P.b 1099511627776) (and2 (Nat.blt P.q 65536) (f8 P (Nat.mul 2 P.S) P.bd (Nat.sub 1099511627776 P.b)))

/-- the edge in the other direction -/
def rv (E : Nat) : Nat := Nat.add (Nat.land E 4294967295) (Nat.add (Nat.shiftLeft (fE E 48) 32) (Nat.shiftLeft (fE E 32) 48))
def nth (l : List Nat) : Nat → Nat := List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun a _ ih i => Nat.rec (motive := fun _ => Nat) a (fun i _ => ih i) i) l
def nthL (l : List (List Nat)) : Nat → List Nat := List.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun a _ ih i => Nat.rec (motive := fun _ => List Nat) a (fun i _ => ih i) i) l
def sumL (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add a ih) l
def lng (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) l
/-- `2 S - μ - ν` if this is a natural number; the multipliers are stored plus `2^20` -/
def wt {α : Type} (P : Pm) (z : α) (x y : Nat) (f : Nat → α) : α := force (Nat.add x y) fun t => force (Nat.add (Nat.mul 2 P.S) 2097152) fun G =>
  Bool.rec (motive := fun _ => α) z (force (Nat.sub G t) f) (Nat.ble t G)
def z0 : Nat := 1048576

/-- the final inequality: `s` the score, `mu` the sum of the multipliers (`k` numbers plus `2^20`), `Ms` the sum of `nf` bounds, `lo` low marked vertices with the sum `ld` of the degrees -/
def score (P : Pm) (s mu k Ms nf lo ld : Nat) : Bool :=
  let c := Int.sub (Int.ofNat mu) (Int.ofNat (Nat.add (Nat.mul 1048576 k) (Nat.mul P.e lo)))
  let r := Int.mul 1000000000000000 (Int.sub (Int.sub (Int.ofNat (Nat.add (Nat.add s (Nat.mul nf P.b)) Ms)) (Int.ofNat (Nat.mul 1099511627776 nf))) (Int.ofNat (Nat.mul (Nat.mul P.e P.an) ld)))
  and2 (leI r (Int.mul c 411774832291321348096)) (leI r (Int.mul c 411774832291321479168))
/-- for a degree with the code `n` (degree minus 4): 1 if it is low -/
def low (n : Nat) : Nat := Bool.rec (motive := fun _ => Nat) 0 1 (Nat.ble n 1)
def lowd (n : Nat) : Nat := Bool.rec (motive := fun _ => Nat) 0 (Nat.add n 4) (Nat.ble n 1)

/-- one star: the code of the degree, the multiplier, the edge, the bound of a face, the score -/
structure Sg where
  (n m E M s : Nat)
def sgOK (P : Pm) (r : Sg) : Bool :=
  and2 (wt P false r.m z0 fun a => wt P false z0 z0 fun o => force (rv r.E) fun E' => f4 P a r.E o P.bd a E' r.M)
    (score P r.s r.m 1 (Nat.mul (Nat.add r.n 4) r.M) (Nat.add r.n 4) (low r.n) (lowd r.n))

/-- two adjacent stars: codes of the degrees, multipliers, the common edge, the edges `1, ...` of both, the two common faces, the other faces, the score -/
structure Pr where
  (n k m0 m1 E : Nat) (V U : List Nat) (M0 M1 : Nat) (MV MU : List Nat) (s : Nat)
def prOK (P : Pm) (r : Pr) : Bool :=
  wt P false r.m0 z0 fun a => wt P false r.m1 z0 fun c => wt P false r.m0 r.m1 fun x => wt P false z0 z0 fun o => force (rv r.E) fun E' =>
  and2 (force (nth r.U (Nat.add r.k 2)) fun A => force (rv (nth r.V 0)) fun B => f1 P c A a B x r.E r.M0)
  (and2 (force (nth r.V (Nat.add r.n 2)) fun A => force (rv (nth r.U 0)) fun B => f1 P a A c B x E' r.M1)
  (and2 (all (Nat.add r.n 2) fun i => force (nth r.V i) fun A => force (rv (nth r.V (Nat.add i 1))) fun B => force (nth r.MV i) fun M => f4 P a A o P.bd a B M)
  (and2 (all (Nat.add r.k 2) fun i => force (nth r.U i) fun A => force (rv (nth r.U (Nat.add i 1))) fun B => force (nth r.MU i) fun M => f4 P c A o P.bd c B M)
  (and2 (and2 (Nat.beq (lng r.MV) (Nat.add r.n 2)) (Nat.beq (lng r.MU) (Nat.add r.k 2)))
    (score P r.s (Nat.add r.m0 r.m1) 2 (Nat.add (Nat.add r.M0 r.M1) (Nat.add (sumL r.MV) (sumL r.MU))) (Nat.add (Nat.add r.n r.k) 6) (Nat.add (low r.n) (low r.k)) (Nat.add (lowd r.n) (lowd r.k)))))))

/-- a star with its second ring: `w` the codes of the degrees of the neighbours; multipliers of the centre and of the neighbours; the edges from the centre, between the neighbours, to the
outside; the bounds of the faces at the centre, of the opposite faces, of the other faces; the score -/
structure Rw where
  (w : List Nat) (m0 : Nat) (m W Z : List Nat) (U : List (List Nat)) (MC MO : List Nat) (MF : List (List Nat)) (s : Nat)
def ringFace (P : Pm) (r : Rw) (d i : Nat) : Bool :=
  force (Nat.mod (Nat.add i 1) d) fun j => force (nth r.w i) fun n => force (nth r.m i) fun x => force (nth r.m j) fun y =>
  wt P false r.m0 x fun a0 => wt P false x y fun a1 => wt P false r.m0 y fun a2 => wt P false x z0 fun ax => wt P false y z0 fun ay => wt P false z0 z0 fun o =>
  force (nth r.W i) fun A => force (nth r.Z i) fun B => force (rv (nth r.W j)) fun C => force (nth r.MC i) fun M =>
  and2 (fc P.L a0 A a1 B a2 C M)
  (and2 (force (rv B) fun B => force (nth (nthL r.U i) n) fun A => force (rv (nth (nthL r.U j) 0)) fun C => force (nth r.MO i) fun M => f2 P a1 B ax A ay C M)
  (and2 (Nat.beq (lng (nthL r.MF i)) n)
    (all n fun k => force (nth (nthL r.U i) k) fun A => force (rv (nth (nthL r.U i) (Nat.add k 1))) fun B => force (nth (nthL r.MF i) k) fun M => f4 P ax A o P.bd ax B M)))
def sumLL (l : List (List Nat)) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add (sumL a) ih) l
def cnt (f : Nat → Nat) (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add (f a) ih) l
def ringOK (P : Pm) (r : Rw) : Bool :=
  force (lng r.w) fun d =>
  and2 (and2 (Nat.ble 4 d) (and2 (Nat.beq (lng r.m) d) (and2 (Nat.beq (lng r.MC) d) (and2 (Nat.beq (lng r.MO) d) (Nat.beq (List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) r.MF) d)))))
  (and2 (all d fun i => ringFace P r d i)
    (score P r.s (Nat.add r.m0 (sumL r.m)) (Nat.add d 1) (Nat.add (Nat.add (sumL r.MC) (sumL r.MO)) (sumLL r.MF)) (Nat.add (Nat.mul 2 d) (sumL r.w))
      (Nat.add (low (Nat.sub d 4)) (cnt low r.w)) (Nat.add (lowd (Nat.sub d 4)) (cnt lowd r.w))))
def allL {α : Type} (f : α → Bool) (l : List α) : Bool := List.rec (motive := fun _ => Bool) true (fun a _ ih => and2 (f a) ih) l

/-! ### The tables -/
/-- number of the lanes `(i, j)` with `a ≤ i < a + c`, if `a + c ≤ n` -/
def cT (n a c : Nat) : Nat := Nat.sub (Nat.mul c (Nat.sub n a)) (Nat.div (Nat.mul c (Nat.sub c 1)) 2)
/-- `1` in the lowest `k` lanes -/
def on (k : Nat) : Nat := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 42 k)) 1) 4398046511103
def tree (n : Nat) (cn : Nat → Nat → Nat) (f : Nat → Nat) (d : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun a => f a) (fun d ih a => force (Nat.add a (Nat.pow 2 d)) fun b =>
    Bool.rec (motive := fun _ => Nat) (ih a) (Nat.add (ih a) (Nat.shiftLeft (ih b) (Nat.mul 42 (cn a (Nat.pow 2 d))))) (Nat.blt b n)) d
def row (n e : Nat) (g : Nat → Nat) : Nat := tree n (fun _ c => c) g e 0
/-- one level: the node `(i, j)` has the value `g i`, `g j`, `g (n - 1 - i - j)` -/
def lv0 (n e : Nat) (g : Nat → Nat) : Nat := tree n (cT n) (fun i => Nat.mul (g i) (on (Nat.sub n i))) e 0
def lv1 (n e : Nat) (g : Nat → Nat) : Nat := force (row n e g) fun X => tree n (cT n) (fun i => Nat.land X (Nat.sub (Nat.pow 2 (Nat.mul 42 (Nat.sub n i))) 1)) e 0
def lv2 (n e : Nat) (g : Nat → Nat) : Nat := force (row n e fun i => force (Nat.sub (Nat.sub n 1) i) g) fun X => tree n (cT n) (fun i => Nat.shiftRight X (Nat.mul 42 i)) e 0
/-- several levels -/
def lvs (L : Nat) (h : Nat → Nat) (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun r _ ih => Nat.add (force r h) (Nat.shiftLeft ih (Nat.mul 42 L))) l
/-- the entry `c` of the node `i` of a row, plus or minus -/
def raw (r i c : Nat) : Nat := Nat.land (Nat.shiftRight r (Nat.mul 40 (Nat.add 1 (Nat.add (Nat.mul 21 i) c)))) 1099511627775
def upN (c r i : Nat) : Nat := Nat.sub (raw r i (Nat.add 5 c)) 274877644800
def lwN (c r i : Nat) : Nat := Nat.sub 274878169088 (raw r i (Nat.add 5 c))
def sbOK (L : Nat) (lv : (Nat → Nat) → Nat) (l : List Nat) (T : Sb) : Bool :=
  and2 (Nat.beq T.A (lvs L (fun r => lv (lwN 1 r)) l)) (and2 (Nat.beq T.X (lvs L (fun r => lv (upN 2 r)) l)) (and2 (Nat.beq T.Y (lvs L (fun r => lv (lwN 3 r)) l))
  (and2 (Nat.beq T.N (lvs L (fun r => lv (upN 4 r)) l)) (Nat.beq T.Q (lvs L (fun r => lv (upN 6 r)) l)))))
def bOK (n e L : Nat) (l : List Nat) (B : Bk) : Bool :=
  and2 (sbOK L (lv0 n e) l B.a) (and2 (sbOK L (lv1 n e) l B.b) (and2 (sbOK L (lv2 n e) l B.c)
  (and2 (Nat.beq B.one (on (Nat.mul l.length L))) (Nat.beq B.hi (Nat.mul 2199023255552 B.one)))))
def seg (n e L s : Nat) (Bs : List Bk) : Nat → List Nat → Bool :=
  List.rec (motive := fun _ => Nat → List Nat → Bool) (fun c _ => Nat.beq c 0) (fun B _ ih c l =>
    Nat.rec (motive := fun _ => Bool) true (fun c _ => and2 (bOK n e L (l.take s) B) (ih c (l.drop s))) c) Bs
def segs (n e s : Nat) (Bs : List Bk) (l : List Nat) (a c : Nat) : Bool :=
  force (cT n 0 n) fun L => force (Nat.mul s a) fun x => seg n e L s (Bs.drop a) c (l.drop x)

end Tammes.StarK
