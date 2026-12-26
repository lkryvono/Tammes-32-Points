module

public import Tammes.StarK

/-! # Prices of stars for one class of degrees, the kernel part (worker E), Init only

`Vl`: lower bounds for one cost, by the codes `degree - 4`: single stars, adjacent stars, stars with their second rings by the number `cod` of the word (first letter lowest, base 4).
`covD`: every nonzero bound of a word has a row (`Rw`), after a turn or a reflection. `Mu`: the multipliers of one cost (the multiplier `g` is `2 h`, `u` and `w` are stored plus `2^40`).
`leaf`: the inequality for one word; `cls`: all words that fit into a class. The method is X4's (cert/work/x4/large/PROOF.md). -/

@[expose] public noncomputable section
namespace Tammes.StarK
open FaceK (force and2 all)
set_option linter.unusedVariables false

structure Vl where
  (L D R0 R1 R2 R3 : Nat)
def f64 (T i : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul 64 i)) 18446744073709551615
def fw (T i : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul 160 i)) 1461501637330902918203684832716283019655932542975
def f40 (T i : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul 40 i)) 1099511627775
def Vl.R (V : Vl) (d : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) V.R0 (fun d _ => Nat.rec (motive := fun _ => Nat) V.R1 (fun d _ => Nat.rec (motive := fun _ => Nat) V.R2 (fun _ _ => V.R3) d) d) d

/-! ### Every bound has a row -/
def cod (w : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add a (Nat.mul 4 ih)) w
/-- the number of the word in the other direction -/
def codr (w : List Nat) : Nat → Nat := List.rec (motive := fun _ => Nat → Nat) (fun x => x) (fun a _ ih x => force (Nat.add a (Nat.mul 4 x)) ih) w
/-- `n` turns of the word with the number `c`: the bounds are at most `s`, the numbers are marked in `m`; `q` is `4^(d-1)` -/
def orb (T s q : Nat) (n : Nat) : Nat → Nat → (Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → (Nat → Bool) → Bool) (fun _ m k => k m)
    (fun _ ih c m k => and2 (Nat.ble (f40 T c) s) (force (Nat.lor m (Nat.shiftLeft 1 c)) fun m => force (Nat.add (Nat.div c 4) (Nat.mul q (Nat.mod c 4))) fun c => ih c m k)) n
def small4 (w : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun a _ ih => and2 (Nat.blt a 4) ih) w
/-- one row of the degree `d` -/
def cov1 (T q d : Nat) (r : Rw) (m : Nat) (k : Nat → Bool) : Bool :=
  and2 (and2 (Nat.beq (lng r.w) d) (small4 r.w)) (force (cod r.w) fun c => orb T r.s q d c m fun m => force (codr r.w 0) fun c => orb T r.s q d c m k)
def covL (T q d : Nat) (l : List Rw) : Nat → (Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → (Nat → Bool) → Bool) (fun m k => k m) (fun r _ ih m k => cov1 T q d r m fun m => ih m k) l
def covLL (T q d : Nat) (l : List (List Rw)) : Nat → (Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → (Nat → Bool) → Bool) (fun m k => k m) (fun r _ ih m k => covL T q d r m fun m => ih m k) l
/-- every word without mark has the bound 0 -/
def rest0 (T q m : Nat) : Bool := all q fun i => all 4 fun j => force (Nat.add (Nat.mul 4 i) j) fun c => Bool.rec (motive := fun _ => Bool) (Nat.beq (f40 T c) 0) true (Nat.testBit m c)
def covD (T q d : Nat) (l : List (List Rw)) : Bool := covLL T q d l 0 (rest0 T q)
def exL {α : Type} (f : α → Bool) (l : List α) : Bool := List.rec (motive := fun _ => Bool) false (fun a _ ih => Bool.rec (motive := fun _ => Bool) ih true (f a)) l
def covS (V : Vl) (l : List Sg) : Bool := all 4 fun a => exL (fun r => and2 (Nat.beq r.n a) (Nat.ble (f64 V.L a) r.s)) l
def covP (V : Vl) (l : List Pr) : Bool := all 4 fun a => all 4 fun b => force (f64 V.D (Nat.add (Nat.mul 4 a) b)) fun s =>
  exL (fun r => and2 (Nat.ble s r.s) (Bool.rec (motive := fun _ => Bool) (and2 (Nat.beq r.n b) (Nat.beq r.k a)) true (and2 (Nat.beq r.n a) (Nat.beq r.k b)))) l

/-! ### One class -/
structure Mu where
  (K lam B h l u w : Nat)
def oz : Nat := 1099511627776
/-- the multipliers are symmetric, and their sums over the corners of a triangle vanish -/
def Mu.ok (M : Mu) : Bool := all 4 fun a => all 4 fun b => and2 (Nat.beq (f64 M.l (Nat.add (Nat.mul 4 a) b)) (f64 M.l (Nat.add (Nat.mul 4 b) a)))
  (all 4 fun c =>
    let t (T : Nat) := Nat.beq (Nat.add (f64 T (Nat.add (Nat.mul 16 a) (Nat.add (Nat.mul 4 b) c))) (Nat.add (f64 T (Nat.add (Nat.mul 16 b) (Nat.add (Nat.mul 4 c) a)))
      (f64 T (Nat.add (Nat.mul 16 c) (Nat.add (Nat.mul 4 a) b))))) 3298534883328
    and2 (t M.u) (t M.w))
/-- one list after the other -/
def app (l m : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) m (fun a _ ih => a :: ih) l
/-- the sum over the pairs of neighbours in a list, `a` the letter before -/
def sp (f : Nat → Nat → Nat) (l : List Nat) : Nat → Nat := List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun b _ ih a => Nat.add (f a b) (ih b)) l
/-- the smallest value of four letters in a row, `p a b` the letters before -/
def mn (f : Nat → Nat → Nat → Nat → Nat) (l : List Nat) : Nat → Nat → Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat) (fun _ _ _ m => m)
    (fun r _ ih p a b m => force (f p a b r) fun v => Bool.rec (motive := fun _ => Nat) (ih a b r m) (ih a b r v) (Nat.ble v m)) l
/-- the value at the corner between `a` and `b` -/
def Mu.cor (M : Mu) (d p a b r : Nat) : Nat :=
  Nat.add (Nat.add (f64 M.h p) (f64 M.h r)) (Nat.add (Nat.add (f64 M.l (Nat.add (Nat.mul 4 d) a)) (f64 M.l (Nat.add (Nat.mul 4 d) b))) (f64 M.u (Nat.add (Nat.mul 16 d) (Nat.add (Nat.mul 4 a) b))))
def nth3 (w : List Nat) (f : Nat → Nat → Nat → List Nat → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a l _ => List.rec (motive := fun _ => Bool) false (fun b l _ => List.rec (motive := fun _ => Bool) false (fun c l _ => f a b c l) l) l) w
/-- the part of one cost in the inequality of the word `w = a b c l`, `D` letters round a vertex with the code `d`; `R` the bound of the ring; positive and negative terms -/
def comp (V : Vl) (M : Mu) (d D a b c : Nat) (l w : List Nat) (R p n : Nat) (f : Nat → Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f p n) (fun _ _ =>
    force (Nat.add (Nat.add M.K (Nat.mul 2 (f64 M.h d))) (mn (M.cor d) (app l [a, b, c]) a b c 1208925819614629174706176)) fun P =>
    force (Nat.add oz (cnt (fun x => Nat.mul 2 (Nat.add (f64 M.h x) (f64 M.l (Nat.add (Nat.mul 4 d) x)))) w)) fun Q =>
    force (Nat.add p (Nat.mul M.lam (Nat.add (Nat.add (Nat.mul (Nat.mul 2 (f64 M.h d)) R) (cnt (fun x => force (Nat.add (Nat.mul 4 d) x) fun i => Nat.mul (f64 M.l i) (f64 V.D i)) w))
      (Nat.mul M.B (sp (fun a b => f64 M.w (Nat.add (Nat.mul 16 d) (Nat.add (Nat.mul 4 a) b))) (b :: c :: app l [a]) a))))) fun p =>
    force (Nat.add n (Nat.mul M.lam (Nat.mul M.B (Nat.mul D oz)))) fun n =>
    Bool.rec (motive := fun _ => Bool) (f p (Nat.add n (Nat.mul M.lam (Nat.mul (Nat.sub Q P) M.B)))) (f (Nat.add p (Nat.mul M.lam (Nat.mul (Nat.sub P Q) (f64 V.L d)))) n) (Nat.ble Q P)) M.lam

/-- the bound of a ring is impossible: larger than the budget `B`, alone or with the rest `t` (the sum of the bounds of all stars) -/
def imp (V : Vl) (B t d R : Nat) (w : List Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Nat.blt (Nat.add (Nat.mul 3 B) (cnt (f64 V.L) w)) (Nat.add (Nat.add R (f64 V.L d)) t)) true (Nat.blt B R)
def orT (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) b true a
/-- the numbers of a word in the table of the search -/
def num5 (w : List Nat) : Nat → Nat := List.rec (motive := fun _ => Nat → Nat) (fun x => x) (fun a _ ih x => force (Nat.add (Nat.mul 5 x) (Nat.succ a)) ih) w
def num5r (w : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add (Nat.mul 5 ih) (Nat.succ a)) w

/-- the data of a class: two costs with multipliers, sums of the bounds of the stars, the divisor, the smallest values of the degrees (positive and negative part) -/
structure Cl where
  (V0 V1 : Vl) (M0 M1 : Mu) (t0 t1 Z P N : Nat)
def leaf (C : Cl) (e : Nat → Nat) (d D : Nat) (w : List Nat) : Bool :=
  orT (Nat.ble D (Nat.succ (cnt (fun x => Nat.rec (motive := fun _ => Nat) 1 (fun _ _ => 0) x) w)))
    (force (cod w) fun c => force (f40 (C.V0.R d) c) fun r0 => orT (imp C.V0 C.M0.B C.t0 d r0 w) (force (f40 (C.V1.R d) c) fun r1 => orT (imp C.V1 C.M1.B C.t1 d r1 w)
      (nth3 w fun a b c l => comp C.V0 C.M0 d D a b c l w r0 0 0 fun p n => comp C.V1 C.M1 d D a b c l w r1 p n fun p n =>
        force (Nat.add p (fw C.N d)) fun p => force (Nat.add n (fw C.P d)) fun n =>
        and2 (Nat.ble (Nat.add n (Nat.mul C.Z (e (num5 w 0)))) p) (Nat.ble (Nat.add n (Nat.mul C.Z (e (num5r w)))) p))))

/-- for all letters `d` with `n d > 0`; `k` gets the letter and the remaining numbers -/
def pick (k : Nat → Nat → Nat → Nat → Nat → Bool) (n0 n1 n2 n3 : Nat) : Bool :=
  and2 (Nat.rec (motive := fun _ => Bool) true (fun n _ => k 0 n n1 n2 n3) n0) (and2 (Nat.rec (motive := fun _ => Bool) true (fun n _ => k 1 n0 n n2 n3) n1)
    (and2 (Nat.rec (motive := fun _ => Bool) true (fun n _ => k 2 n0 n1 n n3) n2) (Nat.rec (motive := fun _ => Bool) true (fun n _ => k 3 n0 n1 n2 n) n3)))
/-- all words with `n` more letters before `w` -/
def words (f : List Nat → Bool) (n : Nat) : List Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => List Nat → Nat → Nat → Nat → Nat → Bool) (fun w _ _ _ _ => f w) (fun _ ih w => pick fun a => ih (a :: w)) n
def cls (C : Cl) (e : Nat → Nat → Nat) : Nat → Nat → Nat → Nat → Bool := pick fun d => words (leaf C (e (Nat.add d 4)) d (Nat.add d 4)) (Nat.add d 4) []
/-- the budget of a cost: `B` is at least the sum of the costs of all faces for `N` points, `n0`, `n1` of them with the degrees 4, 5 -/
def bud (P : Pm) (N n0 n1 B : Nat) : Bool := force (Nat.mul P.e (Nat.add n0 n1)) fun x => and2 (Nat.ble x (Nat.mul P.S N))
  (Nat.ble (Nat.add (Nat.mul 411774832291321479168 (Nat.sub (Nat.mul P.S N) x)) (Nat.mul 1000000000000000 (Nat.mul (Nat.mul P.e P.an) (Nat.add (Nat.mul 4 n0) (Nat.mul 5 n1)))))
    (Nat.mul 1000000000000000 (Nat.add B (Nat.mul P.b (Nat.sub (Nat.mul 2 N) 4)))))
/-- the sum over the degrees -/
def tot (f : Nat → Nat) (n0 n1 n2 n3 : Nat) : Nat := Nat.add (Nat.add (Nat.mul n0 (f 0)) (Nat.mul n1 (f 1))) (Nat.add (Nat.mul n2 (f 2)) (Nat.mul n3 (f 3)))
/-- the prices are at most `m` together -/
def Cl.fin (C : Cl) (m n0 n1 n2 n3 : Nat) : Bool :=
  Nat.blt (Nat.add (Nat.add (Nat.mul C.M0.lam (Nat.mul (Nat.mul 3 C.M0.K) C.M0.B)) (Nat.mul C.M1.lam (Nat.mul (Nat.mul 3 C.M1.K) C.M1.B))) (tot (fw C.N) n0 n1 n2 n3))
    (Nat.add (Nat.mul C.Z (Nat.succ m)) (tot (fw C.P) n0 n1 n2 n3))
/-- everything of a class except the words -/
def Cl.ok (C : Cl) (P0 P1 : Pm) (N m n0 n1 n2 n3 : Nat) : Bool :=
  and2 (and2 (C.M0.ok) (C.M1.ok)) (and2 (and2 (bud P0 N n0 n1 C.M0.B) (bud P1 N n0 n1 C.M1.B)) (and2 (and2 (Nat.beq C.t0 (tot (f64 C.V0.L) n0 n1 n2 n3)) (Nat.beq C.t1 (tot (f64 C.V1.L) n0 n1 n2 n3)))
    (C.fin m n0 n1 n2 n3)))
/-- the single stars exclude a class -/
def sing (V : Vl) (P : Pm) (N B n0 n1 n2 n3 : Nat) : Bool := and2 (bud P N n0 n1 B) (Nat.blt (Nat.mul 3 B) (tot (f64 V.L) n0 n1 n2 n3))
end Tammes.StarK
