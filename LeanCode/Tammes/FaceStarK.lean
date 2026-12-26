module

public import Tammes.FaceColK

/-! # Slacks of stars from prices with opposite degrees (worker B), Init only

One profile `n0, n1, n2, n3`: the numbers of vertices of degree 4, 5, 6, 7 (codes 0 to 3). `F`: 1024 fields of 32 bits, index `256 d + 64 p + 16 q + 4 r + s`, the number `g = 2 ^ 31 - H`,
where `H` is the share of a corner: `d` the vertex, `p, q, r, s` four consecutive neighbours, the corner lies between `q` and `r`. The three shares of a tile are at least `2 M` (`faceOK4`),
so the star of `v` pays `p2 + 2 V - ∑ H ≥ 0`, and all stars together pay at most `∑ p2`. `walk4` compares the entries of a table with these payments for all words that fit into
the profile. Data by X4 (cert/work/x4/nN/alternate/absorbed.tsv). -/

@[expose] public noncomputable section
namespace Tammes.Star4
open FaceK (force and2)
open CertK (cFee)
set_option linter.unusedVariables false

def fld (F i : Nat) : Nat := Nat.mod (Nat.shiftRight F (Nat.mul 32 i)) 4294967296
def ix (d p q r s : Nat) : Nat := Nat.add (Nat.mul 256 d) (Nat.add (Nat.mul 64 p) (Nat.add (Nat.mul 16 q) (Nat.add (Nat.mul 4 r) s)))
/-- for all letters `d` with `n d > 0`; `k` gets the letter and the remaining numbers -/
def pick (k : Nat → Nat → Nat → Nat → Nat → Bool) (n0 n1 n2 n3 : Nat) : Bool :=
  and2 (Nat.rec (motive := fun _ => Bool) true (fun n _ => k 0 n n1 n2 n3) n0) (and2 (Nat.rec (motive := fun _ => Bool) true (fun n _ => k 1 n0 n n2 n3) n1)
    (and2 (Nat.rec (motive := fun _ => Bool) true (fun n _ => k 2 n0 n1 n n3) n2) (Nat.rec (motive := fun _ => Bool) true (fun n _ => k 3 n0 n1 n2 n) n3)))
/-- one more letter `d` after the three letters `W` (base 4): the new three letters and the sum -/
def put {α : Type} (G W s d : Nat) (f : Nat → Nat → α) : α := force (Nat.add (Nat.mul 4 W) d) fun i => force (Nat.add s (fld G i)) fun s => force (Nat.mod i 64) fun W => f W s
/-- `n` more letters, then the first three letters `a, b, c` again; `x` the number of the word, `e` its entry, `K` a constant of the degree -/
def walk4 (e : Nat → Nat) (den G K a b c : Nat) (n : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (fun W s x _ _ _ _ => put G W s a fun W s => put G W s b fun W s => put G W s c fun _ s => Nat.ble (Nat.add (Nat.mul den (e x)) K) s)
    (fun _ ih W s x => pick fun d n0 n1 n2 n3 => put G W s d fun W s => force (Nat.add (Nat.mul 5 x) (Nat.succ d)) fun x => ih W s x n0 n1 n2 n3) n
/-- all words with `n + 3` letters -/
def star4 (e : Nat → Nat) (den G K n : Nat) : Nat → Nat → Nat → Nat → Bool :=
  pick fun a => pick fun b => pick fun c n0 n1 n2 n3 => force (Nat.add (Nat.mul 16 a) (Nat.add (Nat.mul 4 b) c)) fun W =>
    force (Nat.add (Nat.mul 25 (Nat.succ a)) (Nat.add (Nat.mul 5 (Nat.succ b)) (Nat.succ c))) fun x => walk4 e den G K a b c n W 0 x n0 n1 n2 n3
/-- the constant `d 2 ^ 31 - p2 - 2 V` of the degree with the code `d` -/
def cst (V p2 : List Int) (d : Nat) : Int := Int.sub (Int.ofNat (Nat.mul (Nat.add d 4) 2147483648)) (Int.add (p2.getD d 0) (Int.mul 2 (V.getD d 0)))
/-- the stars of the degree with the code `d`; the numbers without the centre -/
def starD (e : Nat → Nat → Nat) (den F : Nat) (V p2 : List Int) (d n0 n1 n2 n3 : Nat) : Bool :=
  force (Nat.mod (Nat.shiftRight F (Nat.mul 8192 d)) (Nat.pow 2 8192)) fun G => force (Int.toNat (cst V p2 d)) fun K =>
  and2 (FaceK.leI 0 (cst V p2 d)) (star4 (e (Nat.add d 4)) den G K (Nat.succ d) n0 n1 n2 n3)
def starOK4 (e : Nat → Nat → Nat) (den F : Nat) (V p2 : List Int) (n0 n1 n2 n3 : Nat) : Bool := pick (fun d => starD e den F V p2 d) n0 n1 n2 n3

/-- the share does not depend on the direction -/
def symOK4 (F : Nat) : Bool := FaceK.all 4 fun d => FaceK.all 4 fun p => FaceK.all 4 fun q => FaceK.all 4 fun r => FaceK.all 4 fun s => Nat.beq (fld F (ix d p q r s)) (fld F (ix d s r q p))
/-- the shares of a tile: corners `a, b, c` with the opposite degrees `A, B, C` -/
def face4 (F Q a A b B c C : Nat) : Bool :=
  Nat.ble (Nat.add (fld F (ix a C b c B)) (Nat.add (fld F (ix b A c a C)) (fld F (ix c B a b A))))
    (Nat.add 6442450944 (Nat.mul 2 (cFee 4 Q (Nat.add (Nat.mul 4 a) A) (Nat.add (Nat.mul 4 b) B) (Nat.add (Nat.mul 4 c) C))))
/-- for the letters `d` with `n d > 0` -/
def occ (n0 n1 n2 n3 : Nat) (k : Nat → Bool) : Bool := pick (fun d _ _ _ _ => k d) n0 n1 n2 n3
def faceOK4 (F Q n0 n1 n2 n3 : Nat) : Bool :=
  let o := occ n0 n1 n2 n3
  o fun a => o fun A => o fun b => o fun B => o fun c => o fun C => face4 F Q a A b B c C
/-- twice the budget -/
def bud4 (p2 : List Int) (n0 n1 n2 n3 : Nat) : Int :=
  Int.add (Int.add (Int.mul (Int.ofNat n0) (p2.getD 0 0)) (Int.mul (Int.ofNat n1) (p2.getD 1 0))) (Int.add (Int.mul (Int.ofNat n2) (p2.getD 2 0)) (Int.mul (Int.ofNat n3) (p2.getD 3 0)))

end Tammes.Star4
