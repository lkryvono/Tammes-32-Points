module
public import Tammes.BigKernel

/-! # The search checker for up to 32 labels, with four slack conditions at the same time

As `Tammes/BigKernel.lean` (31 labels), with the same rules and the same tables. A label `x = 1..32` is written as its address `8 x`. The number `w` of a state is a multiple of 8, and
its fields are read with the mask `2040 = 8 * 255`: a field is 8 times a byte of `w / 8`, so the address `8 * 32 = 256` fits. A hole with the labels `x₁ … x_L` is the number with the
fields `16 L, 8 x₁, …, 8 x_L` of 16 bits, lowest first. The field of `w` at bit `p`, for addresses `u`, `v`:
* 0: address of the last label;
* `v`: `192 + 8 h` if the final degree `h` of `v` is known, else 0;
* `32 v + u`: third vertex left of the dart `u v`, or 0;
* `8448 + v`: `192 + 8 k`, where `k` is the number of known neighbours of `v`;
* `8704 + v`: `248 - 8 m`, where `v` has at most `m` further neighbours;
* `8960 + v`: 8 if `v` is marked, else 0;
* `9216 + v`: 8 times the number of holes through `v`;
* `9448 + 8 h`, `h = 4..7`: 504 minus 8 times the number of vertices of degree `h` that are still to be found.

The bank, the tables and the tokens are as in `Tammes/BigKernel.lean`; the labels in the tokens of the kinds 1 and 2 are written as `x - 1`.
The meaning is proved in `Tammes/BiggStep.lean` and `Tammes/BiggRun.lean`. -/

@[expose] public noncomputable section
namespace Tammes.Bigg
open Tammes.Wide hiding Cls ent wrd low val bank1 bank
open Tammes.Big (Cls M4 H4 ent)
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight
local infixl:75 " <<' " => Nat.shiftLeft
/-- the field of `w` at bit `p` -/
local notation "by(" w ", " p ")" => Nat.land (Nat.shiftRight w p) 2040

/-- Choice between two agendas, and between two numbers. -/
local notation "sel(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Ag) e t b
local notation "seln(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Nat) e t b

/-! ## Slack -/

/-- `K` of 8 times the number of the word with `n + 1` letters read from `x` on, after a word with the number `a`; 0 if one of
the neighbours is not known. `L`: the codes of the degrees, `R`: the row of the centre. -/
def wrd (L R : Nat) (K : Nat → Nat) (n : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun x a => seln(Nat.beq x 0, 0, K (dig L x +' 5 *' a)))
    (fun _ ih x a => ih by(R, x) (dig L x +' 5 *' a)) n
/-- 34 bytes without the lowest field (which belongs to the row before) -/
def low : Nat := 7588550360256754183279148073529370729071901715047420004889892225542594864082843648
/-- are vertices of degree 4 and of degree 7 left? -/
def sts (w : Nat) : Nat := seln(Nat.beq by(w, 9480) 504, 0, 4) +' seln(Nat.beq by(w, 9504) 504, 0, 8)
def val (T : Tr) (s L R l u : Nat) : Nat := wrd L R (ent T s l) ((l >>' 3) -' 25) u 0

def bank1 (c s v w : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.beq (Nat.land (s +' c) H4) 0, Ag.cons (w +' 8 <<' (8960 +' v)) s hs r, r)
def bank (T : Tr) (c v u w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.beq by(w, 8960 +' v) 0,
    sel(Nat.beq by(w, v) 0, Ag.cons w b hs r,
      bank1 c (b +' val T (sts w) (Nat.land w low) (Nat.land (w >>' (32 *' v)) low) by(w, v) u) v w hs r), Ag.cons w b hs r)
def bankT (C : Cls) (v u w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.beq v 8, bank C.t0 C.c v u w b hs r,
    sel(Nat.beq by(w, 256 +' v) 0, bank C.t2 C.c v u w b hs r, bank C.t1 C.c v u w b hs r))

/-! ## Final degrees -/

def cls00 (v d m w : Nat) (r : Ag) (k : Nat → Ag) : Ag := sel(Nat.beq by(w, m) 504, r, k (w +' d <<' v +' 8 <<' m))
def cls0 (v d w : Nat) (r : Ag) (k : Nat → Ag) : Ag :=
  sel(Nat.ble 224 d, cls00 v d (9256 +' d) w r k, r)
/-- `v` leaves its last hole: its final degree is the number of its known neighbours. -/
def cls1 (v w : Nat) (r : Ag) (k : Nat → Ag) : Ag :=
  sel(Nat.beq by(w, v) 0, cls0 v by(w, 8448 +' v) w r k, sel(Nat.beq by(w, 8704 +' v) 248, k w, r))
/-- `v` leaves a hole. -/
def cls (v w : Nat) (r : Ag) (k : Nat → Ag) : Ag :=
  sel(Nat.beq by(w, 9216 +' v) 8, cls1 v w r k, k (w -' 8 <<' (9216 +' v)))

/-- `l`: the code of the new degree, `m`: the place of its counter -/
def asg (w x l m d : Nat) : Nat := w +' l <<' x +' 8 <<' m +' (248 +' d -' (l +' by(w, 8704 +' x))) <<' (8704 +' x)
def opt (w x d l m b : Nat) (hs : List Nat) (r : Ag) : Ag := sel(Nat.beq by(w, m) 504, r, Ag.cons (asg w x l m d) b hs r)
def split6 (w x d b : Nat) (hs : List Nat) (r : Ag) : Ag := opt w x d 240 9496 b hs (opt w x d 248 9504 b hs r)
def split5 (w x d b : Nat) (hs : List Nat) (r : Ag) : Ag := opt w x d 232 9488 b hs (split6 w x d b hs r)
def split4 (w x d b : Nat) (hs : List Nat) (r : Ag) : Ag := opt w x d 224 9480 b hs (split5 w x d b hs r)
def split0 (w x d b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.ble d 239, sel(Nat.ble d 231, split4 w x d b hs r, split5 w x d b hs r),
    sel(Nat.ble d 247, split6 w x d b hs r, opt w x d 248 9504 b hs r))
/-- All final degrees of `x`; no change if `x` is not a label or has its final degree. -/
def split (x w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.beq by(w, x) 0, sel(Nat.beq by(w, 8448 +' x) 0, Ag.cons w b hs r, split0 w x by(w, 8448 +' x) b hs r),
    Ag.cons w b hs r)

/-! ## The third vertex at a dart `a b` of a hole

`R` is the hole without its first field, turned so that it starts with `a`, `b`; `l` is its length times 16. -/

/-- one new vertex; one new edge; two new edges and one more hole; a new vertex with at most 5 or 4 further neighbours -/
def E0 : Nat := 8
def E1 : Nat := 8 <<' 8448 +' 8 <<' 8704
def E2 : Nat := 16 <<' 8448 +' 16 <<' 8704 +' 8 <<' 9216
def E5 : Nat := 208 <<' 8448 +' 208 <<' 8704 +' 8 <<' 9216
def E4 : Nat := 208 <<' 8448 +' 216 <<' 8704 +' 8 <<' 9216

/-- `c` follows `b` -/
def kidF (a b c R l : Nat) (os : List Nat) (w s : Nat) (r : Ag) : Ag :=
  sel(Nat.ble by(w, 8704 +' c) 240, sel(Nat.beq by(w, 32 *' c +' a) 0,
    cls b (face w a b c +' E1 <<' a +' E1 <<' c) r
      (fun w => Ag.cons w s (((R >>' 32) <<' 32 +' a <<' 16 +' (l -' 16)) :: os) r), r), r)
/-- `c` precedes `a` -/
def kidL (a b c R l : Nat) (os : List Nat) (w s : Nat) (r : Ag) : Ag :=
  sel(Nat.ble by(w, 8704 +' c) 240, sel(Nat.beq by(w, 32 *' b +' c) 0,
    cls a (face w a b c +' E1 <<' b +' E1 <<' c) r
      (fun w => Ag.cons w s (((R >>' 16) <<' 16 +' (l -' 16)) :: os) r), r), r)
/-- `c` is the entry of `R` at bit `k`, `48 ≤ k ≤ l - 32` -/
def kidM (a b c k R l : Nat) (os : List Nat) (w s : Nat) (r : Ag) : Ag :=
  sel(Nat.ble by(w, 8704 +' c) 232, sel(Nat.beq by(w, 32 *' b +' c) 0, sel(Nat.beq by(w, 32 *' c +' a) 0,
    Ag.cons (face w a b c +' E1 <<' a +' E1 <<' b +' E2 <<' c) s
      ((Nat.mod (R >>' 16) (1 <<' k) <<' 16 +' k) :: ((R >>' k) <<' 32 +' a <<' 16 +' (l +' 16 -' k)) :: os) r, r), r), r)
def kidN (M a b c R l : Nat) (os : List Nat) (w s : Nat) (r : Ag) : Ag :=
  sel(Nat.ble c M, Ag.cons (face w a b c +' E1 <<' a +' E1 <<' b +' seln(Nat.beq by(w, 9504) 504, E4, E5) <<' c +' E0) s
    (((R >>' 16) <<' 48 +' c <<' 32 +' a <<' 16 +' (l +' 16)) :: os) r, r)
def mids (a b R l : Nat) (os : List Nat) (w s : Nat) (r : Ag) (n : Nat) : Nat → Ag :=
  Nat.rec (motive := fun _ => Nat → Ag) (fun _ => r) (fun _ ih k => kidM a b (Nat.land (R >>' k) 65535) k R l os w s (ih (k +' 16))) n
/-- neither `a` nor `b` is full -/
def thrA (M a b R l : Nat) (os : List Nat) (w s : Nat) (r : Ag) : Ag :=
  kidN M a b (Nat.land w 2040 +' 8) R l os w s (kidF a b (Nat.land (R >>' 32) 65535) R l os w s
    (mids a b R l os w s (kidL a b (R >>' (l -' 16)) R l os w s r) ((l >>' 4) -' 4) 48))
def thr3 (M a b R l : Nat) (os : List Nat) (w s : Nat) (r : Ag) : Ag :=
  sel(Nat.beq by(w, 8704 +' b) 248,
    sel(Nat.beq by(w, 8704 +' a) 248, r, kidF a b (Nat.land (R >>' 32) 65535) R l os w s r),
    sel(Nat.beq by(w, 8704 +' a) 248, kidL a b (R >>' (l -' 16)) R l os w s r, thrA M a b R l os w s r))
/-- a hole of length 3 is a face -/
def fill (a b c : Nat) (os : List Nat) (w s : Nat) (r e : Ag) : Ag :=
  sel(Nat.beq by(w, 32 *' a +' b) c, e,
    cls a (face w a b c) r (fun w => cls b w r (fun w => cls c w r (fun w => Ag.cons w s os r))))
/-- `e` is returned if the step does not apply -/
def thr2 (M R l : Nat) (os : List Nat) (w s : Nat) (r e : Ag) : Ag :=
  sel(Nat.ble 64 l, thr3 M (Nat.land R 65535) (Nat.land (R >>' 16) 65535) R l os w s r,
    sel(Nat.beq l 48, fill (Nat.land R 65535) (Nat.land (R >>' 16) 65535) (R >>' 32) os w s r e, e))
def thr (M H p : Nat) (os : List Nat) (w s : Nat) (r e : Ag) : Ag :=
  thr2 M (rot p (H >>' 16) (Nat.land H 65535)) (Nat.land H 65535) os w s r e

/-! ## The loop -/

/-- a state that is closed elsewhere, or a state without holes that has too few labels (`M` = 8 times the number of vertices) -/
def fin (M : Nat) (ok : Nat → Nat → Nat → List Nat → Bool) (i w s : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(ok i w s hs, r, List.rec (motive := fun _ => Ag) (sel(Nat.blt (Nat.land w 2040) M, r, Ag.cons w s hs r))
    (fun _ _ _ => Ag.cons w s hs r) hs)
def step1 (M S w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.beq (Nat.land S 7) 0,
    (fun i => thr M (nth i hs) (Nat.land (S >>' 4) 496) (del i hs) w b r (Ag.cons w b hs r)) (Nat.land (S >>' 3) 31),
    split (Nat.land S 248 +' 8) w b hs r)
def step2 (C : Cls) (ok : Nat → Nat → Nat → List Nat → Bool) (S w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.beq (Nat.land S 7) 2, bankT C (Nat.land S 248 +' 8) (Nat.land (S >>' 5) 248 +' 8) w b hs r,
    fin C.m ok (Nat.land (S >>' 3) 1023) w b hs r)
def step (C : Cls) (ok : Nat → Nat → Nat → List Nat → Bool) (S w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.ble (Nat.land S 7) 1, step1 C.m S w b hs r, step2 C ok S w b hs r)
def go (C : Cls) (ok : Nat → Nat → Nat → List Nat → Bool) (f : Nat) : Nat → Ag → Ag :=
  Nat.rec (motive := fun _ => Nat → Ag → Ag) (fun _ A => A) (fun _ ih S A =>
    Ag.rec (motive := fun _ => Ag) Ag.nil (fun w b hs r _ => ih (S >>' 13) (step C ok S w b hs r)) A) f
def runs (C : Cls) (ok : Nat → Nat → Nat → List Nat → Bool) (L : List Nat) : Ag → Ag :=
  List.rec (motive := fun _ => Ag → Ag) (fun A => A) (fun S _ ih A =>
    Ag.rec (motive := fun _ => Ag) Ag.nil (fun w b hs r _ => ih (go C ok 200 S (Ag.cons w b hs r))) A) L

end Tammes.Bigg
