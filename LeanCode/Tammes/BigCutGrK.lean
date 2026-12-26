import Tammes.BigCutK
import Tammes.CertKernel

/-! # The packed tables of a grid for the check ANGLE, lanes of 48 bits: what the kernel evaluates (worker E; the scheme of worker F's `CertKernel`)

`grOK n l G`: the numbers of `G` are the tables of the rows `l`, `n = m + 1` nodes on every level. -/

noncomputable section
namespace Tammes.Big.C.Grid48
open FaceK (nd)
open CertK (up lw lanes)

/-- `g 0, …, g (n - 1)` in `n` lanes, `g 0` lowest -/
def asc (g : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun i s => Nat.add s (Nat.mul (g i) (Nat.pow 281474976710656 i))) n
/-- `g (n - 1), …, g 0`, `g 0` highest -/
def desc (g : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun i s => Nat.add (g i) (Nat.mul 281474976710656 s)) n
def blocks (n : Nat) (h : Nat → Nat) (c : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ ih i => Nat.add (h i) (Nat.mul (Nat.pow 281474976710656 (Nat.sub n i)) (ih (Nat.succ i)))) c
/-- one level for the side 0: `g i` in all lanes of block `i`; side 1: `g j`; side 2: `g (m - i - j)` -/
def lev0 (n : Nat) (g : Nat → Nat) : Nat := force (asc (fun _ => 1) n) fun o => blocks n (fun i => Nat.mul (g i) (Nat.mod o (Nat.pow 281474976710656 (Nat.sub n i)))) n 0
def lev1 (n : Nat) (g : Nat → Nat) : Nat := force (asc g n) fun o => blocks n (fun i => Nat.mod o (Nat.pow 281474976710656 (Nat.sub n i))) n 0
def lev2 (n : Nat) (g : Nat → Nat) : Nat := force (desc g n) fun o => blocks n (fun i => Nat.div o (Nat.pow 281474976710656 i)) n 0
/-- all levels, first row lowest; `w = 2 ^ (48 * lanes of a level)` -/
def levs (w : Nat) (h : Nat → Nat) (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun r _ ih => Nat.add (h r) (Nat.mul w ih)) l
/-- the tables of one side -/
def sdOK (n : Nat) (l : List Nat) (lv : (Nat → Nat) → Nat) (T : Sd) : Bool :=
  force (Nat.pow 281474976710656 (lanes n)) fun w =>
  an (an (an (Nat.beq (levs w (fun r => lv (up 0 r)) l) T.AU) (Nat.beq (levs w (fun r => lv (lw 1 r)) l) T.AL))
         (an (Nat.beq (levs w (fun r => lv (up 4 r)) l) T.NU) (Nat.beq (levs w (fun r => lv (lw 5 r)) l) T.NL)))
     (an (an (Nat.beq (levs w (fun r => lv (up 6 r)) l) T.QU) (Nat.beq (levs w (fun r => lv (lw 7 r)) l) T.QL))
         (an (Nat.beq (levs w (fun r => lv (up 2 r)) l) T.XU) (Nat.beq (levs w (fun r => lv (lw 3 r)) l) T.XL)))
def oneOK (n : Nat) (l : List Nat) (o : Nat) : Bool := force (Nat.pow 281474976710656 (lanes n)) fun w => Nat.beq (levs w (fun _ => lev0 n fun _ => 1) l) o
def allL (p : Nat → Bool) (l : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun r _ ih => an (p r) ih) l
/-- the first function: lower value at most upper value; the sum of two tables `2^18 - lower` lies between `lo` and `hh` -/
def extOK (n : Nat) (l : List Nat) (lo hh : Nat) : Bool :=
  allL (fun r => an (all n fun i => Nat.ble 524288 (Nat.add (up 0 r i) (lw 1 r i)))
    (all n fun i => force (lw 1 r i) fun a => all (Nat.sub n i) fun j => force (Nat.add a (lw 1 r j)) fun t => an (Nat.ble lo t) (Nat.ble t hh))) l
end Tammes.Big.C.Grid48
