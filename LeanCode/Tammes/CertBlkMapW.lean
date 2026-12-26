module

public import Tammes.CertBlkMap

/-! # Up to 96 edges for the block certificates (worker D), Init only

A certificate of `Tammes/CertBlkK.lean` keeps its edges in a tree with 64 numbers, enough for 22 vertices (60 edges). A triangulation with 27 vertices has 75 edges, one with 32 has 90.
The tree and the checker `one` stay as they are; the places are shared: place `i < 32` holds the number of the edge `i` in its lowest 64 bits and the number of the edge `64 + i` above them.
An edge number has 62 bits, so nothing overlaps, and two places still differ in their lowest 64 bits (the kernel hashes a numeral by these bits).

`W.mkMp`, `W.mapOK` are `mkMp`, `mapOK` with these places. -/

@[expose] public noncomputable section
namespace Tammes.CertK.Blk.W
open FaceK (and2)

/-- the 96 edge numbers of the tree in their order -/
def leafs : List (L3 → Nat) :=
  [fun t => Nat.land t.a.a.a 18446744073709551615, fun t => Nat.land t.a.a.b 18446744073709551615, fun t => Nat.land t.a.a.c 18446744073709551615, fun t => Nat.land t.a.a.d 18446744073709551615,
   fun t => Nat.land t.a.b.a 18446744073709551615, fun t => Nat.land t.a.b.b 18446744073709551615, fun t => Nat.land t.a.b.c 18446744073709551615, fun t => Nat.land t.a.b.d 18446744073709551615,
   fun t => Nat.land t.a.c.a 18446744073709551615, fun t => Nat.land t.a.c.b 18446744073709551615, fun t => Nat.land t.a.c.c 18446744073709551615, fun t => Nat.land t.a.c.d 18446744073709551615,
   fun t => Nat.land t.a.d.a 18446744073709551615, fun t => Nat.land t.a.d.b 18446744073709551615, fun t => Nat.land t.a.d.c 18446744073709551615, fun t => Nat.land t.a.d.d 18446744073709551615,
   fun t => Nat.land t.b.a.a 18446744073709551615, fun t => Nat.land t.b.a.b 18446744073709551615, fun t => Nat.land t.b.a.c 18446744073709551615, fun t => Nat.land t.b.a.d 18446744073709551615,
   fun t => Nat.land t.b.b.a 18446744073709551615, fun t => Nat.land t.b.b.b 18446744073709551615, fun t => Nat.land t.b.b.c 18446744073709551615, fun t => Nat.land t.b.b.d 18446744073709551615,
   fun t => Nat.land t.b.c.a 18446744073709551615, fun t => Nat.land t.b.c.b 18446744073709551615, fun t => Nat.land t.b.c.c 18446744073709551615, fun t => Nat.land t.b.c.d 18446744073709551615,
   fun t => Nat.land t.b.d.a 18446744073709551615, fun t => Nat.land t.b.d.b 18446744073709551615, fun t => Nat.land t.b.d.c 18446744073709551615, fun t => Nat.land t.b.d.d 18446744073709551615,
   fun t => t.c.a.a, fun t => t.c.a.b, fun t => t.c.a.c, fun t => t.c.a.d,
   fun t => t.c.b.a, fun t => t.c.b.b, fun t => t.c.b.c, fun t => t.c.b.d,
   fun t => t.c.c.a, fun t => t.c.c.b, fun t => t.c.c.c, fun t => t.c.c.d,
   fun t => t.c.d.a, fun t => t.c.d.b, fun t => t.c.d.c, fun t => t.c.d.d,
   fun t => t.d.a.a, fun t => t.d.a.b, fun t => t.d.a.c, fun t => t.d.a.d,
   fun t => t.d.b.a, fun t => t.d.b.b, fun t => t.d.b.c, fun t => t.d.b.d,
   fun t => t.d.c.a, fun t => t.d.c.b, fun t => t.d.c.c, fun t => t.d.c.d,
   fun t => t.d.d.a, fun t => t.d.d.b, fun t => t.d.d.c, fun t => t.d.d.d,
   fun t => Nat.shiftRight t.a.a.a 64, fun t => Nat.shiftRight t.a.a.b 64, fun t => Nat.shiftRight t.a.a.c 64, fun t => Nat.shiftRight t.a.a.d 64,
   fun t => Nat.shiftRight t.a.b.a 64, fun t => Nat.shiftRight t.a.b.b 64, fun t => Nat.shiftRight t.a.b.c 64, fun t => Nat.shiftRight t.a.b.d 64,
   fun t => Nat.shiftRight t.a.c.a 64, fun t => Nat.shiftRight t.a.c.b 64, fun t => Nat.shiftRight t.a.c.c 64, fun t => Nat.shiftRight t.a.c.d 64,
   fun t => Nat.shiftRight t.a.d.a 64, fun t => Nat.shiftRight t.a.d.b 64, fun t => Nat.shiftRight t.a.d.c 64, fun t => Nat.shiftRight t.a.d.d 64,
   fun t => Nat.shiftRight t.b.a.a 64, fun t => Nat.shiftRight t.b.a.b 64, fun t => Nat.shiftRight t.b.a.c 64, fun t => Nat.shiftRight t.b.a.d 64,
   fun t => Nat.shiftRight t.b.b.a 64, fun t => Nat.shiftRight t.b.b.b 64, fun t => Nat.shiftRight t.b.b.c 64, fun t => Nat.shiftRight t.b.b.d 64,
   fun t => Nat.shiftRight t.b.c.a 64, fun t => Nat.shiftRight t.b.c.b 64, fun t => Nat.shiftRight t.b.c.c 64, fun t => Nat.shiftRight t.b.c.d 64,
   fun t => Nat.shiftRight t.b.d.a 64, fun t => Nat.shiftRight t.b.d.b 64, fun t => Nat.shiftRight t.b.d.c 64, fun t => Nat.shiftRight t.b.d.d 64]
def leaf (i : Nat) : L3 → Nat := nth (fun _ => 0) leafs i
def mkFc (EL : List (Nat × Nat)) (t : Nat × Nat × Nat) : Fc :=
  ⟨leaf (eid EL t.1 t.2.1), leaf (eid EL t.2.1 t.2.2), leaf (eid EL t.2.2 t.1), Nat.mul 24 (ix t.1 t.2.1), Nat.mul 24 (ix t.2.1 t.2.2), Nat.mul 24 (ix t.2.2 t.1),
    dir t.1 t.2.1, dir t.2.1 t.2.2, dir t.2.2 t.1⟩
def mkEc : Nat → List (Nat × Nat) → List Ec
  | _, [] => []
  | j, p :: l => ⟨leaf j, Nat.mul 15 p.1, Nat.mul 15 p.2, Nat.mul 24 (ix p.1 p.2)⟩ :: mkEc (Nat.succ j) l
def mkMp (N F : Nat) (EL : List (Nat × Nat)) : Mp := ⟨(dec (Nat.sub (Nat.mul 2 N) 4) F).map (mkFc EL), mkEc 0 EL⟩
def mapOK (N F : Nat) (EL : List (Nat × Nat)) : Bool :=
  and2 (Nat.ble EL.length 96) ((dec (Nat.sub (Nat.mul 2 N) 4) F).all fun t => and2 (sideOK N EL t.1 t.2.1) (and2 (sideOK N EL t.2.1 t.2.2) (sideOK N EL t.2.2 t.1)))
end Tammes.CertK.Blk.W
