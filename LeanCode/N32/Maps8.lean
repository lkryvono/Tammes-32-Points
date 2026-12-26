import N32.M8_0

/-! # The list of the 857 triangulations with a vertex of degree 8, in blocks of 128 (worker F, written by work/F/n32/genc.py) -/

noncomputable section
namespace N32
/-- the number of triangulations with a vertex of degree 8 -/
abbrev nH8 : Nat := 857
/-- the block `b` -/
def HB8 (b : Nat) : Nat := (bif Nat.blt b 3 then (bif Nat.blt b 1 then M8.H0 else (bif Nat.blt b 2 then M8.H1 else M8.H2)) else (bif Nat.blt b 5 then (bif Nat.blt b 4 then M8.H3 else M8.H4) else (bif Nat.blt b 6 then M8.H5 else M8.H6)))
end N32
end
