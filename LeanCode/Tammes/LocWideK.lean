import Tammes.LocQuickK

/-! # The quick checker for the ends of a tree near the optimum, with passes of up to 32 pieces (worker D)

As `Frame.quick` (Tammes/LocQuickK.lean, at most 16 pieces); written by work/d/next/wide.py. -/

noncomputable section
namespace Tammes.Loc.K.Ps
def Pass.runQ32 (N m : Nat) (es : List (Tm × Tm)) (p : Pass) (st : List Iv) (k : List Iv → Bool) : Bool :=
  nd (Nat.blt 0 p.n) <| nd (Nat.ble p.n 32) <| nd (Nat.blt 0 m) <| nd (Nat.ble m 25) <| nd (Nat.ble es.length 256) <| nd (Nat.blt 0 p.rows.length) <|
  fc (ones p.rows) fun one => fc (Nat.mul HB one) fun H => fc (Nat.mul 21267647932558653966460912964485513215 one) fun M =>
  fc (Nat.pow 2 (Nat.sub m 1)) fun h => fc (Nat.mul (Nat.mul 2 p.n) 1267650600228229401496703205376) fun b =>
  fc (Nat.mul (Nat.mul h 295147905162172956672) one) fun cl => fc (Nat.mul (Nat.add (Nat.mul h 295147905196532695040) 68719476735) one) fun ch =>
  fc (Nat.mul 2 h) fun h2 =>
  colsC m p.rows (List.range N) fun cs => edgesQ H one M h h2 cl ch b cs st p.n es 0 0 fun R L U =>
  fc (Nat.mul 1393796574908163946345982392040522594123776 (Nat.sub es.length 1)) fun c =>
  nd (all (upOk R L U b c st p.rows.length) p.ups) <| stC (p.ups.foldl upd st) k
def runsQ32 (N m : Nat) (es : List (Tm × Tm)) (fin : List Iv → Bool) (l : List Pass) (st : List Iv) : Bool :=
  List.rec (motive := fun _ => List Iv → Bool) fin (fun p _ ih st => p.runQ32 N m es st ih) l st

end Tammes.Loc.K.Ps

/-- all passes from one start state; a pass has at most 32 pieces -/
def Tammes.Loc.K.Frame.wide (F : Tammes.Loc.K.Frame) (start : List Tammes.Loc.K.Iv) (l : List Tammes.Loc.K.Ps.Pass) (fin : List Tammes.Loc.K.Iv → Bool) : Bool :=
  Tammes.Loc.K.subs F.big start && Tammes.Loc.K.Ps.runsQ32 F.N F.m F.es fin l start
end
