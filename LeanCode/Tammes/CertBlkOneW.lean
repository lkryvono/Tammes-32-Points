import Tammes.CertBlkOne
import Tammes.CertBlkMapW

/-! # Soundness of `Blk.one` for up to 96 edges (worker D)

As `Tammes/CertBlkOne.lean` (worker F), with the places of `Tammes/CertBlkMapW.lean`. The proofs of F do not use which number of the tree belongs to an edge, only that it is the same number wherever
the edge occurs; they are repeated here for `W.leaf`. `W.one_sound` is the hypothesis `one_ok` of `Blk.run_sound`. -/

noncomputable section
namespace Tammes.CertK.Blk.W
open FaceK (force and2)

variable (C : Ct) (EL : List (ℕ × ℕ))
/-- the number of the edge -/
def Ev (x y : ℕ) : ℕ := leaf (eid EL x y) C.e
def n0v (x y : ℕ) : ℤ := sW (Ev C EL x y) - wv C x - wv C y
def nv (x y : ℕ) : ℤ := (en (Ev C EL x y) : ℤ)
def qv (x y : ℕ) : ℤ := sq (Ev C EL x y)
def bv (x y : ℕ) : ℤ := sb (Ev C EL x y) (dir x y)

theorem Ev_comm (x y : ℕ) : Ev C EL y x = Ev C EL x y := by unfold Ev; rw [eid_comm]
theorem bv_anti (x y : ℕ) (h : x ≠ y) : bv C EL y x = - bv C EL x y := by
  unfold bv sb
  rw [Ev_comm, dir_of, dir_of]
  rcases lt_or_gt_of_ne h with c | c
  · rw [if_neg (show ¬ y < x by omega), if_pos c, show Nat.beq 0 1 = false from rfl, show Nat.beq 1 1 = true from rfl]
    cases bit (Ev C EL x y) 4294967296 <;> simp
  · rw [if_pos c, if_neg (show ¬ x < y by omega), show Nat.beq 0 1 = false from rfl, show Nat.beq 1 1 = true from rfl]
    cases bit (Ev C EL x y) 4294967296 <;> simp
theorem co_eq (x y : ℕ) : co (Ev C EL x y) (dir x y) = (wv C x + wv C y + n0v C EL x y, nv C EL x y, qv C EL x y, bv C EL x y) := by
  unfold n0v; rw [show wv C x + wv C y + (sW (Ev C EL x y) - wv C x - wv C y) = sW (Ev C EL x y) by ring]; rfl

variable {c0 : ℝ} {Ts : List (List Bk)}
/-- the three sides of the triple `t` are bounded by `M` -/
def Bd (c0 : ℝ) (Z : ℕ) (t : ℕ × ℕ × ℕ) (M : ℤ) : Prop :=
  BoxBound c0 (fld Z (ix t.1 t.2.1)) (fld Z (ix t.2.1 t.2.2)) (fld Z (ix t.2.2 t.1)) (co (Ev C EL t.1 t.2.1) (dir t.1 t.2.1)) (co (Ev C EL t.2.1 t.2.2) (dir t.2.1 t.2.2))
    (co (Ev C EL t.2.2 t.1) (dir t.2.2 t.1)) M

theorem faces_spec (HT : ∀ L ∈ Ts, ∃ m l d, Good c0 m l d L) {Z : ℕ} {f : ℕ → Bool} : ∀ (T : List (ℕ × ℕ × ℕ)) (B s : ℕ), faces Ts C.e Z f (T.map (mkFc EL)) B s = true →
    ∃ M : List ℤ, M.length = T.length ∧ (∀ p ∈ T.zip M, Bd C EL c0 Z p.1 p.2) ∧ ∃ a : ℕ, (a : ℤ) = M.sum + 17179869184 * T.length ∧ f (s + a) = true
  | [], B, s, h => ⟨[], rfl, by simp, 0, by simp, h⟩
  | t :: T, B, s, h => by
    have h : (force (Ev C EL t.1 t.2.1) fun E0 => force (Ev C EL t.2.1 t.2.2) fun E1 => force (Ev C EL t.2.2 t.1) fun E2 =>
      force (Nat.land (Nat.shiftRight Z (Nat.mul 24 (ix t.1 t.2.1))) 16777215) fun f0 => force (Nat.land (Nat.shiftRight Z (Nat.mul 24 (ix t.2.1 t.2.2))) 16777215) fun f1 =>
      force (Nat.land (Nat.shiftRight Z (Nat.mul 24 (ix t.2.2 t.1))) 16777215) fun f2 =>
      force (Nat.land (Nat.shiftRight B 3) 34359738367) fun m =>
      and2 (pick Ts (fun L => face L E0 (dir t.1 t.2.1) E1 (dir t.2.1 t.2.2) E2 (dir t.2.2 t.1) m f0 f1 f2) (Nat.land B 7))
        (force (Nat.shiftRight B 38) fun B => force (Nat.add s m) fun s => faces Ts C.e Z f (T.map (mkFc EL)) B s)) = true := h
    simp only [fast_force, and2_iff, fld_eq] at h
    obtain ⟨h1, h2⟩ := h
    generalize Nat.land (Nat.shiftRight B 3) 34359738367 = m at h1 h2
    obtain ⟨L, hL, h1⟩ := pick_spec h1
    obtain ⟨m', l, d, G⟩ := HT L hL
    have b := face_ok G (fld_lt _ _) (fld_lt _ _) (fld_lt _ _) h1
    obtain ⟨M, e1, e2, a, e3, e4⟩ := faces_spec HT T _ _ h2
    refine ⟨((m : ℤ) - 17179869184) :: M, by simp [e1], ?_, m + a, ?_, ?_⟩
    · intro p hp
      rw [List.zip_cons_cons] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact b
      · exact e2 p hp
    · push_cast [List.sum_cons, List.length_cons]; rw [e3]; ring
    · rw [← add_assoc]; exact e4

theorem edges_spec {Z : ℕ} : ∀ (l : List (ℕ × ℕ)) (j : ℕ), edges C.w C.e Z (mkEc j l) = true → ∀ i, i < l.length →
    polyOK (sW (leaf (j + i) C.e) - wv C (nth (0, 0) l i).1 - wv C (nth (0, 0) l i).2) (en (leaf (j + i) C.e)) (sq (leaf (j + i) C.e)) (fld Z (ix (nth (0, 0) l i).1 (nth (0, 0) l i).2)) = true
  | [], _, _, i, hi => by simp at hi
  | p :: l, j, h, i, hi => by
    have h : and2 (force (leaf j C.e) fun E => force (Nat.add (Nat.land (Nat.shiftRight C.w (Nat.mul 15 p.1)) 32767) (Nat.land (Nat.shiftRight C.w (Nat.mul 15 p.2)) 32767)) fun V =>
      force (Nat.land (Nat.shiftRight Z (Nat.mul 24 (ix p.1 p.2))) 16777215) fun f => edge1 E V f) (edges C.w C.e Z (mkEc (j + 1) l)) = true := h
    simp only [fast_force, and2_iff, fld_eq] at h
    cases i with
    | zero => exact edge1_spec h.1
    | succ i => have := edges_spec l (j + 1) h.2 i (by simpa using hi); rwa [show j + 1 + i = j + (i + 1) by omega] at this

/-- **A certificate excludes a box.** -/
theorem one_sound (h0 : 0 ≤ c0) (h1 : c0 < 1) (HT : ∀ L ∈ Ts, ∃ m l d, Good c0 m l d L) {N : ℕ} [NeZero N] {F : ℕ} {EL : List (ℕ × ℕ)} {P : Mp} (hP : P = mkMp N F EL)
    (ok : mapOK N F EL = true) {C : Ct} {Z : ℕ} (h : one Ts N P C Z = true) (Y : Fin N → V) (s : Equiv.Perm (Fin N)) (sep : Sep c0 Y) :
    ¬ ∃ (A : Hull27.Atlas N) (R g : Fin N → Fin N → ℝ), A.Regular ∧ Metric A c0 Y R g ∧ Shows A s (triples N F) ∧ InX c0 (triples N F) Z (Y ∘ s) := by
  subst hP
  obtain ⟨hE, hF⟩ := and2_iff.mp h
  obtain ⟨-, ok⟩ := and2_iff.mp ok
  have ok := List.all_eq_true.mp ok
  simp only [and2_iff] at ok
  change ∀ t ∈ dec (2 * N - 4) F, _ at ok
  have hE : edges C.w C.e Z (mkEc 0 EL) = true := hE
  have hF : faces Ts C.e Z (total C.w N (2 * N - 4)) ((dec (2 * N - 4) F).map (mkFc EL)) C.m 0 = true := hF
  obtain ⟨M, e1, e2, a, e3, e4⟩ := faces_spec C EL HT _ _ _ hF
  have fv {x : ℕ} (hx : x < N) : ((fin N x : Fin N) : ℕ) = x := Nat.mod_eq_of_lt hx
  have ln : (dec (2 * N - 4) F).length = 2 * N - 4 := dec_len _ _
  refine box_out h0 h1 (w := wv C) (n0 := n0v C EL) (n := nv C EL) (q := qv C EL) (b := bv C EL) (fun x u => by unfold n0v; rw [Ev_comm]; ring)
    (fun x u => by unfold nv; rw [Ev_comm]) (fun x u => by unfold qv; rw [Ev_comm]) (bv_anti C EL) (M := M) (by rw [e1, triples, List.length_map]) ?_ ?_ ?_ Y s sep
  · intro p hp
    rw [triples, List.zip_map_left] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨o1, o2, o3⟩ := ok _ (List.of_mem_zip hq).1
    have b := e2 q hq
    unfold Bd at b
    rw [co_eq, co_eq, co_eq] at b
    simp only [Prod.map_fst, Prod.map_snd, id, fv (side_nth EL o1).1, fv (side_nth EL o2).1, fv (side_nth EL o3).1]
    exact b
  · intro t ht p hp lt
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    obtain ⟨o1, o2, o3⟩ := ok q hq
    have key : ∀ x y, sideOK N EL x y = true → x < y → polyOK (n0v C EL x y) (nv C EL x y) (qv C EL x y) (fld Z (ix x y)) = true := by
      intro x y o c
      obtain ⟨-, e⟩ := side_nth EL o
      rw [min_eq_left c.le, max_eq_right c.le] at e
      have := edges_spec C EL 0 hE (eid EL x y) (nth_len (z := (0, 0)) (by rw [e]; intro z; have := (Prod.mk.inj z).2; omega))
      rw [zero_add, e] at this
      exact this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp only [fv (side_nth EL o1).1, fv (side_nth EL o2).1, fv (side_nth EL o3).1] at lt ⊢
    · exact key _ _ o1 lt
    · exact key _ _ o2 lt
    · exact key _ _ o3 lt
  · have := total_spec C e4
    rw [ln] at e3
    rwa [show (((0 + a : ℕ) : ℤ)) - 17179869184 * ((2 * N - 4 : ℕ) : ℤ) = M.sum by rw [zero_add, e3]; ring] at this
end Tammes.CertK.Blk.W
