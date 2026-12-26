import Tammes.MainEnds

/-! # Case distinctions in the chains of boxes (worker F)

A chain of boxes (`run`) has no branches. For some triangulations this is not enough. The step `S`: for an edge `u v` and a cut, either all images of the edge under the
symmetries that leave the box unchanged lie on one side of the cut, or, after a change of the numbering, the edge `u v` lies on the other side. Nothing is excluded here,
so no table is needed. A proof tree consists of chains between such steps; every leaf is a box without configurations (`Dead`), or one leaf is in the neighbourhood of the reference. -/

namespace Tammes.CertK
open FaceK (force and2)
/-- The two parts of the box `X`. `s = 1`: in `Xa` the edge `u v` and its images under the symmetries `A` are at most `cut`, in `Xo` the edge `u v` is at least `cut`.
`s = 0`: with "at least" and "at most" exchanged. `n = 2 N - 4`. -/
noncomputable def splitB (N n F : Nat) (A : List Nat) (X u v s cut Xa Xo : Nat) : Bool :=
  and2 (and2 (labOK N n F) (and2 (Nat.blt cut 4096) (and2 (Nat.blt u N) (and2 (Nat.blt v N) (dartF u v n F)))))
    (force (fld X (ix u v)) fun f =>
     force (Bool.rec (motive := fun _ => Nat) (high f cut) (low f cut) (Nat.beq s 1)) fun r =>
     force (Bool.rec (motive := fun _ => Nat) (low f cut) (high f cut) (Nat.beq s 1)) fun e =>
     and2 (Nat.beq (putO X n F u v r A) Xa) (Nat.beq (put X (ix u v) e) Xo))

open Hull27 Gen
open scoped RealInnerProductSpace
variable {N : ℕ} {c0 : ℝ}

/-- no configuration lies in the box -/
def Dead (c0 : ℝ) (t : List (Triple N)) (X : ℕ) : Prop := ∀ (Y : Fin N → V) (σ : Equiv.Perm (Fin N)), Sep c0 Y → ¬ Rz c0 t X Y σ

theorem Dead.of_chain {t : List (Triple N)} {X X' : ℕ} (d : Dead c0 t X') (a : Chain c0 t X X') : Dead c0 t X := fun Y σ s h => by
  obtain ⟨σ', h'⟩ := a Y σ s h; exact d Y σ' s h'

section
variable [NeZero N] {F : ℕ}
attribute [local irreducible] CertK.putO CertK.put fld ix low high InX Lab Syms triples

theorem split_aux {Y : Fin N → V} {X r e : ℕ} {u v : Fin N} {A : List ℕ} (hd : (u, v) ∈ darts (triples N F)) (lab : Lab N (2 * N - 4) F) (hA : Syms F N A)
    (hr : r < 16777216) (he : e < 16777216) (split : ∀ x, InF (fld X (ix u v)) x → InF e x ∨ InF r x) {s : Equiv.Perm (Fin N)} (hs : Rz c0 (triples N F) X Y s) :
    (∃ s', Rz c0 (triples N F) (CertK.putO X (2 * N - 4) F u v r A) Y s') ∨ ∃ s', Rz c0 (triples N F) (CertK.put X (ix u v) e) Y s' := by
  by_cases no : ∃ s', Rz c0 (triples N F) (CertK.put X (ix u v) e) Y s'
  · exact Or.inr no
  · have key : ∀ {s'}, Rz c0 (triples N F) X Y s' → E c0 (Y ∘ s') r u v := by
      rintro s' hs'
      have hs2 := hs'
      obtain ⟨T, R, g, r', M, S, hX⟩ := hs2
      exact (split _ (inX_iff.mp hX u v hd)).resolve_left fun k => no ⟨s', Rz.put hs' hd he k⟩
    exact Or.inl ⟨s, hs.putO hd hr (key hs) hA fun p _ hst P hP hAut => (key (hs.sym hAut (stab_perm lab hst hP))).perm⟩
end

/-- what the test says, without the order of evaluation -/
theorem splitB_iff {N n F : ℕ} {A : List ℕ} {X u v s cut Xa Xo : ℕ} (h : splitB N n F A X u v s cut Xa Xo = true) :
    (labOK N n F = true ∧ cut < 4096 ∧ u < N ∧ v < N ∧ dartF u v n F = true) ∧
      ((CertK.putO X n F u v (low (fld X (ix u v)) cut) A = Xa ∧ CertK.put X (ix u v) (high (fld X (ix u v)) cut) = Xo) ∨
        (CertK.putO X n F u v (high (fld X (ix u v)) cut) A = Xa ∧ CertK.put X (ix u v) (low (fld X (ix u v)) cut) = Xo)) := by
  unfold splitB at h
  simp -implicitDefEqProofs only [force_id] at h
  obtain ⟨h0, h1⟩ := and2_iff.mp h
  obtain ⟨hl, h0⟩ := and2_iff.mp h0
  obtain ⟨hc, h0⟩ := and2_iff.mp h0
  obtain ⟨hu, h0⟩ := and2_iff.mp h0
  obtain ⟨hv, hd⟩ := and2_iff.mp h0
  refine ⟨⟨hl, by simpa using hc, by simpa using hu, by simpa using hv, hd⟩, ?_⟩
  cases hs' : Nat.beq s 1 with
  | false =>
    rw [hs'] at h1
    obtain ⟨ha, ho⟩ := and2_iff.mp h1
    exact Or.inr ⟨beq_iff.mp ha, beq_iff.mp ho⟩
  | true =>
    rw [hs'] at h1
    obtain ⟨ha, ho⟩ := and2_iff.mp h1
    exact Or.inl ⟨beq_iff.mp ha, beq_iff.mp ho⟩

variable [NeZero N] {F X Xa Xo u v s cut : ℕ} {Aut : List (ℕ × ℕ × ℕ)}

section
attribute [local irreducible] CertK.putO CertK.put fld ix low high InX Lab Syms triples labOK dartF splitB
/-- **The case distinction.** `A` is a part of the list of symmetries: all of them, or none. -/
theorem split_sound (auts : autsOK N (2 * N - 4) F Aut = true) {A : List ℕ} (sub : A = Aut.map Prod.fst ∨ A = [])
    (h : splitB N (2 * N - 4) F A X u v s cut Xa Xo = true) (Y : Fin N → V) (σ : Equiv.Perm (Fin N)) (hs : Rz c0 (triples N F) X Y σ) :
    (∃ σ', Rz c0 (triples N F) Xa Y σ') ∨ ∃ σ', Rz c0 (triples N F) Xo Y σ' := by
  obtain ⟨⟨hl, hc, hu, hv, hd⟩, h⟩ := splitB_iff h
  have lab : Lab N (2 * N - 4) F := labOK_sound F hl
  have hd : ((⟨u, hu⟩ : Fin N), (⟨v, hv⟩ : Fin N)) ∈ darts (triples N F) := by
    obtain ⟨f, hf, hd⟩ := dartF_sound F hd
    obtain ⟨l1, l2, l3⟩ : f.1 < N ∧ f.2.1 < N ∧ f.2.2 < N := by unfold Lab at lab; exact lab f hf
    refine mem_darts.mpr ⟨_, mem_triples (x := f.1) (y := f.2.1) (z := f.2.2) hf, ?_⟩
    simp only [Fin.ext_iff, fin_val l1, fin_val l2, fin_val l3]
    exact hd
  have hA : Syms F N A := by
    rcases sub with rfl | rfl
    · exact autsOK_sound lab auts
    · unfold Syms; intro p hp; cases hp
  have hf := fld_lt X (ix u v)
  rcases h with ⟨ha, ho⟩ | ⟨ha, ho⟩
  · rw [← ha, ← ho]
    exact split_aux hd lab hA (low_lt hc) (high_lt hf hc) (fun x hx => (inF_split hc hx).symm) hs
  · rw [← ha, ← ho]
    exact split_aux hd lab hA (high_lt hf hc) (low_lt hc) (fun x hx => inF_split hc hx) hs
end

/-- both parts are empty -/
theorem Dead.of_split (auts : autsOK N (2 * N - 4) F Aut = true) {A : List ℕ} (sub : A = Aut.map Prod.fst ∨ A = [])
    (h : splitB N (2 * N - 4) F A X u v s cut Xa Xo = true) (a : Dead c0 (triples N F) Xa) (o : Dead c0 (triples N F) Xo) : Dead c0 (triples N F) X := fun Y σ sep hs => by
  rcases split_sound auts sub h Y σ hs with ⟨σ', k⟩ | ⟨σ', k⟩
  exacts [a Y σ' sep k, o Y σ' sep k]

/-- the second part is empty: the chain continues with the first -/
theorem Chain.of_split_a (auts : autsOK N (2 * N - 4) F Aut = true) {A : List ℕ} (sub : A = Aut.map Prod.fst ∨ A = [])
    (h : splitB N (2 * N - 4) F A X u v s cut Xa Xo = true) (o : Dead c0 (triples N F) Xo) : Chain c0 (triples N F) X Xa := fun Y σ sep hs =>
  (split_sound auts sub h Y σ hs).resolve_right fun ⟨σ', k⟩ => o Y σ' sep k

/-- the first part is empty: the chain continues with the second -/
theorem Chain.of_split_o (auts : autsOK N (2 * N - 4) F Aut = true) {A : List ℕ} (sub : A = Aut.map Prod.fst ∨ A = [])
    (h : splitB N (2 * N - 4) F A X u v s cut Xa Xo = true) (a : Dead c0 (triples N F) Xa) : Chain c0 (triples N F) X Xo := fun Y σ sep hs =>
  (split_sound auts sub h Y σ hs).resolve_left fun ⟨σ', k⟩ => a Y σ' sep k

/-- **An empty start box excludes the map number `k` of the list of the search.** -/
theorem out_of_dead_hull (h1 : c0 < 1) (h : rootOK N X = true) {HH k : ℕ} (hF : F = conv (fc N) (hullAt (24 * fc N) HH k)) (d : Dead c0 (triples N F) X) :
    SOut c0 (mapOf N (hullAt (24 * fc N) HH k)) :=
  out_of_chain_hull h1 h hF (X' := X) (fun _ σ _ k => ⟨σ, k⟩) d
end Tammes.CertK
