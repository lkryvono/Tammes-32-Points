import Tammes.CertBlkK
import Tammes.MainTree

/-! # Chains of boxes for any test of a certificate (worker E)

`Blk.run_sound`: the theorem of `Tammes/MainRun.lean` for the steps `Blk.St` of the new checker (`Tammes/CertBlkK.lean`, worker F). `one C Z` is any test; it must exclude the box `Z`.
The labels are tested once for a triangulation (`labOK`), not in every certificate. -/

noncomputable section
namespace Tammes.CertK.Blk
open FaceK (force and2)
open Hull27

variable {N : ℕ} {one : Ct → ℕ → Bool}

theorem run_cons (st : St) (A : List ℕ) (l : List St) (n F X X' : ℕ) : run one N n F A (st :: l) X X' =
    and2 (and2 (Nat.blt st.cut 4096) (and2 (Nat.blt st.u N) (and2 (Nat.blt st.v N) (dartF st.u st.v n F))))
     (Bool.rec (motive := fun _ => Bool)
      (and2 (one st.C (put X (ix st.u st.v) (Bool.rec (motive := fun _ => Nat) (low (fld X (ix st.u st.v)) st.cut) (high (fld X (ix st.u st.v)) st.cut) (Nat.beq st.s 1))))
        (run one N n F A l (putO X n F st.u st.v (Bool.rec (motive := fun _ => Nat) (high (fld X (ix st.u st.v)) st.cut) (low (fld X (ix st.u st.v)) st.cut) (Nat.beq st.s 1)) A) X'))
      (and2 (one st.C (putO X n F st.u st.v (Bool.rec (motive := fun _ => Nat) (low (fld X (ix st.u st.v)) st.cut) (high (fld X (ix st.u st.v)) st.cut) (Nat.beq st.s 1)) A))
        (run one N n F A l (put X (ix st.u st.v) (Bool.rec (motive := fun _ => Nat) (high (fld X (ix st.u st.v)) st.cut) (low (fld X (ix st.u st.v)) st.cut) (Nat.beq st.s 1))) X'))
      (Nat.beq st.g 1)) := by
  unfold run; simp -implicitDefEqProofs only [force_id]

variable [NeZero N] {F : ℕ}

/-- **One step**: `r` the part that is retained, `e` the part that the certificate excludes -/
theorem step_sound {c0 : ℝ} {Y : Fin N → V} {X r e g : ℕ} {C : Ct} {u v : Fin N} {A : List ℕ} (hd : (u, v) ∈ darts (triples N F)) (lab : Lab N (2 * N - 4) F) (hA : Syms F N A)
    (hr : r < 16777216) (he : e < 16777216) (split : ∀ x, InF (fld X (ix u v)) x → InF e x ∨ InF r x)
    (one_ok : ∀ C Z, one C Z = true → ∀ s, ¬ Rz c0 (triples N F) Z Y s) {R : ℕ → Bool}
    (h : (Bool.rec (motive := fun _ => Bool) (and2 (one C (put X (ix u v) e)) (R (putO X (2 * N - 4) F u v r A)))
      (and2 (one C (putO X (2 * N - 4) F u v e A)) (R (put X (ix u v) r))) (Nat.beq g 1) : Bool) = true)
    {s : Equiv.Perm (Fin N)} (hs : Rz c0 (triples N F) X Y s) : ∃ X1, R X1 = true ∧ ∃ s', Rz c0 (triples N F) X1 Y s' := by
  have dich : ∀ {s'}, Rz c0 (triples N F) X Y s' → E c0 (Y ∘ s') e u v ∨ E c0 (Y ∘ s') r u v := by
    rintro s' ⟨T, R, g, r', M, S, hX⟩
    exact split _ (inX_iff.mp hX u v hd)
  cases hg : Nat.beq g 1 with
  | false =>
    rw [hg] at h
    have h : and2 (one C (put X (ix u v) e)) (R (putO X (2 * N - 4) F u v r A)) = true := h
    rw [and2_iff] at h
    obtain ⟨h1, h2⟩ := h
    have no := one_ok _ _ h1
    have key : ∀ {s'}, Rz c0 (triples N F) X Y s' → E c0 (Y ∘ s') r u v := fun {s'} hs' => (dich hs').resolve_left fun k => no s' (Rz.put hs' hd he k)
    exact ⟨_, h2, s, hs.putO hd hr (key hs) hA fun p _ hst P hP hAut => (key (hs.sym hAut (stab_perm lab hst hP))).perm⟩
  | true =>
    rw [hg] at h
    have h : and2 (one C (putO X (2 * N - 4) F u v e A)) (R (put X (ix u v) r)) = true := h
    rw [and2_iff] at h
    obtain ⟨h1, h2⟩ := h
    have no' := one_ok _ _ h1
    by_contra no
    have key : ∀ {s'}, Rz c0 (triples N F) X Y s' → E c0 (Y ∘ s') e u v := fun {s'} hs' => (dich hs').resolve_right fun k => no ⟨_, h2, s', Rz.put hs' hd hr k⟩
    exact no' s (hs.putO hd he (key hs) hA fun p _ hst P hP hAut => (key (hs.sym hAut (stab_perm lab hst hP))).perm)

theorem run_sound_aux {c0 : ℝ} {Y : Fin N → V} (one_ok : ∀ C Z, one C Z = true → ∀ s, ¬ Rz c0 (triples N F) Z Y s) (lab : Lab N (2 * N - 4) F) {A : List ℕ} (hA : Syms F N A)
    {X' : ℕ} (l : List St) : ∀ X, run one N (2 * N - 4) F A l X X' = true → ∀ s, Rz c0 (triples N F) X Y s → ∃ s', Rz c0 (triples N F) X' Y s' := by
  induction l with
  | nil => intro X h s hs; have h : Nat.beq X X' = true := h; rw [beq_iff] at h; exact ⟨s, h ▸ hs⟩
  | cons st l ih =>
    intro X h s hs
    rw [run_cons] at h
    obtain ⟨h0, h⟩ := and2_iff.mp h
    simp only [and2_iff] at h0
    obtain ⟨hc, hu, hv, hd⟩ := h0
    have hc : st.cut < 4096 := by simpa using hc
    have hu : st.u < N := by simpa using hu
    have hv : st.v < N := by simpa using hv
    have hd : ((⟨st.u, hu⟩ : Fin N), (⟨st.v, hv⟩ : Fin N)) ∈ darts (triples N F) := by
      obtain ⟨f, hf, hd⟩ := dartF_sound F hd
      obtain ⟨l1, l2, l3⟩ := lab f hf
      refine mem_darts.mpr ⟨_, mem_triples (x := f.1) (y := f.2.1) (z := f.2.2) hf, ?_⟩
      simp only [Fin.ext_iff, fin_val l1, fin_val l2, fin_val l3]
      exact hd
    have hf := fld_lt X (ix st.u st.v)
    obtain ⟨X1, h1, s1, hs1⟩ : ∃ X1, run one N (2 * N - 4) F A l X1 X' = true ∧ ∃ s', Rz c0 (triples N F) X1 Y s' := by
      cases hs' : Nat.beq st.s 1 with
      | false =>
        rw [hs'] at h
        exact step_sound (R := fun Z => run one N (2 * N - 4) F A l Z X') hd lab hA (high_lt hf hc) (low_lt hc) (fun x hx => inF_split hc hx) one_ok h hs
      | true =>
        rw [hs'] at h
        exact step_sound (R := fun Z => run one N (2 * N - 4) F A l Z X') hd lab hA (low_lt hc) (high_lt hf hc) (fun x hx => (inF_split hc hx).symm) one_ok h hs
    exact ih X1 h1 s1 hs1

/-- **An accepted list of steps leads from the box `X` to the box `X'`**, for any test `one` whose certificates exclude their boxes. -/
theorem chain {c0 : ℝ} (one_ok : ∀ C Z, one C Z = true → ∀ (Y : Fin N → V) s, Sep c0 Y → ¬ Rz c0 (triples N F) Z Y s) (lab : labOK N (2 * N - 4) F = true)
    {Aut : List (ℕ × ℕ × ℕ)} (auts : autsOK N (2 * N - 4) F Aut = true) {l : List St} {X X' : ℕ} (h : run one N (2 * N - 4) F (Aut.map Prod.fst) l X X' = true) :
    Chain c0 (triples N F) X X' :=
  fun Y s hY hs => run_sound_aux (fun C Z hC s' => one_ok C Z hC Y s' hY) (labOK_sound F lab) (autsOK_sound (labOK_sound F lab) auts) l X h s hs

/-- a certificate for the whole box -/
theorem empty {c0 : ℝ} (one_ok : ∀ C Z, one C Z = true → ∀ (Y : Fin N → V) s, Sep c0 Y → ¬ Rz c0 (triples N F) Z Y s) {C : Ct} {X : ℕ} (h : one C X = true) :
    Into c0 (triples N F) X [] := .empty (one_ok C X h)

end Tammes.CertK.Blk
#print axioms Tammes.CertK.Blk.chain
