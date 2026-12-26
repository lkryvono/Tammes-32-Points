import Tammes.BiggCutLem
import Tammes.BigCutAng

/-! # The kernel check ANGLE is sound for up to 32 labels (worker E)

Only the statements that read the state are repeated here; the tables of the grids, the edges, the faces and the outside are those of Tammes/BigCutAng.lean. -/

noncomputable section
namespace Tammes.Big.C.L32
open Hull27 Hull27.Atlas Finset
open scoped Classical
open Tammes.Wide (View byt)
open Tammes.Packed
open Tammes.Cut (Part fc dl ve NN op com sd av av_neg Slot)
open Grid (ndv4)
open FaceK (nd)
open CertK (up lw Small up_eq lw_eq)

variable {G : Gr} {c0 : ℝ} {m : ℕ} {l : List ℕ} {J : List Nd}
theorem al_iff {S k j : ℕ} : al S k j = true ↔ 0 < qu S j ∧ k ≤ j + 4 := by
  unfold al; rw [an_iff, blt_iff, ble_iff]
theorem vok_ok {S c WL LN s x d f k : ℕ} (h1 : dg S x = d) (h2 : bt c x = f) (h3 : kn S x = k) (h : vok G S c WL LN s x = true) :
    (d ≠ 0 ∧ f = d) ∨ (slotK G LN s (fd WL (Nat.mul 66 x) 73786976294838206463) = true ∧ (d ≠ 0 → f ≤ d) ∧ (d = 0 → ∀ j < 4, qu S j ≠ 0 → k ≤ j + 4 → f ≤ j + 4)) := by
  unfold vok at h
  simp only [force_eq] at h
  rw [h1, h2, h3, oor_iff, an_iff, an_iff, blt_iff, beq_iff, ite_eq] at h
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact .inl ⟨by omega, b⟩
  · refine .inr ⟨a, fun d0 => ?_, fun d0 j hj q0 kj => ?_⟩
    · rw [if_pos (blt_iff.mpr (by omega))] at b; exact ble_iff.mp b
    · rw [if_neg (fun k => by have := blt_iff.mp k; omega)] at b
      have b := four_iff.mp b j hj
      rw [oor_iff, ite_eq, if_pos (al_iff.mpr ⟨by omega, kj⟩)] at b
      rcases b with b | b
      · exact absurd b (by decide)
      · exact ble_iff.mp b
theorem vb_ok {S c WL ET x d f k : ℕ} (h1 : dg S x = d) (h2 : bt c x = f) (h3 : kn S x = k) :
    (d ≠ 0 → vb S c WL ET x = tl (d - f) (lm WL x) 64) ∧ (d = 0 → ∀ j < 4, qu S j ≠ 0 → k ≤ j + 4 → tl (j + 4 - f) (lm WL x) 96 ≤ vb S c WL ET x + et ET j) := by
  unfold vb
  simp only [force_eq]
  rw [h1, h2, h3, ite_eq]
  refine ⟨fun d0 => by rw [if_pos (blt_iff.mpr (by omega))]; rfl, fun d0 j hj q0 kj => ?_⟩
  rw [if_neg (fun k => by have := blt_iff.mp k; omega)]
  have := mx4_le (f := fun j => ite (al S k j) (Nat.sub (tl (Nat.sub (Nat.add j 4) f) (lm WL x) 96) (fd ET (Nat.mul 48 j) 281474976710655)) 0) hj
  try dsimp only at this
  rw [ite_eq, if_pos (al_iff.mpr ⟨by omega, kj⟩)] at this
  have this : tl (j + 4 - f) (lm WL x) 96 - et ET j ≤ _ := this
  omega
theorem ub_ok {S UL ET j : ℕ} (hj : j < 4) (q0 : qu S j ≠ 0) : tl (j + 4) (lm UL j) 96 + tp (wt UL j) ≤ ub S UL ET + et ET j := by
  have := mx4_le (f := fun j => ite (Nat.blt 0 (qu S j)) (Nat.sub (Nat.add (tl (Nat.add j 4) (lm UL j) 96) (tp (wt UL j))) (fd ET (Nat.mul 48 j) 281474976710655)) 0) hj
  try dsimp only at this
  rw [ite_eq, if_pos (blt_iff.mpr (by omega))] at this
  have this : tl (j + 4) (lm UL j) 96 + tp (wt UL j) - et ET j ≤ ub S UL ET := this
  omega

theorem fac_inj {S FL st nf : ℕ} (h : ordK S FL st nf = true) {i j : ℕ} (hi : i < nf) (hj : j < nf) (e : fac S FL st i = fac S FL st j) : i = j := by
  have e1 : cd FL st i % 32 + 1 = cd FL st j % 32 + 1 := congrArg Prod.fst e
  have e2 : cd FL st i / 32 + 1 = cd FL st j / 32 + 1 := congrArg (fun p => p.2.1) e
  rcases lt_trichotomy i j with l | l | l
  · have := ord_mono h i j l hj; omega
  · exact l
  · have := ord_mono h j i l hi; omega

/-! ## The assembly -/
variable {nv : ℕ} {T : Atlas nv} {S nf FL WL UL ET LN CC H : ℕ} {V : View} {φ : ℕ → Fin nv} {Hs : List (List ℕ)} {w : Fin nv → ℕ} {b : ℕ} {P0 : ℕ → Prop}
  {Y : Fin nv → Tammes.V} {Rr g : Fin nv → Fin nv → ℝ}

theorem angle_asm (O : GrOk G c0 m l J) (E : Rd S V) (Re : Wide.Real T w V b P0 Hs φ) (ht : T.Sphere) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y Rr g) (sp : Sep c0 Y) (h0 : 0 ≤ c0) (h1 : c0 < 1) {EM : ℕ} (s : ℕ) (ho : ordK S FL 58 nf = true)
    (hf : ∀ i < nf, face G (pk J fun _ => 2 ^ 47) (kk J (fun x => x.2.1) fun x => x.2.2) (kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2) (kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1)
      (drt S FL 58 nf) EM CC WL (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655) (fac S FL 58 i).1 (fac S FL 58 i).2.1 (fac S FL 58 i).2.2 = true)
    (hout : out G (pk J fun _ => 2 ^ 47) (kk J (fun x => x.2.1) fun x => x.2.2) (kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2) (kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1) LN s CC H = true)
    (hu : V.n < nv → ∀ j < 4, qu S j ≠ 0 → slotK G LN s (fd UL (Nat.mul 66 j) 73786976294838206463) = true)
    (hv : ∀ i < V.n, vok G S (cnt S FL 58 nf) WL LN s (i + 1) = true) (hn : nf + 4 ≤ 2 * nv)
    (hfin : ∑ i ∈ range nf, fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 + (H * (2 * nv - (nf + 4)) + (sm4 (fun j => Nat.mul (qu S j) (et ET j))
        + (∑ i ∈ range V.n, vb S (cnt S FL 58 nf) WL ET (i + 1) + ((nv - V.n) * ub S UL ET + tp (∑ i ∈ range V.n, wt WL (i + 1))))))
      < 70368744177664 * nf + (13194139533312 * (2 * nv - (nf + 4)) + (140737488355328 * sm4 (fun j => qu S j) + 281474976710656 * (V.n + (nv - V.n))))) : False := by
  have n31 := E.n28
  have P := part_ok E Re reg ho
  have hnN : V.n ≤ nv := P.le
  obtain ⟨cc, hL, cn, hO⟩ := out_ok O hout
  have dgT : ∀ v, Wide.deg T v = (T.nbr v).card := fun v => min_eq_left (reg v).2
  let mf : ℕ × ℕ × ℕ → ℤ := fun f => if h : ∃ i, i < nf ∧ fac S FL 58 i = f then (fd FL (Nat.add (Nat.mul 58 h.choose) 10) 281474976710655 : ℕ) - 70368744177664 else 0
  have mfe : ∀ i < nf, mf (fac S FL 58 i) = (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) - 70368744177664 := fun i hi => by
    have h : ∃ j, j < nf ∧ fac S FL 58 j = fac S FL 58 i := ⟨i, hi, rfl⟩
    have e : h.choose = i := fac_inj ho h.choose_spec.1 hi h.choose_spec.2
    simp only [mf, dif_pos h, e]
  have F1 := fun i (hi : i < nf) => face_ok O (ord_facts ho hi).2.1 (ord_facts ho hi).2.2 (hf i hi)
  have bits : ∀ {x y : ℕ}, 1 ≤ x ∧ x ≤ 32 → 1 ≤ y ∧ y ≤ 32 → (bit (drt S FL 58 nf) (Nat.add (Nat.mul 32 x) y) = true ↔ (x, y) ∈ (Fs S FL 58 nf).flatMap dl) := fun hx hy => drt_ok E P hx.1 hx.2 hy.1 hy.2
  have ids : ∀ {x y : ℕ}, (x, y) ∈ (Fs S FL 58 nf).flatMap dl → x ≠ y ∧ (1 ≤ x ∧ x ≤ 32) ∧ (1 ≤ y ∧ y ≤ 32) := fun {x y} hp => by
    have i := P.ids hp
    refine ⟨fun e => ?_, by omega, by omega⟩
    obtain ⟨f, hf', k⟩ := List.mem_flatMap.mp hp
    have t := P.tri f hf'
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at k
    rcases k with k | k | k
    · exact ht.toRegular.ne t.a.edge (by rw [← k.1, ← k.2, e])
    · exact ht.toRegular.ne t.b.edge (by rw [← k.1, ← k.2, e])
    · exact ht.toRegular.ne t.c.edge (by rw [← k.1, ← k.2, e])
  -- from the smaller to the larger label the sign of the multiplier is tested
  have pos : ∀ {x y : ℕ}, (x, y) ∈ (Fs S FL 58 nf).flatMap dl → x < y → NN (ef (drt S FL 58 nf) EM CC x y) := fun {x y} hp xy => by
    obtain ⟨f, hf', k⟩ := List.mem_flatMap.mp hp
    obtain ⟨i, hi, rfl⟩ := mem_Fs.mp hf'
    have o := ord_facts ho hi
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at k
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (F1 i hi).1
    · exact (F1 i hi).2.1 xy
    · omega
  have fcv : ∀ x, 1 ≤ x → x ≤ V.n → bt (cnt S FL 58 nf) x = fc (Fs S FL 58 nf) x := fun x x1 x2 => cnt_ok E P ht.toRegular x1 x2
  have VO := fun x (x1 : 1 ≤ x) (x2 : x ≤ V.n) => vok_ok (G := G) (LN := LN) (s := s) (WL := WL) (dg_ok E x1 (by omega)) (fcv x x1 x2) (kn_ok E x1 x2)
    (by have := hv (x - 1) (by omega); rwa [Nat.sub_add_cancel x1] at this)
  have VB := fun x (x1 : 1 ≤ x) (x2 : x ≤ V.n) => vb_ok (WL := WL) (ET := ET) (dg_ok E x1 (by omega)) (fcv x x1 x2) (kn_ok E x1 x2)
  have quv : ∀ j, 4 ≤ j → j ≤ 7 → qu S (j - 4) = V.q j := fun j j4 j7 => by rw [qu_ok E (by omega), Nat.sub_add_cancel j4]
  refine Cut.angle P ht.toRegular M sp h0 h1 O.cov O.m0 deg (lo := V.kn) (fun i i1 i2 _ => dgT (φ i) ▸ Re.kn_le ht ⟨i1, i2⟩) cn (e := ef (drt S FL 58 nf) EM CC)
    (fun x y hx hy => ?_) (fun x y hx hy => ?_) (w := fun v => -(wt WL v : ℤ)) (mx := mf) (fun f hf' k hk i0 i1 i2 hi => ?_) (co := cor0 LN s l) (lam := fun v => (lm WL v : ℕ) - 4398046511104)
    (fun i i1 i2 no => ?_) (wu := fun j => -(wt UL (j - 4) : ℤ)) (lu := fun j => (lm UL (j - 4) : ℕ) - 4398046511104) (fun nN j j4 j7 q0 => slot_ok O hL (hu nN (j - 4) (by omega) (by rw [quv j j4 j7]; exact q0)))
    (H := H - 13194139533312) hO (b := fun i => (vb S (cnt S FL 58 nf) WL ET i : ℕ) - 281474976710656) (eta := fun j => (et ET (j - 4) : ℕ) - 140737488355328)
    (fun i i1 i2 li => ?_) (fun i i1 i2 li j j4 j7 q0 kj => ?_) (U := (ub S UL ET : ℕ) - 281474976710656) (pu := fun j => -(tp (wt UL (j - 4)) : ℤ)) (fun nN j j4 j7 q0 => ⟨?_, ?_⟩)
    (pn := -(tp (∑ i ∈ range V.n, wt WL (i + 1)) : ℤ)) ?_ ?_
  · have i := ids hx
    have e2 : ef (drt S FL 58 nf) EM CC y x = op (ef (drt S FL 58 nf) EM CC x y) := by unfold ef; rw [er_symm i.1, dr_flip i.1]
    refine ⟨?_, e2⟩
    rcases Nat.lt_or_gt_of_ne i.1 with c | c
    · exact pos hx c
    · have := NN_op (pos hy c)
      rwa [e2, op_op] at this
  · have i := ids hx
    have e : er (drt S FL 58 nf) EM CC x y = CC := by
      unfold er
      rw [ite_eq, if_neg]
      rw [an_iff, bits i.2.1 i.2.2, bits i.2.2 i.2.1]
      exact fun k => hy k.2
    unfold ef; rw [e, dec_com cc, dr_com]
  · obtain ⟨i, hi', rfl⟩ := mem_Fs.mp hf'
    rw [mfe i hi']
    exact (F1 i hi').2.2 _ (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk) i0 i1 i2 hi
  · rcases VO i i1 i2 with k | k
    · exact absurd k no
    · exact slot_ok O hL k.1
  · have fl : fc (Fs S FL 58 nf) i ≤ V.lab i := by
      rcases VO i i1 i2 with k | k
      · exact k.2.le
      · exact k.2.1 li
    have l7 := lab_le E i1 (by omega : i ≤ 32)
    have v := tl_val (L := lm WL i) (b := 64) (by omega : V.lab i - fc (Fs S FL 58 nf) i ≤ 64)
    rw [(VB i i1 i2).1 li, v]; push_cast [Nat.cast_sub fl]; linarith
  · have q0' : qu S (j - 4) ≠ 0 := by rw [quv j j4 j7]; exact q0
    have fl : fc (Fs S FL 58 nf) i ≤ j := by
      rcases VO i i1 i2 with k | k
      · exact absurd li k.1
      · have := k.2.2 li (j - 4) (by omega) q0' (by omega); omega
    have u := (VB i i1 i2).2 li (j - 4) (by omega) q0' (by omega)
    rw [Nat.sub_add_cancel j4] at u
    have v := tl_val (L := lm WL i) (b := 96) (by omega : j - fc (Fs S FL 58 nf) i ≤ 96)
    zify at u
    rw [v] at u
    push_cast [Nat.cast_sub fl] at u
    linarith
  · have := tp_ok (wt UL (j - 4))
    push_cast; linarith
  · have u := ub_ok (S := S) (UL := UL) (ET := ET) (by omega : j - 4 < 4) (by rw [quv j j4 j7]; exact q0)
    rw [Nat.sub_add_cancel j4] at u
    have v := tl_val (L := lm UL (j - 4)) (b := 96) (by omega : j ≤ 96)
    zify at u
    rw [v] at u
    push_cast at u
    linarith
  · have a := tp_ok (∑ i ∈ range V.n, wt WL (i + 1))
    have e : ∑ i ∈ Icc 1 V.n, ((-(wt WL i : ℤ) : ℤ) : ℝ) = -((∑ i ∈ range V.n, wt WL (i + 1) : ℕ) : ℝ) := by
      have := sum_shift V.n fun i => -(wt WL i : ℤ)
      have := congrArg (Int.cast : ℤ → ℝ) this
      push_cast at this ⊢
      rw [this, sum_neg_distrib]
    rw [e]; push_cast at a ⊢; linarith
  · have e1 : ((Fs S FL 58 nf).map mf).sum = ((∑ i ∈ range nf, fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) : ℤ) - 70368744177664 * nf := by
      rw [sum_Fs S FL 58 nf (fun i _ => (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) - 70368744177664) mf mfe, sum_sub_distrib]
      push_cast; simp; ring
    have e2 : ((Fs S FL 58 nf).length : ℤ) = nf := by unfold Fs; simp
    have e3 : ∑ i ∈ Icc 1 V.n, (((vb S (cnt S FL 58 nf) WL ET i : ℕ) : ℤ) - 281474976710656) = ((∑ i ∈ range V.n, vb S (cnt S FL 58 nf) WL ET (i + 1) : ℕ) : ℤ) - 281474976710656 * V.n := by
      rw [sum_shift, sum_sub_distrib]; push_cast; simp; ring
    have e4 : ∑ j ∈ Icc 4 7, (V.q j : ℤ) * ((et ET (j - 4) : ℕ) - 140737488355328) = ((sm4 fun j => Nat.mul (qu S j) (et ET j) : ℕ) : ℤ) - 140737488355328 * ((sm4 fun j => qu S j : ℕ) : ℤ) := by
      rw [show (Icc 4 7 : Finset ℕ) = {4, 5, 6, 7} from rfl, sm4_eq, sm4_eq, qu_ok E (by norm_num : 0 < 4), qu_ok E (by norm_num : 1 < 4), qu_ok E (by norm_num : 2 < 4), qu_ok E (by norm_num : 3 < 4)]
      simp only [Nat.mul_eq]
      rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
      push_cast; ring
    rw [e1, e2, e3, e4]
    obtain ⟨u, rfl⟩ : ∃ u, u = nv - V.n := ⟨_, rfl⟩
    obtain ⟨t, ht'⟩ : ∃ t, t = 2 * nv - (nf + 4) := ⟨_, rfl⟩
    have t1 : (t : ℤ) = 2 * nv - 4 - nf := by omega
    have u1 : ((nv - V.n : ℕ) : ℤ) = nv - V.n := by omega
    rw [← ht'] at hfin
    rw [← t1, ← u1]
    generalize nv - V.n = u at *
    zify at hfin
    push_cast at hfin ⊢
    nlinarith [hfin]

/-- **The check ANGLE is sound**: a state of the search with an accepted certificate has no completion. -/
theorem angle_ok (O : GrOk G c0 m l J) (E : Rd S V) (Re : Wide.Real T w V b P0 Hs φ) (ht : T.Sphere) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y Rr g) (sp : Sep c0 Y) (h0 : 0 ≤ c0) (h1 : c0 < 1) {R EN s : ℕ}
    (h : angle G nv S nf FL R EN WL UL ET s LN CC H = true) : False := by
  unfold angle at h
  rw [force_eq] at h
  obtain ⟨ho, h⟩ := pas_ok h
  simp only [force_eq] at h
  have hi : Nat.shiftLeft G.one 47 = pk J fun _ => 2 ^ 47 := by
    rw [O.one]; show (pk J fun _ => 1) <<< 47 = _; rw [Nat.shiftLeft_eq, mul_comm, pk_one]
  have k0 : Nat.add G.a.AL G.b.AL = kk J (fun x => x.2.1) fun x => x.2.2 := by rw [O.a.AL, O.b.AL]; exact pk_add
  have k1 : Nat.add G.b.AL G.c.AL = kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2 := by rw [O.b.AL, O.c.AL]; exact pk_add
  have k2 : Nat.add G.c.AL G.a.AL = kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1 := by rw [O.c.AL, O.a.AL]; exact pk_add
  rw [hi, k0, k1, k2, nn_ok E] at h
  obtain ⟨hf, h⟩ := an_iff.mp h
  obtain ⟨hout, h⟩ := an_iff.mp h
  obtain ⟨hu, h⟩ := an_iff.mp h
  obtain ⟨hv, h⟩ := an_iff.mp h
  obtain ⟨hn, h⟩ := an_iff.mp h
  have h := blt_iff.mp h
  rw [sm_eq, sm_eq, sm_eq] at h
  have hf := all_iff.mp hf
  simp only [fa_eq] at hf
  refine angle_asm O E Re ht reg deg M sp h0 h1 s ho hf hout (fun nN j hj q0 => ?_) (all_iff.mp hv) (ble_iff.mp hn) h
  · rcases oor_iff.mp hu with k | k
    · have := ble_iff.mp k; omega
    · rcases oor_iff.mp (four_iff.mp k j hj) with k | k
      · exact absurd (beq_iff.mp k) q0
      · exact k
end Tammes.Big.C.L32
