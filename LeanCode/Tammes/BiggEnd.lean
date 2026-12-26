import Tammes.BiggEndK
import Tammes.BigCol
import Tammes.BigShow
import Tammes.BiggState
import Tammes.BiggRun
import Tammes.CodeBlocks

/-! # The tests of the finished states are correct, up to 32 labels

`never_JC`: if the prices hold for `T` and if neither `T` nor its mirror image is one of the maps of the list `HC` (15 bits for a triangle), then no finished state that the test
`JC` accepts is `T`. `goodC_ok`: the darts of every map of the list are different, from one test for each block. -/

noncomputable section
open Finset
namespace Tammes.Bigg.W
open Hull27 Hull27.Atlas CertK
open Tammes.Wide (lb symQ qf and_iff fc dartsOf lab1)
variable {nv : ℕ} {T : Atlas nv} {w : ℕ} {ψ : ℕ → Fin nv}

/-! ## Colours -/

theorem _root_.Tammes.Bigg.Shape.map3 (F : Shape T w ψ) : FinCol.Map3 T (fun p => Nat.land (Nat.shiftRight w p) 2040) ψ where
  inj := F.inj
  onto := F.onto
  edge x y hx hy := by
    show _ ↔ Nat.land (Nat.shiftRight w (32 * (8 * y) + 8 * x)) 2040 ≠ 0
    rw [show 32 * (8 * y) + 8 * x = 8 * (32 * y + x) by ring, fl_eq]; exact F.edge x y hx hy
  tri x y hx hy h := by
    have h : Nat.land (Nat.shiftRight w (32 * (8 * y) + 8 * x)) 2040 ≠ 0 := h
    show ∃ z, lb nv z ∧ Nat.land (Nat.shiftRight w (32 * (8 * y) + 8 * x)) 2040 = 8 * z ∧ _
    rw [show 32 * (8 * y) + 8 * x = 8 * (32 * y + x) by ring, fl_eq] at h ⊢; exact F.tri x y hx hy h

theorem faceF_eq (Q c w : ℕ) :
    faceF Q c w = FinCol.faceG (fun p => Nat.land (Nat.shiftRight w p) 2040) (fun F => 8 * (Nat.land F 31 + 1)) (fun F => Nat.land (Nat.shiftRight F 2) 248 + 8) Q c := by
  funext k F m s
  unfold faceF faceF1 faceF2 FinCol.faceG
  rw [Wide.bsel, Wide.bsel]
  simp only [show ∀ a b, (Nat.blt a b = true) = (a < b) from fun a b => Nat.ble_eq]
  unfold tileF
  rw [Wide.bsel]
  simp only [show ∀ a b, (Nat.blt a b = true) = (a < b) from fun a b => Nat.ble_eq]
  rfl

/-- the colour test never accepts `T` -/
theorem colF_no {Q VN c F : ℕ} {V : ℕ → ℤ} (n28 : nv ≤ 32) (r : T.Regular) (sy : symQ Q = true) (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (pr : Prices4 T V (gM4 Q))
    (h : colF nv Q VN c F w = true) (S : Shape T w ψ) : False := by
  unfold colF facesF at h
  rw [faceF_eq] at h
  exact FinCol.no_col (c := c) n28 S.map3 pr r sy hV (fun F => ⟨_, Nat.le_add_left 1 _, rfl⟩) (fun F => ⟨_, by rw [Wide.fld248]; exact (Nat.mul_succ 8 _).symm⟩)
    (Wide.vertF_ok FinCol.ltV_false) h

/-! ## The maps of the list -/

/-- the numbers of the darts of a list of triangles -/
def codes (L : List (ℕ × ℕ × ℕ)) : List ℕ := L.flatMap fun t => [32 * t.1 + t.2.1, 32 * t.2.1 + t.2.2, 32 * t.2.2 + t.1]

theorem dec_succ (n F : ℕ) : CertK.dec (n + 1) F = (F % 32, F / 32 % 32, F / 1024 % 32) :: CertK.dec n (F / 32768) := by
  show (F % 32, (F >>> 5) % 32, (F >>> 10) % 32) :: CertK.dec n (F >>> 15) = _
  simp only [Nat.shiftRight_eq_div_pow]

theorem len_dec : ∀ n F : ℕ, (CertK.dec n F).length = n
  | 0, _ => rfl
  | n + 1, F => congrArg Nat.succ (len_dec n (F >>> 15))

theorem dart_ok {a b M : ℕ} {k : ℕ → Bool} (h : dartC a b k M = true) : M.testBit (32 * a + b) = false ∧ k (M ||| 2 ^ (32 * a + b)) = true := by
  obtain ⟨h1, h2⟩ := and_iff.mp h
  refine ⟨?_, ?_⟩
  · have h1 : (M >>> (32 * a + b)) &&& 1 = 0 := Nat.eq_of_beq_eq_true h1
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod, h1]; rfl
  · have h2 : k (M ||| 1 <<< (32 * a + b)) = true := h2
    rwa [Nat.shiftLeft_eq, one_mul] at h2

theorem darts_ok {N : ℕ} : ∀ {n F M : ℕ}, dartsC N n F M = true →
    (∀ t ∈ CertK.dec n F, t.1 < N ∧ t.2.1 < N ∧ t.2.2 < N) ∧ (codes (CertK.dec n F)).Nodup ∧ ∀ c ∈ codes (CertK.dec n F), M.testBit c = false
  | 0, _, _, _ => by simp [codes, CertK.dec]
  | n + 1, F, M, h => by
    have h : and (Nat.blt (Nat.land F 31) N) (and (Nat.blt (Nat.land (Nat.shiftRight F 5) 31) N) (and (Nat.blt (Nat.land (Nat.shiftRight F 10) 31) N)
      (dartC (Nat.land F 31) (Nat.land (Nat.shiftRight F 5) 31) (dartC (Nat.land (Nat.shiftRight F 5) 31) (Nat.land (Nat.shiftRight F 10) 31)
        (dartC (Nat.land (Nat.shiftRight F 10) 31) (Nat.land F 31) (dartsC N n (Nat.shiftRight F 15)))) M))) = true := h
    have e : ∀ k, Nat.land (Nat.shiftRight F k) 31 = F / 2 ^ k % 32 := fun k => by rw [Wide.land31, show Nat.shiftRight F k = F >>> k from rfl, Nat.shiftRight_eq_div_pow]
    rw [e, e, Wide.land31, show Nat.shiftRight F 15 = F / 2 ^ 15 from Nat.shiftRight_eq_div_pow F 15] at h
    obtain ⟨n1, h⟩ := and_iff.mp h
    obtain ⟨n2, h⟩ := and_iff.mp h
    obtain ⟨n3, h⟩ := and_iff.mp h
    have n1 := Nat.ble_eq.mp n1
    have n2 := Nat.ble_eq.mp n2
    have n3 := Nat.ble_eq.mp n3
    obtain ⟨a1, h⟩ := dart_ok h
    obtain ⟨a2, h⟩ := dart_ok h
    obtain ⟨a3, h⟩ := dart_ok h
    obtain ⟨ls, nd, H⟩ := darts_ok h
    have H1 := fun c hc => Wide.or_bit (H c hc)
    have H2 := fun c hc => Wide.or_bit (H1 c hc).1
    have H3 := fun c hc => Wide.or_bit (H2 c hc).1
    obtain ⟨a3, m3⟩ := Wide.or_bit a3
    obtain ⟨a3, m4⟩ := Wide.or_bit a3
    obtain ⟨a2, m5⟩ := Wide.or_bit a2
    rw [dec_succ]
    refine ⟨fun t ht => ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp ht with rfl | ht
      exacts [⟨n1, n2, n3⟩, ls t ht]
    · show (_ :: _ :: _ :: codes _).Nodup
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨m5.symm, m4.symm, fun hc => (H3 _ hc).2 rfl⟩, ⟨m3.symm, fun hc => (H2 _ hc).2 rfl⟩, fun hc => (H1 _ hc).2 rfl, nd⟩
    · intro c hc
      have hc : c ∈ _ :: _ :: _ :: codes _ := hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | rfl | hc
      exacts [a1, a2, a3, (H3 c hc).1]

variable [NeZero nv]
theorem fin_val {a : ℕ} (h : a < nv) : (CertK.fin nv a).val = a := by unfold CertK.fin; rw [Fin.val_ofNat, Nat.mod_eq_of_lt h]

theorem nodup_darts {n F : ℕ} (h : dartsC nv n F 0 = true) : (dartsOf ((CertK.dec n F).map fun t => (CertK.fin nv t.1, CertK.fin nv t.2.1, CertK.fin nv t.2.2))).Nodup := by
  obtain ⟨ls, nd, -⟩ := darts_ok h
  apply List.Nodup.of_map fun d : Fin nv × Fin nv => 32 * d.1.val + d.2.val
  convert nd using 1
  generalize CertK.dec n F = L at ls
  induction L with
  | nil => rfl
  | cons t L ih =>
    obtain ⟨a, b, c⟩ := ls t List.mem_cons_self
    have ih := ih fun t ht => ls t (List.mem_cons_of_mem _ ht)
    simp only [dartsOf, codes, List.map_cons, List.flatMap_cons, List.map_append, List.map_nil, List.cons_append, List.nil_append] at ih ⊢
    rw [fin_val a, fin_val b, fin_val c, ih]

/-! ## Comparison -/

/-- the label of the state for the vertex `a` of the map -/
def pt (P a : ℕ) : ℕ := Nat.land (Nat.shiftRight P (16 * a)) 65535

theorem places (F : ℕ) : Nat.land (Nat.shiftLeft F 4) 496 = 16 * (F % 32) ∧ Nat.land (Nat.shiftRight F 1) 496 = 16 * (F / 32 % 32) ∧
    Nat.land (Nat.shiftRight F 6) 496 = 16 * (F / 1024 % 32) := by
  have h : ∀ x, Nat.land x 496 = 16 * (x / 16 % 32) := fun x => land_mid x 4 5
  refine ⟨?_, ?_, ?_⟩
  · rw [h, show Nat.shiftLeft F 4 = F * 2 ^ 4 from Nat.shiftLeft_eq F 4]; congr 2; omega
  · rw [h, show Nat.shiftRight F 1 = F / 2 ^ 1 from Nat.shiftRight_eq_div_pow F 1, Nat.div_div_eq_div_mul, show 2 ^ 1 * 16 = 32 by norm_num]
  · rw [h, show Nat.shiftRight F 6 = F / 2 ^ 6 from Nat.shiftRight_eq_div_pow F 6, Nat.div_div_eq_div_mul, show 2 ^ 6 * 16 = 1024 by norm_num]

theorem faces_ok {P : ℕ} : ∀ {n F : ℕ}, facesC w P n F = true → ∀ t ∈ CertK.dec n F, Nat.land (Nat.shiftRight w (32 * pt P t.2.1 + pt P t.1)) 2040 = pt P t.2.2
  | 0, _, _ => by simp [CertK.dec]
  | n + 1, F, h => by
    obtain ⟨h1, h2⟩ := and_iff.mp h
    have h2 : facesC w P n (Nat.shiftRight F 15) = true := h2
    rw [(places F).1, (places F).2.1, (places F).2.2] at h1
    rw [show Nat.shiftRight F 15 = F / 32768 from Nat.shiftRight_eq_div_pow F 15] at h2
    rw [dec_succ]
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Nat.eq_of_beq_eq_true h1
    · exact faces_ok h2 t ht
theorem facesM_ok {P : ℕ} : ∀ {n F : ℕ}, facesCM w P n F = true → ∀ t ∈ CertK.dec n F, Nat.land (Nat.shiftRight w (32 * pt P t.1 + pt P t.2.1)) 2040 = pt P t.2.2
  | 0, _, _ => by simp [CertK.dec]
  | n + 1, F, h => by
    obtain ⟨h1, h2⟩ := and_iff.mp h
    have h2 : facesCM w P n (Nat.shiftRight F 15) = true := h2
    rw [(places F).1, (places F).2.1, (places F).2.2] at h1
    rw [show Nat.shiftRight F 15 = F / 32768 from Nat.shiftRight_eq_div_pow F 15] at h2
    rw [dec_succ]
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Nat.eq_of_beq_eq_true h1
    · exact facesM_ok h2 t ht

omit [NeZero nv] in
theorem perm_ok {P Q : ℕ} : ∀ {n a : ℕ}, permC (8 * nv) P Q n a = true → ∀ i, a ≤ i → i < a + n → ∃ p, 1 ≤ p ∧ p ≤ nv ∧ pt P i = 8 * p ∧ Nat.land (Nat.shiftRight Q (pt P i)) 255 = i
  | 0, _, _ => fun i h1 h2 => absurd h2 (by omega)
  | n + 1, a, h => fun i h1 h2 => by
    obtain ⟨h3, h4⟩ := and_iff.mp h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · obtain ⟨h3, h5⟩ := and_iff.mp h3
      obtain ⟨h6, h7⟩ := and_iff.mp h3
      obtain ⟨h7, h8⟩ := and_iff.mp h7
      have h6 : Nat.land (pt P a) 7 = 0 := Nat.eq_of_beq_eq_true h6
      rw [show ∀ x, Nat.land x 7 = x % 8 from fun x => Nat.and_two_pow_sub_one_eq_mod x 3] at h6
      have h7 : 8 ≤ pt P a := Nat.ble_eq.mp h7
      have h8 : pt P a ≤ 8 * nv := Nat.ble_eq.mp h8
      exact ⟨pt P a / 8, by omega, by omega, by omega, Nat.eq_of_beq_eq_true h5⟩
    · exact perm_ok (show permC (8 * nv) P Q n (a + 1) = true from h4) i h1 (by omega)

/-- the map of the labels -/
theorem map_ok (S : Shape T w ψ) {P Q : ℕ} (h : permC (8 * nv) P Q nv 0 = true) : ∃ φ : Fin nv → Fin nv, Function.Injective φ ∧
    ∀ a b c, a < nv → b < nv → c < nv → Nat.land (Nat.shiftRight w (32 * pt P b + pt P a)) 2040 = pt P c → T.Tri (φ (CertK.fin nv a)) (φ (CertK.fin nv b)) (φ (CertK.fin nv c)) := by
  have pm := perm_ok h
  refine ⟨fun a => ψ (pt P a.val / 8), fun a b e => ?_, fun a b c ha hb hc f => ?_⟩
  · obtain ⟨p, p1, p2, e1, e2⟩ := pm a.val (Nat.zero_le _) (by have := a.2; omega)
    obtain ⟨q, q1, q2, e3, e4⟩ := pm b.val (Nat.zero_le _) (by have := b.2; omega)
    have e : ψ (pt P a.val / 8) = ψ (pt P b.val / 8) := e
    rw [e1, e3, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)] at e
    have := S.inj p q ⟨p1, p2⟩ ⟨q1, q2⟩ e
    exact Fin.ext (by rw [← e2, ← e4, e1, e3, this])
  · obtain ⟨p, p1, p2, e1, -⟩ := pm a (Nat.zero_le _) (by omega)
    obtain ⟨q, q1, q2, e2, -⟩ := pm b (Nat.zero_le _) (by omega)
    obtain ⟨r, r1, r2, e3, -⟩ := pm c (Nat.zero_le _) (by omega)
    rw [e1, e2, e3, show 32 * (8 * q) + 8 * p = 8 * (32 * q + p) by ring, fl_eq] at f
    obtain ⟨z, -, e, t⟩ := S.tri p q ⟨p1, p2⟩ ⟨q1, q2⟩ (by omega)
    obtain rfl : z = r := by omega
    simp only [fin_val ha, fin_val hb, fin_val hc, e1, e2, e3, Nat.mul_div_cancel_left _ (show 0 < 8 by norm_num)]
    exact t

variable {HC : ℕ → ℕ} {nH : ℕ}
/-- the labels of the maps are below `nv`, and the darts of every map are different -/
def GoodC (nv : ℕ) (HC : ℕ → ℕ) (nH : ℕ) : Prop := ∀ k < nH, dartsC nv (fc nv) (codeB nv HC k) 0 = true

omit [NeZero nv] in
theorem goodC_get {H : ℕ} : ∀ {i k : ℕ}, goodC nv H i k = true → ∀ j, k ≤ j → j < k + i → dartsC nv (fc nv) (codeAt (15 * Gen.fc nv) H j) 0 = true
  | 0, _, _ => fun j h1 h2 => absurd h2 (by omega)
  | i + 1, k, h => fun j h1 h2 => by
    obtain ⟨h3, h4⟩ := and_iff.mp h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h3
    · exact goodC_get (show goodC nv H i (k + 1) = true from h4) j h1 (by omega)

omit [NeZero nv] in
/-- **All maps of the list are good**, from one test for each block of 128 maps. -/
theorem goodC_ok (h : ∀ b, 128 * b < nH → goodC nv (HC b) (Gen.sizeB nH b) 0 = true) : GoodC nv HC nH := fun k hk => by
  have hb : 128 * (k / 128) < nH := by omega
  rw [codeB_eq]
  exact goodC_get (h _ hb) _ (Nat.zero_le _) (by unfold Gen.sizeB; omega)

/-- **The test of the ends for the class.** -/
theorem never_JC {Q VN : ℕ} {V : ℕ → ℤ} (n28 : nv ≤ 32) (n4 : 4 ≤ nv) (r : T.Regular) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (sy : symQ Q = true)
    (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (pr : Prices4 T V (gM4 Q)) (good : GoodC nv HC nH)
    (no : ∀ k < nH, ∀ σ, ¬Shows T σ (triples nv (codeB nv HC k)) ∧ ¬Shows T.flip σ (triples nv (codeB nv HC k))) : Never (JC nv Q VN HC nH) T := by
  intro d w φ h S
  match d, h with
  | [], h => exact absurd h (by simp [JC])
  | [_], h => exact absurd h (by simp [JC])
  | [c, F], h => exact colF_no n28 r sy hV pr h S
  | [_, _, _], h => exact absurd h (by simp [JC, codJ])
  | [m, P, Q', k], h =>
    obtain ⟨h1, h2⟩ := and_iff.mp h
    obtain ⟨h2, h3⟩ := and_iff.mp h2
    have hk : k < nH := Nat.ble_eq.mp h1
    have dt := good k hk
    have len : (triples nv (codeB nv HC k)).length = fc nv := by unfold triples; rw [List.length_map]; exact len_dec _ _
    have lt := (darts_ok dt).1
    obtain ⟨φ, inj, tri⟩ := map_ok S h2
    cases c : Nat.beq m 0 <;> rw [c] at h3
    · obtain ⟨σ, h⟩ := FinCol.shows_list (Wide.flip_regular r r.pure) deg n4 len (nodup_darts dt) inj fun f hf => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
        obtain ⟨l1, l2, l3⟩ := lt t ht
        exact Wide.tri_flip r (tri _ _ _ l2 l1 l3 (facesM_ok h3 t ht))
      exact (no k hk σ).2 (Wide.flip_eq r ▸ h)
    · obtain ⟨σ, h⟩ := FinCol.shows_list r deg n4 len (nodup_darts dt) inj fun f hf => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
        obtain ⟨l1, l2, l3⟩ := lt t ht
        exact tri _ _ _ l1 l2 l3 (faces_ok h3 t ht)
      exact (no k hk σ).1 h
  | _ :: _ :: _ :: _ :: _ :: _, h => exact absurd h (by simp [JC, codJ])

/-- **The test of the ends for the class, for `T` and for its mirror image.** -/
theorem never_JC2 {Q VN : ℕ} {V : ℕ → ℤ} (n28 : nv ≤ 32) (n4 : 4 ≤ nv) (r : T.Regular) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (sy : symQ Q = true)
    (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (pr : Prices4 T V (gM4 Q)) (good : GoodC nv HC nH)
    (no : ∀ k < nH, ∀ σ, ¬Shows T σ (triples nv (codeB nv HC k)) ∧ ¬Shows T.flip σ (triples nv (codeB nv HC k))) :
    Never (JC nv Q VN HC nH) T ∧ Never (JC nv Q VN HC nH) (Wide.flip T) :=
  ⟨never_JC n28 n4 r deg sy hV pr good no, never_JC n28 n4 (Wide.flip_regular r r.pure) deg sy hV (Wide.prices_flip r sy pr) good fun k hk σ => by
    rw [Wide.flip_eq r]; exact ⟨(no k hk σ).2, (no k hk σ).1⟩⟩

end Tammes.Bigg.W
