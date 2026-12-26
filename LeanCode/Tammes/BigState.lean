import Tammes.BigBytes

/-! # States with up to 31 labels: reading, a new face, the first state, finished states, classes -/

noncomputable section
namespace Tammes.Big
open Tammes.Wide
open Hull27 Hull27.Atlas Finset

/-! ### Step -/
section

variable {nv : ℕ}
/-- The conditions on the triangulation -/
structure Ctx (T : Atlas nv) (s : Fin nv → ℕ) (C : Wide.Cls) : Prop where
  ht : T.Sphere
  pure : T.Pure
  clique : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x
  conn : Linked (relation T) (support (relation T))
  reg : ∀ v, 4 ≤ deg T v ∧ deg T v ≤ 7
  sum : ∑ v, s v ≤ C.B
  m : C.m = 8 * nv
  n28 : nv ≤ 31

def St (T : Atlas nv) (s : Fin nv → ℕ) (w b : ℕ) (hs : List ℕ) : Prop :=
  ∃ V φ Hs, Real T s V b (fun _ => False) Hs φ ∧ Enc w V ∧ hs = Hs.map hole

variable {T : Atlas nv} {s : Fin nv → ℕ} {C : Wide.Cls} {V : View} {φ : ℕ → Fin nv} {P : ℕ → Prop} {G : ℕ → ℕ → List ℕ → Prop}
  {w b x v h B : ℕ} {hs os : List ℕ} {Hs Os : List (List ℕ)} {r e : Ag} {k : ℕ → Ag}

/-! ## The rest of the agenda stays -/

theorem cls_tail (hr : r.has G) (hk : ∀ w, (k w).has G) : (cls v w r k).has G :=
  has_sel (has_sel (has_sel (has_sel hr (hk _)) hr) (has_sel (hk _) hr)) (hk _)
theorem opt_tail {d l m : ℕ} (hr : r.has G) : (opt w x d l m b hs r).has G := has_sel hr (Or.inr hr)
theorem split_tail (hr : r.has G) : (split x w b hs r).has G := by
  have h6 : ∀ d, (split6 w x d b hs r).has G := fun d => opt_tail (opt_tail hr)
  have h5 : ∀ d, (split5 w x d b hs r).has G := fun d => opt_tail (h6 d)
  exact has_sel (has_sel (Or.inr hr) (has_sel (has_sel (opt_tail (h5 _)) (h5 _)) (has_sel (h6 _) (opt_tail hr)))) (Or.inr hr)
variable {a c R l i : ℕ}
theorem kidF_tail (hr : r.has G) : (kidF a v c R l os w b r).has G :=
  has_sel (has_sel (cls_tail hr fun _ => Or.inr hr) hr) hr
theorem kidL_tail (hr : r.has G) : (kidL a v c R l os w b r).has G :=
  has_sel (has_sel (cls_tail hr fun _ => Or.inr hr) hr) hr
theorem kidM_tail (hr : r.has G) : (kidM a v c i R l os w b r).has G :=
  has_sel (has_sel (has_sel (Or.inr hr) hr) hr) hr
theorem kidN_tail {M : ℕ} (hr : r.has G) : (kidN M a v c R l os w b r).has G := has_sel (Or.inr hr) hr
theorem mids_tail (hr : r.has G) (n : ℕ) : ∀ i, (mids a v R l os w b r n i).has G := by
  induction n with
  | zero => intro i; exact hr
  | succ n ih => intro i; exact kidM_tail (ih _)
theorem thrA_tail {M : ℕ} (hr : r.has G) : (thrA M a v R l os w b r).has G := kidN_tail (kidF_tail (mids_tail (kidL_tail hr) _ _))
theorem thr3_tail {M : ℕ} (hr : r.has G) : (thr3 M a v R l os w b r).has G :=
  has_sel (has_sel hr (kidF_tail hr)) (has_sel (kidL_tail hr) (thrA_tail hr))
theorem fill_tail (hr : r.has G) (he : e.has G) : (fill a v c os w b r e).has G :=
  has_sel he (cls_tail hr fun _ => cls_tail hr fun _ => cls_tail hr fun _ => Or.inr hr)
theorem thr2_tail {M : ℕ} (hr : r.has G) (he : e.has G) : (thr2 M R l os w b r e).has G :=
  has_sel (thr3_tail hr) (has_sel (fill_tail hr he) he)

/-- the entry with the given index -/
theorem mids_hit {n j : ℕ} (hj : j < n) : ∀ i, (∀ r', (kidM a v (Nat.land (Nat.shiftRight R (i + 8 * j)) 255) (i + 8 * j) R l os w b r').has G) →
    (mids a v R l os w b r n i).has G := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    intro i hit
    cases j with
    | zero => exact hit _
    | succ j =>
      refine kidM_tail (ih (j := j) (by omega) (i + 8) fun r' => ?_)
      rw [show i + 8 + 8 * j = i + 8 * (j + 1) by ring]; exact hit r'

/-! ## Reading the state -/

theorem at_kn (v : ℕ) : Nat.add 8192 (8 * v) = 8 * (1024 + v) := by show 8192 + 8 * v = _; ring
theorem at_rm (v : ℕ) : Nat.add 8448 (8 * v) = 8 * (1056 + v) := by show 8448 + 8 * v = _; ring
theorem at_mk (v : ℕ) : Nat.add 8704 (8 * v) = 8 * (1088 + v) := by show 8704 + 8 * v = _; ring
theorem at_oc (v : ℕ) : Nat.add 8960 (8 * v) = 8 * (1120 + v) := by show 8960 + 8 * v = _; ring
/-! ## A new face -/

theorem Real.small {l : List ℕ} (R : Real T s V b P Hs φ) (E : Enc w V) (hl : l ∈ Hs) :
    (∀ x ∈ l, V.id x) ∧ (∀ x ∈ l, x < 32) ∧ l.length ≤ 31 := by
  have h1 : ∀ x ∈ l, V.id x := fun x hx => R.flat_id (List.mem_flatten.mpr ⟨l, hl, hx⟩)
  have n28 := E.n28
  refine ⟨h1, fun x hx => by have := (h1 x hx).2; omega, ?_⟩
  rw [← List.toFinset_card_of_nodup (R.nd l hl)]
  refine le_trans (card_le_card (t := Icc 1 V.n) fun x hx => mem_Icc.mpr (h1 x (List.mem_toFinset.mp hx))) ?_
  simpa using n28

theorem two_eq (p q x : ℕ) : Nat.shiftLeft (Nat.add (Nat.shiftLeft p 8192) (Nat.shiftLeft q 8448)) (8 * x) =
    p * 256 ^ (1024 + x) + q * 256 ^ (1056 + x) := two_eq_aux p q 1024 1056 x
theorem three_eq (p q o x : ℕ) : Nat.shiftLeft (Nat.add (Nat.add (Nat.shiftLeft p 8192) (Nat.shiftLeft q 8448)) (Nat.shiftLeft o 8960)) (8 * x) =
    p * 256 ^ (1024 + x) + q * 256 ^ (1056 + x) + o * 256 ^ (1120 + x) := three_eq_aux p q o 1024 1056 1120 x

/-- `Enc.face` with the bounds taken from the new state -/
theorem Enc.next {a b c e1 e2 o β : ℕ} (E : Enc w V) (X : Ctx T s C) (A : Apart V a b c)
    (R : Real T s (V.face a b c e1 e2 (Function.update V.occ c (V.occ c + o))) β P Hs φ)
    (ha : e2 ≤ V.rm a) (hb : e1 ≤ V.rm b) (hc : e1 + e2 ≤ V.rm c) (ho : V.occ c + o < 256) :
    Enc (Wide.face w (8 * a) (8 * b) (8 * c)
        + (8 * e2) * 256 ^ (1024 + a) + (8 * e1) * 256 ^ (1024 + b) + (8 * (e1 + e2)) * 256 ^ (1024 + c)
        + (8 * e2) * 256 ^ (1056 + a) + (8 * e1) * 256 ^ (1056 + b) + (8 * (e1 + e2)) * 256 ^ (1056 + c)
        + o * 256 ^ (1120 + c)) (V.face a b c e1 e2 (Function.update V.occ c (V.occ c + o))) := by
  rw [face_eq]
  exact E.face A.ia A.ib A.ic A.ab A.ac A.bc A.t1 A.t2 A.t3
    (fun x ix => (R.kn_le X.ht (x := x) ix).trans (X.reg _).2) (fun x _ => inc_le A ha hb hc x) ho

theorem full_eq (E : Enc w V) (iv : V.id v) : Nat.land (Nat.shiftRight w (Nat.add 8448 (8 * v))) 255 = 255 - 8 * V.rm v := by
  have := E.n28; have := iv.2
  rw [at_rm, by_eq, E.rm v iv.1 (by omega), if_pos iv.2]
theorem edge_eq {x y : ℕ} (E : Enc w V) (ix : V.id x) (iy : V.id y) :
    Nat.land (Nat.shiftRight w (Nat.add (Nat.mul 32 (8 * y)) (8 * x))) 255 = 8 * V.τ x y := by
  have := E.n28; have := ix.2; have := iy.2
  rw [at_th, by_eq, E.third x y (by omega) iy.1 (by omega)]

end

/-! ### Loop -/
section

variable {nv : ℕ}
variable {T : Atlas nv} {s : Fin nv → ℕ} {C : Wide.Cls} {V : View} {φ : ℕ → Fin nv} {P : ℕ → Prop} {G : ℕ → ℕ → List ℕ → Prop}
  {w b x v h B a c d : ℕ} {hs os : List ℕ} {Hs Os : List (List ℕ)} {r e : Ag} {k : ℕ → Ag} {m : List ℕ} {t : Fin nv}

theorem Real.occ_le (R : Real T s V b (fun _ => False) Hs φ) (E : Enc w V) (X : Ctx T s C) (hx : x ∈ Hs.flatten) : V.occ x ≤ 7 := by
  classical
  have ix := R.flat_id hx
  have low : (nb V x).card ≤ 7 := by
    refine (R.map.nb_le' X.ht).trans ?_
    by_contra k
    obtain ⟨y, iy, ey, -, off, -⟩ := R.big (φ x) (by omega)
    rw [R.map.inj _ _ iy ix ey] at off
    exact off hx
  refine le_trans ?_ low
  rw [R.occ x (Or.inr hx), if_neg not_false, add_zero, ← flat_fst, List.count_eq_length_filter, List.filter_map, List.length_map]
  set F := (Hs.flatMap ring).filter ((fun y => y == x) ∘ Prod.fst)
  have hF : ∀ p ∈ F, p ∈ Hs.flatMap ring ∧ p.1 = x := fun p hp => by simpa [F] using hp
  have nd : (F.map Prod.snd).Nodup := (List.nodup_map_iff_inj_on (R.map.nodup.filter _)).mpr fun p hp q hq e =>
    Prod.ext ((hF p hp).2.trans (hF q hq).2.symm) e
  rw [← List.length_map (f := Prod.snd), ← List.toFinset_card_of_nodup nd]
  refine card_le_card fun y hy => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  obtain ⟨h1, rfl⟩ := hF p hp
  exact mem_nb.mpr ⟨(R.map.bd_id h1).2, Or.inr ((R.map.bd _ _).mp h1).2⟩

end

/-! ### Flip -/
section

open Finset
open scoped Classical
variable {nv : ℕ}
variable {T : Atlas nv} {s : Fin nv → ℕ} {C : Wide.Cls} {u v x y : Fin nv} {n : ℕ}

theorem flip_sphere (h : T.Sphere) (p : T.Pure) : (flip T).Sphere where
  toRegular := flip_regular h.toRegular p
  fill := by
    intro L fit fl
    obtain ⟨q, hq⟩ := h.fill L fit fl
    refine ⟨fun a b => -q b a, fun a b e => ?_⟩
    obtain ⟨z, t⟩ := p _ _ (h.rev e)
    have h1 := (hq _ _ t.a.edge).1
    have h2 := (hq _ _ t.b.edge).1
    rw [t.a.next] at h1; rw [t.b.next] at h2
    refine ⟨?_, ?_⟩
    · show -q b a = -q (T.turn b a) b
      rw [t.a.next, h1, h2]
    · have := (hq _ _ e).2
      show -q b a - -q a b = _
      linarith

theorem Ctx.flip (X : Ctx T s C) : Ctx (flip T) s C where
  ht := flip_sphere X.ht X.pure
  pure := flip_pure X.ht.toRegular X.pure
  clique := by
    have r := X.ht.toRegular
    intro x u y h1 h2 h3
    rcases X.clique u x y (r.rev h1) (r.rev h3) (r.rev h2) with t | t
    · exact Or.inl (tri_flip r t)
    · exact Or.inr (tri_flip r t.rot.rot)
  conn := X.conn
  reg := X.reg
  sum := X.sum
  m := X.m
  n28 := X.n28

/-! ## Words -/

theorem Both.flip {f} (X : Ctx T s C) (B : Both T s f) : Both (flip T) s f where
  fw := fun v u e => by
    rw [word_flip X.pure X.ht.toRegular e]
    exact B.bw v _ (X.ht.toRegular.post (X.ht.rev e))
  bw := fun v u e => by
    rw [word_flip X.pure X.ht.toRegular e, List.reverse_reverse]
    exact B.fw v _ (X.ht.toRegular.post (X.ht.rev e))

end

/-! ### Star -/
section

variable {nv : ℕ}
/-- the byte at `32 r + c` of the number of a state -/
def spec (V : View) (r c : ℕ) : ℕ :=
  if r = 0 then (if c = 0 then 1 else code (V.lab c))
  else if r ≤ 31 then 8 * V.τ c r
  else if r = 32 then (if c = 0 then 8 * V.n else if c ≤ V.n then 192 + 8 * V.kn c else 0)
  else if r = 33 then (if 1 ≤ c ∧ c ≤ V.n then 255 - 8 * V.rm c else 0)
  else if r = 34 then (if 1 ≤ c then V.mark c else 1)
  else if r = 35 then (if 1 ≤ c ∧ c ≤ V.n then V.occ c else 0)
  else (if c ≤ 3 then 255 - V.q (4 + c) else 0)
def encB (w : ℕ) (V : View) : Bool :=
  (List.range 37).all fun r => (List.range 32).all fun c => Nat.beq (Nat.land (Nat.shiftRight w (8 * (32 * r + c))) 255) (spec V r c)

theorem encB_ok {w : ℕ} {V : View} (h : encB w V = true) (n28 : V.n ≤ 31) (n1 : 1 ≤ V.n) (bl : V.Blank)
    (lab7 : ∀ x, 1 ≤ x → x ≤ 31 → V.lab x = 0 ∨ 4 ≤ V.lab x ∧ V.lab x ≤ 7) (q28 : ∀ h, V.q h ≤ 31)
    (rm7 : ∀ x, 1 ≤ x → x ≤ V.n → V.rm x ≤ 7) : Enc w V := by
  have k : ∀ r < 37, ∀ c < 32, byt w (32 * r + c) = spec V r c := fun r hr c hc => (by_eq _ _).symm.trans
    (Nat.eq_of_beq_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h r (List.mem_range.mpr hr)) c (List.mem_range.mpr hc)))
  constructor
  · have := k 32 (by norm_num) 0 (by norm_num); simpa [spec] using this
  · exact n28
  · exact n1
  · exact bl
  · exact lab7
  · intro x h1 h2; have := k 0 (by norm_num) x (by omega)
    rw [spec, if_pos rfl, if_neg (by omega), mul_zero, zero_add] at this; exact this
  · intro g h4 h7
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h4
    have := k 36 (by norm_num) c (by omega)
    rw [spec, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)] at this
    rw [show cnt (4 + c) = 32 * 36 + c by unfold cnt; omega, this]
  · exact q28
  · intro x y hx y1 y28; have := k y (by omega) x (by omega)
    rw [spec, if_neg (by omega), if_pos y28] at this; exact this
  · intro x h1 h2; have := k 32 (by norm_num) x (by omega)
    rw [spec, if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega)] at this
    rw [show 1024 + x = 32 * 32 + x by ring, this]
  · intro x h1 h2; have := k 33 (by norm_num) x (by omega)
    rw [spec, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl] at this
    rw [show 1056 + x = 32 * 33 + x by ring, this]; split_ifs <;> first | rfl | omega
  · exact rm7
  · intro x h1 h2; have := k 34 (by norm_num) x (by omega)
    rw [spec, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos h1] at this
    exact this
  · have z := k 0 (by norm_num) 0 (by norm_num)
    rw [spec, if_pos rfl, if_pos rfl] at z
    refine ⟨?_, by rw [show 0 = 32 * 0 + 0 by norm_num, z]; exact one_ne_zero⟩
    have := k 34 (by norm_num) 0 (by norm_num)
    rw [spec, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega)] at this
    rw [show 1088 = 32 * 34 + 0 by ring, this]; exact one_ne_zero
  · intro x h1 h2; have := k 35 (by norm_num) x (by omega)
    rw [spec, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl] at this
    rw [show 1120 + x = 32 * 35 + x by ring, this]; split_ifs <;> first | rfl | omega

variable {T : Atlas nv} {s : Fin nv → ℕ} {C : Wide.Cls} {u v : Fin nv} {N : ℕ → ℕ} {ds : List ℕ} {w : ℕ}

theorem four_le (X : Ctx T s C) (v : Fin nv) : 4 ≤ (T.nbr v).card := (X.reg v).1.trans (min_le_left _ _)

theorem star_real (X : Ctx T s C) (lone : Lone T v) (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = N k) (e : T.edge v u) (hd : T.word v u = ds) :
    Real T s (stV ds N) 0 (fun _ => False) [List.range' 2 ds.length] (fun x => if x = 1 then v else T.ringAt v u (x - 2)) := by
  have r := X.ht.toRegular
  have len : ds.length = (T.nbr v).card := by rw [← hd]; simp [Atlas.word]
  have h4 := four_le X v
  have h7 := lone.eight
  rw [← len] at h4 h7
  obtain ⟨h, hh⟩ : ∃ h, h = ds.length := ⟨_, rfl⟩
  have hw : ∀ i < h, ds.getD i 0 = deg T (T.ringAt v u i) := fun i hi => by
    have : i < (T.word v u).length := by rw [hd]; omega
    subst hd
    rw [List.getD_eq_getElem _ _ this]
    simp only [Atlas.word, List.getElem_map, List.getElem_range]
    exact (deg_low (lone.ring r e i)).symm
  have per : T.ringAt v u h = u := by
    have := ringAt_add_card r e 0; rw [zero_add] at this
    rw [hh, len]; exact this
  -- the faces
  have tri : ∀ i, T.Tri (T.ringAt v u i) v (T.ringAt v u (i + 1)) := fun i => by
    obtain ⟨z, t⟩ := X.pure _ _ (r.rev (ringAt_edge r e i))
    rw [ringAt_succ, t.a.next]; exact t
  set φ : ℕ → Fin nv := fun x => if x = 1 then v else T.ringAt v u (x - 2) with hφ
  have f1 : φ 1 = v := if_pos rfl
  have f2 : ∀ x, 2 ≤ x → φ x = T.ringAt v u (x - 2) := fun x hx => if_neg (by omega)
  have nxr : ∀ x, 2 ≤ x → x ≤ h + 1 → φ (nx h x) = T.ringAt v u (x - 2 + 1) := fun x h1 h2 => by
    unfold nx; split_ifs with k
    · rw [f2 _ le_rfl, show x - 2 + 1 = h by omega, per]; rfl
    · rw [f2 _ (by omega)]; congr 1; omega
  have T3 : ∀ x, 2 ≤ x → x ≤ h + 1 → T.Tri (φ x) (φ 1) (φ (nx h x)) := fun x h1 h2 => by
    rw [nxr x h1 h2, f1, f2 x h1]; exact tri _
  -- the third vertices
  have τ1 : ∀ x y, (stV ds N).τ x y ≠ 0 → (y = 1 ∧ 2 ≤ x ∧ x ≤ h + 1 ∧ (stV ds N).τ x y = nx h x) ∨
      (∃ z, x = 1 ∧ 2 ≤ z ∧ z ≤ h + 1 ∧ y = nx h z ∧ (stV ds N).τ x y = z) ∨ (2 ≤ y ∧ y ≤ h + 1 ∧ x = nx h y ∧ (stV ds N).τ x y = 1) := by
    intro x y k
    simp only [stV, ← hh] at k ⊢
    by_cases a : y = 1
    · rw [if_pos a] at k ⊢
      by_cases b : 2 ≤ x ∧ x ≤ h + 1
      · rw [if_pos b]; exact Or.inl ⟨a, b.1, b.2, rfl⟩
      · rw [if_neg b] at k; exact absurd rfl k
    rw [if_neg a] at k ⊢
    by_cases c : x = 1
    · rw [if_pos c] at k ⊢
      by_cases b : 2 ≤ y ∧ y ≤ h + 1
      · rw [if_pos b]
        exact Or.inr (Or.inl ⟨pv h y, c, by unfold pv; split_ifs <;> omega, by unfold pv; split_ifs <;> omega, by unfold pv nx; split_ifs <;> omega, rfl⟩)
      · rw [if_neg b] at k; exact absurd rfl k
    rw [if_neg c] at k ⊢
    by_cases f : 2 ≤ y ∧ y ≤ h + 1 ∧ x = nx h y
    · rw [if_pos f]; exact Or.inr (Or.inr ⟨f.1, f.2.1, f.2.2, rfl⟩)
    · rw [if_neg f] at k; exact absurd rfl k
  have n2 : ∀ x, 2 ≤ x → x ≤ h + 1 → 2 ≤ nx h x ∧ nx h x ≤ h + 1 ∧ nx h x ≠ x := fun x h1 h2 => by
    unfold nx; split_ifs <;> omega
  have t1 : ∀ x, 2 ≤ x → x ≤ h + 1 → (stV ds N).τ x 1 = nx h x := fun x h1 h2 => by
    simp only [stV, ← hh]; rw [if_pos trivial, if_pos ⟨h1, h2⟩]
  have t2 : ∀ x, 2 ≤ x → x ≤ h + 1 → (stV ds N).τ 1 (nx h x) = x := fun x h1 h2 => by
    obtain ⟨a, b, -⟩ := n2 x h1 h2
    simp only [stV, ← hh]; rw [if_neg (by omega), if_pos trivial, if_pos ⟨a, b⟩]; unfold pv nx; split_ifs <;> omega
  have t3 : ∀ x, 2 ≤ x → x ≤ h + 1 → (stV ds N).τ (nx h x) x = 1 := fun x h1 h2 => by
    obtain ⟨a, b, -⟩ := n2 x h1 h2
    simp only [stV, ← hh]; rw [if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2, trivial⟩]
  have ids : ∀ x, (stV ds N).id x ↔ 1 ≤ x ∧ x ≤ h + 1 := fun x => by rw [hh]; rfl
  have inj : ∀ x y, (stV ds N).id x → (stV ds N).id y → φ x = φ y → x = y := by
    intro x y hx hy he
    rw [ids] at hx hy
    have off : ∀ i, T.ringAt v u i ≠ v := fun i k => r.ne (ringAt_edge r e i) k.symm
    by_cases x1 : x = 1 <;> by_cases y1 : y = 1
    · rw [x1, y1]
    · rw [x1, f1, f2 y (by omega)] at he; exact absurd he.symm (off _)
    · rw [y1, f1, f2 x (by omega)] at he; exact absurd he (off _)
    · rw [f2 x (by omega), f2 y (by omega)] at he
      have := ringAt_injOn r e (x₁ := x - 2) (x₂ := y - 2) (by simp; omega) (by simp; omega) he
      omega
  have rng : ∀ x, x ∈ List.range' 2 h ↔ 2 ≤ x ∧ x ≤ h + 1 := fun x => by rw [List.mem_range'_1]; omega
  have labs : ∀ x, (stV ds N).id x → (stV ds N).lab x = deg T (φ x) := by
    intro x hx
    rw [ids] at hx
    show (if x = 1 then min ds.length 7 else ds.getD (x - 2) 0) = _
    split_ifs with k
    · rw [k, f1, len]; rfl
    · rw [f2 x (by omega), hw _ (by omega)]
  have map : Map T (stV ds N) ([List.range' 2 ds.length].flatMap ring) φ := by
    rw [← hh, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨inj, fun x y k => ?_, fun x y k => ?_, fun x y k => ?_, ?_, ?_, fun x y => ?_⟩
    · simp only [ids]
      rcases τ1 x y k with ⟨rfl, h1, h2, h3⟩ | ⟨z, rfl, h1, h2, rfl, h3⟩ | ⟨h1, h2, rfl, h3⟩
      · have := n2 x h1 h2; rw [h3]; omega
      · have := n2 z h1 h2; rw [h3]; omega
      · have := n2 y h1 h2; rw [h3]; omega
    · rcases τ1 x y k with ⟨rfl, h1, h2, h3⟩ | ⟨z, rfl, h1, h2, rfl, h3⟩ | ⟨h1, h2, rfl, h3⟩
      · rw [h3]; exact ⟨(T3 x h1 h2).a.edge, (T3 x h1 h2).a.next⟩
      · rw [h3]; exact ⟨(T3 z h1 h2).b.edge, (T3 z h1 h2).b.next⟩
      · rw [h3]; exact ⟨(T3 y h1 h2).c.edge, (T3 y h1 h2).c.next⟩
    · rcases τ1 x y k with ⟨rfl, h1, h2, h3⟩ | ⟨z, rfl, h1, h2, rfl, h3⟩ | ⟨h1, h2, rfl, h3⟩
      · rw [h3, t2 x h1 h2]
      · rw [h3, t3 z h1 h2]
      · rw [h3, t1 y h1 h2]
    · intro q q1 q2
      have nz1 : ∀ x, 2 ≤ x → x ≤ h + 1 → (stV ds N).τ x 1 ≠ 0 := fun x h1 h2 => by rw [t1 x h1 h2]; have := n2 x h1 h2; omega
      have nz2 : ∀ x, 2 ≤ x → x ≤ h + 1 → (stV ds N).τ 1 (nx h x) ≠ 0 := fun x h1 h2 => by rw [t2 x h1 h2]; omega
      have a1 : ∀ x, 2 ≤ x → x ≤ h + 1 → q x 1 = q 1 (nx h x) := fun x h1 h2 => by
        have := q1 x 1 (nz1 x h1 h2); rwa [t1 x h1 h2] at this
      have a2 : ∀ x, 2 ≤ x → x ≤ h + 1 → q 1 (nx h x) = q (nx h x) x := fun x h1 h2 => by
        have := q1 1 (nx h x) (nz2 x h1 h2); rwa [t2 x h1 h2] at this
      have a3 : ∀ x, 2 ≤ x → x ≤ h + 1 → q 1 (nx h x) = q (nx h x) 1 := fun x h1 h2 => by
        obtain ⟨a, b, -⟩ := n2 x h1 h2
        exact q2 _ _ (nz2 x h1 h2) (nz1 _ a b)
      have all : ∀ i, i < h → q (i + 2) 1 = q 2 1 := by
        intro i; induction i with
        | zero => intro _; rfl
        | succ i ih =>
          intro hi
          have e1 := (a1 (i + 2) (by omega) (by omega)).trans (a3 (i + 2) (by omega) (by omega))
          have : nx h (i + 2) = i + 1 + 2 := by unfold nx; rw [if_neg (by omega)]
          rw [this] at e1
          rw [← e1]; exact ih (by omega)
      have all' : ∀ x, 2 ≤ x → x ≤ h + 1 → q x 1 = q 2 1 := fun x h1 h2 => by
        have := all (x - 2) (by omega); rwa [show x - 2 + 2 = x by omega] at this
      have one : ∀ x y, (stV ds N).τ x y ≠ 0 → q x y = q 2 1 := fun x y k => by
        rcases τ1 x y k with ⟨rfl, h1, h2, -⟩ | ⟨z, rfl, h1, h2, rfl, -⟩ | ⟨h1, h2, rfl, -⟩
        · exact all' x h1 h2
        · rw [← a1 z h1 h2]; exact all' z h1 h2
        · rw [← a2 y h1 h2, ← a1 y h1 h2]; exact all' y h1 h2
      exact fun x y x' y' k k' => (one x y k).trans (one x' y' k').symm
    · exact List.Nodup.of_map Prod.fst (by rw [ring_fst]; exact List.nodup_range')
    · rw [ring_hole (by omega) (by omega)]
      constructor
      · rintro ⟨h1, h2, rfl⟩
        obtain ⟨a, b, c⟩ := n2 x h1 h2
        refine ⟨?_, by rw [t3 x h1 h2]; exact one_ne_zero⟩
        by_contra k
        rcases τ1 _ _ k with ⟨h, -⟩ | ⟨z, h, -⟩ | ⟨-, -, h, -⟩
        · omega
        · omega
        · unfold nx at h; split_ifs at h <;> omega
      · rintro ⟨k0, k⟩
        rcases τ1 _ _ k with ⟨rfl, h1, h2, -⟩ | ⟨z, rfl, h1, h2, rfl, -⟩ | ⟨h1, h2, h3, -⟩
        · exfalso
          have : y = nx h (pv h y) := by unfold nx pv; split_ifs <;> omega
          rw [this, t2 (pv h y) (by unfold pv; split_ifs <;> omega) (by unfold pv; split_ifs <;> omega)] at k0
          unfold pv at k0; split_ifs at k0 <;> omega
        · exfalso
          obtain ⟨a, b, -⟩ := n2 z h1 h2
          rw [t1 _ a b] at k0
          have := n2 _ a b; omega
        · exact ⟨h1, h2, h3⟩
  refine ⟨⟨map, ?_, fun x i _ => labs x i, ?_, ?_, ?_, ?_, ?_, Nat.zero_le _, ?_⟩, ?_⟩
  · intro H hH; rw [List.mem_singleton.mp hH]; exact List.nodup_range'
  · intro x i
    rw [← labs x i]
    rw [ids] at i
    show (if x = 1 then min ds.length 7 else ds.getD (x - 2) 0) ≤ (if x = 1 then min ds.length 7 else if _ then 3 else 0) + if x = 1 then 0 else _
    split_ifs <;> omega
  · intro x i hx _
    have hx : 2 ≤ x ∧ x ≤ h + 1 := by simpa [← hh, rng] using hx
    have g4 := (X.reg (φ x)).1
    rw [← labs x i] at g4
    have g4 : 4 ≤ if x = 1 then min ds.length 7 else ds.getD (x - 2) 0 := g4
    show (if x = 1 then min ds.length 7 else if _ then 3 else 0) + (if x = 1 then 0 else _) = if x = 1 then min ds.length 7 else _
    have x1 : ¬x = 1 := by omega
    have x2 : 2 ≤ x ∧ x ≤ ds.length + 1 := by omega
    rw [if_neg x1] at g4
    simp only [if_neg x1, if_pos x2]; omega
  · intro x i
    rw [ids] at i
    show (if x = 1 then min ds.length 7 else if _ then 3 else 0) = _
    have hτ : ∀ y, (stV ds N).id y → (((stV ds N).τ x y ≠ 0 ∨ (stV ds N).τ y x ≠ 0) ↔ if x = 1 then 2 ≤ y else y = 1 ∨ y = nx h x ∨ y = pv h x) := by
      intro y iy
      rw [ids] at iy
      constructor
      · rintro (k | k)
        · rcases τ1 _ _ k with ⟨rfl, h1, h2, -⟩ | ⟨z, rfl, h1, h2, rfl, -⟩ | ⟨h1, h2, rfl, -⟩
          · rw [if_neg (by omega)]; exact Or.inl rfl
          · rw [if_pos rfl]; exact (n2 z h1 h2).1
          · rw [if_neg (by have := n2 y h1 h2; omega)]; right; right; unfold pv nx; split_ifs <;> omega
        · rcases τ1 _ _ k with ⟨rfl, h1, h2, -⟩ | ⟨z, rfl, h1, h2, rfl, -⟩ | ⟨h1, h2, rfl, -⟩
          · rw [if_pos rfl]; exact h1
          · rw [if_neg (by have := n2 z h1 h2; omega)]; exact Or.inl rfl
          · rw [if_neg (by omega)]; exact Or.inr (Or.inl rfl)
      · intro k
        split_ifs at k with x1
        · right; rw [x1, t1 y k iy.2]; have := n2 y k iy.2; omega
        · rcases k with rfl | rfl | rfl
          · left; rw [t1 x (by omega) i.2]; have := n2 x (by omega) i.2; omega
          · right; rw [t3 x (by omega) i.2]; exact one_ne_zero
          · left
            have : x = nx h (pv h x) := by unfold nx pv; split_ifs <;> omega
            have t := t3 (pv h x) (by unfold pv; split_ifs <;> omega) (by unfold pv; split_ifs <;> omega)
            rw [← this] at t; rw [t]; exact one_ne_zero
    by_cases x1 : x = 1
    · rw [if_pos x1]
      have : nb (stV ds N) x = Icc 2 (h + 1) := by
        ext y; rw [mem_nb, mem_Icc]
        constructor
        · rintro ⟨iy, k⟩; rw [hτ y iy, if_pos x1] at k; rw [ids] at iy; exact ⟨k, iy.2⟩
        · rintro ⟨h1, h2⟩
          have iy : (stV ds N).id y := (ids y).mpr ⟨by omega, h2⟩
          exact ⟨iy, by rw [hτ y iy, if_pos x1]; exact h1⟩
      rw [this, Nat.card_Icc]; omega
    · rw [if_neg x1, if_pos (by omega)]
      have : nb (stV ds N) x = {1, nx h x, pv h x} := by
        ext y; rw [mem_nb, mem_insert, mem_insert, mem_singleton]
        constructor
        · rintro ⟨iy, k⟩; rwa [hτ y iy, if_neg x1] at k
        · intro k
          have iy : (stV ds N).id y := by
            rw [ids]; rcases k with rfl | rfl | rfl
            · omega
            · have := n2 x (by omega) i.2; omega
            · unfold pv; split_ifs <;> omega
          exact ⟨iy, by rw [hτ y iy, if_neg x1]; exact k⟩
      suffices c3 : (nb (stV ds N) x).card = 3 by rw [c3]; rfl
      rw [this, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · rw [mem_singleton]; unfold nx pv; split_ifs <;> omega
      · rw [mem_insert, mem_singleton]; unfold nx pv; split_ifs <;> omega
  · intro k k4 k7
    have cnt := lab_card ds N k
    have le : ((Icc 1 (stV ds N).n).filter ((stV ds N).lab · = k)).card ≤ num T k := by
      rw [← card_image_of_injOn (f := φ) fun x hx y hy h => inj x y (mem_Icc.mp (mem_filter.mp hx).1) (mem_Icc.mp (mem_filter.mp hy).1) h]
      refine card_le_card fun z hz => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      obtain ⟨h1, h2⟩ := mem_filter.mp hx
      rw [mem_filter]; exact ⟨mem_univ _, by rw [← labs x (mem_Icc.mp h1)]; exact h2⟩
    have e1 : (stV ds N).q k = N k - ((if min ds.length 7 = k then 1 else 0) + ds.count k) := rfl
    rw [cnt] at le
    rw [hN k k4 k7] at le ⊢
    have : (stV ds N).q k + ((Icc 1 (stV ds N).n).filter ((stV ds N).lab · = k)).card = N k := by rw [e1, cnt]; omega
    convert this using 3
  · rintro x (h | hx)
    · exact h.elim
    have hx : 2 ≤ x ∧ x ≤ h + 1 := by simpa [← hh, rng] using hx
    have : ([List.range' 2 ds.length].flatten.count x) = 1 := by
      rw [List.flatten_singleton]
      exact List.count_eq_one_of_mem List.nodup_range' (by rw [← hh]; exact (rng x).mpr hx)
    rw [this, if_neg not_false]
    show (if 2 ≤ x ∧ x ≤ ds.length + 1 then 1 else 0) = 1
    rw [if_pos (by omega)]
  · intro z hz
    obtain ⟨zv, c8⟩ := lone z hz
    rw [zv] at c8
    refine ⟨1, (ids 1).mpr ⟨le_rfl, by omega⟩, f1.trans zv.symm, not_false, fun k => ?_, ?_, ?_⟩
    · have : 2 ≤ 1 ∧ 1 ≤ h + 1 := by simpa [← hh, rng] using k
      omega
    · show (if 1 = 1 ∧ 8 ≤ ds.length then 1 else 0) ≠ 0
      rw [if_pos ⟨rfl, by omega⟩]; exact one_ne_zero
    · show (if 1 = 1 then min ds.length 7 else ds.getD (1 - 2) 0) ≠ 0
      rw [if_pos rfl]; omega
  · intro x i
    rw [ids] at i
    by_cases x1 : x = 1
    · refine ⟨nx h 2, ?_⟩; rw [x1, t2 2 le_rfl (by omega)]; norm_num
    · refine ⟨1, ?_⟩; rw [t1 x (by omega) i.2]; have := n2 x (by omega) i.2; omega

/-- The star of a vertex has at most as many vertices of degree `k` as the triangulation. -/
theorem star_count (X : Ctx T s C) (cap : Cap T) (e : T.edge v u) (k : ℕ) (k4 : 4 ≤ k) (k7 : k ≤ 7) :
    (if (T.word v u).length = k then 1 else 0) + (T.word v u).count k ≤ num T k := by
  have := (star_real X (cap.lone v) (N := num T) (fun _ _ _ => rfl) e rfl).q k k4 k7
  have c := lab_card (T.word v u) (num T) k
  rw [min_eq_left (by simpa [Atlas.word] using cap v)] at c
  rw [← c, ← this]
  refine le_trans (le_of_eq ?_) (Nat.le_add_left _ _)
  congr!

end

/-! ### Shape -/
section

open Finset
variable {nv : ℕ}
variable {T : Atlas nv} {s : Fin nv → ℕ} {C : Wide.Cls} {w b : ℕ} {φ : ℕ → Fin nv} {x y z : ℕ}

structure Shape (T : Atlas nv) (w : ℕ) (φ : ℕ → Fin nv) : Prop where
  inj : ∀ x y, lb nv x → lb nv y → φ x = φ y → x = y
  onto : ∀ v, ∃ x, lb nv x ∧ φ x = v
  edge : ∀ x y, lb nv x → lb nv y → (T.edge (φ x) (φ y) ↔ byt w (32 * y + x) ≠ 0)
  tri : ∀ x y, lb nv x → lb nv y → byt w (32 * y + x) ≠ 0 → ∃ z, lb nv z ∧ byt w (32 * y + x) = 8 * z ∧ T.Tri (φ x) (φ y) (φ z)
  out : ∀ x y, x ≤ 31 → ¬lb nv x → lb nv y → byt w (32 * y + x) = 0
  deg : ∀ x, lb nv x → byt w (1024 + x) = 192 + 8 * deg T (φ x)
  lab : ∀ x, lb nv x → byt w x = 0 ∨ byt w x = 192 + 8 * Wide.deg T (φ x)

/-- A finished state is the whole triangulation. -/
theorem St.shape (X : Ctx T s C) (S : St T s w b []) : ∃ φ, Shape T w φ := by
  obtain ⟨V, φ, Hs, R, En, h⟩ := S
  obtain rfl : Hs = [] := by simpa using h.symm
  obtain ⟨n27, on, ed, tn⟩ := R.done X.ht X.conn En.n1
  have id : ∀ x, lb nv x → V.id x := fun x h => ⟨h.1, by have := h.2; omega⟩
  have n28 := X.n28
  have third : ∀ x y, lb nv x → lb nv y → byt w (32 * y + x) = 8 * V.τ x y := fun x y hx hy => En.third x y (by have := hx.2; omega) hy.1 (hy.2.trans n28)
  refine ⟨φ, fun x y hx hy => R.map.inj x y (id x hx) (id y hy), fun v => ?_, fun x y hx hy => ?_, fun x y hx hy h => ?_, fun x y hx nx hy => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨x, i, h⟩ := on v
    exact ⟨x, ⟨i.1, by have := i.2; omega⟩, h⟩
  · rw [ed x y (id x hx) (id y hy), third x y hx hy]; omega
  · rw [third x y hx hy] at h ⊢
    have nz : V.τ x y ≠ 0 := by omega
    have i := (R.map.dom x y nz).2.2
    obtain ⟨z, t⟩ := X.pure _ _ (R.map.edge x y nz).1
    rw [← t.a.next, tn x y nz] at t
    exact ⟨V.τ x y, ⟨i.1, by have := i.2; omega⟩, rfl, t⟩
  · rw [En.third x y hx hy.1 (hy.2.trans n28)]
    have : V.τ x y = 0 := by
      by_contra k
      have i := (R.map.dom x y k).1
      exact nx ⟨i.1, by have := i.2; omega⟩
    rw [this]
  · rw [En.kn x hx.1 (hx.2.trans (n28.trans (by norm_num))), if_pos (show x ≤ V.n from (id x hx).2), R.kn x (id x hx), R.map.closed X.ht (R.cover x (id x hx)) (by simp)]
  · rw [En.lab x hx.1 (hx.2.trans (n28.trans (by norm_num))), code]
    split_ifs with l
    · exact Or.inl rfl
    · rw [R.lab x (id x hx) l]; exact Or.inr rfl

theorem Shape.turn (F : Shape T w φ) (hx : lb nv x) (hy : lb nv y) (h : byt w (32 * y + x) = 8 * z) (z0 : z ≠ 0) :
    lb nv z ∧ T.turn (φ x) (φ y) = φ z := by
  obtain ⟨z', hz, e, t⟩ := F.tri x y hx hy (by omega)
  obtain rfl : z = z' := by omega
  exact ⟨hz, t.a.next⟩

/-- The word of `x` from its neighbour `y` on, read from the number of a finished state -/
def swd (w x : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, y => (byt w (1024 + y) - 192) / 8 :: swd w x n (byt w (32 * x + y) / 8)

theorem Shape.letters (F : Shape T w φ) (r : T.Regular) (hx : lb nv x) : ∀ n y, lb nv y → T.edge (φ x) (φ y) →
    letters T (φ x) n (φ y) = swd w x n y
  | 0, _, _, _ => rfl
  | n + 1, y, hy, e => by
    obtain ⟨z, hz, e1, t⟩ := F.tri y x hy hx ((F.edge y x hy hx).mp (r.rev e))
    have e2 : 8 * z / 8 = z := Nat.mul_div_cancel_left _ (by norm_num)
    rw [Wide.letters, swd, e1, F.deg y hy, t.a.next, e2, ← Shape.letters F r hx n z hz t.b.edge, Nat.add_sub_cancel_left,
      Nat.mul_div_cancel_left _ (by norm_num)]

/-- The words of the stars of `T` -/
theorem Shape.word (F : Shape T w φ) (cap : Cap T) (r : T.Regular) (hx : lb nv x) (hy : lb nv y) (e : byt w (32 * y + x) ≠ 0) :
    T.word (φ x) (φ y) = swd w x (Wide.deg T (φ x)) y := by
  rw [← letters_word cap]; exact F.letters r hx _ y hy ((F.edge x y hx hy).mpr e)

/-- Sums over the vertices of `T` -/
theorem Shape.sum {M : Type*} [AddCommMonoid M] (F : Shape T w φ) (f : Fin nv → M) : ∑ v, f v = ∑ x ∈ Icc 1 nv, f (φ x) := by
  symm
  refine sum_nbij φ (fun _ _ => mem_univ _) (fun x hx y hy e => F.inj x y (mem_Icc.mp hx) (mem_Icc.mp hy) e) (fun v _ => ?_) fun _ _ => rfl
  obtain ⟨x, hx, e⟩ := F.onto v
  exact ⟨x, mem_Icc.mpr hx, e⟩

/-- The test `J` never applies to `T`: this is what a class needs from the test. -/
def Never (J : List ℕ → ℕ → Bool) (T : Atlas nv) : Prop := ∀ d w φ, J d w = true → ¬Shape T w φ

end

/-! ### Class -/
section

open Finset
variable {nv : ℕ}
variable {T : Atlas nv} {s : Fin nv → ℕ} {C C0 : Wide.Cls} {u v : Fin nv} {w b HH nH : ℕ} {hs : List ℕ} {E : List End} {N : List ℕ}

/-! ## Finished states -/

/-- the labelling of a hull by the labels of a finished state -/
theorem hull_map {ψ : ℕ → Fin nv} (S : Shape T w ψ) {P Q : ℕ} (h1 : perms (8 * nv) P Q nv 8 = true) : ∃ φ : ℕ → Fin nv,
    (∀ x y, 1 ≤ x → x ≤ nv → 1 ≤ y → y ≤ nv → φ x = φ y → x = y) ∧
    ∀ x y z, 1 ≤ x → x ≤ nv → 1 ≤ y → y ≤ nv → 1 ≤ z → z ≤ nv →
      Nat.land (Nat.shiftRight w (32 * (Nat.land (Nat.shiftRight P (8 * y)) 255) + Nat.land (Nat.shiftRight P (8 * x)) 255)) 255 =
        Nat.land (Nat.shiftRight P (8 * z)) 255 → T.Tri (φ x) (φ y) (φ z) := by
  have pm := perms_ok (n := nv) (x := 1) h1
  refine ⟨fun x => ψ (byt P x / 8), fun x y x1 x2 y1 y2 e => ?_, fun a c d a1 a2 c1 c2 d1 d2 f => ?_⟩
  · obtain ⟨p, p1, p2, e1, e2⟩ := pm x x1 (by omega)
    obtain ⟨q, q1, q2, e3, e4⟩ := pm y y1 (by omega)
    have e : ψ (byt P x / 8) = ψ (byt P y / 8) := e
    rw [e1, e3, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)] at e
    have := S.inj p q ⟨p1, p2⟩ ⟨q1, q2⟩ e
    subst this; omega
  · obtain ⟨p, p1, p2, e1, -⟩ := pm a a1 (by omega)
    obtain ⟨q, q1, q2, e2, -⟩ := pm c c1 (by omega)
    obtain ⟨r, r1, r2, e3, -⟩ := pm d d1 (by omega)
    rw [by_eq, by_eq, by_eq, e1, e2, e3, show 32 * (8 * q) + 8 * p = 8 * (32 * q + p) by ring, by_eq] at f
    obtain ⟨z, -, e, t⟩ := S.tri p q ⟨p1, p2⟩ ⟨q1, q2⟩ (by omega)
    obtain rfl : z = r := by omega
    simp only [Nat.mul_div_cancel_left _ (show 0 < 8 by norm_num), e1, e2, e3]
    exact t

/-- A finished state that passes the comparison is the hull. -/
theorem hull_ok {ψ : ℕ → Fin nv} (S : Shape T w ψ) {P Q F : ℕ} (hF : Labs nv F) (h1 : perms (8 * nv) P Q nv 8 = true)
    (h2 : faces w P (fc nv) F = true) : Fit T F := by
  obtain ⟨φ, inj, tr⟩ := hull_map S h1
  refine ⟨φ, inj, fun i hi => ?_⟩
  have f := faces_ok h2 i hi
  obtain ⟨a, a1, a2, ea⟩ := hF (3 * i) (by omega)
  obtain ⟨c, c1, c2, ec⟩ := hF (3 * i + 1) (by omega)
  obtain ⟨d, d1, d2, ed⟩ := hF (3 * i + 2) (by omega)
  rw [ea, ec, ed] at f
  simp only [fv, ea, ec, ed, Nat.mul_div_cancel_left _ (show 0 < 8 by norm_num)]
  exact tr a c d a1 a2 c1 c2 d1 d2 f

theorem mir_ok {ψ : ℕ → Fin nv} (r : T.Regular) (S : Shape T w ψ) {P Q F : ℕ} (hF : Labs nv F) (h1 : perms (8 * nv) P Q nv 8 = true)
    (h2 : facesM w P (fc nv) F = true) : Fit (flip T) F := by
  obtain ⟨φ, inj, tr⟩ := hull_map S h1
  refine ⟨φ, inj, fun i hi => ?_⟩
  have f := facesM_ok h2 i hi
  obtain ⟨a, a1, a2, ea⟩ := hF (3 * i) (by omega)
  obtain ⟨c, c1, c2, ec⟩ := hF (3 * i + 1) (by omega)
  obtain ⟨d, d1, d2, ed⟩ := hF (3 * i + 2) (by omega)
  rw [ea, ec, ed] at f
  simp only [fv, ea, ec, ed, Nat.mul_div_cancel_left _ (show 0 < 8 by norm_num)]
  exact tri_flip r (tr c a d c1 c2 a1 a2 d1 d2 f)

/-! ## Units -/

variable {J : List ℕ → ℕ → Bool}

/-! ## The hulls of the list -/

theorem hullJ_ok (good : goodHulls nv HH nH 0 = true) (r : T.Regular) (no : NoFit HH nH T) : Never (hullJ nv HH nH) T := by
  intro d w φ h S
  have lb := goodHulls_labs good
  match d, h with
  | [m, P, Q, k], h =>
    obtain ⟨h1, h2⟩ := and_iff.mp h
    obtain ⟨h2, h3⟩ := and_iff.mp h2
    have hk : k < nH := Nat.ble_eq.mp h1
    cases c : Nat.beq m 0 <;> rw [c] at h3
    · exact (no k hk).2 (mir_ok r S (lb k hk) h2 h3)
    · exact (no k hk).1 (hull_ok S (lb k hk) h2 h3)
  | [], h => exact absurd h (by simp [hullJ])
  | [_], h => exact absurd h (by simp [hullJ])
  | [_, _], h => exact absurd h (by simp [hullJ])
  | [_, _, _], h => exact absurd h (by simp [hullJ])
  | _ :: _ :: _ :: _ :: _ :: _, h => exact absurd h (by simp [hullJ])

/-! ## Words -/

theorem word_deg (X : Ctx T s C) (cap : Cap T) (v u : Fin nv) : ∀ d ∈ T.word v u, 4 ≤ d ∧ d ≤ 7 := by
  intro d hd
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hd
  exact ⟨four_le X _, cap _⟩
theorem not_excess (X : Ctx T s C) (cap : Cap T) (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k) {l : List ℕ} (h : Has T l) : excess N l = false := by
  obtain ⟨v, u, e, rfl⟩ := h
  rw [Bool.eq_false_iff]
  intro k
  obtain ⟨d, hd, h⟩ := List.any_eq_true.mp k
  have hd : 4 ≤ d ∧ d ≤ 7 := by simp at hd; omega
  have := star_count X cap e d hd.1 hd.2
  rw [hN d hd.1 hd.2] at this
  have h := Nat.ble_eq.mp h
  unfold cn at this
  omega

/-! ## Stages

At the stage of the word `r` the words of the earlier stages do not occur in `T` or its mirror image. -/

/-! ### One vertex of degree 8 as root -/

/-- The case that the test is the comparison with a list of hulls -/
theorem list_ok (good : goodHulls nv HH nH 0 = true) (X : Ctx T s C0) (h : Never (hullJ nv HH nH) T → Never (hullJ nv HH nH) (flip T) → False) :
    ∃ k < nH, Fit T (hullAt (24 * fc nv) HH k) ∨ Fit (flip T) (hullAt (24 * fc nv) HH k) := by
  by_contra k
  have no : NoFit HH nH T := by
    intro j hj; constructor <;> intro h <;> exact k ⟨j, hj, by tauto⟩
  exact h (hullJ_ok good X.ht.toRegular no) (hullJ_ok good X.flip.ht.toRegular fun k hk => ⟨(no k hk).2, (no k hk).1⟩)

end

/-! ### Interface -/
section

variable {nv : ℕ}
structure Input (T : Atlas nv) (s : Fin nv → ℕ) (C : Wide.Cls) (N : List ℕ) : Prop where
  sphere : T.Sphere
  pure : T.Pure
  conn : Linked (relation T) (support (relation T))
  reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7
  num : ∀ k, 4 ≤ k → k ≤ 7 → (Finset.univ.filter fun v => (T.nbr v).card = k).card = N.getD (k - 4) 0
  sum : ∑ v, s v ≤ C.B
  clique : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x
  m : C.m = 8 * nv
  n28 : nv ≤ 31
  fw : ∀ v u, T.edge v u → C.sl (T.nbr v).card (T.word v u) ≤ s v
  bw : ∀ v u, T.edge v u → C.sl (T.nbr v).card (T.word v u).reverse ≤ s v

def Search (nv : ℕ) (J : List ℕ → ℕ → Bool) (C : Wide.Cls) (N : List ℕ) : Prop :=
  ∀ (T : Atlas nv) (s : Fin nv → ℕ), Input T s C N → Never J T → Never J (flip T) → False

def Hulls (nv HH nH : ℕ) (C : Wide.Cls) (N : List ℕ) : Prop :=
  ∀ (T : Atlas nv) (s : Fin nv → ℕ), Input T s C N → ∃ k < nH, Fit T (hullAt (24 * fc nv) HH k) ∨ Fit (flip T) (hullAt (24 * fc nv) HH k)

variable {T : Atlas nv} {s : Fin nv → ℕ} {C : Wide.Cls} {N : List ℕ} {J : List ℕ → ℕ → Bool} {HH nH : ℕ}

theorem Input.cap (I : Input T s C N) : Cap T := fun v => (I.reg v).2
theorem Input.ctx (I : Input T s C N) : Ctx T s C := ⟨I.sphere, I.pure, I.clique, I.conn, fun v => by rw [I.cap.deg]; exact I.reg v, I.sum, I.m, I.n28⟩
theorem Input.both (I : Input T s C N) : Both T s C.sl := ⟨I.fw, I.bw⟩
theorem Input.cnt (I : Input T s C N) : ∀ k, 4 ≤ k → k ≤ 7 → Wide.num T k = cn N k := fun k h4 h7 => by
  rw [cn, ← I.num k h4 h7]; unfold Wide.num
  refine congrArg Finset.card (Finset.filter_congr fun v _ => ?_)
  rw [I.cap.deg]

/-- The mirror image satisfies the same hypotheses, so a test needs a proof only for one `T`. -/
theorem Input.flip (I : Input T s C N) : Input (flip T) s C N :=
  have X := I.ctx.flip
  have B := Both.flip I.ctx I.both
  ⟨X.ht, X.pure, X.conn, I.reg, I.num, X.sum, X.clique, X.m, X.n28, B.fw, B.bw⟩

end

end Tammes.Big
