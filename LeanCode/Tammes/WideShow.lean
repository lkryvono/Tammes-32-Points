import Tammes.WideList
import Tammes.WideInterface
import Tammes.MainHull

/-! # From a hull of the list to a list of triangles

`shows_of`: if `T` is the hull `F` of the list, then the list of triangles `mapOf nv F` shows `T`: every triangle is a tile, and every dart occurs exactly once, because the `6 nv - 12` darts
of the list are different and `T` has exactly so many. -/

noncomputable section
open Finset
namespace Tammes.Wide
variable {nv : ℕ} {F HH nH m : ℕ}
open Hull27 Hull27.Atlas

/-- the numbers `32 a + b` of the darts of the first `n` triangles -/
def codes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, F => (4 * byt F 0 + byt F 1 / 8) :: (4 * byt F 1 + byt F 2 / 8) :: (4 * byt F 2 + byt F 0 / 8) :: codes n (F / 256 ^ 3)

theorem dart1_ok {a b M : ℕ} {k : ℕ → Bool} (h : dart1 a b k M = true) : M.testBit (4 * a + b / 8) = false ∧ k (M ||| 2 ^ (4 * a + b / 8)) = true := by
  obtain ⟨h1, h2⟩ := and_iff.mp h
  have e : Nat.shiftRight b 3 = b / 8 := Nat.shiftRight_eq_div_pow b 3
  rw [e] at h1 h2
  refine ⟨?_, ?_⟩
  · have h1 := Nat.eq_of_beq_eq_true h1
    have h1 : (M >>> (4 * a + b / 8)) &&& 1 = 0 := h1
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod, h1]; rfl
  · have h2 : k (M ||| 1 <<< (4 * a + b / 8)) = true := h2
    rwa [Nat.shiftLeft_eq, one_mul] at h2

theorem or_bit {M c d : ℕ} (h : (M ||| 2 ^ c).testBit d = false) : M.testBit d = false ∧ d ≠ c := by
  rw [Nat.testBit_or, Bool.or_eq_false_iff] at h
  refine ⟨h.1, ?_⟩
  rintro rfl
  rw [Nat.testBit_two_pow_self] at h; exact absurd h.2 (by simp)

theorem darts_codes : ∀ {n F M : ℕ}, darts m n F M = true → (codes n F).Nodup ∧ ∀ c ∈ codes n F, M.testBit c = false
  | 0, _, _, _ => by simp [codes]
  | n + 1, F, M, h => by
    have h := (and_iff.mp (and_iff.mp (and_iff.mp h).2).2).2
    have e0 : Nat.land F 255 = byt F 0 := by rw [land255]; simp [byt]
    have e1 : Nat.land (Nat.shiftRight F 8) 255 = byt F 1 := by rw [show Nat.shiftRight F 8 = Nat.shiftRight F (8 * 1) from rfl, by_eq]
    have e2 : Nat.land (Nat.shiftRight F 16) 255 = byt F 2 := by rw [show Nat.shiftRight F 16 = Nat.shiftRight F (8 * 2) from rfl, by_eq]
    have e3 : Nat.shiftRight F 24 = F / 256 ^ 3 := by rw [show Nat.shiftRight F 24 = Nat.shiftRight F (8 * 3) from rfl, shr]
    rw [e0, e1, e2, e3] at h
    obtain ⟨a1, h⟩ := dart1_ok h
    obtain ⟨a2, h⟩ := dart1_ok h
    obtain ⟨a3, h⟩ := dart1_ok h
    obtain ⟨nd, H⟩ := darts_codes h
    have H1 := fun c hc => or_bit (H c hc)
    have H2 := fun c hc => or_bit (H1 c hc).1
    have H3 := fun c hc => or_bit (H2 c hc).1
    obtain ⟨a3, n3⟩ := or_bit a3
    obtain ⟨a3, n4⟩ := or_bit a3
    obtain ⟨a2, n5⟩ := or_bit a2
    rw [codes]
    refine ⟨?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨n5.symm, n4.symm, fun hc => (H3 _ hc).2 rfl⟩, ⟨n3.symm, fun hc => (H2 _ hc).2 rfl⟩, fun hc => (H1 _ hc).2 rfl, nd⟩
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | rfl | hc
      exacts [a1, a2, a3, (H3 c hc).1]

/-- the darts of a list of triangles -/
def dartsOf (L : List (Triple nv)) : List (Fin nv × Fin nv) := L.flatMap fun f => [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]

variable [NeZero nv]

/-- the vertex with the label `8 (a + 1)` -/
theorem ofNat_lab {b a : ℕ} (h : b = 8 * a) (h1 : 1 ≤ a) (h2 : a ≤ nv) : ((Fin.ofNat nv (b / 8 - 1) : Fin nv) : ℕ) + 1 = a := by
  subst h
  rw [Fin.val_ofNat, Nat.mul_div_cancel_left _ (by norm_num), Nat.mod_eq_of_lt (by omega)]; omega

theorem codes_eq : ∀ (n k : ℕ) (_ : ∀ j < 3 * n, ∃ a, 1 ≤ a ∧ a ≤ nv ∧ byt F (3 * k + j) = 8 * a),
    (dartsOf ((List.range n).map fun i => triOf nv F (k + i))).map (fun d => 32 * (d.1.val + 1) + (d.2.val + 1)) = codes n (F / 256 ^ (3 * k))
  | 0, _, _ => rfl
  | n + 1, k, h => by
    have ih := codes_eq n (k + 1) fun j hj => by have := h (3 + j) (by omega); rwa [show 3 * k + (3 + j) = 3 * (k + 1) + j by ring] at this
    obtain ⟨a, a1, a2, ha⟩ := h 0 (by omega)
    obtain ⟨b, b1, b2, hb⟩ := h 1 (by omega)
    obtain ⟨c, c1, c2, hc⟩ := h 2 (by omega)
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, codes, byt_div, byt_div, byt_div, Nat.div_div_eq_div_mul, ← pow_add, show 3 * k + 3 = 3 * (k + 1) by ring, ← ih,
      show ((fun i => triOf nv F (k + i)) ∘ Nat.succ) = fun i => triOf nv F (k + 1 + i) from funext fun i => by simp only [Function.comp]; congr 1; omega]
    have o1 := ofNat_lab ha a1 a2
    have o2 := ofNat_lab hb b1 b2
    have o3 := ofNat_lab hc c1 c2
    simp only [dartsOf, List.flatMap_cons, List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append, triOf, Nat.add_zero] at *
    rw [o1, o2, o3, ha, hb, hc]
    have e : ∀ x y, 4 * (8 * x) + 8 * y / 8 = 32 * x + y := fun x y => by omega
    rw [e, e, e]

/-- **The triangles of the list show `T`.** -/
theorem shows_of {T : Atlas nv} (r : T.Regular) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (n4 : 4 ≤ nv) (hF : Labs nv F) (hd : darts (8 * nv) (fc nv) F 0 = true) (h : Fit T F) :
    ∃ σ, Shows T σ (mapOf nv F) := by
  obtain ⟨φ, inj, tri⟩ := h
  have fcn : fc nv = 2 * nv - 4 := rfl
  let σ : Equiv.Perm (Fin nv) := Equiv.ofBijective (fun i => φ (i.val + 1)) (Finite.injective_iff_bijective.mp fun i j h => by
    have := inj _ _ (by omega) (by have := i.2; omega) (by omega) (by have := j.2; omega) h
    exact Fin.ext (by omega))
  have at_ : ∀ k < 3 * fc nv, σ (Fin.ofNat nv (byt F k / 8 - 1)) = φ (fv F k) := fun k hk => by
    obtain ⟨a, a1, a2, ha⟩ := hF k hk
    show φ _ = φ _
    rw [ofNat_lab ha a1 a2, fv, ha, Nat.mul_div_cancel_left _ (by norm_num)]
  have tr : ∀ f ∈ mapOf nv F, T.Tri (σ f.1) (σ f.2.1) (σ f.2.2) := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    have hi := List.mem_range.mp hi
    have := tri i hi
    rw [← at_ _ (by omega), ← at_ _ (by omega), ← at_ _ (by omega)] at this
    exact this
  refine ⟨σ, tr, ?_⟩
  classical
  -- the darts of the list are different
  have nd : (dartsOf (mapOf nv F)).Nodup := by
    have c := codes_eq (nv := nv) (F := F) (fc nv) 0 fun j hj => by rw [Nat.mul_zero, Nat.zero_add]; exact hF j hj
    rw [Nat.mul_zero, pow_zero, Nat.div_one] at c
    have : (dartsOf ((List.range (fc nv)).map fun i => triOf nv F (0 + i))).Nodup := List.Nodup.of_map _ (c ▸ (darts_codes hd).1)
    have e : (fun i => triOf nv F (0 + i)) = triOf nv F := funext fun i => by rw [Nat.zero_add]
    rw [e] at this; exact this
  have len : (dartsOf (mapOf nv F)).length = 3 * fc nv := by simp [dartsOf, mapOf, List.length_flatMap, Function.comp_def, Nat.mul_comm]
  -- they are all darts of `T`
  let E : Finset (Fin nv × Fin nv) := univ.filter fun e => T.edge e.1 e.2
  have cE : E.card + 12 = 6 * nv := by
    rw [← deg]
    congr 1
    have : E = (univ.sigma fun x => T.nbr x).map ⟨fun e => (e.1, e.2), fun a b h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))⟩ := by
      ext e; constructor
      · intro h; exact mem_map.mpr ⟨⟨e.1, e.2⟩, mem_sigma.mpr ⟨mem_univ _, mem_nbr.mpr (mem_filter.mp h).2⟩, rfl⟩
      · intro h; obtain ⟨d, hd, rfl⟩ := mem_map.mp h; exact mem_filter.mpr ⟨mem_univ _, mem_nbr.mp (mem_sigma.mp hd).2⟩
    rw [this, card_map, card_sigma]
  let D := (dartsOf (mapOf nv F)).toFinset.map (σ.prodCongr σ).toEmbedding
  have cD : D.card = 3 * fc nv := by rw [card_map, List.toFinset_card_of_nodup nd, len]
  have sub : D ⊆ E := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := mem_map.mp he
    obtain ⟨f, hf, hd⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hd)
    have t := tr f hf
    simp only [E, mem_filter, mem_univ, true_and]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    exacts [t.a.edge, t.b.edge, t.c.edge]
  have eq : D = E := eq_of_subset_of_card_le sub (by omega)
  intro x u e
  have mem : (x, u) ∈ D := by rw [eq]; simp [E, e]
  obtain ⟨d, hd, he⟩ := mem_map.mp mem
  have : d = (σ.symm x, σ.symm u) := by
    have h1 : σ d.1 = x := congrArg Prod.fst he
    have h2 : σ d.2 = u := congrArg Prod.snd he
    rw [← h1, ← h2]; simp
  rw [← this]
  exact List.count_eq_one_of_mem nd (List.mem_toFinset.mp hd)

/-- **A class: `T` or its mirror image is shown by a map of the list.** -/
theorem Hulls.shows {C : Cls} {N : List ℕ} (h : Hulls nv HH nH C N) (good : goodHulls nv HH nH 0 = true) (n4 : 4 ≤ nv) {T : Atlas nv} {s : Fin nv → ℕ} (I : Input T s C N)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) : ∃ l ∈ mapsFrom nv HH 0 nH, ∃ σ, Shows T σ l ∨ Shows (flip T) σ l := by
  obtain ⟨k, hk, h⟩ := h T s I
  refine ⟨mapOf nv (hullAt (24 * fc nv) HH k), mem_mapsFrom.mpr ⟨k, hk, by rw [Nat.zero_add]⟩, ?_⟩
  have lb := goodHulls_labs good k hk
  have dt := goodHulls_ok good k (Nat.zero_le _) (by omega)
  have r := I.sphere.toRegular
  rcases h with h | h
  · obtain ⟨σ, h⟩ := shows_of r deg n4 lb dt h
    exact ⟨σ, Or.inl h⟩
  · obtain ⟨σ, h⟩ := shows_of (flip_regular r r.pure) deg n4 lb dt h
    exact ⟨σ, Or.inr h⟩

end Tammes.Wide
