import Tammes.WideShow

/-! # A list of different darts shows the triangulation

`shows_list`: a list `L` of `2 nv - 4` triangles whose darts are all different shows `T`, if an injective map of the labels carries its triangles to tiles of `T`. -/

noncomputable section
open Finset
namespace Tammes.FinCol
open Hull27 Hull27.Atlas Tammes.Wide
variable {nv : ℕ} [NeZero nv]

theorem shows_list {T : Atlas nv} (r : T.Regular) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (n4 : 4 ≤ nv) {L : List (Triple nv)} (hl : L.length = fc nv) (nd : (dartsOf L).Nodup)
    {φ : Fin nv → Fin nv} (inj : Function.Injective φ) (tri : ∀ f ∈ L, T.Tri (φ f.1) (φ f.2.1) (φ f.2.2)) : ∃ σ, Shows T σ L := by
  have fcn : fc nv = 2 * nv - 4 := rfl
  let σ : Equiv.Perm (Fin nv) := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp inj)
  have tr : ∀ f ∈ L, T.Tri (σ f.1) (σ f.2.1) (σ f.2.2) := tri
  refine ⟨σ, tr, ?_⟩
  classical
  have len : (dartsOf L).length = 3 * fc nv := by rw [← hl]; simp [dartsOf, List.length_flatMap, Function.comp_def, Nat.mul_comm]
  let E : Finset (Fin nv × Fin nv) := univ.filter fun e => T.edge e.1 e.2
  have cE : E.card + 12 = 6 * nv := by
    rw [← deg]
    congr 1
    have : E = (univ.sigma fun x => T.nbr x).map ⟨fun e => (e.1, e.2), fun a b h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))⟩ := by
      ext e; constructor
      · intro h; exact mem_map.mpr ⟨⟨e.1, e.2⟩, mem_sigma.mpr ⟨mem_univ _, mem_nbr.mpr (mem_filter.mp h).2⟩, rfl⟩
      · intro h; obtain ⟨d, hd, rfl⟩ := mem_map.mp h; exact mem_filter.mpr ⟨mem_univ _, mem_nbr.mp (mem_sigma.mp hd).2⟩
    rw [this, card_map, card_sigma]
  let D := (dartsOf L).toFinset.map (σ.prodCongr σ).toEmbedding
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

end Tammes.FinCol
