import Tammes.BigCutGrK
import Tammes.BigCutAng
import Tammes.CertFast

/-! # The packed tables of a grid for the check ANGLE belong to the rows (worker E) -/

noncomputable section
namespace Tammes.Big.C.Grid48
open Tammes.Packed
open FaceK (nd)
open CertK (up lw lanes idx mem_idx idx_map lan mem_lan Small up_eq lw_eq)

/-- the number with the lanes `l`, first lane lowest -/
def ofB (l : List ℕ) : ℕ := l.foldr (fun a s => a + 281474976710656 * s) 0
@[simp] theorem ofB_nil : ofB [] = 0 := rfl
@[simp] theorem ofB_cons (a : ℕ) (l : List ℕ) : ofB (a :: l) = a + 281474976710656 * ofB l := rfl
theorem ofB_append (l r : List ℕ) : ofB (l ++ r) = ofB l + 281474976710656 ^ l.length * ofB r := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.cons_append, ofB_cons, ih, List.length_cons, pow_succ]; ring
theorem ofB_lt {l : List ℕ} (h : ∀ a ∈ l, a < 281474976710656) : ofB l < 281474976710656 ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h a (List.mem_cons_self ..)
    simp only [ofB_cons, List.length_cons, pow_succ]; omega
theorem ofB_split {l : List ℕ} (h : ∀ a ∈ l, a < 281474976710656) (k : ℕ) (hk : k ≤ l.length) :
    ofB l % 281474976710656 ^ k = ofB (l.take k) ∧ ofB l / 281474976710656 ^ k = ofB (l.drop k) := by
  have e : ofB l = ofB (l.take k) + 281474976710656 ^ k * ofB (l.drop k) := by
    conv_lhs => rw [← List.take_append_drop k l, ofB_append]
    rw [List.length_take, min_eq_left hk]
  have b : ofB (l.take k) < 281474976710656 ^ k := by
    have := ofB_lt (l := l.take k) fun a ha => h a (List.mem_of_mem_take ha)
    rwa [List.length_take, min_eq_left hk] at this
  constructor
  · rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b]
  · rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt b, zero_add]
theorem ofB_mul {ι : Type} (c : ℕ) (l : List ι) (f : ι → ℕ) : c * ofB (l.map f) = ofB (l.map fun x => c * f x) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, ofB_cons, ← ih]; ring
/-- the two forms of a packed number -/
theorem pk_ofB (f : Nd → ℕ) (J : List Nd) : ofB (J.map f) = pk J f := by
  induction J with
  | nil => rfl
  | cons a J ih =>
    rw [List.map_cons, ofB_cons, ih]
    unfold pk
    rw [List.length_cons, packSum_succ]
    rfl

theorem asc_eq (g : ℕ → ℕ) (n : ℕ) : asc g n = ofB ((List.range n).map g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : asc g (n + 1) = asc g n + g n * 281474976710656 ^ n := rfl
    rw [this, ih, List.range_succ, List.map_append, ofB_append]; simp; ring
theorem desc_eq (g : ℕ → ℕ) (n : ℕ) : desc g n = ofB ((List.range n).map g).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : desc g (n + 1) = g n + 281474976710656 * desc g n := rfl
    rw [this, ih, List.range_succ, List.map_append, List.reverse_append]; rfl
theorem blocks_eq {n : ℕ} {h : ℕ → ℕ} {H : ℕ → List ℕ} : ∀ (c i : ℕ), i + c ≤ n → (∀ i < n, h i = ofB (H i) ∧ (H i).length = n - i) →
    blocks n h c i = ofB ((List.range' i c).flatMap H) := by
  intro c
  induction c with
  | zero => intro i _ _; rfl
  | succ c ih =>
    intro i hi hh
    have : blocks n h (c + 1) i = h i + 281474976710656 ^ (n - i) * blocks n h c (i + 1) := rfl
    rw [this, ih (i + 1) (by omega) hh, (hh i (by omega)).1, List.range'_succ, List.flatMap_cons, ofB_append, (hh i (by omega)).2]
theorem lev0_eq (n : ℕ) (g : ℕ → ℕ) : lev0 n g = ofB ((idx n).map fun p => g p.1) := by
  rw [idx_map]
  refine blocks_eq n 0 (by omega) fun i hi => ⟨?_, by simp⟩
  show g i * (asc (fun _ => 1) n % 281474976710656 ^ (n - i)) = _
  rw [asc_eq, (ofB_split (l := (List.range n).map fun _ => 1) (by simp) (n - i) (by simp)).1, ← List.map_take, List.take_range, min_eq_left (by omega), ofB_mul]
  simp
theorem lev1_eq (n : ℕ) (g : ℕ → ℕ) (hg : ∀ i < n, g i < 281474976710656) : lev1 n g = ofB ((idx n).map fun p => g p.2) := by
  rw [idx_map]
  refine blocks_eq n 0 (by omega) fun i hi => ⟨?_, by simp⟩
  show asc g n % 281474976710656 ^ (n - i) = _
  rw [asc_eq, (ofB_split (l := (List.range n).map g) (by simpa using hg) (n - i) (by simp)).1, ← List.map_take, List.take_range, min_eq_left (by omega)]
theorem lev2_eq (n : ℕ) (g : ℕ → ℕ) (hg : ∀ i < n, g i < 281474976710656) : lev2 n g = ofB ((idx n).map fun p => g (n - 1 - p.1 - p.2)) := by
  rw [idx_map]
  refine blocks_eq n 0 (by omega) fun i hi => ⟨?_, by simp⟩
  show desc g n / 281474976710656 ^ i = _
  rw [desc_eq, (ofB_split (l := ((List.range n).map g).reverse) (by simpa using hg) i (by simp; omega)).2]
  congr 1
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  simp only [List.getElem_drop, List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  congr 1; omega
theorem levs_eq {n : ℕ} (hn : (idx n).length = lanes n) {h : ℕ → ℕ} {v : ℕ → ℕ × ℕ → ℕ} (l : List ℕ) (hv : ∀ r ∈ l, h r = ofB ((idx n).map (v r))) :
    levs (281474976710656 ^ lanes n) h l = ofB ((lan n l).map fun x => v x.1 x.2) := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    have : levs (281474976710656 ^ lanes n) h (r :: l) = h r + 281474976710656 ^ lanes n * levs (281474976710656 ^ lanes n) h l := rfl
    have e : lan n (r :: l) = ((idx n).map fun p => (r, p)) ++ lan n l := List.flatMap_cons
    rw [this, ih fun x hx => hv x (List.mem_cons_of_mem _ hx), hv r (List.mem_cons_self ..), e, List.map_append, ofB_append, List.length_map, List.length_map, hn, List.map_map]
    rfl

theorem sd_ok {n : ℕ} (hn : (idx n).length = lanes n) {l : List ℕ} (h : Small n l) (s : ℕ × ℕ → ℕ) (lv : (ℕ → ℕ) → ℕ)
    (hl : ∀ g : ℕ → ℕ, (∀ i < n, g i < 281474976710656) → lv g = ofB ((idx n).map fun p => g (s p))) {T : Sd} (k : sdOK n l lv T = true) : SdOk (lan n l) (fun x => s x.2) T := by
  have u : ∀ c < 8, levs (281474976710656 ^ lanes n) (fun r => lv (up c r)) l = pk (lan n l) fun x => up c x.1 (s x.2) := fun c hc => by
    rw [← pk_ofB]; exact levs_eq hn (v := fun r p => up c r (s p)) l fun r hr => hl _ fun i hi => lt_of_le_of_lt (up_eq h hr hi hc).2 (by norm_num)
  have w : ∀ c < 8, levs (281474976710656 ^ lanes n) (fun r => lv (lw c r)) l = pk (lan n l) fun x => lw c x.1 (s x.2) := fun c hc => by
    rw [← pk_ofB]; exact levs_eq hn (v := fun r p => lw c r (s p)) l fun r hr => hl _ fun i hi => lt_of_le_of_lt (lw_eq h hr hi hc).2 (by norm_num)
  unfold sdOK at k
  simp only [force_eq, an_iff, beq_iff] at k
  obtain ⟨⟨⟨a, b⟩, c, d⟩, ⟨e, f⟩, i, j⟩ := k
  exact ⟨a ▸ u 0 (by norm_num), b ▸ w 1 (by norm_num), c ▸ u 4 (by norm_num), d ▸ w 5 (by norm_num), e ▸ u 6 (by norm_num), f ▸ w 7 (by norm_num), i ▸ u 2 (by norm_num), j ▸ w 3 (by norm_num)⟩

theorem allL_iff {p : ℕ → Bool} {l : List ℕ} : allL p l = true ↔ ∀ r ∈ l, p r = true := by
  induction l with
  | nil => simp [allL]
  | cons a l ih =>
    have e : allL p (a :: l) = an (p a) (allL p l) := rfl
    rw [e, an_iff, ih]; simp

/-- **The packed tables of a grid**: `grid_table` computes them, the kernel compares them once with the rows. -/
theorem gr_ok {c0 : ℝ} {m : ℕ} {l : List ℕ} {G : Gr} (cov : Grid.Cov c0 m l) (m0 : 0 < m) (hn : (idx (m + 1)).length = lanes (m + 1)) (sm : CertK.smallF (m + 1) l = true)
    (a : sdOK (m + 1) l (lev0 (m + 1)) G.a = true) (b : sdOK (m + 1) l (lev1 (m + 1)) G.b = true) (c : sdOK (m + 1) l (lev2 (m + 1)) G.c = true)
    (o : oneOK (m + 1) l G.one = true) (e : extOK (m + 1) l G.lo G.hh = true) : GrOk G c0 m l (lan (m + 1) l) := by
  have sl := CertK.small_sound (CertK.smallF_sound sm)
  have ex := allL_iff.mp e
  refine ⟨cov, m0, sl, fun r hr i hi => ?_, fun x hx => ?_, fun r hr i j hij => mem_lan hr (by omega), sd_ok hn sl (fun p => p.1) _ (fun g _ => lev0_eq _ g) a,
    sd_ok hn sl (fun p => p.2) _ (fun g hg => lev1_eq _ g hg) b, sd_ok hn sl (fun p => m + 1 - 1 - p.1 - p.2) _ (fun g hg => lev2_eq _ g hg) c, ?_, fun r hr i j hij => ?_⟩
  · have := ble_iff.mp (all_iff.mp (an_iff.mp (ex r hr)).1 i hi)
    obtain ⟨a1, -⟩ := up_eq sl hr hi (c := 0) (by norm_num)
    obtain ⟨a2, -⟩ := lw_eq sl hr hi (c := 1) (by norm_num)
    have a1 : ((up 0 r i : ℕ) : ℤ) = 262144 + nd r i 5 := a1
    have a2 : ((lw 1 r i : ℕ) : ℤ) = 262144 - nd r i 6 := a2
    have this : 524288 ≤ up 0 r i + lw 1 r i := this
    omega
  · obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    simp only [idx, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, j, hj, rfl⟩ := hp
    exact ⟨hr, by dsimp only; omega⟩
  · unfold oneOK at o
    have o := beq_iff.mp o
    rw [← o, ← pk_ofB]
    exact levs_eq hn (v := fun _ _ => 1) l fun r _ => lev0_eq _ _
  · have := all_iff.mp (an_iff.mp (ex r hr)).2 i (by omega)
    rw [force_eq] at this
    have := all_iff.mp this j (show j < m + 1 - i by omega)
    rw [force_eq] at this
    obtain ⟨p, q⟩ := an_iff.mp this
    exact ⟨ble_iff.mp p, ble_iff.mp q⟩
end Tammes.Big.C.Grid48
