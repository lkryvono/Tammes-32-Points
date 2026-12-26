import Tammes.LocWideK
import Tammes.LocQuick

/-! # The quick checker with passes of up to 32 pieces is sound (worker D)

`Frame.goes_wide7`: as `Frame.goes_quick7` (Tammes/LocQuick.lean), for `Frame.wide` (Tammes/LocWideK.lean). The proofs are those of LocPass, LocFastP, LocQuick with
2^106, 2^107 in the place of 2^105, 2^106 (twice the number of pieces); the offsets 2^140, 2^141 and the width of a lane stay. Written by work/d/next/wide.py. -/

noncomputable section
namespace Tammes.Loc.K.Ps
open Real

variable {l : List ℕ}

def Pass.runF32 (N m : Nat) (es : List (Tm × Tm)) (p : Pass) (st : List Iv) (k : List Iv → Bool) : Bool :=
  nd (Nat.blt 0 p.n) <| nd (Nat.ble p.n 32) <| nd (Nat.blt 0 m) <| nd (Nat.ble m 25) <| nd (Nat.ble es.length 256) <| nd (Nat.blt 0 p.rows.length) <|
  fc (ones p.rows) fun one => fc (Nat.mul HB one) fun H => fc (Nat.mul 21267647932558653966460912964485513215 one) fun M =>
  fc (Nat.pow 2 (Nat.sub m 1)) fun h => fc (Nat.mul (Nat.mul 2 p.n) 1267650600228229401496703205376) fun b =>
  fc (Nat.mul (Nat.mul h 295147905162172956672) one) fun cl => fc (Nat.mul (Nat.add (Nat.mul h 295147905196532695040) 68719476735) one) fun ch =>
  colsC m p.rows (List.range N) fun cs => edgesF H one M h (Nat.mul 2 h) cl ch b cs st p.n es 0 0 fun R L U =>
  fc (Nat.mul 1393796574908163946345982392040522594123776 (Nat.sub es.length 1)) fun c =>
  nd (all (upOk R L U b c st p.rows.length) p.ups) <| stC (p.ups.foldl upd st) k
def runsF32 (N m : Nat) (es : List (Tm × Tm)) (fin : List Iv → Bool) (l : List Pass) (st : List Iv) : Bool :=
  List.rec (motive := fun _ => List Iv → Bool) fin (fun p _ ih st => p.runF32 N m es st ih) l st


theorem endL_sound32 {jl ju : ℕ → ℕ} {b : ℕ} (hb : b ≤ 81129638414606681695789005144064) (hl : ∀ W ∈ l, jl W ≤ 162259276829213363391578010288128) (hu : ∀ W ∈ l, ju W ≤ 162259276829213363391578010288128)
    {e : ℤ} {k : ℕ → ℕ → Bool} (h : endL (ones l) b (pk l jl) (pk l ju) e k = true) :
    ∃ f g : ℕ → ℕ, k (pk l f) (pk l g) = true ∧ ∀ W ∈ l, f W < 2787593149816327892691964784081045188247552 ∧ g W < 2787593149816327892691964784081045188247552 ∧
      ∀ J : ℝ, (jl W : ℝ) - b ≤ J → J ≤ ju W - b → (f W : ℝ) - 1393796574908163946345982392040522594123776 ≤ J * e ∧ J * e ≤ (g W : ℝ) - 1393796574908163946345982392040522594123776 := by
  unfold endL at h
  cases e with
  | ofNat n =>
    simp only [nd_iff, fc_eq, nadd, nmul, nsub, pk_mul, pk_one, pk_add] at h
    obtain ⟨hn, h⟩ := h
    have hn := Nat.le_of_ble_eq_true hn
    refine ⟨_, _, h, fun W hW => ?_⟩
    have m1 : n * jl W ≤ 4294967296 * 162259276829213363391578010288128 := Nat.mul_le_mul hn (hl W hW)
    have m2 : n * ju W ≤ 4294967296 * 162259276829213363391578010288128 := Nat.mul_le_mul hn (hu W hW)
    have m3 : n * b ≤ 4294967296 * 81129638414606681695789005144064 := Nat.mul_le_mul hn hb
    have c : ((1393796574908163946345982392040522594123776 - n * b : ℕ) : ℝ) = 1393796574908163946345982392040522594123776 - n * b := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    refine ⟨by omega, by omega, fun J j1 j2 => ?_⟩
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    rw [Nat.cast_add, Nat.cast_add, c, Nat.cast_mul, Nat.cast_mul]
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left j1 n0]
    · linarith only [mul_le_mul_of_nonneg_left j2 n0]
  | negSucc n =>
    simp only [nd_iff, fc_eq, nadd, nmul, nsub, pk_mul, pk_one] at h
    obtain ⟨hn, h⟩ := h
    have hn : n + 1 ≤ 4294967296 := by have := Nat.le_of_ble_eq_true hn; omega
    have m1 (W) (hW : W ∈ l) : (n + 1) * jl W ≤ 4294967296 * 162259276829213363391578010288128 := Nat.mul_le_mul hn (hl W hW)
    have m2 (W) (hW : W ∈ l) : (n + 1) * ju W ≤ 4294967296 * 162259276829213363391578010288128 := Nat.mul_le_mul hn (hu W hW)
    have m3 : (n + 1) * b ≤ 4294967296 * 81129638414606681695789005144064 := Nat.mul_le_mul hn hb
    rw [pk_sub fun W hW => by have := m2 W hW; omega, pk_sub fun W hW => by have := m1 W hW; omega] at h
    refine ⟨_, _, h, fun W hW => ?_⟩
    have m1 := m1 W hW
    have m2 := m2 W hW
    refine ⟨by omega, by omega, fun J j1 j2 => ?_⟩
    have n0 : (0:ℝ) ≤ n + 1 := by positivity
    have c1 : ((1393796574908163946345982392040522594123776 + (n + 1) * b - (n + 1) * ju W : ℕ) : ℝ) = 1393796574908163946345982392040522594123776 + (n + 1) * b - (n + 1) * ju W := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have c2 : ((1393796574908163946345982392040522594123776 + (n + 1) * b - (n + 1) * jl W : ℕ) : ℝ) = 1393796574908163946345982392040522594123776 + (n + 1) * b - (n + 1) * jl W := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [c1, c2, Int.cast_negSucc]
    push_cast
    constructor
    · linarith only [mul_le_mul_of_nonneg_left j2 n0]
    · linarith only [mul_le_mul_of_nonneg_left j1 n0]


section real
variable {Con : ℕ → ℕ → Bool} {X Y : ℕ → V} {m : ℕ}

theorem edgesF_sound32 {N : ℕ} (hl : l ≠ []) (hm : 0 < m) (hm' : m ≤ 25) {st : List Iv} {n : ℕ} (hn : 0 < n) (hn' : n ≤ 32)
    {ξ : ℕ → Bool → ℕ → ℝ} (hξ : ∀ W ∈ l, ∀ leg, ∀ j < n, (j : ℝ) ≤ ξ W leg j * n ∧ ξ W leg j * n ≤ (j + 1 : ℕ)) :
    ∀ (es : List (Tm × Tm)) (_ : ∀ e ∈ es, EdOk N Con X Y st e) (L U : ℕ → ℕ) (k : List Rec → ℕ → ℕ → Bool),
      edgesF (HB * ones l) (ones l) (21267647932558653966460912964485513215 * ones l) (2 ^ (m - 1)) (2 * 2 ^ (m - 1)) (2 ^ (m - 1) * 295147905162172956672 * ones l)
        ((2 ^ (m - 1) * 295147905196532695040 + 68719476735) * ones l) (2 * n * 1267650600228229401496703205376) ((List.range N).map fun v => col m v l) st n es (pk l L) (pk l U) k = true →
      ∃ (R : List Rec) (f g : ℕ → ℕ), k R (pk l f) (pk l g) = true ∧ R.length = es.length ∧
        (∀ W ∈ l, f W ≤ L W + es.length * 2787593149816327892691964784081045188247552 ∧ g W ≤ U W + es.length * 2787593149816327892691964784081045188247552 ∧
          (f W : ℝ) - L W - es.length * 1393796574908163946345982392040522594123776 ≤ (es.map fun e => Pe Con X Y m ξ n e W).sum ∧
          (es.map fun e => Pe Con X Y m ξ n e W).sum ≤ (g W : ℝ) - U W - es.length * 1393796574908163946345982392040522594123776) ∧
        ∀ (i : ℕ) (h : i < es.length) (h' : i < R.length), ∃ jl ju pl pu : ℕ → ℕ, R[i] = ⟨pk l jl, pk l ju, pk l pl, pk l pu⟩ ∧
          ∀ W ∈ l, jl W < HB ∧ ju W < HB ∧ pl W < HB ∧ pu W < HB ∧
            (jl W : ℝ) - (2 * n * 1267650600228229401496703205376 : ℕ) ≤ Je Con X Y m ξ n es[i] W ∧ Je Con X Y m ξ n es[i] W ≤ (ju W : ℝ) - (2 * n * 1267650600228229401496703205376 : ℕ) ∧
            (f W : ℝ) - L W - pl W - (es.length - 1) * 1393796574908163946345982392040522594123776 + Pe Con X Y m ξ n es[i] W ≤ (es.map fun e => Pe Con X Y m ξ n e W).sum ∧
            (es.map fun e => Pe Con X Y m ξ n e W).sum ≤ (g W : ℝ) - U W - pu W - (es.length - 1) * 1393796574908163946345982392040522594123776 + Pe Con X Y m ξ n es[i] W
  | [], _, L, U, k, h => ⟨[], L, U, h, rfl, fun W _ => by simp, fun i h => by simp at h⟩
  | e :: es, ok, L, U, k, h => by
    have o := ok e List.mem_cons_self
    rw [edgesF_cons] at h
    rw [pk_zero l] at h
    obtain ⟨f1, g1, h, c1⟩ := corF_sound hl hm hm' o.v1 o.w1 o.n1 hn hξ h
    obtain ⟨f2, g2, h, c2⟩ := corF_sound hl hm hm' o.v2 o.w2 o.n2 hn hξ h
    rw [ivC_eq] at h
    have b0 : 2 * n * 1267650600228229401496703205376 ≤ 81129638414606681695789005144064 := by omega
    have b1 (W) (hW : W ∈ l) : f2 W ≤ 162259276829213363391578010288128 := by
      have := (c1 W hW).1; have := (c2 W hW).1; omega
    have b2 (W) (hW : W ∈ l) : g2 W ≤ 162259276829213363391578010288128 := by
      have := (c1 W hW).2.1; have := (c2 W hW).2.1; omega
    obtain ⟨x1, y1, h, d1⟩ := endL_sound32 b0 b1 b2 h
    obtain ⟨x2, y2, h, d2⟩ := endL_sound32 b0 b1 b2 h
    have big : 2787593149816327892691964784081045188247552 < HB := by unfold HB; norm_num
    have big' : 162259276829213363391578010288128 < HB := by unfold HB; norm_num
    simp only [mn2_eq] at h
    rw [mm_eq (fun W hW => (d1 W hW).1.trans big) fun W hW => (d2 W hW).1.trans big, mm_eq (fun W hW => (d1 W hW).2.1.trans big) fun W hW => (d2 W hW).2.1.trans big] at h
    simp only [fc_eq, nadd, pk_add] at h
    obtain ⟨R, f, g, h, len, s, r⟩ := edgesF_sound32 hl hm hm' hn hn' hξ es (fun e he => ok e (List.mem_cons_of_mem _ he)) _ _ _ h
    have J (W) (hW : W ∈ l) : (f2 W : ℝ) - (2 * n * 1267650600228229401496703205376 : ℕ) ≤ Je Con X Y m ξ n e W ∧ Je Con X Y m ξ n e W ≤ (g2 W : ℝ) - (2 * n * 1267650600228229401496703205376 : ℕ) := by
      obtain ⟨-, -, a1, a2⟩ := c1 W hW
      obtain ⟨-, -, a3, a4⟩ := c2 W hW
      unfold Je
      push_cast at a1 a2 ⊢
      constructor
      · linarith only [a1, a3]
      · linarith only [a2, a4]
    have P (W) (hW : W ∈ l) : ((min (x1 W) (x2 W) : ℕ) : ℝ) - 1393796574908163946345982392040522594123776 ≤ Pe Con X Y m ξ n e W ∧
        Pe Con X Y m ξ n e W ≤ ((max (y1 W) (y2 W) : ℕ) : ℝ) - 1393796574908163946345982392040522594123776 := by
      obtain ⟨j1, j2⟩ := J W hW
      obtain ⟨p1, p2⟩ := (d1 W hW).2.2 _ j1 j2
      obtain ⟨p3, p4⟩ := (d2 W hW).2.2 _ j1 j2
      have m1 : ((min (x1 W) (x2 W) : ℕ) : ℝ) ≤ x1 W := by exact_mod_cast min_le_left _ _
      have m2 : ((min (x1 W) (x2 W) : ℕ) : ℝ) ≤ x2 W := by exact_mod_cast min_le_right _ _
      have m3 : (y1 W : ℝ) ≤ ((max (y1 W) (y2 W) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
      have m4 : (y2 W : ℝ) ≤ ((max (y1 W) (y2 W) : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
      exact mul_ends o.w1.x.1 o.w1.x.2 (by linarith only [m1, p1]) (by linarith only [m2, p3]) (by linarith only [m3, p2]) (by linarith only [m4, p4])
    refine ⟨_, f, g, h, by simp [len], fun W hW => ?_, fun i hi hi' => ?_⟩
    · obtain ⟨s1, s2, s3, s4⟩ := s W hW
      obtain ⟨p1, p2⟩ := P W hW
      have := (d1 W hW).1
      have := (d1 W hW).2.1
      have := (d2 W hW).2.1
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      rw [Nat.cast_add] at s3 s4
      push_cast at s3 s4 p1 p2 ⊢
      refine ⟨by omega, by omega, by linarith only [s3, p1], by linarith only [s4, p2]⟩
    · cases i with
      | zero =>
        refine ⟨f2, g2, _, _, rfl, fun W hW => ?_⟩
        obtain ⟨-, -, s3, s4⟩ := s W hW
        obtain ⟨p1, p2⟩ := P W hW
        obtain ⟨j1, j2⟩ := J W hW
        refine ⟨(b1 W hW).trans_lt big', (b2 W hW).trans_lt big', (min_le_left _ _).trans_lt ((d1 W hW).1.trans big), max_lt ((d1 W hW).2.1.trans big) ((d2 W hW).2.1.trans big), j1, j2, ?_, ?_⟩
        · simp only [List.length_cons, List.map_cons, List.sum_cons, List.getElem_cons_zero]
          rw [Nat.cast_add] at s3
          push_cast at s3 ⊢
          linarith only [s3]
        · simp only [List.length_cons, List.map_cons, List.sum_cons, List.getElem_cons_zero]
          rw [Nat.cast_add] at s4
          push_cast at s4 ⊢
          linarith only [s4]
      | succ i =>
        obtain ⟨jl, ju, pl, pu, e1, q⟩ := r i (by simpa using hi) (by simpa using hi')
        refine ⟨jl, ju, pl, pu, by simpa using e1, fun W hW => ?_⟩
        obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := q W hW
        obtain ⟨p1, p2⟩ := P W hW
        refine ⟨q1, q2, q3, q4, by simpa using q5, by simpa using q6, ?_, ?_⟩
        · simp only [List.length_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
          rw [Nat.cast_add] at q7
          push_cast at q7 p1 ⊢
          linarith only [q7, p1]
        · simp only [List.length_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
          rw [Nat.cast_add] at q8
          push_cast at q8 p2 ⊢
          linarith only [q8, p2]


theorem Pass.soundF32 {N : ℕ} {E : List (ℕ × ℕ)} {es : List (Tm × Tm)} (idx : es.map (fun e => e.1.ix) = List.range E.length)
    (ok : ∀ e ∈ es, (e.1.At E ∧ e.2.At E) ∧ (Val Con X Y e.1.k ∧ Val Con X Y e.2.k) ∧ (e.1.k.a < N ∧ e.1.k.b < N ∧ e.1.k.c < N) ∧ (e.2.k.a < N ∧ e.2.k.b < N ∧ e.2.k.c < N))
    (rel : ∀ (w : ℕ → ℝ) (n : ℕ), 0 < n → ∃ ξ : Bool → ℕ → ℝ, (∀ leg, ∀ j < n, (j : ℝ) ≤ ξ leg j * n ∧ ξ leg j * n ≤ (j + 1 : ℕ) ∧ 0 ≤ ξ leg j ∧ ξ leg j ≤ 1) ∧
      (es.map fun e => (∑ j ∈ Finset.range n, (Fg w (pth Con X Y (Con e.1.k.b e.1.k.c) (ξ (Con e.1.k.b e.1.k.c) j)) (tri e.1.k)
        + Fg w (pth Con X Y (Con e.2.k.b e.2.k.c) (ξ (Con e.2.k.b e.2.k.c) j)) (tri e.2.k))) * del X Y e.1.k.b e.1.k.c).sum = 0)
    {p : Pass} {st : List Iv} {k : List Iv → Bool} (r : Rt X Y E st) (h : p.runF32 N m es st k = true) : ∃ st', k st' = true ∧ Rt X Y E st' := by
  unfold Pass.runF32 at h
  simp only [nd_iff] at h
  obtain ⟨n0, n1, m0, m1, el, ne, h⟩ := h
  have ne : p.rows ≠ [] := fun e => by rw [e] at ne; cases ne
  have n0 := (Nat.blt_eq).mp n0
  have n1 := Nat.le_of_ble_eq_true n1
  have m0 := (Nat.blt_eq).mp m0
  have m1 := Nat.le_of_ble_eq_true m1
  have el := Nat.le_of_ble_eq_true el
  rw [fc_eq, fc_eq, fc_eq, fc_eq, fc_eq, fc_eq, fc_eq, colsC_eq] at h
  rw [show Nat.mul HB (ones p.rows) = HB * ones p.rows from rfl, show Nat.pow 2 (Nat.sub m 1) = 2 ^ (m - 1) from rfl,
    show Nat.mul 21267647932558653966460912964485513215 (ones p.rows) = 21267647932558653966460912964485513215 * ones p.rows from rfl,
    show Nat.mul (Nat.mul (2 ^ (m - 1)) 295147905162172956672) (ones p.rows) = 2 ^ (m - 1) * 295147905162172956672 * ones p.rows from rfl,
    show Nat.mul (Nat.add (Nat.mul (2 ^ (m - 1)) 295147905196532695040) 68719476735) (ones p.rows) = (2 ^ (m - 1) * 295147905196532695040 + 68719476735) * ones p.rows from rfl,
    show Nat.mul 2 (2 ^ (m - 1)) = 2 * 2 ^ (m - 1) from rfl, show Nat.mul (Nat.mul 2 p.n) 1267650600228229401496703205376 = 2 * p.n * 1267650600228229401496703205376 from rfl] at h
  choose ξ hξ zero using fun W : ℕ => rel (wr m W) p.n n0
  have good : ∀ e ∈ es, EdOk N Con X Y st e := fun e he => by
    obtain ⟨⟨a1, a2⟩, ⟨v1, v2⟩, n1, n2⟩ := ok e he
    exact ⟨v1, v2, a1.now r, a2.now r, n1, n2⟩
  rw [pk_zero p.rows] at h
  obtain ⟨R, f, g, h, len, s, rr⟩ := edgesF_sound32 ne m0 m1 n0 n1 (ξ := ξ) (fun W _ leg j hj => ⟨(hξ W leg j hj).1, (hξ W leg j hj).2.1⟩) es good _ _ _ h
  rw [fc_eq, nd_iff, stC_eq, nmul, nsub] at h
  obtain ⟨ups, h⟩ := h
  refine ⟨_, h, upd_sound p.ups r fun q hq hi => ?_⟩
  have le : es.length = E.length := by simpa using congrArg List.length idx
  have i0 : q.i < es.length := by omega
  have ix : es[q.i].1.ix = q.i := by
    have := congrArg (fun l => l[q.i]?) idx
    simpa [i0, hi] using this
  have mem := List.getElem_mem i0
  have now := (good _ mem).w1.x
  rw [ix] at now
  have z : ∀ W ∈ p.rows, (es.map fun e => Pe Con X Y m ξ p.n e W).sum = 0 := fun W _ => by
    have e : (es.map fun e => Pe Con X Y m ξ p.n e W) = es.map fun e => u ^ 3 * ((∑ j ∈ Finset.range p.n, (Fg (wr m W) (pth Con X Y (Con e.1.k.b e.1.k.c) (ξ W (Con e.1.k.b e.1.k.c) j)) (tri e.1.k)
        + Fg (wr m W) (pth Con X Y (Con e.2.k.b e.2.k.c) (ξ W (Con e.2.k.b e.2.k.c) j)) (tri e.2.k))) * del X Y e.1.k.b e.1.k.c) := by
      refine List.map_congr_left fun e _ => ?_
      unfold Pe Je Ft
      rw [Finset.sum_add_distrib]
      ring
    rw [e, List.sum_map_mul_left, zero W, mul_zero]
  have bd : ∀ W ∈ p.rows, f W < HB ∧ g W < HB := fun W hW => by
    obtain ⟨a, b, -, -⟩ := s W hW
    have : es.length * 2787593149816327892691964784081045188247552 ≤ 256 * 2787593149816327892691964784081045188247552 := Nat.mul_le_mul_right _ el
    have hb : 256 * 2787593149816327892691964784081045188247552 < HB := by unfold HB; norm_num
    omega
  have told := upOk_sound len bd rr z i0 now ((all_iff.mp ups) q hq)
  have e := del_has (X := X) (Y := Y) (ok _ mem).1.1.x.2
  rw [ix] at e
  rw [e]
  exact told
end real

theorem _root_.Tammes.Loc.K.Frame.goes_fast32 (F : Frame) {A : List N3} (ok : F.ok7 A = true) {start : List Iv} {l : List Pass} {fin : List Iv → Bool} (g : (subs F.big start && runsF32 F.N F.m F.es fin l start) = true) : F.Goes start fin := by
  intro X Y hX hT hY E hE M hM s hs n2 r
  simp only [Bool.and_eq_true] at g
  obtain ⟨Con, idx, h, rel⟩ := F.core7 ok hX hT hY hE hM hs n2 (subs_sound g.1 r)
  have go : ∀ (l : List Pass) (st : List Iv), runsF32 F.N F.m F.es fin l st = true → Rt (ex X) (ex Y) F.E st → ∃ st, fin st = true ∧ Rt (ex X) (ex Y) F.E st := by
    intro l
    induction l with
    | nil => intro st h r; exact ⟨st, h, r⟩
    | cons p l ih =>
      intro st q r
      obtain ⟨st', a, b⟩ := Pass.soundF32 idx h rel r q
      exact ih st' a b
  exact go l start g.2 r


theorem Pass.runQ32_runF32 {N m : ℕ} {es : List (Tm × Tm)} {p : Pass} {st : List Iv} {k k' : List Iv → Bool} (kk : ∀ s, k s = true → k' s = true) (q : p.runQ32 N m es st k = true) : p.runF32 N m es st k' = true := by
  unfold Pass.runQ32 at q
  unfold Pass.runF32
  simp only [nd_iff] at q ⊢
  obtain ⟨n0, n1, m0, m1, el, ne, q⟩ := q
  refine ⟨n0, n1, m0, m1, el, ne, ?_⟩
  rw [fc_eq, fc_eq, fc_eq, fc_eq, fc_eq, fc_eq, fc_eq, fc_eq, colsC_eq] at q
  rw [fc_eq, fc_eq, fc_eq, fc_eq, fc_eq, fc_eq, fc_eq, colsC_eq]
  refine edgesQ_edgesF ((Nat.blt_eq).mp n0) es _ _ _ _ (fun R L U q => ?_) q
  rw [fc_eq, nd_iff, stC_eq] at q ⊢
  exact ⟨q.1, kk _ q.2⟩

theorem runsQ32_runsF32 {N m : ℕ} {es : List (Tm × Tm)} {fin : List Iv → Bool} : ∀ (l : List Pass) (st : List Iv), runsQ32 N m es fin l st = true → runsF32 N m es fin l st = true
  | [], _, q => q
  | _ :: l, _, q => Pass.runQ32_runF32 (fun s => runsQ32_runsF32 l s) q


end Tammes.Loc.K.Ps

namespace Tammes.Loc.K
open Ps

theorem Frame.goes_wide7 (F : Frame) {A : List N3} (ok : F.ok7 A = true) {start : List Iv} {l : List Pass} {fin : List Iv → Bool} (g : F.wide start l fin = true) : F.Goes start fin := by
  unfold Frame.wide at g
  refine F.goes_fast32 ok (l := l) ?_
  rw [Bool.and_eq_true] at g ⊢
  exact ⟨g.1, runsQ32_runsF32 l start g.2⟩

end Tammes.Loc.K
end
#print axioms Tammes.Loc.K.Frame.goes_wide7
