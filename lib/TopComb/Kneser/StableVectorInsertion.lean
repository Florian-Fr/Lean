module

public import TopComb.Index.AlternationCoindex
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Analysis.Convex.Topology

/-!
# Odd maps from a sphere with spread-out alternating signs

For a real sequence `v` and numbers `d 0, d 1, …` an alternating sequence of length `L` with steps
`d` is a sequence of places `p 0 < p 1 < ⋯ < p (L - 1)` such that `p i + d i ≤ p (i + 1)` and such
that the values of `v` at consecutive places have opposite signs (`StableVector.IsAlternating`).

* `StableVector.exists_odd_map_alternating`: for every `D`, every `L ≥ 1` and all `d i ≥ 1` there is
  an odd continuous map `v` from `S^D` to `ℝ^N`, `N = D + L + ∑_{i < L - 1} (d i - 1)`, such that
  every `v x` has an alternating sequence of length `L` with steps `d`.

For `d = 1` this is the alternation of the numbers `(-1)ⁱ P(i)` for a nonzero polynomial `P` of
degree at most `D` (`exists_alternating_signs`). The other cases follow by the insertion of zeros,
one step after the other: for `d r = g + 1` one inserts `g` zeros between the places `p r` and
`p (r + 1)`. The cuts at which this is possible for some alternating sequence form an interval of
integers (`StableVector.IsCut.of_le_of_le`), and a possible cut at `x` is possible at all points
near `x` and at `-x`. A partition of unity gives an even continuous function `c` with values in the
convex hulls of these intervals. Between two integers one interpolates linearly between the two
insertions; then one entry is divided among two places, and both parts have its sign
(`StableVector.insertZeros`).
-/

@[expose] public section

noncomputable section

open Finset Topology TopComb.Examples

namespace TopComb.StableVector

/-! ### Alternating sequences and cuts -/

/-- The places `p 0, …, p (L - 1)` form an alternating sequence of `v` with steps `d`: the values
at consecutive places have opposite signs, and `p (i + 1) - p i ≥ d i`. -/
def IsAlternating (L : ℕ) (d : ℕ → ℕ) (v : ℕ → ℝ) (p : ℕ → ℕ) : Prop :=
  ∀ i, i + 1 < L → p i + d i ≤ p (i + 1) ∧ v (p i) * v (p (i + 1)) < 0

/-- The number `c` is a cut in the step `r`: some alternating sequence has its first `r + 1` places
before `c` and the other places at or after `c`. -/
def IsCut (L : ℕ) (d : ℕ → ℕ) (r : ℕ) (v : ℕ → ℝ) (c : ℕ) : Prop :=
  ∃ p, IsAlternating L d v p ∧ p r < c ∧ c ≤ p (r + 1)

variable {L r : ℕ} {d : ℕ → ℕ} {v : ℕ → ℝ} {p : ℕ → ℕ}

theorem IsAlternating.le (h : IsAlternating L d v p) {i j : ℕ} (hij : i ≤ j) (hj : j < L) :
    p i ≤ p j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans ((Nat.le_add_right _ _).trans (h j hj).1)

theorem IsAlternating.ne_zero (h : IsAlternating L d v p) (hL : 2 ≤ L) {i : ℕ} (hi : i < L) :
    v (p i) ≠ 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · exact left_ne_zero_of_mul (h 0 (by omega)).2.ne
  · have := (h (i - 1) (by omega)).2.ne
    rw [Nat.sub_add_cancel h0] at this
    exact right_ne_zero_of_mul this

theorem IsAlternating.neg (h : IsAlternating L d v p) : IsAlternating L d (-v) p :=
  fun i hi => ⟨(h i hi).1, by simpa using (h i hi).2⟩

theorem IsCut.neg {c : ℕ} (h : IsCut L d r v c) : IsCut L d r (-v) c :=
  let ⟨p, hp, h'⟩ := h
  ⟨p, hp.neg, h'⟩

/-- **The cuts in the step `r` form an interval**, if the steps from `r` on have length one: for
two alternating sequences take the beginning of the first and the end of the second. If the
signs do not fit, one of the two sequences works, or the end of the second sequence is taken from
one place earlier on. -/
theorem IsCut.of_le_of_le (hd : ∀ i, r ≤ i → d i = 1) (hr : r + 1 < L) {a b c : ℕ}
    (ha : IsCut L d r v a) (hb : IsCut L d r v b) (hac : a ≤ c) (hcb : c ≤ b) :
    IsCut L d r v c := by
  obtain ⟨p, hp, hpa, hap⟩ := ha
  obtain ⟨q, hq, hqb, hbq⟩ := hb
  by_cases h1 : v (p r) * v (q (r + 1)) < 0
  · refine ⟨fun i => if i ≤ r then p i else q i, fun i hi => ?_, by simp; omega, by simp; omega⟩
    rcases lt_trichotomy i r with h | rfl | h
    · simpa [h.le, Nat.succ_le_of_lt h] using hp i hi
    · have := hd i le_rfl
      simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false]
      exact ⟨by omega, h1⟩
    · simpa [h.not_ge, show ¬ i + 1 ≤ r by omega] using hq i hi
  by_cases h2 : q r < c
  · exact ⟨q, hq, h2, by omega⟩
  have h3 : v (p r) * v (q r) < 0 := by
    have h4 := (hq r hr).2
    have h5 : v (p r) ≠ 0 := hp.ne_zero (by omega) (by omega)
    have h6 : v (q (r + 1)) ≠ 0 := hq.ne_zero (by omega) hr
    have h7 : 0 < v (p r) * v (q (r + 1)) := (not_lt.1 h1).lt_of_ne' (mul_ne_zero h5 h6)
    by_contra! h8
    nlinarith [mul_nonneg h8 (mul_self_nonneg (v (q (r + 1)))), mul_pos_of_neg_of_neg
      (neg_neg_of_pos h7) h4, mul_neg_of_pos_of_neg h7 h4]
  refine ⟨fun i => if i ≤ r then p i else q (i - 1), fun i hi => ?_, by simp; omega,
    by simp; omega⟩
  rcases lt_trichotomy i r with h | rfl | h
  · simpa [h.le, Nat.succ_le_of_lt h] using hp i hi
  · have := hd i le_rfl
    simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false, Nat.add_sub_cancel]
    exact ⟨by omega, h3⟩
  · have h4 := hq (i - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega), hd (i - 1) (by omega)] at h4
    simpa [h.not_ge, show ¬ i + 1 ≤ r by omega, hd i h.le] using h4

/-- A cut at a point is a cut at all points nearby. -/
theorem IsCut.eventually {X : Type*} [TopologicalSpace X] {v : X → ℕ → ℝ}
    (hv : ∀ i, Continuous fun x => v x i) {x : X} {c : ℕ} (h : IsCut L d r (v x) c) :
    ∀ᶠ y in 𝓝 x, IsCut L d r (v y) c := by
  obtain ⟨p, hp, hc⟩ := h
  have h1 : ∀ i ∈ range (L - 1), ∀ᶠ y in 𝓝 x, v y (p i) * v y (p (i + 1)) < 0 := fun i hi =>
    ((hv _).mul (hv _)).continuousAt.eventually_lt continuousAt_const
      (hp i (by have := mem_range.1 hi; omega)).2
  filter_upwards [(Filter.eventually_all_finset _).2 h1] with y hy
  exact ⟨p, fun i hi => ⟨(hp i hi).1, hy i (mem_range.2 (by omega))⟩, hc⟩

/-- **An even continuous choice of cuts.** If every point has a cut in the step `r`, there is an
even nonnegative continuous function whose integer part is a cut at every point. -/
theorem exists_even_cut {D : ℕ} {v : Sphere D → ℕ → ℝ} (hv : ∀ i, Continuous fun x => v x i)
    (hneg : ∀ x, v (-x) = -v x) (hd : ∀ i, r ≤ i → d i = 1) (hr : r + 1 < L)
    (h : ∀ x, ∃ c, IsCut L d r (v x) c) :
    ∃ c : Sphere D → ℝ, Continuous c ∧ (∀ x, c (-x) = c x) ∧ (∀ x, 0 ≤ c x) ∧
      ∀ x, IsCut L d r (v x) ⌊c x⌋₊ := by
  let t (x : Sphere D) : Set ℝ :=
    {y | ∃ a b : ℕ, IsCut L d r (v x) a ∧ IsCut L d r (v x) b ∧ (a : ℝ) ≤ y ∧ y ≤ b}
  have ht (x) : Convex ℝ (t x) := by
    refine Set.OrdConnected.convex ⟨fun y hy z hz w hw => ?_⟩
    obtain ⟨a, -, ha, -, hay, -⟩ := hy
    obtain ⟨-, b, -, hb, -, hzb⟩ := hz
    exact ⟨a, b, ha, hb, hay.trans hw.1, hw.2.trans hzb⟩
  have htneg (x) : t (-x) = t x := by
    have h1 (c) : IsCut L d r (v (-x)) c ↔ IsCut L d r (v x) c := by
      rw [hneg]
      exact ⟨fun h => by simpa using h.neg, fun h => h.neg⟩
    simp only [t, h1]
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const ht fun x => by
    obtain ⟨c, hc⟩ := h x
    exact ⟨c, (hc.eventually hv).mono fun y hy => ⟨c, c, hy, hy, le_rfl, le_rfl⟩⟩
  have hmem (x) : (g x + g (-x)) / 2 ∈ t x := by
    have h1 := ht x (hg x) (htneg x ▸ hg (-x)) (a := 1 / 2) (b := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h1
    convert h1 using 1
    ring
  refine ⟨fun x => (g x + g (-x)) / 2, by fun_prop, fun x => by simp [add_comm], fun x => ?_,
    fun x => ?_⟩
  · obtain ⟨a, -, -, -, hay, -⟩ := hmem x
    exact (Nat.cast_nonneg a).trans hay
  · obtain ⟨a, b, ha, hb, hay, hyb⟩ := hmem x
    exact ha.of_le_of_le hd hr hb (Nat.le_floor hay) (Nat.floor_le_of_le hyb)

/-! ### Insertion of zeros -/

/-- The part of the entry in place `i` that stays in its place for the cut `c`. -/
def stay (c : ℝ) (i : ℕ) : ℝ := max 0 (min 1 (c - i))

theorem stay_eq_one {c : ℝ} {i : ℕ} (h : (i : ℝ) + 1 ≤ c) : stay c i = 1 := by
  rw [stay, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem stay_eq_zero {c : ℝ} {i : ℕ} (h : c ≤ i) : stay c i = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem stay_lt_one {c : ℝ} {i : ℕ} (h : c < (i : ℝ) + 1) : stay c i < 1 :=
  max_lt zero_lt_one ((min_le_right _ _).trans_lt (by linarith))

/-- The insertion of `g` zeros into the sequence `v` at the real cut `c`. For an integer `c` the
entries in the places `i ≥ c` move to `i + g`; in between the insertions at the two neighbouring
integers are interpolated linearly. -/
def insertZeros (g : ℕ) (c : ℝ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  stay c i * v i + if g ≤ i then (1 - stay c (i - g)) * v (i - g) else 0

theorem insertZeros_neg (g : ℕ) (c : ℝ) (v : ℕ → ℝ) :
    insertZeros g c (-v) = -insertZeros g c v := by
  funext i
  simp only [insertZeros, Pi.neg_apply]
  split_ifs <;> ring

theorem insertZeros_eq_zero {g N : ℕ} {c : ℝ} (hv : ∀ i, N ≤ i → v i = 0) {i : ℕ}
    (hi : N + g ≤ i) : insertZeros g c v i = 0 := by
  simp [insertZeros, hv i (by omega), hv (i - g) (by omega)]

theorem continuous_insertZeros {X : Type*} [TopologicalSpace X] {v : X → ℕ → ℝ} {c : X → ℝ}
    (hv : ∀ i, Continuous fun x => v x i) (hc : Continuous c) (g i : ℕ) :
    Continuous fun x => insertZeros g (c x) (v x) i := by
  have h1 (j : ℕ) : Continuous fun x => stay (c x) j := by unfold stay; fun_prop
  unfold insertZeros
  split_ifs
  · exact ((h1 i).mul (hv i)).add ((continuous_const.sub (h1 _)).mul (hv _))
  · exact ((h1 i).mul (hv i)).add continuous_const

/-- An entry before the cut stays in its place. -/
theorem insertZeros_of_lt (g : ℕ) {c : ℝ} (hc : 0 ≤ c) {i : ℕ} (h : i < ⌊c⌋₊) :
    insertZeros g c v i = v i := by
  have h1 : (i : ℝ) + 1 ≤ c := by exact_mod_cast (Nat.le_floor_iff hc).1 h
  have h2 : ((i - g : ℕ) : ℝ) + 1 ≤ c := by
    have : ((i - g : ℕ) : ℝ) ≤ i := Nat.cast_le.2 (Nat.sub_le _ _)
    linarith
  simp [insertZeros, stay_eq_one h1, stay_eq_one h2]

/-- An entry after the cut moves by `g` places, up to a positive factor. -/
theorem insertZeros_of_le (g : ℕ) {c : ℝ} {i : ℕ} (h : ⌊c⌋₊ ≤ i) :
    ∃ θ : ℝ, 0 < θ ∧ insertZeros g c v (i + g) = θ * v i := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · refine ⟨1, one_pos, ?_⟩
    simp only [insertZeros, Nat.zero_le, ite_true, Nat.sub_zero, add_zero]
    ring
  · have h1 : c < (i : ℝ) + 1 := (Nat.lt_floor_add_one c).trans_le
      (add_le_add_left (Nat.cast_le.2 h) 1)
    have h2 : c ≤ ((i + g : ℕ) : ℝ) := h1.le.trans (by exact_mod_cast Nat.add_le_add_left hg i)
    refine ⟨1 - stay c i, sub_pos.2 (stay_lt_one h1), ?_⟩
    simp [insertZeros, stay_eq_zero h2]

/-- The insertion of `g` zeros at a cut in the step `r` makes this step longer by `g`. -/
theorem IsCut.exists_isAlternating_insertZeros {c : ℝ} (hc : 0 ≤ c) (hr : r + 1 < L) (hd : d r = 1)
    (h : IsCut L d r v ⌊c⌋₊) (g : ℕ) :
    ∃ q, IsAlternating L (Function.update d r (g + 1)) (insertZeros g c v) q := by
  obtain ⟨p, hp, hpr, hrp⟩ := h
  have h1 {i : ℕ} (hi : i ≤ r) : insertZeros g c v (p i) = v (p i) :=
    insertZeros_of_lt g hc ((hp.le hi (by omega)).trans_lt hpr)
  have h2 {i : ℕ} (hi : r + 1 ≤ i) (hiL : i < L) :
      ∃ θ : ℝ, 0 < θ ∧ insertZeros g c v (p i + g) = θ * v (p i) :=
    insertZeros_of_le g (hrp.trans (hp.le hi hiL))
  refine ⟨fun i => if i ≤ r then p i else p i + g, fun i hi => ?_⟩
  have h3 := hp i hi
  rcases lt_trichotomy i r with h | rfl | h
  · simp only [h.le, Nat.succ_le_of_lt h, ite_true, Function.update_of_ne h.ne, h1]
    exact h3
  · obtain ⟨θ, hθ, h4⟩ := h2 le_rfl hi
    simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false, Function.update_self, h1, h4]
    exact ⟨by omega, by nlinarith [mul_neg_of_pos_of_neg hθ h3.2]⟩
  · obtain ⟨θ, hθ, h4⟩ := h2 h (by omega)
    obtain ⟨η, hη, h5⟩ := h2 (i := i + 1) (by omega) hi
    simp only [h.not_ge, show ¬ i + 1 ≤ r by omega, ite_false, Function.update_of_ne h.ne', h4, h5]
    exact ⟨by omega, by nlinarith [mul_neg_of_pos_of_neg (mul_pos hθ hη) h3.2]⟩

/-! ### The odd map -/

/-- The values `(-1)ⁱ P(i)` for the polynomials `P` with coefficient vector on the sphere: the case
of steps of length one. -/
theorem exists_odd_map_alternating_one (D L : ℕ) :
    ∃ v : Sphere D → ℕ → ℝ, (∀ i, Continuous fun x => v x i) ∧ (∀ x, v (-x) = -v x) ∧
      (∀ x i, D + L ≤ i → v x i = 0) ∧ ∀ x, ∃ p, IsAlternating L (fun _ => 1) (v x) p := by
  let P (x : Sphere D) : Polynomial ℝ :=
    ∑ k : Fin (D + 1), Polynomial.C (x.val k) * Polynomial.X ^ (k : ℕ)
  have heval (x : Sphere D) (t : ℝ) : (P x).eval t = ∑ k, x.val k * t ^ (k : ℕ) := by
    simp [P, Polynomial.eval_finsetSum]
  have hdeg (x : Sphere D) : (P x).natDegree ≤ D :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 k.isLt)
  have hP0 (x : Sphere D) : P x ≠ 0 := by
    intro h
    refine sphere_coords_ne_zero x (funext fun j => ?_)
    have h2 : (P x).coeff j = x.val j := by
      rw [Polynomial.finsetSum_coeff, Fintype.sum_eq_single j]
      · simp
      · intro k hk
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with h
        · exact absurd (Fin.ext h.symm) hk
        · rfl
    rw [← h2, h, Polynomial.coeff_zero]
    rfl
  refine ⟨fun x i => if i < D + L then (-1) ^ i * (P x).eval (i : ℝ) else 0, fun i => ?_,
    fun x => funext fun i => ?_, fun x i hi => ite_eq_right hi.not_gt, fun x => ?_⟩
  · simp only [heval]
    split_ifs
    · fun_prop
    · exact continuous_const
  · simp only [heval, Pi.neg_apply]
    split_ifs
    · rw [← mul_neg, ← sum_neg_distrib]
      simp
    · simp
  · obtain ⟨S, hS, hS0, hSS, hcard⟩ := exists_alternating_signs (hP0 x) (D + L)
    have hL : L ≤ S.card := by have := hdeg x; omega
    let e := S.orderEmbOfFin rfl
    refine ⟨fun i => if h : i < S.card then e ⟨i, h⟩ else 0, fun i hi => ?_⟩
    have hi1 : i < S.card := by omega
    have hi2 : i + 1 < S.card := by omega
    have ha := S.orderEmbOfFin_mem rfl ⟨i, hi1⟩
    have hb := S.orderEmbOfFin_mem rfl ⟨i + 1, hi2⟩
    have hab : e ⟨i, hi1⟩ < e ⟨i + 1, hi2⟩ := e.lt_iff_lt.2 (Fin.lt_def.2 (Nat.lt_succ_self i))
    simp only [hi1, hi2, dite_true]
    refine ⟨hab, ?_⟩
    rw [ite_eq_left (hS _ ha), ite_eq_left (hS _ hb)]
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (mul_ne_zero (hS0 _ ha) (hS0 _ hb))
    obtain ⟨y, hy, h1, h2, -⟩ := hSS _ ha _ hb hab h
    obtain ⟨j, rfl⟩ : ∃ j, e j = y := by
      have : y ∈ Set.range (S.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hy
      exact this
    have h1' : i < j.val := e.lt_iff_lt.1 h1
    have h2' : j.val < i + 1 := e.lt_iff_lt.1 h2
    omega

/-- **An odd map with spread-out alternating signs.** For all `D` and `L ≥ 1` and all steps
`d i ≥ 1` there is an odd continuous map `v` from `S^D` to `ℝ^N`,
`N = D + L + ∑_{i < L - 1} (d i - 1)`, such that every `v x` has places `p 0, …, p (L - 1)` with
`p (i + 1) - p i ≥ d i` at which the signs alternate. The vectors are written as sequences that
vanish from the place `N` on. -/
theorem exists_odd_map_alternating (D : ℕ) {L : ℕ} (hL : 1 ≤ L) {d : ℕ → ℕ} (hd : ∀ i, 1 ≤ d i) :
    ∃ v : Sphere D → ℕ → ℝ, (∀ i, Continuous fun x => v x i) ∧ (∀ x, v (-x) = -v x) ∧
      (∀ x i, D + L + ∑ j ∈ range (L - 1), (d j - 1) ≤ i → v x i = 0) ∧
      ∀ x, ∃ p, IsAlternating L d (v x) p := by
  suffices H : ∀ r, r + 1 ≤ L → ∃ v : Sphere D → ℕ → ℝ, (∀ i, Continuous fun x => v x i) ∧
      (∀ x, v (-x) = -v x) ∧ (∀ x i, D + L + ∑ j ∈ range r, (d j - 1) ≤ i → v x i = 0) ∧
      ∀ x, ∃ p, IsAlternating L (fun i => if i < r then d i else 1) (v x) p by
    obtain ⟨v, h1, h2, h3, h4⟩ := H (L - 1) (by omega)
    refine ⟨v, h1, h2, h3, fun x => ?_⟩
    obtain ⟨p, hp⟩ := h4 x
    exact ⟨p, fun i hi => by simpa [show i < L - 1 by omega] using hp i hi⟩
  intro r
  induction r with
  | zero => simpa using fun _ => exists_odd_map_alternating_one D L
  | succ r ih =>
    intro hr
    obtain ⟨v, h1, h2, h3, h4⟩ := ih (by omega)
    set d' : ℕ → ℕ := fun i => if i < r then d i else 1 with hd'
    obtain ⟨c, hc, hce, hc0, hcut⟩ := exists_even_cut (L := L) (d := d') (r := r) h1 h2
      (fun i hi => ite_eq_right hi.not_gt) hr fun x => by
        obtain ⟨p, hp⟩ := h4 x
        have := (hp r hr).1
        simp only [hd', lt_irrefl, ite_false] at this
        exact ⟨p (r + 1), p, hp, by omega, le_rfl⟩
    refine ⟨fun x => insertZeros (d r - 1) (c x) (v x), fun i => continuous_insertZeros h1 hc _ i,
      fun x => ?_, fun x i hi => insertZeros_eq_zero (h3 x) ?_, fun x => ?_⟩
    · simp only [h2, hce, insertZeros_neg]
    · rw [sum_range_succ] at hi
      omega
    · obtain ⟨q, hq⟩ := (hcut x).exists_isAlternating_insertZeros (hc0 x) hr
        (by simp [hd']) (d r - 1)
      refine ⟨q, ?_⟩
      convert hq using 1
      funext i
      rcases eq_or_ne i r with rfl | h
      · simp [Nat.sub_add_cancel (hd i)]
      · simp only [Function.update_of_ne h, hd', show i < r + 1 ↔ i < r by omega]

end TopComb.StableVector
