module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Set.Card
public import TopComb.Pseudolines.Basic

/-!
# Wiring diagrams

Let `X i j` be real numbers, symmetric in `i` and `j`, such that for `i < j < k` the number `X i k`
is strictly between `X i j` and `X j k` or the three numbers are equal. Then there is an arrangement
of pseudolines whose crossings have the abscissas `X i j`. An explicit example is the wiring
diagram: the height of the pseudoline `i` at `x` is the number of the pseudolines below it, except
for `|x - X i j| < ε`, where the heights of `i` and `j` change linearly. The formula is a sum over
all `j ≠ i` of the ramp function that increases from `0` to `1` in the interval
`[X i j - ε, X i j + ε]`, or of one minus this function.

Applied to the crossings of a given arrangement of pseudolines this shows that every arrangement is
affinely isomorphic to one that consists of polygonal lines. Before that the abscissas are changed
by small multiples of the heights of the crossings. In this way different crossings get different
abscissas.

## Main definitions

* `Pseudolines.wiringDiagram X ε`: the explicit arrangement.
* `Pseudolines.IsPiecewiseAffine h`: the graph of `h` is a polygonal line.

## Main results

* `Pseudolines.isPseudolineArrangement_wiringDiagram`, `Pseudolines.crossing_wiringDiagram`: the
  arrangement with prescribed abscissas of the crossings.
* `Pseudolines.exists_crossing_eq`: every crossing pattern belongs to an arrangement.
* `Pseudolines.exists_wiringDiagram`: **every arrangement of pseudolines is affinely isomorphic to a
  wiring diagram**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.2.
-/

@[expose] public section

noncomputable section

open Set Function

namespace TopComb.Pseudolines

variable {ι : Type*} {f : ι → ℝ → ℝ} {i j k : ι} {x ε : ℝ} {X : ι → ι → ℝ}

/-! ### The ramp function -/

/-- The ramp function: `0` for `t ≤ -ε`, `1` for `t ≥ ε`, and affine in between. -/
def ramp (ε t : ℝ) : ℝ := max 0 (min 1 (t / (2 * ε) + 1 / 2))

theorem ramp_nonneg (ε t : ℝ) : 0 ≤ ramp ε t := le_max_left _ _

theorem ramp_le_one (ε t : ℝ) : ramp ε t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem continuous_ramp (ε : ℝ) : Continuous (ramp ε) := by unfold ramp; fun_prop

theorem monotone_ramp (hε : 0 < ε) : Monotone (ramp ε) := fun s t h => by
  unfold ramp
  gcongr

theorem ramp_of_mem (hε : 0 < ε) {t : ℝ} (h1 : -ε ≤ t) (h2 : t ≤ ε) :
    ramp ε t = t / (2 * ε) + 1 / 2 := by
  have h3 : t / (2 * ε) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h4 : -(1 / 2) ≤ t / (2 * ε) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [ramp, min_eq_right (by linarith), max_eq_right (by linarith)]

theorem ramp_zero (hε : 0 < ε) : ramp ε 0 = 1 / 2 := by
  rw [ramp_of_mem hε (by linarith) hε.le, zero_div, zero_add]

theorem ramp_of_le (hε : 0 < ε) {t : ℝ} (h : t ≤ -ε) : ramp ε t = 0 := by
  refine le_antisymm ((monotone_ramp hε h).trans_eq ?_) (ramp_nonneg _ _)
  rw [ramp_of_mem hε le_rfl (by linarith)]
  field_simp
  norm_num

theorem ramp_of_ge (hε : 0 < ε) {t : ℝ} (h : ε ≤ t) : ramp ε t = 1 := by
  refine le_antisymm (ramp_le_one _ _) (le_of_eq_of_le ?_ (monotone_ramp hε h))
  rw [ramp_of_mem hε (by linarith) le_rfl]
  field_simp
  norm_num

theorem ramp_lt_half (hε : 0 < ε) {t : ℝ} (h : t < 0) : ramp ε t < 1 / 2 := by
  rcases le_total t (-ε) with h1 | h1
  · rw [ramp_of_le hε h1]; norm_num
  · rw [ramp_of_mem hε h1 (by linarith)]
    linarith [div_neg_of_neg_of_pos h (show 0 < 2 * ε by linarith)]

theorem half_lt_ramp (hε : 0 < ε) {t : ℝ} (h : 0 < t) : 1 / 2 < ramp ε t := by
  rcases le_total ε t with h1 | h1
  · rw [ramp_of_ge hε h1]; norm_num
  · rw [ramp_of_mem hε (by linarith) h1]
    linarith [div_pos h (show 0 < 2 * ε by linarith)]

/-! ### The arrangement with given crossings -/

section LinearOrder

variable [LinearOrder ι]

/-- The contribution of the pseudoline `j` to the height of the pseudoline `i`: it is `1` if `j` is
below `i` and `0` if `j` is above `i`, apart from a neighbourhood of the crossing. -/
def wiringTerm (X : ι → ι → ℝ) (ε : ℝ) (i j : ι) (x : ℝ) : ℝ :=
  if j < i then 1 - ramp ε (x - X i j) else if i < j then ramp ε (x - X i j) else 1 / 2

/-- **The wiring diagram** with crossings at `X i j`: the height of the pseudoline `i` is the number
of the pseudolines below it, except in the `ε`-neighbourhoods of the numbers `X i j`. -/
def wiringDiagram [Fintype ι] (X : ι → ι → ℝ) (ε : ℝ) (i : ι) (x : ℝ) : ℝ :=
  ∑ j, wiringTerm X ε i j x - 1 / 2

theorem wiringTerm_self : wiringTerm X ε i i x = 1 / 2 := by simp [wiringTerm]

theorem wiringTerm_of_lt (h : j < i) : wiringTerm X ε i j x = 1 - ramp ε (x - X i j) :=
  ite_eq_left h

theorem wiringTerm_of_gt (h : i < j) : wiringTerm X ε i j x = ramp ε (x - X i j) := by
  rw [wiringTerm, ite_eq_right h.not_gt, ite_eq_left h]

theorem continuous_wiringTerm (X : ι → ι → ℝ) (ε : ℝ) (i j : ι) :
    Continuous (wiringTerm X ε i j) := by
  have h := (continuous_ramp ε).comp (continuous_id.sub (continuous_const (y := X i j)))
  unfold wiringTerm
  split_ifs
  · exact continuous_const.sub h
  · exact h
  · exact continuous_const

theorem continuous_wiringDiagram [Fintype ι] (X : ι → ι → ℝ) (ε : ℝ) (i : ι) :
    Continuous (wiringDiagram X ε i) :=
  (continuous_finsetSum _ fun j _ => continuous_wiringTerm X ε i j).sub continuous_const

/-- The numbers `X i j` form a crossing pattern, and for `i < j < k` they are equal or have distance
at least `2 ε`. -/
private def Separated (X : ι → ι → ℝ) (ε : ℝ) : Prop :=
  ∀ i j k, i < j → j < k → (X i j + 2 * ε ≤ X i k ∧ X i k + 2 * ε ≤ X j k) ∨
    (X i j = X i k ∧ X i k = X j k) ∨ (X i k + 2 * ε ≤ X i j ∧ X j k + 2 * ε ≤ X i k)

private theorem wiringTerm_le (hε : 0 < ε) (hs : ∀ i j, X i j = X j i) (hX : Separated X ε)
    (hik : i < k) (hx : x ≤ X i k) (j : ι) : wiringTerm X ε i j x ≤ wiringTerm X ε k j x := by
  have hm := monotone_ramp hε
  rcases lt_trichotomy j i with h | rfl | h
  · rw [wiringTerm_of_lt h, wiringTerm_of_lt (h.trans hik), sub_le_sub_iff_left, hs k j, hs i j]
    rcases hX j i k h hik with h1 | h1 | h1
    · exact hm (by linarith)
    · rw [h1.1]
    · rw [ramp_of_le hε (by linarith)]
      exact ramp_nonneg _ _
  · rw [wiringTerm_self, wiringTerm_of_lt hik, hs k j]
    have := hm (show x - X j k ≤ 0 by linarith)
    rw [ramp_zero hε] at this
    linarith
  rcases lt_trichotomy j k with h' | rfl | h'
  · rw [wiringTerm_of_gt h, wiringTerm_of_lt h', hs k j]
    rcases hX i j k h h' with h1 | h1 | h1
    · rw [ramp_of_le hε (show x - X j k ≤ -ε by linarith), sub_zero]
      exact ramp_le_one _ _
    · have h2 := hm (show x - X j k ≤ 0 by linarith)
      have h3 := hm (show x - X i j ≤ 0 by linarith)
      rw [ramp_zero hε] at h2 h3
      linarith
    · rw [ramp_of_le hε (show x - X i j ≤ -ε by linarith)]
      exact sub_nonneg.2 (ramp_le_one _ _)
  · rw [wiringTerm_self, wiringTerm_of_gt hik]
    exact (hm (show x - X i j ≤ 0 by linarith)).trans_eq (ramp_zero hε)
  · rw [wiringTerm_of_gt h, wiringTerm_of_gt h']
    rcases hX i k j hik h' with h1 | h1 | h1
    · rw [ramp_of_le hε (show x - X i j ≤ -ε by linarith)]
      exact ramp_nonneg _ _
    · rw [h1.2]
    · exact hm (by linarith)

private theorem le_wiringTerm (hε : 0 < ε) (hs : ∀ i j, X i j = X j i) (hX : Separated X ε)
    (hik : i < k) (hx : X i k ≤ x) (j : ι) : wiringTerm X ε k j x ≤ wiringTerm X ε i j x := by
  have hm := monotone_ramp hε
  rcases lt_trichotomy j i with h | rfl | h
  · rw [wiringTerm_of_lt h, wiringTerm_of_lt (h.trans hik), sub_le_sub_iff_left, hs k j, hs i j]
    rcases hX j i k h hik with h1 | h1 | h1
    · rw [ramp_of_ge hε (show ε ≤ x - X j k by linarith)]
      exact ramp_le_one _ _
    · rw [h1.1]
    · exact hm (by linarith)
  · rw [wiringTerm_self, wiringTerm_of_lt hik, hs k j]
    have := hm (show 0 ≤ x - X j k by linarith)
    rw [ramp_zero hε] at this
    linarith
  rcases lt_trichotomy j k with h' | rfl | h'
  · rw [wiringTerm_of_gt h, wiringTerm_of_lt h', hs k j]
    rcases hX i j k h h' with h1 | h1 | h1
    · rw [ramp_of_ge hε (show ε ≤ x - X i j by linarith)]
      exact sub_le_self _ (ramp_nonneg _ _)
    · have h2 := hm (show 0 ≤ x - X j k by linarith)
      have h3 := hm (show 0 ≤ x - X i j by linarith)
      rw [ramp_zero hε] at h2 h3
      linarith
    · rw [ramp_of_ge hε (show ε ≤ x - X j k by linarith), sub_self]
      exact ramp_nonneg _ _
  · rw [wiringTerm_self, wiringTerm_of_gt hik]
    exact (ramp_zero hε).ge.trans (hm (show 0 ≤ x - X i j by linarith))
  · rw [wiringTerm_of_gt h, wiringTerm_of_gt h']
    rcases hX i k j hik h' with h1 | h1 | h1
    · exact hm (by linarith)
    · rw [h1.2]
    · rw [ramp_of_ge hε (show ε ≤ x - X i j by linarith)]
      exact ramp_le_one _ _

private theorem Separated.of_isCrossingPattern (h : IsCrossingPattern X)
    (hgap : ∀ i j k, i < j → j < k →
      (X i j ≠ X i k → 2 * ε ≤ |X i k - X i j|) ∧ (X i k ≠ X j k → 2 * ε ≤ |X j k - X i k|)) :
    Separated X ε := by
  intro i j k hij hjk
  obtain ⟨h1, h2⟩ := hgap i j k hij hjk
  rcases h i j k hij hjk with h3 | h3 | h3
  · have h4 := h1 h3.1.ne
    have h5 := h2 h3.2.ne
    rw [abs_of_pos (sub_pos.2 h3.1)] at h4
    rw [abs_of_pos (sub_pos.2 h3.2)] at h5
    exact .inl ⟨by linarith, by linarith⟩
  · exact .inr (.inl h3)
  · have h4 := h1 h3.1.ne'
    have h5 := h2 h3.2.ne'
    rw [abs_of_neg (sub_neg.2 h3.1)] at h4
    rw [abs_of_neg (sub_neg.2 h3.2)] at h5
    exact .inr (.inr ⟨by linarith, by linarith⟩)

variable [Fintype ι]

private theorem wiringDiagram_crosses (hε : 0 < ε) (hs : ∀ i j, X i j = X j i)
    (hX : Separated X ε) (hik : i < k) :
    wiringDiagram X ε i (X i k) = wiringDiagram X ε k (X i k) ∧
      (∀ y < X i k, wiringDiagram X ε i y < wiringDiagram X ε k y) ∧
      ∀ y, X i k < y → wiringDiagram X ε k y < wiringDiagram X ε i y := by
  refine ⟨le_antisymm ?_ ?_, fun y hy => ?_, fun y hy => ?_⟩
  · exact sub_le_sub_right (Finset.sum_le_sum fun j _ => wiringTerm_le hε hs hX hik le_rfl j) _
  · exact sub_le_sub_right (Finset.sum_le_sum fun j _ => le_wiringTerm hε hs hX hik le_rfl j) _
  · refine sub_lt_sub_right (Finset.sum_lt_sum
      (fun j _ => wiringTerm_le hε hs hX hik hy.le j) ⟨k, Finset.mem_univ _, ?_⟩) _
    rw [wiringTerm_self, wiringTerm_of_gt hik]
    exact ramp_lt_half hε (sub_neg.2 hy)
  · refine sub_lt_sub_right (Finset.sum_lt_sum
      (fun j _ => le_wiringTerm hε hs hX hik hy.le j) ⟨k, Finset.mem_univ _, ?_⟩) _
    rw [wiringTerm_self, wiringTerm_of_gt hik]
    exact half_lt_ramp hε (sub_pos.2 hy)

/-- **The arrangement with prescribed crossings.** If the numbers `X i j` form a crossing pattern
and the different ones among `X i j`, `X i k`, `X j k`, `i < j < k`, have distance at least `2 ε`,
then the wiring diagram is an arrangement of pseudolines. -/
theorem isPseudolineArrangement_wiringDiagram (hε : 0 < ε) (hs : ∀ i j, X i j = X j i)
    (hX : IsCrossingPattern X) (hgap : ∀ i j k, i < j → j < k →
      (X i j ≠ X i k → 2 * ε ≤ |X i k - X i j|) ∧ (X i k ≠ X j k → 2 * ε ≤ |X j k - X i k|)) :
    IsPseudolineArrangement (wiringDiagram X ε) :=
  ⟨continuous_wiringDiagram X ε, fun _ _ h =>
    ⟨_, wiringDiagram_crosses hε hs (.of_isCrossingPattern hX hgap) h⟩⟩

/-- The crossings of the wiring diagram have the given abscissas. -/
theorem crossing_wiringDiagram (hε : 0 < ε) (hs : ∀ i j, X i j = X j i)
    (hX : IsCrossingPattern X) (hgap : ∀ i j k, i < j → j < k →
      (X i j ≠ X i k → 2 * ε ≤ |X i k - X i j|) ∧ (X i k ≠ X j k → 2 * ε ≤ |X j k - X i k|))
    (hij : i ≠ j) : crossing (wiringDiagram X ε) i j = X i j := by
  have key : ∀ i j, i < j → crossing (wiringDiagram X ε) i j = X i j := fun i j h => by
    obtain ⟨h1, h2, h3⟩ := wiringDiagram_crosses hε hs (.of_isCrossingPattern hX hgap) h
    exact crossing_eq h1 h2 h3
  rcases hij.lt_or_gt with h | h
  · exact key i j h
  · rw [crossing_comm, key j i h, hs]

/-- Finitely many real numbers: the positive ones are bounded from below by a positive number. -/
theorem exists_pos_forall_le {κ : Type*} [Finite κ] (d : κ → ℝ) :
    ∃ ε > 0, ∀ a, 0 < d a → ε ≤ d a := by
  have := Fintype.ofFinite κ
  classical
  by_cases h : (Finset.univ.filter fun a => 0 < d a).Nonempty
  · obtain ⟨a, ha, h1⟩ := Finset.exists_min_image _ d h
    exact ⟨d a, (Finset.mem_filter.1 ha).2, fun b hb =>
      h1 b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)⟩
  · refine ⟨1, one_pos, fun a ha => absurd ⟨a, ?_⟩ h⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩

/-- **Every crossing pattern belongs to an arrangement of pseudolines.** -/
theorem exists_crossing_eq (hs : ∀ i j, X i j = X j i) (hX : IsCrossingPattern X) :
    ∃ f : ι → ℝ → ℝ, IsPseudolineArrangement f ∧ ∀ i j, i ≠ j → crossing f i j = X i j := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_le
    fun p : (ι × ι) × ι × ι => |X p.1.1 p.1.2 - X p.2.1 p.2.2|
  have h1 : ∀ a b c d, X a b ≠ X c d → 2 * (δ / 2) ≤ |X c d - X a b| := fun a b c d hne => by
    rw [mul_div_cancel₀ _ two_ne_zero, abs_sub_comm]
    exact h ((a, b), c, d) (abs_pos.2 (sub_ne_zero.2 hne))
  exact ⟨_, isPseudolineArrangement_wiringDiagram (half_pos hδ) hs hX fun i j k _ _ =>
    ⟨h1 _ _ _ _, h1 _ _ _ _⟩, fun i j hij => crossing_wiringDiagram (half_pos hδ) hs hX
      (fun i j k _ _ => ⟨h1 _ _ _ _, h1 _ _ _ _⟩) hij⟩

/-! ### The shape of the wiring diagram -/

/-- Away from its crossings the pseudoline `i` of the wiring diagram is horizontal. Its height is
the number of the pseudolines that are below it. -/
theorem wiringDiagram_eq_card (hε : 0 < ε) (hx : ∀ j, j ≠ i → ε ≤ |x - X i j|) :
    wiringDiagram X ε i x =
      (Finset.univ.filter fun j => (j < i ∧ x < X i j) ∨ (i < j ∧ X i j < x)).card := by
  have h1 : ∀ j, wiringTerm X ε i j x =
      (if (j < i ∧ x < X i j) ∨ (i < j ∧ X i j < x) then 1 else 0) +
        if j = i then 1 / 2 else 0 := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simp [wiringTerm]
    have h2 := hx j hj
    rcases le_total 0 (x - X i j) with h3 | h3
    · rw [abs_of_nonneg h3] at h2
      have h4 : X i j < x := by linarith
      rcases hj.lt_or_gt with h5 | h5
      · simp [wiringTerm_of_lt h5, ramp_of_ge hε h2, hj, h5.not_gt, h4.not_gt]
      · simp [wiringTerm_of_gt h5, ramp_of_ge hε h2, hj, h5, h4]
    · rw [abs_of_nonpos h3] at h2
      have h4 : x < X i j := by linarith
      have h6 : ramp ε (x - X i j) = 0 := ramp_of_le hε (by linarith)
      rcases hj.lt_or_gt with h5 | h5
      · simp [wiringTerm_of_lt h5, h6, hj, h5, h4]
      · simp [wiringTerm_of_gt h5, h6, hj, h5.not_gt, h4.not_gt]
  rw [wiringDiagram, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib]
  simp

omit [LinearOrder ι] [Fintype ι] in
/-- The graph of `h` is a polygonal line: there are finitely many points such that `h` is affine on
every closed interval that contains none of them in its interior. -/
def IsPiecewiseAffine (h : ℝ → ℝ) : Prop :=
  ∃ T : Finset ℝ, ∀ u v, (∀ t ∈ T, t ∉ Ioo u v) → ∃ a b, ∀ x ∈ Icc u v, h x = a * x + b

omit [Fintype ι] in
theorem isPiecewiseAffine_wiringTerm (hε : 0 < ε) (i j : ι) :
    IsPiecewiseAffine (wiringTerm X ε i j) := by
  have h : ∀ u v, (∀ t ∈ ({X i j - ε, X i j + ε} : Finset ℝ), t ∉ Ioo u v) →
      ∃ a b, ∀ x ∈ Icc u v, ramp ε (x - X i j) = a * x + b := by
    intro u v h
    have h1 := h (X i j - ε) (by simp)
    have h2 := h (X i j + ε) (by simp)
    rcases le_or_gt v (X i j - ε) with h3 | h3
    · exact ⟨0, 0, fun x hx => by rw [ramp_of_le hε (by linarith [hx.2])]; ring⟩
    have h4 : X i j - ε ≤ u := not_lt.1 fun h4 => h1 ⟨h4, h3⟩
    rcases le_or_gt (X i j + ε) u with h5 | h5
    · exact ⟨0, 1, fun x hx => by rw [ramp_of_ge hε (by linarith [hx.1])]; ring⟩
    have h6 : v ≤ X i j + ε := not_lt.1 fun h6 => h2 ⟨h5, h6⟩
    exact ⟨1 / (2 * ε), 1 / 2 - X i j / (2 * ε), fun x hx => by
      rw [ramp_of_mem hε (by linarith [hx.1]) (by linarith [hx.2])]; ring⟩
  refine ⟨{X i j - ε, X i j + ε}, fun u v huv => ?_⟩
  obtain ⟨a, b, hab⟩ := h u v huv
  rcases lt_trichotomy j i with h1 | rfl | h1
  · exact ⟨-a, 1 - b, fun x hx => by rw [wiringTerm_of_lt h1, hab x hx]; ring⟩
  · exact ⟨0, 1 / 2, fun x _ => by rw [wiringTerm_self]; ring⟩
  · exact ⟨a, b, fun x hx => by rw [wiringTerm_of_gt h1, hab x hx]⟩

/-- The pseudolines of the wiring diagram are polygonal lines. -/
theorem isPiecewiseAffine_wiringDiagram (hε : 0 < ε) (i : ι) :
    IsPiecewiseAffine (wiringDiagram X ε i) := by
  classical
  choose T hT using isPiecewiseAffine_wiringTerm (X := X) hε i
  refine ⟨Finset.univ.biUnion T, fun u v h => ?_⟩
  have h1 : ∀ j, ∃ a b, ∀ x ∈ Icc u v, wiringTerm X ε i j x = a * x + b := fun j =>
    hT j u v fun t ht => h t (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, ht⟩)
  choose a b hab using h1
  refine ⟨∑ j, a j, ∑ j, b j - 1 / 2, fun x hx => ?_⟩
  rw [wiringDiagram, Finset.sum_congr rfl fun j _ => hab j x hx, Finset.sum_add_distrib,
    Finset.sum_mul]
  ring

/-! ### Every arrangement is isomorphic to a wiring diagram -/

/-- Crossings with the same order on every triple: small multiples of the heights of the crossings
are added to the abscissas, so that different crossings get different abscissas. -/
private theorem exists_shifted_crossings (hf : IsPseudolineArrangement f) :
    ∃ X : ι → ι → ℝ, (∀ i j, X i j = X j i) ∧
      (∀ i j k l, crossing f i j < crossing f k l → X i j < X k l) ∧
      ∀ i j k l, X i j = X k l ↔
        crossing f i j = crossing f k l ∧ f i (crossing f i j) = f k (crossing f k l) := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_le
    fun p : (ι × ι) × ι × ι => crossing f p.1.1 p.1.2 - crossing f p.2.1 p.2.2
  obtain ⟨M, hM⟩ := (Set.finite_range fun p : ι × ι => |f p.1 (crossing f p.1 p.2)|).bddAbove
  have hM' : ∀ i j, |f i (crossing f i j)| ≤ M := fun i j => hM ⟨(i, j), rfl⟩
  have hM0 : 0 < 2 * |M| + 1 := by positivity
  set η := δ / (2 * |M| + 1) with hη
  have hη0 : 0 < η := div_pos hδ hM0
  have h1 : η * (2 * |M| + 1) = δ := div_mul_cancel₀ _ hM0.ne'
  have h2 : ∀ i j k l, crossing f i j < crossing f k l →
      crossing f i j + η * f i (crossing f i j) < crossing f k l + η * f k (crossing f k l) := by
    intro i j k l hlt
    have h3 : δ ≤ crossing f k l - crossing f i j := h ((k, l), i, j) (sub_pos.2 hlt)
    have h4 := abs_le.1 ((hM' i j).trans (le_abs_self M))
    have h5 := abs_le.1 ((hM' k l).trans (le_abs_self M))
    have h6 : η * f i (crossing f i j) ≤ η * |M| := mul_le_mul_of_nonneg_left h4.2 hη0.le
    have h7 : η * -|M| ≤ η * f k (crossing f k l) := mul_le_mul_of_nonneg_left h5.1 hη0.le
    linarith
  refine ⟨fun i j => crossing f i j + η * f i (crossing f i j), fun i j => ?_, h2,
    fun i j k l => ⟨fun he => ?_, fun he => ?_⟩⟩
  · rcases eq_or_ne i j with rfl | hij
    · rfl
    · have h3 : f i (crossing f i j) = f j (crossing f i j) := (hf.eq_iff hij).2 rfl
      dsimp only
      rw [h3, crossing_comm f j i]
  · dsimp only at he
    rcases lt_trichotomy (crossing f i j) (crossing f k l) with h3 | h3 | h3
    · exact absurd he (h2 _ _ _ _ h3).ne
    · refine ⟨h3, ?_⟩
      rw [h3] at he ⊢
      exact mul_left_cancel₀ hη0.ne' (add_left_cancel he)
    · exact absurd he (h2 _ _ _ _ h3).ne'
  · dsimp only
    rw [he.2, he.1]

/-- **Every arrangement of pseudolines is affinely isomorphic to a wiring diagram** `g`. The
pseudolines of `g` are polygonal lines. Outside the `ε`-neighbourhoods of its crossings a pseudoline
is horizontal, and its height is the number of the pseudolines below it. Different crossings have
different abscissas, and their neighbourhoods are disjoint. -/
theorem exists_wiringDiagram (hf : IsPseudolineArrangement f) :
    ∃ (g : ι → ℝ → ℝ) (ε : ℝ), 0 < ε ∧ IsPseudolineArrangement g ∧ AffinelyIsomorphic f g ∧
      (∀ i, IsPiecewiseAffine (g i)) ∧
      (∀ i x, (∀ j, j ≠ i → ε ≤ |x - crossing g i j|) →
        g i x = {j | g j x < g i x}.ncard) ∧
      (∀ i j k l, i ≠ j → k ≠ l → crossing g i j = crossing g k l →
        g i (crossing g i j) = g k (crossing g k l)) ∧
      ∀ i j k l, i ≠ j → k ≠ l → crossing g i j ≠ crossing g k l →
        2 * ε ≤ |crossing g i j - crossing g k l| := by
  obtain ⟨X, hs, hlt, heq⟩ := exists_shifted_crossings hf
  have heq' : ∀ i j k, i < j → j < k → crossing f i j = crossing f i k →
      crossing f i k = crossing f j k → X i j = X i k ∧ X i k = X j k := by
    intro i j k hij hjk h1 h2
    refine ⟨(heq _ _ _ _).2 ⟨h1, by rw [h1]⟩, (heq _ _ _ _).2 ⟨h2, ?_⟩⟩
    rw [← h2, ← h1]
    exact hf.apply_crossing hij
  have hX : IsCrossingPattern X := by
    intro i j k hij hjk
    rcases hf.isCrossingPattern i j k hij hjk with h | h | h
    · exact .inl ⟨hlt _ _ _ _ h.1, hlt _ _ _ _ h.2⟩
    · exact .inr (.inl (heq' i j k hij hjk h.1 h.2))
    · exact .inr (.inr ⟨hlt _ _ _ _ h.1, hlt _ _ _ _ h.2⟩)
  obtain ⟨δ, hδ, hgap⟩ := exists_pos_forall_le
    fun p : (ι × ι) × ι × ι => |X p.1.1 p.1.2 - X p.2.1 p.2.2|
  have hε := half_pos hδ
  have h1 : ∀ a b c d, X a b ≠ X c d → 2 * (δ / 2) ≤ |X a b - X c d| := fun a b c d hne => by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact hgap ((a, b), c, d) (abs_pos.2 (sub_ne_zero.2 hne))
  have h2 : ∀ i j k : ι, i < j → j < k → (X i j ≠ X i k → 2 * (δ / 2) ≤ |X i k - X i j|) ∧
      (X i k ≠ X j k → 2 * (δ / 2) ≤ |X j k - X i k|) := fun i j k _ _ =>
    ⟨fun h => h1 _ _ _ _ h.symm, fun h => h1 _ _ _ _ h.symm⟩
  have hg := isPseudolineArrangement_wiringDiagram hε hs hX h2
  have hc : ∀ i j, i ≠ j → crossing (wiringDiagram X (δ / 2)) i j = X i j := fun i j h =>
    crossing_wiringDiagram hε hs hX h2 h
  refine ⟨wiringDiagram X (δ / 2), δ / 2, hε, hg, ?_,
    isPiecewiseAffine_wiringDiagram hε, fun i x hx => ?_, fun i j k l hij hkl h => ?_,
    fun i j k l hij hkl h => ?_⟩
  · rw [affinelyIsomorphic_iff_tripleSign hf hg]
    intro i j k hij hjk
    rw [tripleSign, tripleSign, hc i j hij.ne, hc i k (hij.trans hjk).ne]
    rcases hf.isCrossingPattern i j k hij hjk with h | h | h
    · rw [sign_pos (sub_pos.2 h.1), sign_pos (sub_pos.2 (hlt _ _ _ _ h.1))]
    · rw [sub_eq_zero.2 h.1.symm, sub_eq_zero.2 (heq' i j k hij hjk h.1 h.2).1.symm]
    · rw [sign_neg (sub_neg.2 h.1), sign_neg (sub_neg.2 (hlt _ _ _ _ h.1))]
  · refine (wiringDiagram_eq_card hε fun j hj => hc i j hj.symm ▸ hx j hj).trans ?_
    rw [← Set.ncard_coe_finset]
    congr 2
    ext j
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
    rcases lt_trichotomy j i with h | rfl | h
    · rw [hg.lt_iff h, hc j i h.ne, hs j i]
      simp [h, h.not_gt]
    · simp
    · rw [hg.gt_iff h, hc i j h.ne]
      simp [h, h.not_gt]
  · rw [hc i j hij, hc k l hkl] at h
    rcases eq_or_ne i k with rfl | hik
    · rw [hc i j hij, hc i l hkl, h]
    · have h3 := (heq i j k l).1 h
      have h4 : crossing f i j = crossing f i k := (hf.eq_iff hik).1 (by rw [h3.2, h3.1])
      have h5 : X i j = X i k := (heq _ _ _ _).2 ⟨h4, by rw [h4]⟩
      rw [hc k l hkl, ← h, ← hc i j hij, hg.eq_iff hik, hc i j hij, hc i k hik, h5]
  · rw [hc i j hij, hc k l hkl] at h ⊢
    exact h1 _ _ _ _ h

end LinearOrder

end TopComb.Pseudolines
