module

public import TopComb.GraphAsymptotics.ContentGrowth
public import TopComb.GraphAsymptotics.PaddedContent

/-!
# Growth scales

The dimension of a space of configurations with labelled points is a function on the multisets of
labels. A growth scale is a rule for the comparison of such functions: a filter on the multisets,
and a sequence of functions with which the values are compared. The functions that are small for a
growth scale are closed under sums, smaller functions, extensions, and under the shift, which is the
sum over all ways to remove one label.

There are two growth scales. For the first one, the contents are the finite sets of labels, and the
functions are `k ^ d * k!`, where `k` is the number of labels. This scale is used for the Betti
numbers. For the second one, the contents are the multisets `paddedContent k α` for a fixed `α` and
growing `k`, and the functions are `k ^ (card α + d)`. This scale is used for the dimensions of the
invariants under the stabilizers of labellings, and thus for the multiplicities in characteristic
zero.

## Main definitions

* `TopComb.GraphAsymptotics.GrowthScale I`: the growth scales.
* `TopComb.GraphAsymptotics.GrowthScale.IsSmall d a`: the functions `a` with values in the natural
  numbers that are small for the exponent `d`.
* `TopComb.GraphAsymptotics.factorialScale I`, `TopComb.GraphAsymptotics.paddedScale`: the two
  growth scales.

## Main results

* `TopComb.GraphAsymptotics.GrowthScale.IsSmall.shift`: the shift preserves small functions.
* `TopComb.GraphAsymptotics.isSmall_factorialScale_iff`: the small functions for the first scale.
* `TopComb.GraphAsymptotics.isSmall_paddedScale_iff`: the small functions for the second scale.
* `TopComb.GraphAsymptotics.IsPaddedBounded.isSmall`: a padded bounded function with exponent `d` is
  small for the exponent `d`.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 4.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Multiset

namespace TopComb.GraphAsymptotics

variable {I : Type*} {d d' : ℕ}

/-! ### Growth scales -/

variable (I) in
/-- **A growth scale** on the multisets of labels: a filter and a sequence of functions `scale d`
that grows with `d`, such that the functions in `o(scale d)` are closed under the shift
`f ↦ (c ↦ ∑ f (c - l))`, where the sum is over the different labels `l` in `c`. -/
structure GrowthScale where
  /-- The filter. -/
  filter : Filter (Multiset I)
  /-- The function for the exponent `d`. -/
  scale : ℕ → Multiset I → ℝ
  scale_nonneg : ∀ d c, 0 ≤ scale d c
  isBigO_scale : ∀ {d d'}, d ≤ d' → scale d =O[filter] scale d'
  isLittleO_shift : ∀ [DecidableEq I] {d} {f : Multiset I → ℝ}, f =o[filter] scale d →
    (fun c => ∑ l ∈ c.toFinset, f (c.erase l)) =o[filter] scale d

namespace GrowthScale

variable (G : GrowthScale I)

/-- **The small functions** for a growth scale: the functions with values in the natural numbers
that lie in `o(scale d)`. -/
def IsSmall (d : ℕ) (a : Multiset I → ℕ) : Prop := (fun c => (a c : ℝ)) =o[G.filter] G.scale d

namespace IsSmall

variable {G} {a b : Multiset I → ℕ}

theorem mono (hb : G.IsSmall d b) (h : ∀ c, a c ≤ b c) : G.IsSmall d a :=
  (isBigO_of_le _ fun c => by simpa using h c).trans_isLittleO hb

theorem of_le (ha : G.IsSmall d a) (h : d ≤ d') : G.IsSmall d' a :=
  ha.trans_isBigO (G.isBigO_scale h)

theorem zero : G.IsSmall d fun _ => 0 := by
  simp [IsSmall]

theorem add (ha : G.IsSmall d a) (hb : G.IsSmall d b) : G.IsSmall d fun c => a c + b c :=
  (IsLittleO.add ha hb).congr_left fun c => by simp

theorem sum {ι : Type*} (s : Finset ι) {a : ι → Multiset I → ℕ} (h : ∀ i ∈ s, G.IsSmall d (a i)) :
    G.IsSmall d fun c => ∑ i ∈ s, a i c :=
  (IsLittleO.sum h).congr_left fun c => by simp

theorem const_mul (r : ℕ) (ha : G.IsSmall d a) : G.IsSmall d fun c => r * a c :=
  (IsLittleO.const_mul_left ha (r : ℝ)).congr_left fun c => by simp

/-- The shift of a small function is small. -/
theorem shift [DecidableEq I] (ha : G.IsSmall d a) :
    G.IsSmall d fun c => ∑ l ∈ c.toFinset, a (c.erase l) :=
  (G.isLittleO_shift ha).congr_left fun c => by simp

/-- The difference of two functions is small if the distance of the values is. -/
theorem isLittleO_sub {e : Multiset I → ℕ} (he : G.IsSmall d e) (h1 : ∀ c, a c ≤ b c + e c)
    (h2 : ∀ c, b c ≤ a c + e c) :
    (fun c => (a c : ℝ) - b c) =o[G.filter] G.scale d := by
  refine (isBigO_of_le _ fun c => ?_).trans_isLittleO he
  have h3 : (a c : ℝ) ≤ b c + e c := by exact_mod_cast h1 c
  have h4 : (b c : ℝ) ≤ a c + e c := by exact_mod_cast h2 c
  rw [Real.norm_natCast, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

end IsSmall

end GrowthScale

/-! ### The scale for sets of labels -/

variable (I) in
/-- **The growth scale for the Betti numbers**: the filter is given by the finite sets with many
labels, and the functions are `k ^ d * k!`, where `k` is the number of labels. -/
def factorialScale : GrowthScale I where
  filter := map Finset.val (contentFilter I)
  scale d c := growthScale d (card c)
  scale_nonneg _ _ := growthScale_nonneg _ _
  isBigO_scale h := isBigO_map.2 (isBigO_contentScale h)
  isLittleO_shift {_ _ f} h := isLittleO_map.2 <|
    (isLittleO_contentShift (φ := fun c => f c.val) (isLittleO_map.1 h)).congr_left fun c => by
      simp [contentShift_apply]

/-- A function on multisets is small for the scale `factorialScale` if and only if its restriction
to the finite sets is small. -/
theorem isSmall_factorialScale_iff {a : Multiset I → ℕ} :
    (factorialScale I).IsSmall d a ↔ IsSmall d fun c : Finset I => a c.val := isLittleO_map

/-! ### The scale for contents with many equal labels -/

/-- The filter of the multisets `paddedContent k α` for fixed `α` and growing `k`. A statement holds
eventually if for every `α` it holds for all large `k`. -/
def paddedFilter : Filter (Multiset ℕ) := ⨆ α, map (paddedContent · α) atTop

/-- The function with the value `k ^ (card α + d)` at `paddedContent k α` for `k ≥ card α`. -/
def paddedPower (d : ℕ) (c : Multiset ℕ) : ℝ := (card c : ℝ) ^ (card c - count 0 c + d)

theorem paddedPower_paddedContent {k : ℕ} {α : Multiset ℕ} (h : card α ≤ k) (d : ℕ) :
    paddedPower d (paddedContent k α) = (k : ℝ) ^ (card α + d) := by
  rw [paddedPower, card_paddedContent h, paddedContent, count_zero_padZeros, Nat.sub_sub_self h]

theorem eventually_paddedPower (d : ℕ) (α : Multiset ℕ) :
    (fun k => paddedPower d (paddedContent k α)) =ᶠ[atTop] fun k => (k : ℝ) ^ (card α + d) :=
  (eventually_ge_atTop (card α)).mono fun _ h => paddedPower_paddedContent h d

/-- A function on multisets lies in `o` of `paddedPower d` if and only if for every `α` its values
at `paddedContent k α` lie in `o(k ^ (card α + d))`. -/
theorem isLittleO_paddedPower_iff {f : Multiset ℕ → ℝ} :
    f =o[paddedFilter] paddedPower d ↔ ∀ α, (fun k => f (paddedContent k α)) =o[atTop]
      fun k : ℕ => (k : ℝ) ^ (card α + d) := by
  simp only [isLittleO_iff, paddedFilter, eventually_iSup, eventually_map]
  refine ⟨fun h α C hC => ?_, fun h C hC α => ?_⟩
  · filter_upwards [h hC α, eventually_paddedPower d α] with k h1 h2
    rwa [← h2]
  · filter_upwards [h α hC, eventually_paddedPower d α] with k h1 h2
    rwa [h2]

theorem isBigO_paddedPower (h : d ≤ d') : paddedPower d =O[paddedFilter] paddedPower d' := by
  refine IsBigO.of_bound 1 (eventually_iSup.2 fun α => eventually_map.2 ?_)
  filter_upwards [eventually_paddedPower d α, eventually_paddedPower d' α, eventually_ge_atTop 1]
    with k h1 h2 hk
  rw [h1, h2, one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_right₀ (mod_cast hk) (Nat.add_le_add_left h _)

/-- The values at `paddedContent k α`, as a function of the number of zeros. -/
theorem isLittleO_comp_paddedContent_iff {f : Multiset ℕ → ℝ} {α : Multiset ℕ} {e : ℕ} :
    (fun k => f (paddedContent k α)) =o[atTop] (fun k : ℕ => (k : ℝ) ^ e) ↔
      (fun j => f (padZeros j α)) =o[atTop] fun j : ℕ => (j : ℝ) ^ e := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine ((h.comp_tendsto (tendsto_add_atTop_nat (card α))).congr_left fun j => ?_).trans_isBigO
      ((isEquivalent_natCast_add (card α)).isBigO.pow e)
    simp [paddedContent]
  · exact (h.comp_tendsto (tendsto_sub_atTop_nat (card α))).trans_isBigO
      ((isEquivalent_natCast_sub (card α)).isBigO.pow e)

/-- The shift preserves the functions in `o` of `paddedPower d`. -/
theorem isLittleO_shift_paddedPower {f : Multiset ℕ → ℝ} (h : f =o[paddedFilter] paddedPower d) :
    (fun c => ∑ l ∈ c.toFinset, f (c.erase l)) =o[paddedFilter] paddedPower d := by
  simp only [isLittleO_paddedPower_iff, isLittleO_comp_paddedContent_iff (f := f)] at h
  rw [isLittleO_paddedPower_iff]
  intro α
  rw [isLittleO_comp_paddedContent_iff (f := fun c => ∑ l ∈ c.toFinset, f (c.erase l))]
  simp only [sum_toFinset_padZeros f]
  refine IsLittleO.add ?_ (IsLittleO.fun_sum fun l hl => (h (α.erase l)).trans_isBigO ?_)
  · refine (((h α).comp_tendsto (tendsto_sub_atTop_nat 1)).trans_isBigO
      ((isEquivalent_natCast_sub 1).isBigO.pow _)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ne_atTop 0] with j hj
    rw [ite_eq_right hj]
    rfl
  · refine IsBigO.of_bound 1 ((eventually_ge_atTop 1).mono fun j hj => ?_)
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ (mod_cast hj)
      (Nat.add_le_add_right (card_le_card (erase_le l α)) d)

/-- **The growth scale for the multiplicities in characteristic zero**: the filter is given by the
multisets `paddedContent k α` for fixed `α` and growing `k`, and the functions are
`k ^ (card α + d)`. -/
def paddedScale : GrowthScale ℕ where
  filter := paddedFilter
  scale := paddedPower
  scale_nonneg _ _ := by unfold paddedPower; positivity
  isBigO_scale := isBigO_paddedPower
  isLittleO_shift {inst _ _} h := by
    convert! isLittleO_shift_paddedPower h

/-- **The small functions for the second scale**: for every `α` the values at `paddedContent k α`
lie in `o(k ^ (card α + d))`. -/
theorem isSmall_paddedScale_iff {a : Multiset ℕ → ℕ} :
    paddedScale.IsSmall d a ↔ ∀ α, (fun k => (a (paddedContent k α) : ℝ)) =o[atTop]
      fun k : ℕ => (k : ℝ) ^ (card α + d) :=
  isLittleO_paddedPower_iff (f := fun c => (a c : ℝ))

/-! ### Bounded functions -/

/-- The number of ways to write `j` as an ordered sum of `e` natural numbers, for `e ≥ 1`. -/
theorem isEquivalent_multichoose (e : ℕ) : (fun j => ((e + 1).multichoose j : ℝ)) ~[atTop]
    fun j : ℕ => 1 / (e.factorial : ℝ) * (j : ℝ) ^ e := by
  have h1 := isEquivalent_wordTupleCount (m := e + 1) (Nat.le_add_left _ _)
  have h2 : (fun j : ℕ => (j.factorial : ℝ)⁻¹) ~[atTop] fun j => (j.factorial : ℝ)⁻¹ := .refl
  refine ((h2.mul h1).congr_left (.of_forall fun j => ?_)).congr_right (.of_forall fun j => ?_)
  · have := Nat.cast_ne_zero (R := ℝ) |>.2 j.factorial_ne_zero
    simp [wordTupleCount, this]
  · have := Nat.cast_ne_zero (R := ℝ) |>.2 j.factorial_ne_zero
    simp only [Pi.mul_apply, growthScale_apply, Nat.add_sub_cancel]
    field_simp

namespace IsPaddedBounded

variable {a : Multiset ℕ → ℕ}

/-- **The bound in terms of powers**: the values at `paddedContent k α` lie in `O(k ^ e)` for
`card α + d ≤ e + 1`. -/
theorem isBigO (ha : IsPaddedBounded d a) {α : Multiset ℕ} {e : ℕ} (h : card α + d ≤ e + 1) :
    (fun k => (a (paddedContent k α) : ℝ)) =O[atTop] fun k : ℕ => (k : ℝ) ^ e := by
  obtain ⟨C, hC⟩ := ha α
  have h1 : (fun j => (a (padZeros j α) : ℝ)) =O[atTop] fun j : ℕ => (j : ℝ) ^ e := by
    refine .trans (.of_bound C (.of_forall fun j => ?_))
      ((isEquivalent_multichoose e).isBigO.trans ((isBigO_refl _ _).const_mul_left _))
    rw [Real.norm_natCast, Real.norm_natCast]
    exact_mod_cast (hC j).trans (Nat.mul_le_mul_left _ (multichoose_le_multichoose_left h j))
  exact (h1.comp_tendsto (tendsto_sub_atTop_nat (card α))).trans
    ((isEquivalent_natCast_sub (card α)).isBigO.pow e)

/-- **A padded bounded function is small** for the same exponent. -/
theorem isSmall (ha : IsPaddedBounded d a) : paddedScale.IsSmall d a := by
  refine isSmall_paddedScale_iff.2 fun α => ?_
  rcases Nat.eq_zero_or_pos (card α + d) with h | h
  · obtain ⟨C, hC⟩ := ha α
    refine (isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (card α)] with k hk
    have h1 := hC (k - card α)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hk
    rw [h, show k - card α = j + 1 by omega, Nat.multichoose_zero_succ, mul_zero] at h1
    rw [paddedContent, show k - card α = j + 1 by omega, Nat.le_zero.1 h1, Nat.cast_zero]
  · exact (ha.isBigO (e := card α + d - 1) (by omega)).trans_isLittleO
      ((isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (by omega)).comp_tendsto
        tendsto_natCast_atTop_atTop)

end IsPaddedBounded

end TopComb.GraphAsymptotics
