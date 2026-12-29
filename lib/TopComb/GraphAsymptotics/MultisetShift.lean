module

public import TopComb.GraphAsymptotics.ContentCount
public import TopComb.GraphAsymptotics.GrowthScale

/-!
# The shift of functions on multisets of labels

The dimension of a space of configurations with labelled points is a function on the multisets of
labels. The shift `multisetShift f c = ∑ f (c - l)`, where the sum is over the different labels `l`
in `c`, is the effect on dimensions of the splitting of one labelled point. On the finite sets of
labels it is the operator `contentShift`.

This file treats the products of the operators `r w • multisetShift - 1` for the elements `w` of a
finite set, for any growth scale. The numbers `partCount m n c` are invariant under the shift up to
functions of smaller growth, for the scale of the contents with many equal labels. Hence the product
of the operators acts on them as the product of the numbers `r w - 1`.

## Main definitions

* `TopComb.GraphAsymptotics.multisetShift`: the shift.
* `TopComb.GraphAsymptotics.multisetShiftFactors`: the product of the operators
  `r w • multisetShift - 1`.

## Main results

* `TopComb.GraphAsymptotics.GrowthScale.isLittleO_multisetShiftFactors`: the product preserves the
  functions in `o(scale d)`.
* `TopComb.GraphAsymptotics.GrowthScale.isLittleO_sub_multisetShiftFactors_insert`: the induction
  step for one more factor.
* `TopComb.GraphAsymptotics.multisetShiftFactors_val`: the relation with `contentShiftFactors`.
* `TopComb.GraphAsymptotics.isLittleO_multisetShiftFactors_partCount_sub`: **the product of the
  operators acts on the numbers `partCount m n c` as a product of numbers**, up to functions of
  smaller growth.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 4.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Multiset Polynomial

namespace TopComb.GraphAsymptotics

variable {I : Type*} [DecidableEq I] {d : ℕ}

/-! ### The operators -/

/-- **The shift.** If `f c` is the dimension of a space attached to the content `c`, then
`multisetShift f c` is the dimension of the sum of these spaces over all ways to remove one label
from `c`. -/
def multisetShift : (Multiset I → ℝ) →ₗ[ℝ] Multiset I → ℝ where
  toFun f c := ∑ l ∈ c.toFinset, f (c.erase l)
  map_add' f g := by ext c; simp [Finset.sum_add_distrib]
  map_smul' r f := by ext c; simp [Finset.mul_sum]

theorem multisetShift_apply (f : Multiset I → ℝ) (c : Multiset I) :
    multisetShift f c = ∑ l ∈ c.toFinset, f (c.erase l) := rfl

theorem multisetShift_mono {f g : Multiset I → ℝ} (h : ∀ c, f c ≤ g c) (c : Multiset I) :
    multisetShift f c ≤ multisetShift g c := Finset.sum_le_sum fun _ _ => h _

/-- On the finite sets of labels the shift is the operator `contentShift`. -/
theorem multisetShift_val (f : Multiset I → ℝ) (c : Finset I) :
    multisetShift f c.val = contentShift (fun c => f c.val) c := by
  simp [multisetShift_apply, contentShift_apply]

variable {W : Type*} (r : W → ℝ) (s : Finset W)

/-- The product of the commuting operators `r w • multisetShift - 1` for `w ∈ s`, as a polynomial in
`multisetShift`. -/
def multisetShiftFactors : (Multiset I → ℝ) →ₗ[ℝ] Multiset I → ℝ :=
  aeval multisetShift (∏ w ∈ s, (C (r w) * X - 1))

@[simp] theorem multisetShiftFactors_empty (f : Multiset I → ℝ) :
    multisetShiftFactors r ∅ f = f := by
  simp [multisetShiftFactors]

/-- One more factor of the product. -/
theorem multisetShiftFactors_insert [DecidableEq W] {w : W} (hw : w ∉ s) (f : Multiset I → ℝ) :
    multisetShiftFactors r (insert w s) f =
      r w • multisetShift (multisetShiftFactors r s f) - multisetShiftFactors r s f := by
  rw [multisetShiftFactors, Finset.prod_insert hw, map_mul]
  simp [multisetShiftFactors, Algebra.smul_def]

/-- On the finite sets of labels the product is the operator `contentShiftFactors`. -/
theorem multisetShiftFactors_val (f : Multiset I → ℝ) (c : Finset I) :
    multisetShiftFactors r s f c.val = contentShiftFactors r s (fun c => f c.val) c := by
  classical
  suffices h : (fun c : Finset I => multisetShiftFactors r s f c.val) =
      contentShiftFactors r s fun c => f c.val from congrFun h c
  induction s using Finset.induction_on with
  | empty => simp
  | insert w s hw ih =>
    rw [contentShiftFactors_insert r s hw, ← ih, multisetShiftFactors_insert r s hw]
    ext c
    simp [multisetShift_val]

/-- On the finite sets of labels the product, applied to `partCount m n`, depends only on the number
of labels. -/
theorem multisetShiftFactors_partCount_val (m n : ℕ) (c : Finset I) :
    multisetShiftFactors r s (fun c => (partCount m n c : ℝ)) c.val =
      contentShiftFactors r s (fun c => (mapWordCount m n c.card : ℝ)) c := by
  rw [multisetShiftFactors_val]
  simp only [partCount_val]

/-! ### Growth -/

namespace GrowthScale

variable (G : GrowthScale I) {f g h : Multiset I → ℝ}

theorem isLittleO_multisetShift (hf : f =o[G.filter] G.scale d) :
    multisetShift f =o[G.filter] G.scale d := G.isLittleO_shift hf

theorem isLittleO_multisetShiftFactors (hf : f =o[G.filter] G.scale d) :
    multisetShiftFactors r s f =o[G.filter] G.scale d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hf
  | insert w s hw ih =>
    rw [multisetShiftFactors_insert r s hw]
    exact ((G.isLittleO_multisetShift ih).const_smul_left _).sub ih

/-- The induction step for one more factor: if `g` agrees with the product over `s`, applied to `f`,
up to `o(scale d)`, and if `h` agrees with `r w • multisetShift g - g` up to `o(scale d)`, then `h`
agrees with the product over `insert w s`. -/
theorem isLittleO_sub_multisetShiftFactors_insert [DecidableEq W] {w : W} (hw : w ∉ s)
    (h₁ : (g - multisetShiftFactors r s f) =o[G.filter] G.scale d)
    (h₂ : (h - (r w • multisetShift g - g)) =o[G.filter] G.scale d) :
    (h - multisetShiftFactors r (insert w s) f) =o[G.filter] G.scale d := by
  have h3 := h₂.add (((G.isLittleO_multisetShift h₁).const_smul_left (r w)).sub h₁)
  refine h3.congr_left fun c => ?_
  rw [multisetShiftFactors_insert r s hw, map_sub]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- If the shift of `f` agrees with `f` up to `o(scale d)`, then the product of the operators
`r w • multisetShift - 1` acts on `f` as the product of the numbers `r w - 1`. -/
theorem isLittleO_multisetShiftFactors_sub (hf : (multisetShift f - f) =o[G.filter] G.scale d) :
    (multisetShiftFactors r s f - (∏ w ∈ s, (r w - 1)) • f) =o[G.filter] G.scale d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [multisetShiftFactors_empty, Finset.prod_empty, one_smul, sub_self]
    exact isLittleO_zero _ _
  | insert w s hw ih =>
    have h1 := (((G.isLittleO_multisetShift ih).const_smul_left (r w)).sub ih).add
      (hf.const_smul_left (r w * ∏ w ∈ s, (r w - 1)))
    refine h1.congr_left fun c => ?_
    rw [multisetShiftFactors_insert r s hw, Finset.prod_insert hw, map_sub, map_smul]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

end GrowthScale

/-! ### Contents with many equal labels -/

/-- A function with a leading term `L α * k ^ (card α + d)` at the contents `paddedContent k α`
agrees with its shift up to functions of smaller growth: the removal of a label of `α` lowers the
exponent. -/
theorem isLittleO_multisetShift_sub_of_leading {f : Multiset ℕ → ℝ} {L : Multiset ℕ → ℝ}
    (hf : ∀ α, (fun k => f (paddedContent k α) - L α * (k : ℝ) ^ (card α + d)) =o[atTop]
      fun k : ℕ => (k : ℝ) ^ (card α + d)) :
    (multisetShift f - f) =o[paddedScale.filter] paddedScale.scale d := by
  have h1 : ∀ α, (fun j : ℕ => f (padZeros j α) - L α * (j : ℝ) ^ (card α + d)) =o[atTop]
      fun j : ℕ => (j : ℝ) ^ (card α + d) := fun α => by
    have h2 := ((hf α).comp_tendsto (tendsto_add_atTop_nat (card α))).trans_isBigO
      ((isEquivalent_natCast_add (card α)).isBigO.pow (card α + d))
    have h3 := (((isEquivalent_natCast_add (card α)).pow (card α + d)).isLittleO).const_mul_left
      (L α)
    refine (h2.add h3).congr_left fun j => ?_
    simp only [Function.comp_apply, paddedContent, Nat.add_sub_cancel, Pi.sub_apply, Pi.pow_apply]
    ring
  have h2 : ∀ α, (fun j : ℕ => f (padZeros j α)) =O[atTop] fun j : ℕ => (j : ℝ) ^ (card α + d) :=
    fun α => ((h1 α).isBigO.add ((isBigO_refl _ _).const_mul_left (L α))).congr_left fun j => by
      ring
  refine isLittleO_paddedPower_iff.2 fun α => ?_
  rw [isLittleO_comp_paddedContent_iff (f := multisetShift f - f)]
  have h3 : (fun j : ℕ => f (padZeros (j - 1) α) - f (padZeros j α)) =o[atTop]
      fun j : ℕ => (j : ℝ) ^ (card α + d) := by
    have h4 := ((h1 α).comp_tendsto (tendsto_sub_atTop_nat 1)).trans_isBigO
      ((isEquivalent_natCast_sub 1).isBigO.pow (card α + d))
    have h5 := (((isEquivalent_natCast_sub 1).pow (card α + d)).isLittleO).const_mul_left (L α)
    refine ((h4.add h5).sub (h1 α)).congr_left fun j => ?_
    simp only [Function.comp_apply, Pi.sub_apply, Pi.pow_apply]
    ring
  have h4 : ∀ l ∈ α.toFinset, (fun j : ℕ => f (padZeros j (α.erase l))) =o[atTop]
      fun j : ℕ => (j : ℝ) ^ (card α + d) := fun l hl => by
    refine (h2 _).trans_isLittleO
      ((isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) ?_).comp_tendsto tendsto_natCast_atTop_atTop)
    have := card_erase_lt_of_mem (mem_toFinset.1 hl)
    omega
  refine (h3.add (IsLittleO.fun_sum h4)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ne_atTop 0] with j hj
  rw [Pi.sub_apply, multisetShift_apply, sum_toFinset_padZeros f, ite_eq_right hj]
  ring

/-- **The operators on the numbers of tuples of sets and words.** For `m + n ≥ 1` the product of the
operators `r w • multisetShift - 1` acts on the numbers `partCount m n c` as the product of the
numbers `r w - 1`, up to `o(k ^ (card α + m + n - 1))` at the contents `paddedContent k α`. -/
theorem isLittleO_multisetShiftFactors_partCount_sub {m n : ℕ} (h : 1 ≤ m + n) :
    (multisetShiftFactors r s (fun c : Multiset ℕ => (partCount m n c : ℝ)) -
      (∏ w ∈ s, (r w - 1)) • fun c => (partCount m n c : ℝ)) =o[paddedScale.filter]
        paddedScale.scale (m + n - 1) :=
  paddedScale.isLittleO_multisetShiftFactors_sub r s
    (isLittleO_multisetShift_sub_of_leading fun α => isLittleO_partCount_sub h α)

end TopComb.GraphAsymptotics
