module

public import TauCeti.Topology.PathSpace.Moore.From

/-!
# The monoid of Moore paths in a topological monoid

For a topological monoid `B`, the Moore paths of `B` that start at `1` form a topological monoid
under the pointwise product, the length of a product being the maximum of the lengths.  The end
point is multiplicative.  For a loop `ω` and a path `γ` the pointwise products `ω γ` and `γ ω` are
both homotopic to the concatenation of `ω` and `γ`, by delaying `γ`; the homotopies preserve the
end points.

## Main definitions

* `TopComb.LoopHomology.instMonoidMoorePathFrom`: the pointwise product.
* `TopComb.LoopHomology.delayMul`, `TopComb.LoopHomology.mulDelay`: the product of a path and a
  second path delayed by a multiple of the length of the first, in both orders.
* `TopComb.LoopHomology.loopInclusion`: a Moore loop as a path.

## Main results

* `TopComb.LoopHomology.endpoint_mul`: the end point is multiplicative.
* `TopComb.LoopHomology.delayMul_one_eq_mulDelay_one`: with the full delay, the two orders agree
  if the first path is a loop.
* `TopComb.LoopHomology.delayMul_one_loopInclusion`: with the full delay, the product of a loop and
  a path is their concatenation.
-/

@[expose] public section

noncomputable section

open TauCeti Topology unitInterval
open scoped NNReal

namespace TopComb.LoopHomology

variable {B : Type*} [TopologicalSpace B] [Monoid B] [ContinuousMul B]

/-- The pointwise product of two Moore paths, after delaying the second one by `a` times the length
of the first, for `a ≤ 1`; the paths start at `1`. -/
def delayMulPath (a : I) (γ δ : MoorePathFrom B 1) : MoorePath B where
  toFun t := γ.toMoorePath t *
    δ.toMoorePath (t - unitInterval.toNNReal a * γ.toMoorePath.length)
  continuous_toFun := by fun_prop
  length := max γ.toMoorePath.length
    (δ.toMoorePath.length + unitInterval.toNNReal a * γ.toMoorePath.length)
  apply_of_length_le' t ht := by
    rw [γ.toMoorePath.apply_of_length_le ((le_max_left _ _).trans ht),
      γ.toMoorePath.apply_of_length_le (le_max_left _ _),
      δ.toMoorePath.apply_of_length_le (le_tsub_of_add_le_right ((le_max_right _ _).trans ht)),
      δ.toMoorePath.apply_of_length_le (le_tsub_of_add_le_right (le_max_right _ _))]

/-- The pointwise product in the opposite order: the delayed second path times the first one. -/
def mulDelayPath (a : I) (γ δ : MoorePathFrom B 1) : MoorePath B where
  toFun t := δ.toMoorePath (t - unitInterval.toNNReal a * γ.toMoorePath.length) *
    γ.toMoorePath t
  continuous_toFun := by fun_prop
  length := max γ.toMoorePath.length
    (δ.toMoorePath.length + unitInterval.toNNReal a * γ.toMoorePath.length)
  apply_of_length_le' t ht := by
    rw [γ.toMoorePath.apply_of_length_le ((le_max_left _ _).trans ht),
      γ.toMoorePath.apply_of_length_le (le_max_left _ _),
      δ.toMoorePath.apply_of_length_le (le_tsub_of_add_le_right ((le_max_right _ _).trans ht)),
      δ.toMoorePath.apply_of_length_le (le_tsub_of_add_le_right (le_max_right _ _))]

theorem length_delayMulPath (a : I) (γ δ : MoorePathFrom B 1) :
    (delayMulPath a γ δ).length = max γ.toMoorePath.length
      (δ.toMoorePath.length + unitInterval.toNNReal a * γ.toMoorePath.length) := rfl

theorem length_mulDelayPath (a : I) (γ δ : MoorePathFrom B 1) :
    (mulDelayPath a γ δ).length = max γ.toMoorePath.length
      (δ.toMoorePath.length + unitInterval.toNNReal a * γ.toMoorePath.length) := rfl

theorem delayMulPath_apply (a : I) (γ δ : MoorePathFrom B 1) (t : ℝ≥0) :
    delayMulPath a γ δ t = γ.toMoorePath t *
      δ.toMoorePath (t - unitInterval.toNNReal a * γ.toMoorePath.length) := rfl

theorem mulDelayPath_apply (a : I) (γ δ : MoorePathFrom B 1) (t : ℝ≥0) :
    mulDelayPath a γ δ t = δ.toMoorePath (t - unitInterval.toNNReal a * γ.toMoorePath.length) *
      γ.toMoorePath t := rfl

omit [ContinuousMul B] in
/-- The paths start at `1`. -/
theorem apply_zero (γ : MoorePathFrom B 1) : γ.toMoorePath 0 = 1 :=
  (MoorePath.source_def _).symm.trans γ.source

variable (B) in
/-- The product of a path with a second path delayed by a multiple of the length of the first. -/
def delayMul : C(I × (MoorePathFrom B 1 × MoorePathFrom B 1), MoorePathFrom B 1) where
  toFun p := ⟨delayMulPath p.1 p.2.1 p.2.2, by
    rw [MoorePath.source_def, delayMulPath_apply, zero_tsub, apply_zero, apply_zero, one_mul]⟩
  continuous_toFun := by
    refine (MoorePath.continuous_iff.2 ⟨?_, ?_⟩).subtype_mk _
    · simp only [delayMulPath]
      fun_prop
    · simp only [delayMulPath_apply]
      fun_prop

variable (B) in
/-- The product, in the opposite order, of a path with a second path delayed by a multiple of the
length of the first. -/
def mulDelay : C(I × (MoorePathFrom B 1 × MoorePathFrom B 1), MoorePathFrom B 1) where
  toFun p := ⟨mulDelayPath p.1 p.2.1 p.2.2, by
    rw [MoorePath.source_def, mulDelayPath_apply, zero_tsub, apply_zero, apply_zero, one_mul]⟩
  continuous_toFun := by
    refine (MoorePath.continuous_iff.2 ⟨?_, ?_⟩).subtype_mk _
    · simp only [mulDelayPath]
      fun_prop
    · simp only [mulDelayPath_apply]
      fun_prop

theorem toMoorePath_delayMul (p : I × (MoorePathFrom B 1 × MoorePathFrom B 1)) :
    (delayMul B p).toMoorePath = delayMulPath p.1 p.2.1 p.2.2 :=
  MoorePathFrom.toMoorePath_mk _ _

theorem toMoorePath_mulDelay (p : I × (MoorePathFrom B 1 × MoorePathFrom B 1)) :
    (mulDelay B p).toMoorePath = mulDelayPath p.1 p.2.1 p.2.2 :=
  MoorePathFrom.toMoorePath_mk _ _

/-- The end point of the delayed product is the product of the end points. -/
theorem endpoint_delayMul (a : I) (γ δ : MoorePathFrom B 1) :
    MoorePathFrom.endpoint B 1 (delayMul B (a, γ, δ)) =
      MoorePathFrom.endpoint B 1 γ * MoorePathFrom.endpoint B 1 δ := by
  simp only [MoorePathFrom.endpoint_apply, toMoorePath_delayMul]
  rw [MoorePath.target_def, delayMulPath_apply, length_delayMulPath,
    γ.toMoorePath.apply_of_length_le (le_max_left _ _),
    δ.toMoorePath.apply_of_length_le (le_tsub_of_add_le_right (le_max_right _ _))]

/-- The end point of the delayed product in the opposite order. -/
theorem endpoint_mulDelay (a : I) (γ δ : MoorePathFrom B 1) :
    MoorePathFrom.endpoint B 1 (mulDelay B (a, γ, δ)) =
      MoorePathFrom.endpoint B 1 δ * MoorePathFrom.endpoint B 1 γ := by
  simp only [MoorePathFrom.endpoint_apply, toMoorePath_mulDelay]
  rw [MoorePath.target_def, mulDelayPath_apply, length_mulDelayPath,
    γ.toMoorePath.apply_of_length_le (le_max_left _ _),
    δ.toMoorePath.apply_of_length_le (le_tsub_of_add_le_right (le_max_right _ _))]

/-- The pointwise product of Moore paths that start at `1`. -/
instance instMulMoorePathFrom : Mul (MoorePathFrom B 1) where
  mul γ δ := delayMul B (0, γ, δ)

theorem delayMul_zero (γ δ : MoorePathFrom B 1) : delayMul B (0, γ, δ) = γ * δ := rfl

@[simp]
theorem toMoorePath_mul_apply (γ δ : MoorePathFrom B 1) (t : ℝ≥0) :
    (γ * δ).toMoorePath t = γ.toMoorePath t * δ.toMoorePath t := by
  rw [← delayMul_zero, toMoorePath_delayMul, delayMulPath_apply]
  simp

@[simp]
theorem length_mul (γ δ : MoorePathFrom B 1) :
    (γ * δ).toMoorePath.length = max γ.toMoorePath.length δ.toMoorePath.length := by
  rw [← delayMul_zero, toMoorePath_delayMul]
  simp [delayMulPath]

theorem mulDelay_zero (γ δ : MoorePathFrom B 1) : mulDelay B (0, γ, δ) = δ * γ := by
  refine MoorePathFrom.ext (MoorePath.ext ?_ fun t ↦ ?_)
  · rw [toMoorePath_mulDelay, length_mul]
    simp [mulDelayPath, max_comm]
  · rw [toMoorePath_mulDelay, mulDelayPath_apply, toMoorePath_mul_apply]
    simp

/-- The Moore paths of a topological monoid that start at `1` form a monoid under the pointwise
product. -/
instance instMonoidMoorePathFrom : Monoid (MoorePathFrom B 1) where
  one := MoorePathFrom.refl B 1
  mul_assoc γ δ ε := MoorePathFrom.ext
    (MoorePath.ext (by simp [max_assoc]) fun t ↦ by simp [mul_assoc])
  one_mul γ := MoorePathFrom.ext <| by
    change (MoorePathFrom.refl B 1 * γ).toMoorePath = _
    exact MoorePath.ext (by simp) fun t ↦ by simp
  mul_one γ := MoorePathFrom.ext <| by
    change (γ * MoorePathFrom.refl B 1).toMoorePath = _
    exact MoorePath.ext (by simp) fun t ↦ by simp

theorem one_eq_refl : (1 : MoorePathFrom B 1) = MoorePathFrom.refl B 1 := rfl

instance : ContinuousMul (MoorePathFrom B 1) :=
  ⟨(delayMul B).continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- The end point is multiplicative. -/
@[simp]
theorem endpoint_mul (γ δ : MoorePathFrom B 1) :
    MoorePathFrom.endpoint B 1 (γ * δ) =
      MoorePathFrom.endpoint B 1 γ * MoorePathFrom.endpoint B 1 δ := by
  rw [← delayMul_zero, endpoint_delayMul]

@[simp]
theorem endpoint_one : MoorePathFrom.endpoint B 1 1 = 1 := by
  rw [one_eq_refl, MoorePathFrom.endpoint_apply]
  simp

/-- With the full delay, the products in the two orders agree if the first path is a loop. -/
theorem delayMul_one_eq_mulDelay_one {γ : MoorePathFrom B 1} (hγ : MoorePathFrom.endpoint B 1 γ = 1)
    (δ : MoorePathFrom B 1) : delayMul B (1, γ, δ) = mulDelay B (1, γ, δ) := by
  refine MoorePathFrom.ext (MoorePath.ext
    (by rw [toMoorePath_delayMul, toMoorePath_mulDelay]; rfl) fun t ↦ ?_)
  rw [toMoorePath_delayMul, toMoorePath_mulDelay, delayMulPath_apply, mulDelayPath_apply]
  rw [unitInterval.toNNReal_one, one_mul]
  rcases le_total t γ.toMoorePath.length with ht | ht
  · rw [tsub_eq_zero_of_le ht, apply_zero, one_mul, mul_one]
  · rw [γ.toMoorePath.apply_of_length_le ht, ← MoorePathFrom.endpoint_apply, hγ, one_mul, mul_one]

variable (B) in
/-- A Moore loop at `1`, as a Moore path that starts at `1`. -/
def loopInclusion : C(MooreLoopSpace B 1, MoorePathFrom B 1) where
  toFun ω := ⟨ω.toMoorePath, ω.source_eq⟩
  continuous_toFun := (MooreLoopSpace.continuous_toMoorePath).subtype_mk _

omit [ContinuousMul B] in
@[simp]
theorem toMoorePath_loopInclusion (ω : MooreLoopSpace B 1) :
    (loopInclusion B ω).toMoorePath = ω.toMoorePath :=
  MoorePathFrom.toMoorePath_mk _ _

omit [ContinuousMul B] in
@[simp]
theorem endpoint_loopInclusion (ω : MooreLoopSpace B 1) :
    MoorePathFrom.endpoint B 1 (loopInclusion B ω) = 1 := by
  rw [MoorePathFrom.endpoint_apply]
  simp

/-- With the full delay, the product of a loop and a path is their concatenation. -/
theorem delayMul_one_loopInclusion (ω : MooreLoopSpace B 1) (γ : MoorePathFrom B 1) :
    delayMul B (1, loopInclusion B ω, γ) = ω • γ := by
  rw [MoorePathFrom.smul_eq_leftAct]
  refine MoorePathFrom.ext (MoorePath.ext ?_ fun t ↦ ?_)
  · rw [toMoorePath_delayMul]
    simp [delayMulPath, add_comm]
  · rw [toMoorePath_delayMul, delayMulPath_apply, MoorePathFrom.toMoorePath_leftAct]
    rw [unitInterval.toNNReal_one, one_mul, toMoorePath_loopInclusion]
    rcases le_total t ω.toMoorePath.length with ht | ht
    · rw [tsub_eq_zero_of_le ht, apply_zero, mul_one, MoorePath.trans_apply_of_le _ _ _ ht]
    · rw [MoorePath.trans_apply_of_length_le _ _ _ ht, ω.toMoorePath.apply_of_length_le ht]
      simp

end TopComb.LoopHomology
