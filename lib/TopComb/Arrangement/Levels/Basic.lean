module

public import TopComb.Arrangement.FaceCounts.LowestVertices

/-!
# The level of a point in an arrangement of hyperplanes

Let `f i` be finitely many affine forms on a vector space `V` over an ordered field, and let `u` be
a vector, the upward direction. The arrangement is nonvertical if no hyperplane is parallel to `u`.
The level of a point `x` is the number of the hyperplanes that lie strictly below `x`. The
hyperplanes through `x` are not counted. The hyperplane `f i = 0` lies strictly below `x` if and
only if `f i x` and the slope `(f i).linear u` have the same sign, so all points of a face have the
same level.

## Main definitions

* `AffineArrangement.IsNonvertical f u`: no hyperplane is parallel to `u`.
* `AffineArrangement.below f u x`: the indices of the hyperplanes strictly below `x`.
* `AffineArrangement.level f u x`: **the level of a point**, the number of these hyperplanes.
* `AffineArrangement.faceLevel f u σ`: **the level of a face** with the sign vector `σ`.
* `AffineArrangement.crossing f u x i`: the number `t` for which `x + t • u` lies on the
  hyperplane `f i = 0`.

## Main results

* `AffineArrangement.mem_below_iff_exists`: the geometric meaning of `below`.
* `AffineArrangement.level_eq_faceLevel`: the level is constant on faces.
* `AffineArrangement.level_le_faceLevel`, `AffineArrangement.faceLevel_le`: the levels of a face and
  of the points of its closure.
* `AffineArrangement.IsNonvertical.level_add_card_add_level`: the numbers of hyperplanes below,
  through and above a point have the sum `n`.
* `AffineArrangement.level_comp_val`: the level in a subfamily.
* `AffineArrangement.IsNonvertical.level_add_smul`: the level on a vertical line.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Sections 4.7 and 6.3.
-/

@[expose] public section

open Module
open scoped TopComb.SignVector

namespace TopComb.AffineArrangement

variable {ι K V : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  {f : ι → V →ᵃ[K] K} {u : V} {σ : ι → SignType} {x y : V} {i : ι}

/-! ### Nonvertical hyperplanes -/

omit [LinearOrder K] in
variable (f u) in
/-- **A nonvertical arrangement**: no hyperplane is parallel to the upward direction `u`, that is,
the linear part of every form is different from zero at `u`. -/
def IsNonvertical : Prop := ∀ i, (f i).linear u ≠ 0

omit [LinearOrder K] in
theorem IsNonvertical.neg (hu : IsNonvertical f u) : IsNonvertical f (-u) := fun i => by
  rw [map_neg]
  exact neg_ne_zero.2 (hu i)

omit [LinearOrder K] in
theorem IsNonvertical.comp {κ : Type*} (hu : IsNonvertical f u) (e : κ → ι) :
    IsNonvertical (f ∘ e) u := fun i => hu (e i)

/-- The number `t` for which the point `x + t • u` of the vertical line through `x` lies on the
hyperplane `f i = 0`, for a hyperplane that is not vertical. -/
def crossing (f : ι → V →ᵃ[K] K) (u x : V) (i : ι) : K := -f i x / (f i).linear u

omit [LinearOrder K] in
theorem IsNonvertical.apply_add_smul (hu : IsNonvertical f u) (x : V) (t : K) (i : ι) :
    f i (x + t • u) = (t - crossing f u x i) * (f i).linear u := by
  rw [map_add_smul, crossing, sub_mul, div_mul_cancel₀ _ (hu i)]
  ring

omit [LinearOrder K] in
/-- The vertical line through `x` meets the hyperplane `f i = 0` in one point. -/
theorem IsNonvertical.apply_add_smul_eq_zero_iff (hu : IsNonvertical f u) {t : K} :
    f i (x + t • u) = 0 ↔ t = crossing f u x i := by
  rw [hu.apply_add_smul, mul_eq_zero, or_iff_left (hu i), sub_eq_zero]

/-! ### Signs -/

theorem mul_pos_iff_sign [IsStrictOrderedRing K] {a b : K} :
    0 < a * b ↔ SignType.sign a ≠ 0 ∧ SignType.sign a = SignType.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · simp [mul_pos_of_neg_of_neg ha hb, sign_neg ha, sign_neg hb]
  · simp [ha.ne]
  · simp [(mul_neg_of_neg_of_pos ha hb).le, sign_neg ha, sign_pos hb, not_lt]
  · simp
  · simp
  · simp
  · simp [(mul_neg_of_pos_of_neg ha hb).le, sign_pos ha, sign_neg hb, not_lt]
  · simp [ha.ne']
  · simp [mul_pos ha hb, sign_pos ha, sign_pos hb]

/-! ### Levels -/

variable [Fintype ι]

/-- **The hyperplanes strictly below `x`**, with respect to the upward direction `u`: those for
which `f i x` and `(f i).linear u` have the same sign. See
`TopComb.AffineArrangement.mem_below_iff_exists` for the geometric meaning. -/
def below (f : ι → V →ᵃ[K] K) (u x : V) : Finset ι :=
  Finset.univ.filter fun i => 0 < f i x * (f i).linear u

/-- **The level of a point `x`** in an arrangement: the number of the hyperplanes that lie strictly
below `x`. The hyperplanes through `x` are not counted. -/
def level (f : ι → V →ᵃ[K] K) (u x : V) : ℕ := (below f u x).card

/-- **The level of a face** with the sign vector `σ`: the common level of its points, see
`TopComb.AffineArrangement.level_eq_faceLevel`. -/
def faceLevel (f : ι → V →ᵃ[K] K) (u : V) (σ : ι → SignType) : ℕ :=
  (Finset.univ.filter fun i => σ i ≠ 0 ∧ σ i = SignType.sign ((f i).linear u)).card

@[simp] theorem mem_below : i ∈ below f u x ↔ 0 < f i x * (f i).linear u := by simp [below]

theorem level_le_card : level f u x ≤ Fintype.card ι := Finset.card_le_univ _

theorem faceLevel_le_card : faceLevel f u σ ≤ Fintype.card ι := Finset.card_le_univ _

variable [IsStrictOrderedRing K]

/-- A hyperplane lies strictly below `x` if and only if it contains a point `x - t • u` with
`t > 0`. -/
theorem mem_below_iff_exists (hi : (f i).linear u ≠ 0) :
    i ∈ below f u x ↔ ∃ t > (0 : K), f i (x - t • u) = 0 := by
  have h1 : ∀ t : K, f i (x - t • u) = f i x - t * (f i).linear u := fun t => by
    rw [sub_eq_add_neg, ← neg_smul, map_add_smul]
    ring
  have h2 : 0 < (f i).linear u * (f i).linear u := mul_self_pos.2 hi
  rw [mem_below]
  constructor
  · refine fun h => ⟨f i x / (f i).linear u, ?_, ?_⟩
    · rw [← mul_div_mul_right _ _ hi]
      exact div_pos h h2
    · rw [h1, div_mul_cancel₀ _ hi, sub_self]
  · rintro ⟨t, ht, h⟩
    rw [h1, sub_eq_zero] at h
    rw [h, mul_assoc]
    exact mul_pos ht h2

theorem below_eq_filter_signVector : below f u x = Finset.univ.filter fun i =>
    signVector f x i ≠ 0 ∧ signVector f x i = SignType.sign ((f i).linear u) :=
  Finset.filter_congr fun _ _ => mul_pos_iff_sign

/-- **All points of a face have the same level.** -/
theorem level_eq_faceLevel : level f u x = faceLevel f u (signVector f x) := by
  rw [level, below_eq_filter_signVector, faceLevel]

theorem level_eq_of_mem_faceSet (hx : x ∈ faceSet f σ) : level f u x = faceLevel f u σ := by
  rw [level_eq_faceLevel, show signVector f x = σ from hx]

/-- The points of a closed face have at most the level of the face. -/
theorem level_le_faceLevel (hx : x ∈ closedFace f σ) : level f u x ≤ faceLevel f u σ := by
  rw [level, below_eq_filter_signVector, faceLevel]
  refine Finset.card_le_card fun i hi => ?_
  rw [Finset.mem_filter_univ] at hi ⊢
  have h1 := mem_closedFace_iff.1 hx i (mt signVector_eq_zero_iff.2 hi.1)
  rw [← h1]
  exact hi

/-- The level of a face exceeds the level of a point `x` of its closure at most by the number of the
hyperplanes through `x`. -/
theorem faceLevel_le (hx : x ∈ closedFace f σ) :
    faceLevel f u σ ≤ level f u x + (zeroIndices f x).card := by
  classical
  rw [level, below_eq_filter_signVector, faceLevel]
  refine (Finset.card_le_card fun i hi => ?_).trans (Finset.card_union_le _ _)
  rw [Finset.mem_filter_univ] at hi
  rw [Finset.mem_union, Finset.mem_filter_univ, mem_zeroIndices]
  by_cases h : f i x = 0
  · exact Or.inr h
  · have h1 := mem_closedFace_iff.1 hx i h
    rw [← h1] at hi
    exact Or.inl hi

omit [IsStrictOrderedRing K] in
theorem disjoint_zeroIndices_below : Disjoint (zeroIndices f x) (below f u x) := by
  rw [Finset.disjoint_left]
  intro i hi h
  rw [mem_zeroIndices] at hi
  rw [mem_below, hi, zero_mul] at h
  exact lt_irrefl _ h

omit [IsStrictOrderedRing K] in
theorem level_add_card_le : level f u x + (zeroIndices f x).card ≤ Fintype.card ι := by
  classical
  rw [level, add_comm, ← Finset.card_union_of_disjoint disjoint_zeroIndices_below]
  exact Finset.card_le_univ _

/-- **Below, through and above**: the hyperplanes strictly below `x`, through `x` and strictly above
`x` are all hyperplanes. The hyperplanes above `x` are those that lie below `x` with respect to
`-u`. -/
theorem IsNonvertical.level_add_card_add_level (hu : IsNonvertical f u) (x : V) :
    level f u x + (zeroIndices f x).card + level f (-u) x = Fintype.card ι := by
  classical
  have h1 : below f (-u) x = (zeroIndices f x ∪ below f u x)ᶜ := by
    ext i
    rw [Finset.mem_compl, Finset.mem_union, mem_zeroIndices, mem_below, mem_below, map_neg, mul_neg,
      neg_pos, not_or, not_lt]
    refine ⟨fun h => ⟨fun h0 => ?_, h.le⟩, fun h => lt_of_le_of_ne h.2 (mul_ne_zero h.1 (hu i))⟩
    rw [h0, zero_mul] at h
    exact lt_irrefl _ h
  have h2 := Finset.card_union_of_disjoint (disjoint_zeroIndices_below (f := f) (u := u) (x := x))
  have h3 := Finset.card_add_card_compl (zeroIndices f x ∪ below f u x)
  rw [← h1] at h3
  rw [level, level]
  omega

omit [IsStrictOrderedRing K] in
/-- **The level in a subfamily** `f i`, `i ∈ s`. -/
theorem level_comp_val [DecidableEq ι] (s : Finset ι) :
    level (fun i : s => f i) u x = (below f u x ∩ s).card := by
  rw [level, ← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext i
  simp only [Finset.mem_map, mem_below, Function.Embedding.subtype_apply, Subtype.exists,
    exists_and_left, exists_prop, Finset.mem_inter]
  constructor
  · rintro ⟨j, h, hj, rfl⟩
    exact ⟨h, hj⟩
  · exact fun h => ⟨i, h.1, h.2, rfl⟩

/-- Nonzero multiples of the forms do not change the level. -/
theorem level_smul {c : ι → K} (hc : ∀ i, c i ≠ 0) :
    level (fun i => c i • f i) u x = level f u x := by
  refine congrArg Finset.card (Finset.ext fun i => ?_)
  rw [mem_below, mem_below, smul_apply, smul_eq_mul, AffineMap.smul_linear, LinearMap.smul_apply,
    smul_eq_mul, show c i * f i x * (c i * (f i).linear u) =
      c i * c i * (f i x * (f i).linear u) by ring]
  exact mul_pos_iff_of_pos_left (mul_self_pos.2 (hc i))

/-- **The level on a vertical line**: the level of `x + t • u` is the number of the hyperplanes that
the line crosses before `t`. -/
theorem IsNonvertical.mem_below_add_smul (hu : IsNonvertical f u) {t : K} :
    i ∈ below f u (x + t • u) ↔ crossing f u x i < t := by
  rw [mem_below, hu.apply_add_smul, mul_assoc,
    mul_pos_iff_of_pos_right (mul_self_pos.2 (hu i)), sub_pos]

theorem IsNonvertical.level_add_smul (hu : IsNonvertical f u) (x : V) (t : K) :
    level f u (x + t • u) = (Finset.univ.filter fun i => crossing f u x i < t).card := by
  rw [level]
  congr 1
  ext i
  rw [hu.mem_below_add_smul, Finset.mem_filter_univ]

/-- The level does not decrease in the upward direction. -/
theorem IsNonvertical.level_mono (hu : IsNonvertical f u) (x : V) {s t : K} (h : s ≤ t) :
    level f u (x + s • u) ≤ level f u (x + t • u) :=
  Finset.card_le_card fun i hi => by
    rw [hu.mem_below_add_smul] at hi ⊢
    exact hi.trans_le h

/-- The points of level zero are the points of the closed face on which all forms have the sign
opposite to their slope. -/
theorem IsNonvertical.level_eq_zero_iff (hu : IsNonvertical f u) :
    level f u x = 0 ↔ x ∈ closedFace f fun i => -SignType.sign ((f i).linear u) := by
  rw [level, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, mem_closedFace_iff]
  refine forall_congr' fun i => ?_
  have h2 : SignType.sign ((f i).linear u) ≠ 0 := mt sign_eq_zero_iff.1 (hu i)
  rw [mem_below, mul_pos_iff_sign, not_and, ← sign_ne_zero (a := f i x)]
  refine forall_congr' fun h1 => ?_
  generalize SignType.sign (f i x) = a at *
  generalize SignType.sign ((f i).linear u) = b at *
  revert a b
  decide

end TopComb.AffineArrangement
