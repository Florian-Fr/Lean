module

public import PaperLib.Geometry.Convex.Tverberg
public import TopComb.CenterTransversal.Measures
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Centerpoints and center transversals of finite sets

* `TopComb.exists_affineSubspace_forall_card_le`: **the center transversal theorem for finite
  families of points**: for at most `r + 1` families in a real vector space of dimension `r + m`
  there is an affine subspace of dimension `r` such that every closed halfspace that contains it has
  at least the part `1/(m + 1)` of each family. It follows from the theorem for measures, applied to
  the sums of the point masses.
* `TopComb.IsAlphaCenterpoint α X x`: every closed halfspace that contains `x` has at least `α |X|`
  points of the finite set `X`. Centerpoints are the case `α = 1/(d + 1)`.
* `TopComb.isAlphaCenterpoint_iff_forall_open`: the form with open halfspaces that have more than
  `(1 - α) |X|` points.
* `TopComb.isAlphaCenterpoint_iff_isCenterpoint`: comparison with `Convex.IsCenterpoint` for
  indexed families.
* `TopComb.exists_isAlphaCenterpoint`: **every finite set has a centerpoint**.
* `TopComb.not_isAlphaCenterpoint_of_affineIndependent`: for `α > 1/(d + 1)` the vertices of a
  simplex have no `α`-centerpoint.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 1.4.
* R. T. Živaljević and S. T. Vrećica, *An extension of the ham sandwich theorem*, Bull. London Math.
  Soc. 22 (1990), 183–186.
-/

@[expose] public section

open Finset Module MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace TopComb

/-! ### Center transversals -/

section Transversal

variable {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype κ]

/-- **The center transversal theorem for finite families of points.** For at most `r + 1` finite
families in a real vector space of dimension `r + m` there is an affine subspace of dimension `r`
such that every closed halfspace that contains it has at least the part `1/(m + 1)` of each
family. -/
theorem exists_affineSubspace_forall_card_le {r m : ℕ} (hE : finrank ℝ E = r + m)
    (h : Fintype.card κ ≤ r + 1) {ι : κ → Type*} [∀ k, Fintype (ι k)] (p : ∀ k, ι k → E) :
    ∃ A : AffineSubspace ℝ E, (A : Set E).Nonempty ∧ finrank ℝ A.direction = r ∧
      ∀ k, ∀ (φ : E →ₗ[ℝ] ℝ) (a : ℝ), (∀ x ∈ A, a ≤ φ x) →
        Fintype.card (ι k) ≤ (m + 1) * #{i | a ≤ φ (p k i)} := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : κ → Measure E := fun k => ∑ i, Measure.dirac (p k i)
  have hμ : ∀ k (S : Set E) [DecidablePred (· ∈ S)], MeasurableSet S →
      μ k S = #{i | p k i ∈ S} := by
    intro k S _ hS
    simp only [μ, sum_apply, Measure.dirac_apply' _ hS, card_filter,
      Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : p k i ∈ S <;> simp [hi]
  obtain ⟨A, h1, h2, h3⟩ := CenterTransversal.exists_affineSubspace hE h μ
  refine ⟨A, h1, h2, fun k φ a ha => ?_⟩
  have h4 := h3 k φ.toContinuousLinearMap a ha
  have hS : MeasurableSet {x | a ≤ φ.toContinuousLinearMap x} :=
    measurableSet_le measurable_const φ.toContinuousLinearMap.continuous.measurable
  classical
  rw [hμ k _ hS, hμ k _ MeasurableSet.univ,
    ENNReal.div_le_iff_le_mul (.inl (by simp)) (.inl (by finiteness))] at h4
  have h5 : ((Fintype.card (ι k) : ℕ) : ℝ≥0∞) ≤ ((#{i | a ≤ φ (p k i)} * (m + 1) : ℕ) : ℝ≥0∞) := by
    push_cast
    rw [← card_univ]
    convert h4 using 3
    · simp
    · simp only [Set.mem_ofPred_eq, LinearMap.coe_toContinuousLinearMap']
      congr
  rw [mul_comm]
  exact_mod_cast h5

end Transversal

/-! ### Centerpoints -/

section Centerpoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α : ℝ} {X : Finset E} {x : E}

/-- The point `x` is an `α`-centerpoint of the finite set `X` if every closed halfspace
`{y | b ≤ ⟪a, y⟫}`, `a ≠ 0`, that contains `x` contains at least `α |X|` points of `X`. The
centerpoints of a finite set of `ℝ^d` are the `α`-centerpoints for `α = 1/(d + 1)`. -/
def IsAlphaCenterpoint (α : ℝ) (X : Finset E) (x : E) : Prop :=
  ∀ a : E, a ≠ 0 → ∀ b : ℝ, b ≤ ⟪a, x⟫ → α * #X ≤ #{y ∈ X | b ≤ ⟪a, y⟫}

/-- It is enough to consider the halfspaces with `x` on the boundary. -/
theorem isAlphaCenterpoint_iff_forall_boundary :
    IsAlphaCenterpoint α X x ↔ ∀ a : E, a ≠ 0 → α * #X ≤ #{y ∈ X | ⟪a, x⟫ ≤ ⟪a, y⟫} := by
  refine ⟨fun h a ha => h a ha _ le_rfl, fun h a ha b hb => (h a ha).trans ?_⟩
  exact_mod_cast card_le_card (monotone_filter_right _ fun y _ hy => hb.trans hy)

/-- **Centerpoints by open halfspaces**: `x` is an `α`-centerpoint of `X` if and only if `x` belongs
to every open halfspace that contains more than `(1 - α) |X|` points of `X`. -/
theorem isAlphaCenterpoint_iff_forall_open : IsAlphaCenterpoint α X x ↔
    ∀ a : E, a ≠ 0 → ∀ b : ℝ, (1 - α) * #X < #{y ∈ X | b < ⟪a, y⟫} → b < ⟪a, x⟫ := by
  have key : ∀ (a : E) (b : ℝ),
      (#{y ∈ X | -b ≤ ⟪-a, y⟫} : ℝ) + #{y ∈ X | b < ⟪a, y⟫} = #X := by
    intro a b
    have h : ({y ∈ X | -b ≤ ⟪-a, y⟫} : Finset E) = {y ∈ X | ¬ b < ⟪a, y⟫} := by
      refine filter_congr fun y _ => ?_
      rw [inner_neg_left, neg_le_neg_iff, not_lt]
    rw [h, add_comm]
    exact_mod_cast card_filter_add_card_filter_not (s := X) fun y => b < ⟪a, y⟫
  constructor
  · intro h a ha b hb
    by_contra hx
    have h1 := h (-a) (neg_ne_zero.2 ha) (-b) (by rw [inner_neg_left]; linarith)
    linarith [key a b]
  · intro h a ha b hb
    by_contra hx
    have h1 := h (-a) (neg_ne_zero.2 ha) (-b)
    have h2 := key (-a) (-b)
    rw [neg_neg, neg_neg] at h2
    have h3 := h1 (by linarith)
    rw [inner_neg_left] at h3
    linarith

/-- The centerpoints of a finite set are the centerpoints of the family of its points. -/
theorem isAlphaCenterpoint_iff_isCenterpoint [FiniteDimensional ℝ E] :
    IsAlphaCenterpoint (1 / (finrank ℝ E + 1)) X x ↔
      Convex.IsCenterpoint ((↑) : X → E) x := by
  have hd : (0 : ℝ) < finrank ℝ E + 1 := by positivity
  have hcard : ∀ a : E, #{i : X | ⟪a, x⟫ ≤ ⟪a, (i : E)⟫} = #{y ∈ X | ⟪a, x⟫ ≤ ⟪a, y⟫} := by
    intro a
    rw [← card_map (Function.Embedding.subtype (· ∈ X))]
    congr 1
    ext y
    simp [and_comm]
  have hiff : ∀ a : E, 1 / (finrank ℝ E + 1 : ℝ) * #X ≤ #{y ∈ X | ⟪a, x⟫ ≤ ⟪a, y⟫} ↔
      #X ≤ (finrank ℝ E + 1) * #{y ∈ X | ⟪a, x⟫ ≤ ⟪a, y⟫} := by
    intro a
    rw [one_div, inv_mul_le_iff₀ hd]
    exact_mod_cast Iff.rfl
  rw [isAlphaCenterpoint_iff_forall_boundary, Convex.isCenterpoint_iff_card_filter]
  constructor
  · intro h φ
    let a : E := (InnerProductSpace.toDual ℝ E).symm φ.toContinuousLinearMap
    have ha : ∀ y, φ y = ⟪a, y⟫ := fun y => by simp [a]
    rw [Fintype.card_coe]
    simp only [ha]
    rw [hcard]
    by_cases h0 : a = 0
    · simp only [h0, inner_zero_left, le_refl, filter_true]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    · exact (hiff a).1 (h a h0)
  · intro h a _
    have h1 := h (innerₗ E a)
    rw [Fintype.card_coe] at h1
    refine (hiff a).2 (h1.trans_eq ?_)
    rw [← hcard]
    congr

/-- **The centerpoint theorem**: every finite set `X` of a Euclidean space of dimension `d` has a
centerpoint, that is, a point `x` such that every closed halfspace that contains `x` has at least
`|X|/(d + 1)` points of `X`. If `X` is not empty, `x` can be chosen in the convex hull of `X`. -/
theorem exists_isAlphaCenterpoint [FiniteDimensional ℝ E] (X : Finset E) :
    ∃ x, IsAlphaCenterpoint (1 / (finrank ℝ E + 1)) X x ∧
      (X.Nonempty → x ∈ convexHull ℝ (X : Set E)) := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · exact ⟨0, by simp [IsAlphaCenterpoint], by simp⟩
  · have := hX.to_subtype
    obtain ⟨c, hc, h⟩ := Convex.exists_mem_convexHull_isCenterpoint ((↑) : X → E)
    exact ⟨c, isAlphaCenterpoint_iff_isCenterpoint.2 h, fun _ => by simpa using hc⟩

/-- A smaller part of the points gives a weaker condition. -/
theorem IsAlphaCenterpoint.anti {β : ℝ} (h : IsAlphaCenterpoint α X x) (hβ : β ≤ α) :
    IsAlphaCenterpoint β X x := fun a ha b hb =>
  (mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg _)).trans (h a ha b hb)

/-- **The part `1/(d + 1)` is best possible**: for `α > 1/(d + 1)` a set of `d + 1` affinely
independent points of a Euclidean space of dimension `d ≥ 1` has no `α`-centerpoint. -/
theorem not_isAlphaCenterpoint_of_affineIndependent [FiniteDimensional ℝ E] [Nontrivial E]
    (hX : AffineIndependent ℝ ((↑) : X → E)) (hcard : #X = finrank ℝ E + 1)
    (hα : 1 / (finrank ℝ E + 1 : ℝ) < α) (x : E) : ¬ IsAlphaCenterpoint α X x := by
  classical
  intro h
  have hd : (0 : ℝ) < finrank ℝ E + 1 := by positivity
  let B : AffineBasis X ℝ E := ⟨(↑), hX, by
    refine hX.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 ?_
    rw [Fintype.card_coe, hcard]⟩
  -- some barycentric coordinate of `x` is positive
  obtain ⟨i, hi⟩ : ∃ i, 0 < B.coord i x := by
    by_contra! hneg
    have := B.sum_coord_apply_eq_one x
    linarith [sum_nonpos fun i (_ : i ∈ univ) => hneg i]
  let φ : E →ₗ[ℝ] ℝ := (B.coord i).linear
  let a : E := (InnerProductSpace.toDual ℝ E).symm φ.toContinuousLinearMap
  have ha : ∀ y z, B.coord i y - B.coord i z = ⟪a, y⟫ - ⟪a, z⟫ := fun y z => by
    rw [← inner_sub_right]
    have := (B.coord i).linear_apply_vsub y z
    simp only [vsub_eq_sub] at this
    simp [a, φ, ← this]
  have hone : #{y ∈ X | ⟪a, x⟫ ≤ ⟪a, y⟫} ≤ 1 := by
    refine card_le_one_iff_subset_singleton.2 ⟨i, fun y hy => ?_⟩
    obtain ⟨hyX, hy⟩ := mem_filter.1 hy
    by_contra hne
    have h1 : B.coord i y = 0 := B.coord_apply_ne (i := i) (j := ⟨y, hyX⟩) fun h => hne (by
      simp [h])
    linarith [ha y x]
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0] at hone
    simp only [inner_zero_left, le_refl, filter_true, hcard] at hone
    have := finrank_pos (R := ℝ) (M := E)
    omega
  have h2 := h a ha0 _ le_rfl
  rw [hcard] at h2
  have h3 : 1 < α * (finrank ℝ E + 1) := by rwa [div_lt_iff₀ hd] at hα
  have h4 : (#{y ∈ X | ⟪a, x⟫ ≤ ⟪a, y⟫} : ℝ) ≤ 1 := by exact_mod_cast hone
  push_cast at h2
  linarith

end Centerpoint

end TopComb
