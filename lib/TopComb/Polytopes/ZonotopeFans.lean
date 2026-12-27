module

public import TopComb.Convex.ArrangementFans
public import TopComb.Polytopes.FaceFans
public import TopComb.Polytopes.PolarPairing
public import TopComb.Polytopes.ZonotopeCells
public import TopComb.Polytopes.ZonotopeFaces
public import TopComb.Polytopes.ZonotopeZones

/-!
# Normal fans of zonotopes

* `TopComb.Polytopes.normalFan_zonotopeCell`: **the normal fan of the zonotope of the vectors `v i`
  is the fan of the arrangement of the hyperplanes `{c | c (v i) = 0}`** in the dual space.
* `TopComb.Polytopes.normalFan_segment_neg`: the normal fan of the segment from `-v` to `v` is the
  fan of one hyperplane.
* `TopComb.Polytopes.fan_strongEvalForms_eq_faceFan`: if the vectors span the space, then the fan is
  the face fan of the polar of the zonotope with center `0`.
* `TopComb.Polytopes.fan_eq_faceFan`, `TopComb.Polytopes.isPolytopal_fan_iff`: **the fan of an
  arrangement with trivial common kernel is the face fan of the polytope `{x | ∑ i, |l i x| ≤ 1}`**,
  and the fans of the other arrangements are no face fans.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  Theorem 7.16 and Corollary 7.18.
-/

@[expose] public section

open Set Module Convex TopComb.AffineArrangement
open scoped TopComb.SignVector

namespace TopComb.Polytopes

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The evaluations at the vectors `v i` as linear forms on the space of the continuous linear
functionals: the restrictions of the forms `TopComb.Polytopes.evalForms v`. -/
noncomputable def strongEvalForms (v : ι → E) : ι → Dual ℝ (StrongDual ℝ E) :=
  fun i => evalForms v i ∘ₗ ContinuousLinearMap.coeLM ℝ

@[simp] theorem strongEvalForms_apply (v : ι → E) (i : ι) (c : StrongDual ℝ E) :
    strongEvalForms v i c = c (v i) := rfl

theorem signVector_strongEvalForms (v : ι → E) (c : StrongDual ℝ E) :
    signVector (centralForms (strongEvalForms v)) c = signsOf v c.toLinearMap := rfl

variable [Fintype ι]

theorem toExposed_zonotopeCell (v : ι → E) (z : E) (c : StrongDual ℝ E) :
    c.toExposed (zonotopeCell v z 0) = zonotopeCell v z (signsOf v c.toLinearMap) :=
  setOf_isMaxOn_zonotopeCell v z c.toLinearMap

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The normal cone of a face of a zonotope is the closed face of the arrangement with the same sign
vector. -/
theorem normalCone_zonotopeCell (v : ι → E) (z : E) {X : ι → SignType}
    (hX : X ∈ faces (centralForms (strongEvalForms v))) :
    normalCone (zonotopeCell v z 0) (zonotopeCell v z X) = signCone (strongEvalForms v) X := by
  obtain ⟨c, rfl⟩ := hX
  ext d
  rw [mem_normalCone_iff_subset (zonotopeCell_subset_zonotope v z _), toExposed_zonotopeCell,
    zonotopeCell_subset_iff (signsOf_mem_covectors v _)]
  rfl

/-- **The normal fan of a zonotope is the fan of a hyperplane arrangement** (G. M. Ziegler,
*Lectures on Polytopes*, Theorem 7.16). -/
theorem normalFan_zonotopeCell (v : ι → E) (z : E) (h : IsPolytope (zonotopeCell v z 0)) :
    normalFan h = fan (strongEvalForms v) := by
  refine normalFan_eq (fun c _ => ?_) fun _ => zonotopeCell_nonempty v z 0
  rw [toExposed_zonotopeCell]
  exact ⟨_, ⟨c, rfl⟩, (normalCone_zonotopeCell v z ⟨c, rfl⟩).symm⟩

omit [Fintype ι] in
/-- The normal fan of the segment from `-v` to `v` is the fan of the hyperplane
`{c | c v = 0}`. -/
theorem normalFan_segment_neg (v : E) (h : IsPolytope (segment ℝ (-v) v)) :
    normalFan h = fan (strongEvalForms fun _ : Unit => v) := by
  have h1 : segment ℝ (-v) v = zonotopeCell (fun _ : Unit => v) 0 0 := by
    ext x
    rw [mem_segment_neg_iff, zonotopeCell_zero]
    simp only [zero_add, Finset.univ_unique, Finset.sum_singleton, mem_ofPred_eq]
    exact ⟨fun ⟨c, hc, hx⟩ => ⟨fun _ => c, fun _ => hc, hx⟩, fun ⟨c, hc, hx⟩ => ⟨_, hc _, hx⟩⟩
  exact (normalFan_congr h1 h (h1 ▸ h)).trans (normalFan_zonotopeCell _ 0 _)

/-- A zonotope with center `0` has `0` in its interior if and only if the vectors span the space. -/
theorem zero_mem_interior_zonotopeCell_iff (v : ι → E) :
    (0 : E) ∈ interior (zonotopeCell v 0 0) ↔ Submodule.span ℝ (range v) = ⊤ := by
  constructor
  · intro h
    have h1 := vectorSpan_zonotopeCell v 0 0
    have h2 : affineSpan ℝ (zonotopeCell v 0 0) = ⊤ :=
      (isPolytope_zonotopeCell v 0 0).convex.interior_nonempty_iff_affineSpan_eq_top.1 ⟨0, h⟩
    rw [← direction_affineSpan, h2, AffineSubspace.direction_top] at h1
    rw [eq_top_iff, h1]
    exact Submodule.span_mono (image_subset_range _ _)
  · intro h
    have h1 : zonotopeCell v 0 0 = Fintype.linearCombination ℝ v '' Icc (-1) 1 := by
      rw [zonotopeCell_eq_image]
      simp only [zero_add, Pi.zero_apply, ne_eq, not_true_eq_false, false_imp_iff, implies_true,
        and_true]
      congr 1
      ext c
      simp only [mem_ofPred_eq, Set.mem_Icc, Pi.le_def, forall_and]
      rfl
    have h2 : IsOpenMap (Fintype.linearCombination ℝ v) :=
      LinearMap.isOpenMap_of_finiteDimensional _ (LinearMap.range_eq_top.1
        ((Fintype.range_linearCombination ℝ v).trans h))
    rw [h1]
    refine h2.image_interior_subset _ ⟨0, ?_, map_zero _⟩
    rw [mem_interior_iff_mem_nhds]
    rw [← pi_univ_Icc]
    exact set_pi_mem_nhds finite_univ fun i _ => Icc_mem_nhds (by simp) (by simp)

/-- **The fan of the arrangement of the hyperplanes `{c | c (v i) = 0}` is the face fan of the polar
of the zonotope**, if the vectors span the space (G. M. Ziegler, *Lectures on Polytopes*,
Corollary 7.18). -/
theorem fan_strongEvalForms_eq_faceFan (v : ι → E)
    (hQ : IsPolytope (StrongDual.oneSidedPolar (zonotopeCell v 0 0)))
    (h0Q : 0 ∈ intrinsicInterior ℝ (StrongDual.oneSidedPolar (zonotopeCell v 0 0)))
    (hv : Submodule.span ℝ (range v) = ⊤) : fan (strongEvalForms v) = faceFan hQ h0Q := by
  rw [← normalFan_zonotopeCell v 0 (isPolytope_zonotopeCell v 0 0)]
  exact normalFan_eq_faceFan _ ((zero_mem_interior_zonotopeCell_iff v).2 hv) _ _

/-! ### Arrangements with trivial common kernel -/

/-- The polytope `{x | ∑ i, |l i x| ≤ 1}`: its face fan is the fan of the arrangement of the
hyperplanes `{x | l i x = 0}`. -/
def absSumBall (l : ι → StrongDual ℝ E) : Set E := {x | ∑ i, |l i x| ≤ 1}

omit [FiniteDimensional ℝ E] in
/-- `absSumBall l` is given by the points of the zonotope of the vectors `l i` of the dual space. -/
theorem absSumBall_eq (l : ι → StrongDual ℝ E) :
    absSumBall l = {x | ∀ c ∈ zonotopeCell l 0 0, c x ≤ 1} := by
  ext x
  let φ : StrongDual ℝ E →ₗ[ℝ] ℝ := (NormedSpace.inclusionInDoubleDual ℝ E x).toLinearMap
  constructor
  · intro hx c hc
    have h := apply_le_of_mem_zonotope (φ := φ) hc
    rw [map_zero, zero_add] at h
    exact h.trans hx
  · intro hx
    have h := (mem_zonotopeCell_signsOf (φ := φ)).1 (center_mem_zonotopeCell l 0 (signsOf l φ))
    have h1 := hx _ h.1
    have h2 := h.2
    rw [map_zero, zero_add ((∑ i, |φ (l i)|))] at h2
    exact h2.symm.le.trans h1

variable {l : ι → StrongDual ℝ E}

theorem isBounded_absSumBall (hl : HasTrivialKernel fun i => (l i).toLinearMap) :
    Bornology.IsBounded (absSumBall l) := by
  let f : E →ₗ[ℝ] ι → ℝ := LinearMap.pi fun i => (l i).toLinearMap
  have hf : LinearMap.ker f = ⊥ := (LinearMap.ker_eq_bot').2 fun x hx => hl x (congrFun hx)
  refine ((LinearMap.isClosedEmbedding_of_injective hf).isCompact_preimage
    (isCompact_closedBall (0 : ι → ℝ) 1)).isBounded.subset fun x hx => ?_
  rw [mem_preimage, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i => (Finset.single_le_sum (f := fun i => |l i x|) (fun i _ => abs_nonneg _)
    (Finset.mem_univ i)).trans hx

omit [FiniteDimensional ℝ E] in
theorem zero_mem_interior_absSumBall (l : ι → StrongDual ℝ E) : 0 ∈ interior (absSumBall l) := by
  refine mem_interior.2 ⟨{x | ∑ i, |l i x| < 1}, fun _ (hx : _ < _) => hx.le,
    isOpen_lt (by fun_prop) continuous_const, by simp⟩

theorem isPolytope_absSumBall_and_polar (hl : HasTrivialKernel fun i => (l i).toLinearMap) :
    IsPolytope (absSumBall l) ∧ StrongDual.oneSidedPolar (absSumBall l) = zonotopeCell l 0 0 := by
  obtain ⟨A, hA⟩ := isPolytope_zonotopeCell l 0 0
  have h1 : absSumBall l = {x | ∀ a ∈ (A : Set (StrongDual ℝ E)), a x ≤ 1} := by
    rw [absSumBall_eq, ← hA]
    ext x
    refine ⟨fun h a ha => h a (subset_convexHull ℝ _ ha), fun h => ?_⟩
    exact convexHull_min (t := {c : StrongDual ℝ E | c x ≤ 1}) h (convex_halfSpace_le
      (NormedSpace.inclusionInDoubleDual ℝ E x).toLinearMap.isLinear 1)
  have hb := isBounded_absSumBall hl
  constructor
  · rw [h1] at hb ⊢
    have h2 := isPolytope_setOf_forall_le (fun a : A => (a : StrongDual ℝ E)) (fun _ => 1)
    simp only [Subtype.forall] at h2
    exact h2 hb
  · have hne : (A : Set (StrongDual ℝ E)).Nonempty := by
      rw [← convexHull_nonempty_iff (𝕜 := ℝ), hA]
      exact zonotopeCell_nonempty l 0 0
    rw [h1] at hb ⊢
    rw [StrongDual.oneSidedPolar_setOf_forall_le_one A.finite_toSet hne hb, hA]

/-- **The fan of an arrangement of hyperplanes with trivial common kernel is a face fan**, namely of
the polytope `{x | ∑ i, |l i x| ≤ 1}` (G. M. Ziegler, *Lectures on Polytopes*, Corollary 7.18). -/
theorem fan_eq_faceFan (hl : HasTrivialKernel fun i => (l i).toLinearMap)
    (hP : IsPolytope (absSumBall l)) (h0 : 0 ∈ intrinsicInterior ℝ (absSumBall l)) :
    fan (fun i => (l i).toLinearMap) = faceFan hP h0 := by
  have h1 := (isPolytope_absSumBall_and_polar hl).2
  rw [faceFan_eq_comap_normalFan hP (zero_mem_interior_absSumBall l) h0
    (StrongDual.isPolytope_oneSidedPolar hP (zero_mem_interior_absSumBall l)),
    normalFan_congr h1 _ (isPolytope_zonotopeCell l 0 0), normalFan_zonotopeCell, comap_fan]
  rfl

/-- **The fan of an arrangement is the face fan of a polytope if and only if the hyperplanes have
only `0` in common.** -/
theorem isPolytopal_fan_iff :
    (fan fun i => (l i).toLinearMap).IsPolytopal ↔ HasTrivialKernel fun i => (l i).toLinearMap := by
  constructor
  · rintro ⟨P, hP, h0, h⟩
    rw [← isPointed_fan_iff, h]
    exact isPointed_faceFan
  · exact fun hl => ⟨_, (isPolytope_absSumBall_and_polar hl).1,
      interior_subset_intrinsicInterior (zero_mem_interior_absSumBall l), fan_eq_faceFan hl _ _⟩

end TopComb.Polytopes
