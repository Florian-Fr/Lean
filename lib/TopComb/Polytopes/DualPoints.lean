module

public import TopComb.Convex.OriginDuality
public import TopComb.Polytopes.PolarDuality

/-!
# Hyperplanes that meet a convex body, and the dual points

Let `P` be a compact convex set in a Euclidean space with `0 ∈ P`, and let `P° = {y | ⟪x, y⟫ ≤ 1 for
all x ∈ P}` be its polar.

* `TopComb.mem_interior_oneSidedPolar_iff`: a point `a` belongs to the interior of `P°` if and only
  if `⟪x, a⟫ < 1` for all `x ∈ P`.
* `TopComb.image_dualPoint_setOf_inter_nonempty`: **the dual points of the hyperplanes that miss `0`
  and meet `P` are the points outside of the interior of `P°`**.
* `TopComb.Polytopes.extremePoints_oneSidedPolar_eq`: for a polytope `P` with `0` in its interior
  **the vertices of `P°` are the dual points of the hyperplanes that are spanned by the facets**
  (`TopComb.Polytopes.dualPoint_affineSpan_eq`), and `P°` is their convex hull
  (`TopComb.Polytopes.oneSidedPolar_eq_convexHull_dualPoint`).

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 5.1.
-/

@[expose] public section

open Module Set Convex RealInnerProductSpace InnerProductSpace

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Set E} {a : E}

/-- The polar of a set is the intersection of the halfspaces of its points. -/
theorem oneSidedPolar_eq_iInter_dualHalfspace (P : Set E) :
    oneSidedPolar P = ⋂ x ∈ P, dualHalfspace x := by
  ext y
  simp

/-- A convex set that contains `0` misses the dual hyperplane of `a` if and only if it lies in the
open halfspace of `a`. -/
theorem disjoint_dualHyperplane_iff (hP : Convex ℝ P) (h0 : 0 ∈ P) :
    Disjoint P (dualHyperplane a : Set E) ↔ P ⊆ openDualHalfspace a := by
  constructor
  · intro h x hx
    rw [mem_openDualHalfspace]
    by_contra hcon
    push Not at hcon
    have h1 : 0 < ⟪a, x⟫ := one_pos.trans_le hcon
    refine disjoint_left.1 h (hP.smul_mem_of_zero_mem h0 hx
      (⟨by positivity, inv_le_one_of_one_le₀ hcon⟩ : ⟪a, x⟫⁻¹ ∈ Icc (0 : ℝ) 1)) ?_
    change _ ∈ dualHyperplane a
    rw [mem_dualHyperplane, inner_smul_right, inv_mul_cancel₀ h1.ne']
  · refine fun h => disjoint_left.2 fun x hx hxa => ?_
    exact (mem_openDualHalfspace.1 (h hx)).ne (mem_dualHyperplane.1 hxa)

/-- The interior of the polar of a compact set. -/
theorem mem_interior_oneSidedPolar_iff (hP : IsCompact P) :
    a ∈ interior (oneSidedPolar P) ↔ P ⊆ openDualHalfspace a := by
  constructor
  · intro ha x hx
    rw [mem_openDualHalfspace, real_inner_comm]
    refine lt_of_le_of_ne (mem_oneSidedPolar.1 (interior_subset ha) x hx) fun h1 => ?_
    have h2 : ∀ᶠ t : ℝ in nhds 1, t • a ∈ interior (oneSidedPolar P) :=
      ((continuous_id.smul continuous_const).tendsto' (1 : ℝ) a (one_smul ℝ a)).eventually
        (isOpen_interior.mem_nhds ha)
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
    have h4 := mem_oneSidedPolar.1
      (interior_subset (@h3 (1 + ε / 2) (by simp [abs_of_pos hε, hε]))) x hx
    rw [inner_smul_right, h1] at h4
    linarith
  · intro h
    have h1 : ∀ᶠ b in nhds a, ∀ x ∈ P, ⟪x, b⟫ < 1 := by
      refine hP.eventually_forall_of_forall_eventually fun x hx => ?_
      have h2 : ⟪x, a⟫ < 1 := by
        rw [real_inner_comm]
        exact h hx
      exact (Continuous.inner continuous_snd continuous_fst).tendsto (a, x)
        |>.eventually (gt_mem_nhds h2)
    exact mem_interior_iff_mem_nhds.2 (h1.mono fun b hb =>
      mem_oneSidedPolar.2 fun x hx => (hb x hx).le)

variable [FiniteDimensional ℝ E]

/-- **The hyperplanes that meet a convex body.** Let `P` be a compact convex set with `0 ∈ P`. The
dual points of the hyperplanes that miss `0` and meet `P` are exactly the points outside of the
interior of the polar of `P`. -/
theorem image_dualPoint_setOf_inter_nonempty (hP : IsCompact P) (hPc : Convex ℝ P) (h0 : 0 ∈ P) :
    dualPoint '' {h | IsHyperplaneMissingZero h ∧ ((h : Set E) ∩ P).Nonempty} =
      (interior (oneSidedPolar P))ᶜ := by
  have key : ∀ b, b ∈ interior (oneSidedPolar P) ↔ ¬((dualHyperplane b : Set E) ∩ P).Nonempty := by
    intro b
    rw [mem_interior_oneSidedPolar_iff hP, ← disjoint_dualHyperplane_iff hPc h0,
      not_nonempty_iff_eq_empty, inter_comm, disjoint_iff_inter_eq_empty]
  ext b
  rw [mem_compl_iff, key, not_not]
  constructor
  · rintro ⟨h, ⟨hh, hne⟩, rfl⟩
    rwa [dualHyperplane_dualPoint hh]
  · intro hne
    have hb : b ≠ 0 := dualHyperplane_nonempty_iff.1 hne.left
    exact ⟨_, ⟨isHyperplaneMissingZero_dualHyperplane hb, hne⟩, dualPoint_dualHyperplane b⟩

namespace Polytopes

/-- The dual point of the hyperplane that is spanned by a facet: it is the only point of the dual
face. -/
theorem dualPoint_affineSpan_eq (hP : IsPolytope P) (h0 : 0 ∈ interior P) {F : Set E}
    (hF : IsFacet P F) :
    IsHyperplaneMissingZero (affineSpan ℝ F) ∧
      Convex.dualFace (oneSidedPolar P) F = {dualPoint (affineSpan ℝ F)} := by
  have hPE : affineDim P = finrank ℝ E := affineDim_eq_finrank ⟨0, h0⟩
  have hd := hF.2.2.2
  obtain ⟨y, -, hy⟩ := (dualFace_eq_singleton_iff hP h0 (by omega) hF.1).2 hF
  have hyF : F ⊆ dualHyperplane y := fun x hx => by
    have h1 : y ∈ Convex.dualFace (oneSidedPolar P) F := hy ▸ mem_singleton y
    change x ∈ dualHyperplane y
    rw [mem_dualHyperplane, real_inner_comm]
    exact h1.2 x hx
  have hle : affineSpan ℝ F ≤ dualHyperplane y := affineSpan_le.2 hyF
  have hh : IsHyperplaneMissingZero (affineSpan ℝ F) := by
    refine ⟨(affineSpan_nonempty ℝ).2 hF.2.1, ?_, fun h => zero_notMem_dualHyperplane y (hle h)⟩
    rw [direction_affineSpan, ← hPE, ← hd]
    rfl
  refine ⟨hh, ?_⟩
  rw [hh.eq_dualHyperplane hle, dualPoint_dualHyperplane, hy]

/-- **The vertices of the polar polytope** are the dual points of the hyperplanes that are spanned
by the facets. -/
theorem extremePoints_oneSidedPolar_eq (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (hE : 1 ≤ finrank ℝ E) :
    (oneSidedPolar P).extremePoints ℝ =
      (fun F => dualPoint (affineSpan ℝ F)) '' {F | IsFacet P F} := by
  ext y
  constructor
  · intro hy
    have h1 : IsFace (oneSidedPolar P) {y} :=
      (isFace_singleton_iff (InnerProductSpace.isPolytope_oneSidedPolar hP h0)).2 hy
    obtain ⟨G, hG⟩ := (dualFaceOrderIso hP h0).surjective (OrderDual.toDual ⟨{y}, h1⟩)
    have h2 := coe_dualFaceOrderIso hP h0 G
    rw [hG] at h2
    have hF : IsFacet P G.1 := (dualFace_eq_singleton_iff hP h0 hE G.2).1 ⟨y, hy, h2.symm⟩
    refine ⟨G.1, hF, ?_⟩
    have h3 := (dualPoint_affineSpan_eq hP h0 hF).2
    rw [← h2] at h3
    exact (singleton_injective h3).symm
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨y, hy, h1⟩ := (dualFace_eq_singleton_iff hP h0 hE hF.1).2 hF
    rw [(dualPoint_affineSpan_eq hP h0 hF).2] at h1
    change dualPoint (affineSpan ℝ F) ∈ _
    rwa [singleton_injective h1]

/-- **The polar polytope is the convex hull of the dual points of the hyperplanes that are spanned
by the facets.** -/
theorem oneSidedPolar_eq_convexHull_dualPoint (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (hE : 1 ≤ finrank ℝ E) :
    oneSidedPolar P =
      convexHull ℝ ((fun F => dualPoint (affineSpan ℝ F)) '' {F | IsFacet P F}) := by
  rw [← extremePoints_oneSidedPolar_eq hP h0 hE]
  exact (InnerProductSpace.isPolytope_oneSidedPolar hP h0).convexHull_extremePoints

end Polytopes

end TopComb
