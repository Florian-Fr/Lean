module

public import LecturesOnPolytopes.Lecture7.Fans
public import LecturesOnPolytopes.Lecture7.ZonotopeFaces
public import TopComb.Polytopes.ZonotopeFans

/-!
# Lecture 7: the normal fan of a zonotope

G. M. Ziegler, *Lectures on Polytopes*, Section 7.3, Theorem 7.16 and Corollary 7.18
(pp. 203–207): the normal fan of the zonotope of the vectors `v i` is the fan of the arrangement of
the hyperplanes `{c | c (v i) = 0}` in the dual space, and it is the face fan of the polar.

`TopComb.Polytopes.strongEvalForms v` is the family of the linear forms `c ↦ c (v i)` on the dual
space, and `TopComb.AffineArrangement.fan` is the fan of a central arrangement.
-/

@[expose] public section

open Module Set Convex TopComb TopComb.Polytopes TopComb.AffineArrangement
open scoped TopComb.SignVector

namespace LecturesOnPolytopes

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The normal fan of a segment** (p. 204): the cones of the normal fan of the segment from `-v`
to `v` are the hyperplane `{c | c v = 0}` and its two closed half-spaces. For `v = 0` the three
cones coincide. -/
theorem page_204_segment (v : E) (C : PointedCone ℝ (StrongDual ℝ E)) :
    C ∈ (normalFan (isPolytope_segment (-v) v)).cones ↔
      (C : Set (StrongDual ℝ E)) = {c | c v = 0} ∨
      (C : Set (StrongDual ℝ E)) = {c | 0 ≤ c v} ∨
      (C : Set (StrongDual ℝ E)) = {c | c v ≤ 0} := by
  rw [normalFan_segment_neg]
  have h : ∀ s : SignType, (signCone (strongEvalForms fun _ : Unit => v) fun _ => s :
      Set (StrongDual ℝ E)) = {c | 0 ≤ (s : ℝ) * c v ∧ (s = 0 → c v = 0)} := fun s => by
    ext c
    exact mem_signCone_iff.trans ⟨fun h => h (), fun h _ => h⟩
  have h0 : (signCone (strongEvalForms fun _ : Unit => v) fun _ => 0 : Set (StrongDual ℝ E)) =
      {c | c v = 0} := by
    rw [h]; ext c; simp
  have h1 : (signCone (strongEvalForms fun _ : Unit => v) fun _ => 1 : Set (StrongDual ℝ E)) =
      {c | 0 ≤ c v} := by
    rw [h]; ext c; simp
  have h2 : (signCone (strongEvalForms fun _ : Unit => v) fun _ => -1 : Set (StrongDual ℝ E)) =
      {c | c v ≤ 0} := by
    rw [h]; ext c; simp
  have hf0 : (fun _ => 0) ∈ faces (centralForms (strongEvalForms fun _ : Unit => v)) :=
    ⟨0, funext fun _ => by simp [signVector]⟩
  constructor
  · rintro ⟨σ, -, rfl⟩
    rw [show σ = fun _ => σ () from rfl]
    rcases SignType.trichotomy (σ ()) with h | h | h <;> rw [h]
    exacts [.inr (.inr h2), .inl h0, .inr (.inl h1)]
  · intro hC
    rcases eq_or_ne v 0 with rfl | hv
    · refine ⟨_, hf0, SetLike.coe_injective (h0.trans ?_)⟩
      rcases hC with hC | hC | hC <;> rw [hC] <;> ext c <;> simp
    · obtain ⟨c, hc⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv
      rcases hC with hC | hC | hC
      · exact ⟨_, hf0, SetLike.coe_injective (h0.trans hC.symm)⟩
      · exact ⟨_, ⟨c, funext fun _ => by simp [signVector, hc]⟩,
          SetLike.coe_injective (h1.trans hC.symm)⟩
      · exact ⟨_, ⟨-c, funext fun _ => by simp [signVector, hc]⟩,
          SetLike.coe_injective (h2.trans hC.symm)⟩

variable [Fintype ι]

/-- **Theorem 7.16** (p. 203): the normal fan of the zonotope of the vectors `v i` is the fan of the
arrangement of the hyperplanes `{c | c (v i) = 0}`; it is the common refinement of the normal fans
of the segments from `-v i` to `v i`. -/
theorem theorem_7_16 (v : ι → E) (z : E) :
    ∃ h : IsPolytope (centeredZonotope v z), normalFan h = fan (strongEvalForms v) ∧
      normalFan h = Finset.univ.inf fun i => normalFan (isPolytope_segment (-v i) (v i)) := by
  have h1 := centeredZonotope_eq_zonotopeCell v z
  have h2 := isPolytope_zonotopeCell v z 0
  refine ⟨(definition_7_13 v z).1, ?_, ?_⟩
  · exact (normalFan_congr h1 _ h2).trans (normalFan_zonotopeCell v z h2)
  · rw [normalFan_congr h1 _ h2, normalFan_zonotopeCell v z h2, fan_eq_inf]
    simp only [normalFan_segment_neg]
    rfl

/-- **Theorem 7.16** (pp. 204–205), the cones. For a functional `c` with the sign vector
`σ = (sign (c (v i)))ᵢ` the points of the zonotope at which `c` is largest form the face of the
points `z + ∑ i, t i • v i`, `-1 ≤ t i ≤ 1`, with `t i = σ i` where `σ i` is not zero. The normal
cone of this face consists of the functionals whose signs conform to `σ`, and `c` is an inner
point of it. -/
theorem theorem_7_16_cones (v : ι → E) (z : E) (c : StrongDual ℝ E) :
    {x ∈ centeredZonotope v z | ∀ y ∈ centeredZonotope v z, c y ≤ c x} =
      zonotopeCell v z (signsOf v c.toLinearMap) ∧
    normalCone (centeredZonotope v z) (zonotopeCell v z (signsOf v c.toLinearMap)) =
      signCone (strongEvalForms v) (signsOf v c.toLinearMap) ∧
    c ∈ intrinsicInterior ℝ
      (signCone (strongEvalForms v) (signsOf v c.toLinearMap) : Set (StrongDual ℝ E)) := by
  rw [centeredZonotope_eq_zonotopeCell]
  refine ⟨setOf_isMaxOn_zonotopeCell v z c.toLinearMap, normalCone_zonotopeCell v z ⟨c, rfl⟩, ?_⟩
  rw [mem_intrinsicInterior_iff_isInnerPoint]
  exact (isInnerPoint_signCone_iff (l := strongEvalForms v) ⟨c, rfl⟩).2 rfl

/-- **Essential arrangements** (p. 205): the vectors `v i` span the space if and only if the
hyperplanes `{c | c (v i) = 0}` have only `0` in common, if and only if the zonotope with center `0`
has `0` in its interior. -/
theorem page_205_essential (v : ι → E) :
    (Submodule.span ℝ (range v) = ⊤ ↔ HasTrivialKernel (strongEvalForms v)) ∧
      (Submodule.span ℝ (range v) = ⊤ ↔ 0 ∈ interior (centeredZonotope v 0)) := by
  rw [centeredZonotope_eq_zonotopeCell, zero_mem_interior_zonotopeCell_iff]
  refine ⟨?_, Iff.rfl⟩
  have h := isPolytope_zonotopeCell v 0 0
  rw [← isPointed_fan_iff, ← normalFan_zonotopeCell v 0 h,
    isPointed_normalFan_iff h (zonotopeCell_nonempty v 0 0), vectorSpan_zonotopeCell]
  have h1 : SignVector.zeros (0 : ι → SignType) = univ := by
    ext i
    simp
  rw [h1, image_univ]

/-- **Corollary 7.18** (p. 207). If the vectors `v i` span the space, then the polar of the zonotope
with center `0` is a polytope with `0` in its interior, and its face fan is the fan of the
arrangement of the hyperplanes `{c | c (v i) = 0}`. -/
theorem corollary_7_18 (v : ι → E) (hv : Submodule.span ℝ (range v) = ⊤) :
    ∃ (hQ : IsPolytope (StrongDual.oneSidedPolar (centeredZonotope v 0)))
      (h0 : 0 ∈ interior (StrongDual.oneSidedPolar (centeredZonotope v 0))),
      fan (strongEvalForms v) = faceFan hQ (interior_subset_intrinsicInterior h0) := by
  have h1 := (page_205_essential v).2.1 hv
  have h2 := (definition_7_13 v 0).1
  refine ⟨StrongDual.isPolytope_oneSidedPolar h2 h1,
    StrongDual.zero_mem_interior_oneSidedPolar h2.isBounded, ?_⟩
  rw [← normalFan_eq_faceFan h2 h1]
  obtain ⟨_, h3, -⟩ := theorem_7_16 v 0
  exact h3.symm

/-- **Corollary 7.18** (p. 207), polytopal fans. The fan of a hyperplane arrangement is the face fan
of a polytope if and only if the arrangement is essential, that is, if the hyperplanes have only `0`
in common. In this case the polytope `{x | ∑ i, |l i x| ≤ 1}` has this face fan. -/
theorem corollary_7_18_polytopal (l : ι → StrongDual ℝ E) :
    ((∃ (P : Set E) (hP : IsPolytope P) (h0 : 0 ∈ intrinsicInterior ℝ P),
        fan (fun i => (l i).toLinearMap) = faceFan hP h0) ↔
      ∀ x : E, (∀ i, l i x = 0) → x = 0) ∧
    ((∀ x : E, (∀ i, l i x = 0) → x = 0) →
      ∃ (hP : IsPolytope {x : E | ∑ i, |l i x| ≤ 1})
        (h0 : 0 ∈ intrinsicInterior ℝ {x : E | ∑ i, |l i x| ≤ 1}),
        fan (fun i => (l i).toLinearMap) = faceFan hP h0) :=
  ⟨isPolytopal_fan_iff, fun h => ⟨(isPolytope_absSumBall_and_polar h).1,
    interior_subset_intrinsicInterior (zero_mem_interior_absSumBall l), fan_eq_faceFan h _ _⟩⟩

end LecturesOnPolytopes
