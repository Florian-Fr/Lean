module

public import TopComb.LengthSpaces.Gluing
public import Mathlib.Topology.MetricSpace.Gluing

/-!
# The gluing theorem of Reshetnyak

Let `X₁` and `X₂` be CAT(κ) spaces and let `Z` be a nonempty complete space with isometric
embeddings `Φ : Z → X₁` and `Ψ : Z → X₂` whose images are convex below `π / √κ`. Then the space that
is obtained from `X₁` and `X₂` by the identification of `Φ z` with `Ψ z` is a CAT(κ) space
(`isCATSpace_glueSpace`). The space is Mathlib's `Metric.GlueSpace`. The theorem is due to Yu. G.
Reshetnyak; see D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Theorem
9.1.21, for complete locally compact spaces with a local curvature bound, and M. Bridson, A.
Haefliger, *Metric Spaces of Non-Positive Curvature* (1999), Chapter II.11, for the statement in the
large.

* `isCATSpace_glueSpace`
* `isCATSpace_wedge`: the case where `Z` is a point, that is, two spaces joined at a point. Repeated
  use gives trees.
-/

@[expose] public section

open Real Set TauCeti Metric

namespace TopComb.LengthSpaces

variable {κ : ℝ} {X₁ X₂ Z : Type*} [MetricSpace X₁] [MetricSpace X₂] [MetricSpace Z]

section Glue

variable [Nonempty Z] {Φ : Z → X₁} {Ψ : Z → X₂} (hΦ : Isometry Φ) (hΨ : Isometry Ψ)

theorem dist_toGlueL_toGlueR (x : X₁) (y : X₂) :
    dist (toGlueL hΦ hΨ x) (toGlueR hΦ hΨ y) = ⨅ p, dist x (Φ p) + dist y (Ψ p) :=
  add_zero _

theorem exists_dist_add_dist_lt_dist_toGlue (x : X₁) (y : X₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, dist x (Φ p) + dist y (Ψ p) < dist (toGlueL hΦ hΨ x) (toGlueR hΦ hΨ y) + ε := by
  rw [dist_toGlueL_toGlueR]
  exact exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hε)

theorem toGlueL_eq_toGlueR (p : Z) : toGlueL hΦ hΨ (Φ p) = toGlueR hΦ hΨ (Ψ p) :=
  congrFun (toGlue_commute hΦ hΨ) p

theorem range_toGlueL_union_range_toGlueR :
    range (toGlueL hΦ hΨ) ∪ range (toGlueR hΦ hΨ) = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨x | y, rfl⟩ := Quotient.mk''_surjective x
  · exact .inl ⟨x, rfl⟩
  · exact .inr ⟨y, rfl⟩

/-- If a point of `X₁` and a point of `X₂` agree in the glued space and `Z` is complete, then they
come from a point of `Z`. -/
theorem exists_eq_of_toGlueL_eq_toGlueR [CompleteSpace Z] {x : X₁} {y : X₂}
    (h : toGlueL hΦ hΨ x = toGlueR hΦ hΨ y) : ∃ p, Φ p = x ∧ Ψ p = y := by
  have hd : dist (toGlueL hΦ hΨ x) (toGlueR hΦ hΨ y) = 0 := by rw [h, dist_self]
  have hx : x ∈ range Φ := by
    rw [← hΦ.isClosedEmbedding.isClosed_range.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨p, hp⟩ := exists_dist_add_dist_lt_dist_toGlue hΦ hΨ x y hε
    exact ⟨Φ p, ⟨p, rfl⟩, by linarith [dist_nonneg (x := y) (y := Ψ p)]⟩
  obtain ⟨p, rfl⟩ := hx
  exact ⟨p, rfl, (toGlueR_isometry hΦ hΨ).injective ((toGlueL_eq_toGlueR hΦ hΨ p).symm.trans h)⟩

/-- The intersection of the two spaces is the image of `Z`. -/
theorem range_toGlueL_inter_range_toGlueR [CompleteSpace Z] :
    range (toGlueL hΦ hΨ) ∩ range (toGlueR hΦ hΨ) = range fun p => toGlueL hΦ hΨ (Φ p) := by
  ext w
  constructor
  · rintro ⟨⟨x, rfl⟩, y, hy⟩
    obtain ⟨p, rfl, -⟩ := exists_eq_of_toGlueL_eq_toGlueR hΦ hΨ hy.symm
    exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨⟨_, rfl⟩, Ψ p, (toGlueL_eq_toGlueR hΦ hΨ p).symm⟩

theorem isClosed_range_toGlueL [CompleteSpace Z] : IsClosed (range (toGlueL hΦ hΨ)) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  rcases (range_toGlueL_union_range_toGlueR hΦ hΨ).symm.subset (mem_univ w) with hw' | ⟨y, rfl⟩
  · exact hw'
  have hy : y ∈ range Ψ := by
    rw [← hΨ.isClosedEmbedding.isClosed_range.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.1 hw (ε / 2) (half_pos hε)
    obtain ⟨p, hp⟩ := exists_dist_add_dist_lt_dist_toGlue hΦ hΨ x y (half_pos hε)
    rw [dist_comm] at hx
    exact ⟨Ψ p, ⟨p, rfl⟩, by linarith [dist_nonneg (x := x) (y := Φ p)]⟩
  obtain ⟨p, rfl⟩ := hy
  exact ⟨Φ p, toGlueL_eq_toGlueR hΦ hΨ p⟩

theorem isClosed_range_toGlueR [CompleteSpace Z] : IsClosed (range (toGlueR hΦ hΨ)) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  rcases (range_toGlueL_union_range_toGlueR hΦ hΨ).symm.subset (mem_univ w) with ⟨x, rfl⟩ | hw'
  · have hx : x ∈ range Φ := by
      rw [← hΦ.isClosedEmbedding.isClosed_range.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 hw (ε / 2) (half_pos hε)
      obtain ⟨p, hp⟩ := exists_dist_add_dist_lt_dist_toGlue hΦ hΨ x y (half_pos hε)
      exact ⟨Φ p, ⟨p, rfl⟩, by linarith [dist_nonneg (x := y) (y := Ψ p)]⟩
    obtain ⟨p, rfl⟩ := hx
    exact ⟨Ψ p, (toGlueL_eq_toGlueR hΦ hΨ p).symm⟩
  · exact hw'

/-- **The gluing theorem of Reshetnyak** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Theorem 9.1.21, in the large and without local compactness): if two CAT(κ) spaces
are glued along complete subsets that are isometric to each other and convex below `π / √κ`, then
the result is a CAT(κ) space. -/
theorem isCATSpace_glueSpace [IsCATSpace κ X₁] [IsCATSpace κ X₂] [CompleteSpace Z]
    (hC₁ : IsConvexBelow κ (range Φ)) (hC₂ : IsConvexBelow κ (range Ψ)) :
    IsCATSpace κ (GlueSpace hΦ hΨ) := by
  have iL := toGlueL_isometry hΦ hΨ
  have iR := toGlueR_isometry hΦ hΨ
  have hinter := range_toGlueL_inter_range_toGlueR hΦ hΨ
  have hconv : IsConvexBelow κ (range (toGlueL hΦ hΨ) ∩ range (toGlueR hΦ hΨ)) := by
    rw [hinter]
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hd m hm
    dsimp only at hd hm
    rcases (range_toGlueL_union_range_toGlueR hΦ hΨ).symm.subset (mem_univ m) with ⟨x, rfl⟩ |
      ⟨y, rfl⟩
    · rw [iL.dist_eq, iL.dist_eq, iL.dist_eq] at hm
      rw [iL.dist_eq] at hd
      obtain ⟨r, rfl⟩ := hC₁ _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hd x hm
      exact ⟨r, rfl⟩
    · rw [toGlueL_eq_toGlueR, toGlueL_eq_toGlueR, iR.dist_eq, iR.dist_eq, iR.dist_eq] at hm
      rw [toGlueL_eq_toGlueR, toGlueL_eq_toGlueR, iR.dist_eq] at hd
      obtain ⟨r, rfl⟩ := hC₂ _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hd y hm
      exact ⟨r, toGlueL_eq_toGlueR hΦ hΨ r⟩
  have cL : IsCATSpace κ (range (toGlueL hΦ hΨ)) := .of_isometryEquiv iL.isometryEquivOnRange
  have cR : IsCATSpace κ (range (toGlueR hΦ hΨ)) := .of_isometryEquiv iR.isometryEquivOnRange
  refine isCATSpace_of_isComplete_inter (isClosed_range_toGlueL hΦ hΨ)
    (isClosed_range_toGlueR hΦ hΨ)
    (range_toGlueL_union_range_toGlueR hΦ hΨ) hconv ?_ ?_
  · rw [hinter]
    exact (iL.comp hΦ).isUniformInducing.isComplete_range
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ε hε
    obtain ⟨p, hp⟩ := exists_dist_add_dist_lt_dist_toGlue hΦ hΨ x y hε
    refine ⟨toGlueL hΦ hΨ (Φ p), by rw [hinter]; exact ⟨p, rfl⟩, ?_⟩
    rw [iL.dist_eq, toGlueL_eq_toGlueR hΦ hΨ p, iR.dist_eq, dist_comm (Ψ p)]
    exact hp

/-- **Two CAT(κ) spaces joined at a point** form a CAT(κ) space. -/
theorem isCATSpace_wedge [IsCATSpace κ X₁] [IsCATSpace κ X₂] (x₁ : X₁) (x₂ : X₂) :
    IsCATSpace κ (GlueSpace (Φ := fun _ : Unit => x₁) (Ψ := fun _ : Unit => x₂)
    (isometry_subsingleton)
      (isometry_subsingleton)) := by
  exact isCATSpace_glueSpace _ _ (isConvexBelow_of_subsingleton κ (subsingleton_range _))
    (isConvexBelow_of_subsingleton κ (subsingleton_range _))

end Glue

end TopComb.LengthSpaces
