module

public import TopComb.Cohomology.Projective.LineProjection
public import TopComb.Cohomology.Integral.Operators

public section

/-!
# Projections of a moving line onto a line and its complement

The two open sets on which a moving line projects onto a second line or
onto its orthogonal complement. Only the second projection moves the pair
onto the incidence locus.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/OrthogonalLineCut.lean`.
-/

noncomputable section
namespace TopComb.Geometry

open TauCeti Projectivization ContinuousMap
open scoped InnerProductSpace

namespace LineCut
variable {n : ℕ} {X : Type} [TopologicalSpace X]
variable (A B : C(X,ComplexLines n))

@[expose] def along := LineProjection.domain (fun x => (A x).submodule.starProjection) B
@[expose] def across := LineProjection.domain (fun x => (A x).submoduleᗮ.starProjection) B

private theorem alongContinuous :
    Continuous (fun x => (A x).submodule.starProjection) := (continuous_line_starProjection n).comp A.continuous
private theorem acrossContinuous : Continuous (fun x => (A x).submoduleᗮ.starProjection) := by
  simp only [Submodule.starProjection_orthogonal']
  exact continuous_const.sub (alongContinuous A)

theorem isOpen_along : IsOpen (along A B) :=
  LineProjection.isOpen_domain _ (alongContinuous A) _ B.continuous

theorem isOpen_across : IsOpen (across A B) :=
  LineProjection.isOpen_domain _ (acrossContinuous A) _ B.continuous

theorem covers : across A B ∪ along A B = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases hz : (A x).submodule.starProjection (B x).rep = 0
  · left
    apply (mem_linearProjectionDomain_iff _).mpr
    change (A x).submoduleᗮ.starProjection (B x).rep ≠ 0
    rw [Submodule.starProjection_orthogonal_val, hz, sub_zero]
    exact (B x).rep_ne_zero
  · exact Or.inr ((mem_linearProjectionDomain_iff _).mpr hz)

private theorem idempotent (S : Submodule ℂ (ComplexEuclidean n)) (v : ComplexEuclidean n) :
    S.starProjection (S.starProjection v) = S.starProjection v :=
  Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem _)

variable [Nonempty (ComplexLines n)]

/-- On nonorthogonal pairs, their two line coordinates are homotopic. -/
theorem homotopic_along :
    (B.comp (subtypeVal (along A B))).Homotopic (A.comp (subtypeVal (along A B))) := by
  let P (x : along A B) := (A x.val).submodule.starProjection
  let L := B.comp (subtypeVal (along A B))
  have hc : Continuous P := (alongContinuous A).comp continuous_subtype_val
  have hd (x : along A B) : x ∈ LineProjection.domain P L := x.property
  have hh := LineProjection.homotopic_projected P hc (fun x => idempotent _) L hd
  have eq : LineProjection.projected P hc L hd = A.comp (subtypeVal (along A B)) := by
    ext x : 1
    apply submodule_injective
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [LineProjection.projected_submodule]
      exact (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr ·) ((A x.val).submodule.starProjection_apply_mem _)
    · rw [finrank_submodule, finrank_submodule]
  rwa [eq] at hh

/-- Moving the second line into the orthogonal complement of the first. -/
def normalLine : C(across A B,ComplexLines n) :=
  LineProjection.projected (fun x : across A B => (A x.val).submoduleᗮ.starProjection)
    ((acrossContinuous A).comp continuous_subtype_val) (B.comp (subtypeVal (across A B))) fun x => x.property

theorem homotopic_normal : (B.comp (subtypeVal (across A B))).Homotopic (normalLine A B) :=
  LineProjection.homotopic_projected _ _ (fun _ => idempotent _) _ _

private theorem normal_submodule (x : across A B) : (normalLine A B x).submodule =
    ℂ ∙ ((A x.val).submoduleᗮ.starProjection (B x.val).rep) :=
  LineProjection.projected_submodule (fun z : across A B => (A z.val).submoduleᗮ.starProjection)
    ((acrossContinuous A).comp continuous_subtype_val) (B.comp (subtypeVal (across A B))) (fun z => z.property) x

theorem normal_le (x : across A B) : (normalLine A B x).submodule ≤ (A x.val).submoduleᗮ := by
  rw [normal_submodule]
  exact (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr ·) ((A x.val).submoduleᗮ.starProjection_apply_mem _)

theorem normal_le_sup (x : across A B) :
    (normalLine A B x).submodule ≤ (A x.val).submodule ⊔ (B x.val).submodule := by
  rw [normal_submodule]
  apply Submodule.span_le.mpr
  apply Set.singleton_subset_iff.mpr
  rw [Submodule.starProjection_orthogonal_val]
  apply Submodule.sub_mem
  · apply (show (B x.val).submodule ≤ (A x.val).submodule ⊔ (B x.val).submodule from le_sup_right)
    rw [submodule_eq]
    exact Submodule.mem_span_singleton_self _
  · exact (show (A x.val).submodule ≤ (A x.val).submodule ⊔ (B x.val).submodule from le_sup_left)
      ((A x.val).submodule.starProjection_apply_mem _)

end LineCut
end TopComb.Geometry
