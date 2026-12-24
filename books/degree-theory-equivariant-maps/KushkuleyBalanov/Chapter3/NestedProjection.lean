module

public import KushkuleyBalanov.Chapter3.RestrictModel

/-!
# Chapter 3. Orthogonal projections for nested fixed spaces

The two normal coordinates for a chain of three stabilizers depend only
on the component normal to the fixed space of the whole group. These
identities allow the two normal models of Lemma 3.8 to be composed.
-/

@[expose] public section

noncomputable section

open Submodule
open scoped RealInnerProductSpace

namespace KushkuleyBalanov

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (ρ : G →* E ≃ₗᵢ[ℝ] E) (H : Subgroup G) [H.Normal]

local notation "P" => sphereFixedSpace (ρ.comp H.subtype)
local notation "R" => sphereFixedSpace (fixedQuotient ρ H)
local notation "A" => sphereFixedSpace ρ

omit [H.Normal] [FiniteDimensional ℝ E] in
theorem sphereFixedSpace_le_subgroup : A ≤ P :=
  fun _ hx h => hx h.val

/-- Successive fixed projections give the projection onto the smallest space. -/
theorem nestedProject (x : E) :
    fixedQuotientEquiv ρ H ((R).orthogonalProjectionOnto ((P).orthogonalProjectionOnto x)) =
      (A).orthogonalProjectionOnto x := by
  rw [← fixedQuotient_project, coe_orthogonalProjectionOnto_apply]
  exact orthogonalProjectionOnto_starProjection_of_le (sphereFixedSpace_le_subgroup ρ H) x

/-- The normal component within the H-fixed space is unchanged upon
subtracting a vector fixed by all of G. -/
theorem nestedNormalProject (x : E) :
    Rᗮ.orthogonalProjectionOnto ((P).orthogonalProjectionOnto x) =
      Rᗮ.orthogonalProjectionOnto ((P).orthogonalProjectionOnto (Aᗮ.starProjection x)) := by
  have hm := (A).starProjection_apply_mem x
  have hz : Rᗮ.orthogonalProjectionOnto ((P).orthogonalProjectionOnto ((A).starProjection x)) =
      0 := by
    apply orthogonalProjectionOnto_eq_zero_iff.mpr
    rw [orthogonal_orthogonal]
    apply (mem_fixedQuotient_iff ρ H _).mpr
    rw [coe_orthogonalProjectionOnto_apply,
      starProjection_eq_self_iff.mpr (sphereFixedSpace_le_subgroup ρ H hm)]
    exact hm
  rw [starProjection_orthogonal_val, map_sub, map_sub, hz, sub_zero]

omit [H.Normal] in
/-- The normal component to the H-fixed space also factors through the
normal projection to the G-fixed space. -/
theorem outerNormalProject (x : E) :
    Pᗮ.orthogonalProjectionOnto x = Pᗮ.orthogonalProjectionOnto (Aᗮ.starProjection x) :=
  (orthogonalProjectionOnto_starProjection_of_le
    (orthogonal_le (sphereFixedSpace_le_subgroup ρ H)) x).symm

/-- On the total normal space the two successive normal coordinates
satisfy the Pythagorean identity. -/
theorem nestedNormal_norm_sq (x : ↥Aᗮ) :
    ‖Rᗮ.orthogonalProjectionOnto ((P).orthogonalProjectionOnto x.val)‖ ^ 2 +
      ‖Pᗮ.orthogonalProjectionOnto x.val‖ ^ 2 = ‖x‖ ^ 2 := by
  have hm : (P).orthogonalProjectionOnto x.val ∈ Rᗮ := by
    apply orthogonalProjectionOnto_eq_zero_iff.mp
    apply (fixedQuotientEquiv ρ H).injective
    rw [nestedProject, map_zero]
    exact orthogonalProjectionOnto_eq_zero_iff.mpr x.property
  rw [Rᗮ.norm_orthogonalProjectionOnto_apply hm]
  exact ((P).norm_sq_eq_add_norm_sq_projection x.val).symm

end KushkuleyBalanov
