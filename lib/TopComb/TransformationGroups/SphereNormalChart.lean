module

public import TopComb.TransformationGroups.SphereTube

/-!
# Product coordinates along a linear subsphere

Normalizing the sum of a point of a linear subsphere and a vector
orthogonal to it gives a product chart. Its image is the complement
of the orthogonal subsphere. In the inverse map, both projections are
rescaled by the reciprocal of the length of the first projection.
-/

@[expose] public section

noncomputable section

open Metric NormedSpace Set Submodule Topology
open scoped RealInnerProductSpace

namespace TopComb.SphereTube

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (P : Submodule ℝ E)

local notation "S" => sphere (0 : E) 1
local notation "B" => sphere (0 : P) 1

theorem orthogonal_sum_ne_zero (u : B) (y : ↥Pᗮ) : u.val.val + y.val ≠ 0 := by
  intro h
  have hp := congrArg P.orthogonalProjectionOnto h
  rw [map_add, orthogonalProjectionOnto_mem_subspace_eq_self,
    orthogonalProjectionOnto_eq_zero_iff.mpr y.property, add_zero, map_zero] at hp
  exact ne_zero_of_mem_sphere one_ne_zero u hp

/-- Unit normalization of a point on the subsphere translated by a normal vector. -/
def normalChart : C(B × ↥Pᗮ, S) where
  toFun p := ⟨normalize (p.1.val.val + p.2.val),
    mem_sphere_zero_iff_norm.mpr (norm_normalize (orthogonal_sum_ne_zero P p.1 p.2))⟩
  continuous_toFun := by
    have hc : Continuous (fun p : B × ↥Pᗮ => p.1.val.val + p.2.val) :=
      continuous_fst.subtype_val.subtype_val.add continuous_snd.subtype_val
    exact ((hc.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (orthogonal_sum_ne_zero P p.1 p.2))).smul
      hc).subtype_mk _

theorem normalChart_zero (u : B) : (normalChart P (u, 0)).val = u.val.val := by
  change normalize (u.val.val + 0) = _
  rw [add_zero]
  exact normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere u)

theorem normalChart_fst (u : B) (y : ↥Pᗮ) :
    P.orthogonalProjectionOnto (normalChart P (u, y)).val =
      ‖u.val.val + y.val‖⁻¹ • u.val := by
  change P.orthogonalProjectionOnto (‖u.val.val + y.val‖⁻¹ • (u.val.val + y.val)) = _
  rw [map_smul, map_add, orthogonalProjectionOnto_mem_subspace_eq_self,
    orthogonalProjectionOnto_eq_zero_iff.mpr y.property, add_zero]

theorem normalChart_snd (u : B) (y : ↥Pᗮ) :
    Pᗮ.orthogonalProjectionOnto (normalChart P (u, y)).val =
      ‖u.val.val + y.val‖⁻¹ • y := by
  change Pᗮ.orthogonalProjectionOnto (‖u.val.val + y.val‖⁻¹ • (u.val.val + y.val)) = _
  rw [map_smul, map_add, orthogonalProjectionOnto_mem_subspace_eq_self,
    orthogonalProjectionOnto_eq_zero_iff.mpr (P.le_orthogonal_orthogonal u.val.property), zero_add]

theorem normalChart_projection_ne_zero (p : B × ↥Pᗮ) :
    P.orthogonalProjectionOnto (normalChart P p).val ≠ 0 := by
  rcases p with ⟨u, y⟩
  rw [normalChart_fst]
  exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (orthogonal_sum_ne_zero P u y)))
    (ne_zero_of_mem_sphere one_ne_zero u)

/-- The chart with codomain restricted to the open complement. -/
def normalChartIn : C(B × ↥Pᗮ, {x : S // P.orthogonalProjectionOnto x.val ≠ 0}) where
  toFun p := ⟨normalChart P p, normalChart_projection_ne_zero P p⟩
  continuous_toFun := (normalChart P).continuous.subtype_mk _

/-- The projections recover the base point and the normal vector. -/
def normalChartInv : C({x : S // P.orthogonalProjectionOnto x.val ≠ 0}, B × ↥Pᗮ) where
  toFun x :=
    (⟨normalize (P.orthogonalProjectionOnto x.val.val),
      mem_sphere_zero_iff_norm.mpr (norm_normalize x.property)⟩,
      ‖P.orthogonalProjectionOnto x.val.val‖⁻¹ • Pᗮ.orthogonalProjectionOnto x.val.val)
  continuous_toFun := by
    let A := {x : S // P.orthogonalProjectionOnto x.val ≠ 0}
    have hc : Continuous (fun x : A => x.val.val) := continuous_subtype_val.subtype_val
    have hf := P.orthogonalProjectionOnto.continuous.comp hc
    have hg := Pᗮ.orthogonalProjectionOnto.continuous.comp hc
    have hi := hf.norm.inv₀ fun x => norm_ne_zero_iff.mpr x.property
    exact ((hi.smul hf).subtype_mk _).prodMk (hi.smul hg)

/-- The product chart identifies the normal bundle of the subsphere
with the complement of the orthogonal subsphere. -/
def normalChartHomeomorph : (B × ↥Pᗮ) ≃ₜ {x : S // P.orthogonalProjectionOnto x.val ≠ 0} where
  toFun := normalChartIn P
  invFun := normalChartInv P
  continuous_toFun := (normalChartIn P).continuous
  continuous_invFun := (normalChartInv P).continuous
  left_inv := by
    rintro ⟨u, y⟩
    have hp : 0 < ‖u.val.val + y.val‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr
      (orthogonal_sum_ne_zero P u y))
    apply Prod.ext
    · apply Subtype.ext
      change normalize (P.orthogonalProjectionOnto (normalChart P (u, y)).val) = _
      rw [normalChart_fst, normalize_smul_of_pos hp,
        normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere u)]
    · change ‖P.orthogonalProjectionOnto (normalChart P (u, y)).val‖⁻¹ •
        Pᗮ.orthogonalProjectionOnto (normalChart P (u, y)).val = y
      rw [normalChart_fst, normalChart_snd, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg hp.le, inv_smul_smul₀ hp.ne']
  right_inv := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    let c := ‖P.orthogonalProjectionOnto x.val.val‖⁻¹
    have hp : 0 < c := inv_pos.mpr (norm_pos_iff.mpr x.property)
    change normalize (((c • P.orthogonalProjectionOnto x.val.val : P) : E) +
      ((c • Pᗮ.orthogonalProjectionOnto x.val.val : Pᗮ) : E)) = x.val.val
    rw [Submodule.coe_smul, Submodule.coe_smul, ← smul_add, coe_orthogonalProjectionOnto_apply,
      coe_orthogonalProjectionOnto_apply, starProjection_add_starProjection_orthogonal,
      normalize_smul_of_pos hp, normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere x.val)]

theorem isOpenEmbedding_normalChart : IsOpenEmbedding (normalChart P) := by
  have ho : IsOpen {x : S | P.orthogonalProjectionOnto x.val ≠ 0} :=
    isOpen_ne_fun (P.orthogonalProjectionOnto.continuous.comp continuous_subtype_val)
      continuous_const
  exact ho.isOpenEmbedding_subtypeVal.comp (normalChartHomeomorph P).isOpenEmbedding

end TopComb.SphereTube
