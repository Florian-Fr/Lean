module

public import KushkuleyBalanov.Chapter3.NormalModel
public import TopComb.TransformationGroups.SphereNormalChart

/-!
# Chapter 3. Product coordinates for the normal model

A normal vector and a point of the fixed cylinder give coordinates on
the complement of the pure normal sphere times the interval. In these
coordinates multiplication by a positive continuous scalar recovers the
product of the fixed data with the cone over the normal direction map.
The same description is local at each protected zero.
-/

@[expose] public section

noncomputable section

open Metric Set Submodule Topology Filter TauCeti TopComb.SphereTube
open scoped unitInterval RealInnerProductSpace

namespace KushkuleyBalanov

variable {G E V : Type*} [Group G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : G →* E ≃ₗᵢ[ℝ] E) (μ : G →* V ≃ₗᵢ[ℝ] V)

local notation "P" => sphereFixedSpace ρ
local notation "Q" => sphereFixedSpace μ
local notation "S" => sphere (0 : E) 1
local notation "B" => sphere (0 : P) 1

/-- Product coordinates preserving the time variable. -/
def normalCylinderChart : C((B × I) × ↥Pᗮ, S × I) where
  toFun p := (normalChart P (p.1.1, p.2), p.1.2)
  continuous_toFun := ((normalChart P).continuous.comp
    (continuous_fst.fst.prodMk continuous_snd)).prodMk continuous_fst.snd

theorem normalCylinderChart_zero (x : B) (t : I) :
    normalCylinderChart ρ ((x, t), 0) = (fixedSphereIncl ρ x, t) :=
  Prod.ext (Subtype.ext (normalChart_zero P x)) rfl

theorem isOpenEmbedding_normalCylinderChart : IsOpenEmbedding (normalCylinderChart ρ) := by
  let e := ((Homeomorph.prodAssoc B I ↥Pᗮ).trans
    ((Homeomorph.refl B).prodCongr (Homeomorph.prodComm I ↥Pᗮ))).trans
      (Homeomorph.prodAssoc B ↥Pᗮ I).symm
  exact ((isOpenEmbedding_normalChart P).prodMap IsOpenEmbedding.id).comp e.isOpenEmbedding

/-- Reciprocal of the coefficient of the normal product in the unit sphere chart. -/
def normalCylinderScale : C((B × I) × ↥Pᗮ, ℝ) :=
  ⟨fun p => ‖p.1.1.val.val + p.2.val‖,
    (continuous_fst.fst.subtype_val.subtype_val.add continuous_snd.subtype_val).norm⟩

theorem normalCylinderScale_pos (p : (B × I) × ↥Pᗮ) : 0 < normalCylinderScale ρ p :=
  norm_pos_iff.mpr (orthogonal_sum_ne_zero P p.1.1 p.2)

variable (f : C(sphere (0 : sphereFixedSpace ρ) 1 × I, sphereFixedSpace μ))
  (hb : ∀ p, ‖f p‖ ≤ 1)
  (ψ : C(sphere (0 : ↥(sphereFixedSpace ρ)ᗮ) 1, sphere (0 : ↥(sphereFixedSpace μ)ᗮ) 1))

local notation "F" => normalModel ρ μ f hb ψ

/-- Product formula in cylinder coordinates. -/
theorem normalModel_chart (x : B) (t : I) (y : ↥Pᗮ) :
    F (normalCylinderChart ρ ((x, t), y)) =
      (normalCylinderScale ρ ((x, t), y))⁻¹ •
        ((f (x, t) : V) + ((sphereCone (fun u => (ψ u).val) y : Qᗮ) : V)) := by
  have hp : 0 ≤ ‖x.val.val + y.val‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  simp only [normalModel, fixedModel, normalCylinderChart, normalCylinderScale,
    ContinuousMap.coe_mk, normalChart_fst, normalChart_snd, sphereCone_smul_coe hp,
    sphereCone_smul hp, ContinuousMap.smul_apply, ContinuousMap.curry_apply,
    Submodule.coe_smul, smul_add]

/-- Positive rescaling removes the common scalar in both components. -/
theorem normalModel_chart_rescale (p : (B × I) × ↥Pᗮ) :
    normalCylinderScale ρ p • F (normalCylinderChart ρ p) =
      (f p.1 : V) + ((sphereCone (fun u => (ψ u).val) p.2 : Qᗮ) : V) := by
  rcases p with ⟨⟨x, t⟩, y⟩
  rw [normalModel_chart, smul_inv_smul₀ (normalCylinderScale_pos ρ _).ne']

/-- A map agreeing with the normal model near a fixed point has the
product germ in these coordinates, up to a positive scalar. -/
theorem normalModel_germ {A : C(S × I, V)} (x : B) (t : I)
    (h : A =ᶠ[𝓝 (fixedSphereIncl ρ x, t)] F) :
    (fun p => A (normalCylinderChart ρ p)) =ᶠ[𝓝 ((x, t), 0)]
      (fun p => (normalCylinderScale ρ p)⁻¹ •
        ((f p.1 : V) + ((sphereCone (fun u => (ψ u).val) p.2 : Qᗮ) : V))) := by
  have ht := (normalCylinderChart ρ).continuous.tendsto' _ _ (normalCylinderChart_zero ρ x t)
  filter_upwards [h.comp_tendsto ht] with p hp
  exact hp.trans (normalModel_chart ρ μ f hb ψ p.1.1 p.1.2 p.2)

theorem normalModel_germ_rescale {A : C(S × I, V)} (x : B) (t : I)
    (h : A =ᶠ[𝓝 (fixedSphereIncl ρ x, t)] F) :
    (fun p => normalCylinderScale ρ p • A (normalCylinderChart ρ p)) =ᶠ[𝓝 ((x, t), 0)]
      (fun p => (f p.1 : V) + ((sphereCone (fun u => (ψ u).val) p.2 : Qᗮ) : V)) := by
  filter_upwards [normalModel_germ ρ μ f hb ψ x t h] with p hp
  rw [hp, smul_inv_smul₀ (normalCylinderScale_pos ρ p).ne']

end KushkuleyBalanov
