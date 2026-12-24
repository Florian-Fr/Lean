module

public import KushkuleyBalanov.Chapter3.NestedProjection
public import KushkuleyBalanov.Chapter3.SubgroupModel

/-!
# Chapter 3. Composition of normal models

In a chain of three stabilizers the two successive normal representations
are orthogonal summands of the full normal representation at a G-fixed
point. Adding the two homogeneous cones gives a norm-preserving map of
the normal spaces. The iterated model splits into the homogeneous fixed
component and the sum of the two cones.
-/

@[expose] public section

noncomputable section

open Metric Set Submodule TauCeti TopComb.SphereTube
open scoped unitInterval RealInnerProductSpace

namespace KushkuleyBalanov

variable {G E V : Type*} [Group G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : G →* E ≃ₗᵢ[ℝ] E) (μ : G →* V ≃ₗᵢ[ℝ] V)
  (H : Subgroup G) [H.Normal]

local notation "P" => sphereFixedSpace (ρ.comp H.subtype)
local notation "Q" => sphereFixedSpace (μ.comp H.subtype)
local notation "R" => sphereFixedSpace (fixedQuotient ρ H)
local notation "A" => sphereFixedSpace ρ
local notation "Z" => sphereFixedSpace μ

variable [FiniteDimensional ℝ E]
  (u : C(sphere (0 : ↥(sphereFixedSpace (fixedQuotient ρ H))ᗮ) 1,
    sphere (0 : ↥(sphereFixedSpace (fixedQuotient μ H))ᗮ) 1))
  (w : C(sphere (0 : ↥(sphereFixedSpace (ρ.comp H.subtype))ᗮ) 1,
    sphere (0 : ↥(sphereFixedSpace (μ.comp H.subtype))ᗮ) 1))

/-- Sum of the two normal cones along the chain of fixed subspaces. -/
def nestedCone : C(E, V) where
  toFun x :=
    (sphereCone (fun y => (u y).val)
      (Rᗮ.orthogonalProjectionOnto ((P).orthogonalProjectionOnto x))).val.val +
    (sphereCone (fun y => (w y).val) (Pᗮ.orthogonalProjectionOnto x)).val
  continuous_toFun := by
    have hu := continuous_sphereCone u.continuous.subtype_val
      (fun y => (norm_eq_of_mem_sphere (u y)).le)
    have hw := continuous_sphereCone w.continuous.subtype_val
      (fun y => (norm_eq_of_mem_sphere (w y)).le)
    exact (hu.comp (Rᗮ.orthogonalProjectionOnto.continuous.comp
      (P).orthogonalProjectionOnto.continuous)).subtype_val.subtype_val.add
      (hw.comp Pᗮ.orthogonalProjectionOnto.continuous).subtype_val

local notation "N" => nestedCone ρ μ H u w

/-- Positive homogeneity on the ambient space. -/
theorem nestedCone_smul {r : ℝ} (hr : 0 ≤ r) (x : E) : N (r • x) = r • N x := by
  simp only [nestedCone, ContinuousMap.coe_mk, map_smul, sphereCone_smul hr, Submodule.coe_smul,
    smul_add]

theorem nestedCone_mem (x : E) : N x ∈ Zᗮ := by
  refine (Zᗮ).add_mem ((mem_subgroupNormal_iff μ H _).mp (Subtype.property _)) ?_
  intro z hz
  exact (show _ ∈ Qᗮ from Subtype.property _) z (fun h => hz h.val)

variable (d : C(sphere (0 : sphereFixedSpace (fixedQuotient ρ H)) 1 × I,
  sphereFixedSpace (fixedQuotient μ H))) (hb : ∀ p, ‖d p‖ ≤ 1)

local notation "f" => normalModel (fixedQuotient ρ H) (fixedQuotient μ H) d hb u
local notation "d₀" => ambientFixedMap ρ μ H d
local notation "b₀" => ambientFixedMap_norm_le ρ μ H d hb

private theorem nestedCone_paths (x : P) (t : I) :
    (sphereCone (f).curry x t).val =
      (sphereCone (d₀).curry (fixedQuotientEquiv ρ H ((R).orthogonalProjectionOnto x)) t).val +
      (sphereCone (fun y => (u y).val) (Rᗮ.orthogonalProjectionOnto x)).val.val := by
  rcases eq_zero_or_exists_eq_smul_coe_sphere x with rfl | ⟨r, hr, y, rfl⟩
  · simp only [map_zero, sphereCone_zero, ContinuousMap.zero_apply, Submodule.coe_zero,
      add_zero]
  have he : (sphereCone (d₀).curry
      (fixedQuotientEquiv ρ H ((R).orthogonalProjectionOnto y.val)) t).val =
      (fixedModel (fixedQuotient ρ H) (fixedQuotient μ H) d hb (y, t)).val := by
    rw [← fixedQuotient_project]
    exact fixedModel_restrict ρ μ H d hb y t
  simp only [map_smul, sphereCone_smul hr.le, sphereCone_coe, ContinuousMap.smul_apply,
    ContinuousMap.curry_apply, Submodule.coe_smul, he, ← smul_add]
  rfl

theorem nestedCone_project (x : E) : N (Aᗮ.starProjection x) = N x := by
  simp only [nestedCone, ContinuousMap.coe_mk, ← nestedNormalProject, ← outerNormalProject]

variable [FiniteDimensional ℝ V]

local notation "hf" => normalModel_norm_le (fixedQuotient ρ H) (fixedQuotient μ H) d hb u
local notation "F" => normalModel (ρ.comp H.subtype) (μ.comp H.subtype) f hf w

/-- The iterated model is a sum of the homogeneous fixed component and
the two normal cones, one for each step in the chain. -/
theorem normalModel_nestedCone (x : sphere (0 : E) 1) (t : I) :
    F (x, t) = fixedModel ρ μ d₀ b₀ (x, t) + N x.val := by
  have h := nestedCone_paths ρ μ H u d hb ((P).orthogonalProjectionOnto x.val) t
  rw [nestedProject] at h
  exact (congrArg (· + (sphereCone (fun y => (w y).val)
    (Pᗮ.orthogonalProjectionOnto x.val)).val) h).trans (add_assoc _ _ _)

end KushkuleyBalanov
