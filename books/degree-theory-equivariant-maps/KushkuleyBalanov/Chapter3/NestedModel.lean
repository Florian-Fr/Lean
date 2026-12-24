module

public import KushkuleyBalanov.Chapter3.NestedCone
public import KushkuleyBalanov.Chapter3.CylinderLift

/-!
# Chapter 3. A common direction map for two successive normal extensions

For the top stratum the sum of the successive cones restricts to a single
map of normal spheres. Applying the normal model construction to that map
gives exactly the same cylinder as extending first inside the H-fixed
space and then in the ambient space.
-/

@[expose] public section

noncomputable section

open Metric Set Submodule TauCeti
open scoped unitInterval RealInnerProductSpace

namespace KushkuleyBalanov

variable {G : Type*} {E V : Type} [Group G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : G →* E ≃ₗᵢ[ℝ] E) (μ : G →* V ≃ₗᵢ[ℝ] V)
  (H : Subgroup G) [H.Normal]

local notation "P" => sphereFixedSpace (ρ.comp H.subtype)
local notation "Q" => sphereFixedSpace (μ.comp H.subtype)
local notation "R" => sphereFixedSpace (fixedQuotient ρ H)
local notation "W" => sphereFixedSpace (fixedQuotient μ H)
local notation "A" => sphereFixedSpace ρ
local notation "Z" => sphereFixedSpace μ
local notation "D" => sphere (0 : ↥Aᗮ) 1
local notation "T" => sphere (0 : ↥Zᗮ) 1
local notation "U" => sphere (0 : ↥Rᗮ) 1
local notation "Y" => sphere (0 : ↥Pᗮ) 1

variable [FiniteDimensional ℝ E]

section Cone

variable (u : C(sphere (0 : ↥(sphereFixedSpace (fixedQuotient ρ H))ᗮ) 1,
    sphere (0 : ↥(sphereFixedSpace (fixedQuotient μ H))ᗮ) 1))
  (w : C(sphere (0 : ↥(sphereFixedSpace (ρ.comp H.subtype))ᗮ) 1,
    sphere (0 : ↥(sphereFixedSpace (μ.comp H.subtype))ᗮ) 1))

local notation "N" => nestedCone ρ μ H u w

/-- The two orthogonal components preserve their respective radii. -/
theorem nestedCone_norm (x : ↥Aᗮ) : ‖N x.val‖ = ‖x‖ := by
  let y := sphereCone (fun a => (u a).val)
    (Rᗮ.orthogonalProjectionOnto ((P).orthogonalProjectionOnto x.val))
  let z := sphereCone (fun a => (w a).val) (Pᗮ.orthogonalProjectionOnto x.val)
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y.val.val z.val
    (z.property y.val.val y.val.property)
  have hy : ‖y.val.val‖ = ‖Rᗮ.orthogonalProjectionOnto ((P).orthogonalProjectionOnto x.val)‖ :=
    norm_sphereCone (fun a => norm_eq_of_mem_sphere (u a)) _
  have hz : ‖z.val‖ = ‖Pᗮ.orthogonalProjectionOnto x.val‖ :=
    norm_sphereCone (fun a => norm_eq_of_mem_sphere (w a)) _
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖y.val.val + z.val‖ ^ 2 = _
  rw [sq, he, hy, hz, ← sq, ← sq, nestedNormal_norm_sq]

/-- Direction map of the composite normal extension. -/
def nestedDirection : C(D, T) :=
  ⟨fun x => ⟨⟨N x.val.val, nestedCone_mem ρ μ H u w _⟩, mem_sphere_zero_iff_norm.mpr
    ((nestedCone_norm ρ μ H u w x.val).trans (norm_eq_of_mem_sphere x))⟩,
    (((N).continuous.comp continuous_subtype_val.subtype_val).subtype_mk _).subtype_mk _⟩

/-- On the H-fixed normal sphere the composite direction agrees with u. -/
theorem nestedDirection_subgroup (x : U) :
    nestedDirection ρ μ H u w (subgroupNormalSphereIncl ρ H x) =
      subgroupNormalSphereIncl μ H (u x) := by
  have hz : Pᗮ.orthogonalProjectionOnto x.val.val.val = 0 :=
    orthogonalProjectionOnto_eq_zero_iff.mpr (by rw [orthogonal_orthogonal]; exact x.val.val.2)
  apply Subtype.ext
  apply Subtype.ext
  change N x.val.val.val = (u x).val.val.val
  simp only [nestedCone, ContinuousMap.coe_mk, hz, orthogonalProjectionOnto_mem_subspace_eq_self,
    sphereCone_zero, Submodule.coe_zero, add_zero, sphereCone_coe]

theorem nestedDirection_cone (x : ↥Aᗮ) :
    (sphereCone (fun a => (nestedDirection ρ μ H u w a).val) x).val = N x.val := by
  rcases eq_zero_or_exists_eq_smul_coe_sphere x with rfl | ⟨r, hr, y, rfl⟩
  · simp [nestedCone]
  rw [sphereCone_smul_coe hr.le, Submodule.coe_smul, Submodule.coe_smul,
    nestedCone_smul ρ μ H u w hr.le]
  rfl

variable [FiniteDimensional ℝ V]
  (d : C(sphere (0 : sphereFixedSpace (fixedQuotient ρ H)) 1 × I,
    sphereFixedSpace (fixedQuotient μ H))) (hb : ∀ p, ‖d p‖ ≤ 1)

local notation "f" => normalModel (fixedQuotient ρ H) (fixedQuotient μ H) d hb u
local notation "hf" => normalModel_norm_le (fixedQuotient ρ H) (fixedQuotient μ H) d hb u

/-- Equality of the iterated and direct normal extensions. -/
theorem normalModel_nestedDirection :
    normalModel (ρ.comp H.subtype) (μ.comp H.subtype) f hf w =
      normalModel ρ μ (ambientFixedMap ρ μ H d) (ambientFixedMap_norm_le ρ μ H d hb)
        (nestedDirection ρ μ H u w) := by
  ext ⟨x, t⟩
  rw [normalModel_nestedCone]
  exact congrArg (_ + ·) ((nestedCone_project ρ μ H u w x.val).symm.trans
    (nestedDirection_cone ρ μ H u w ((Aᗮ).orthogonalProjectionOnto x.val)).symm)

end Cone

variable [FiniteDimensional ℝ V]

/-- For a chain in Lemma 3.8, compatible equivariance at both stages
gives one G-equivariant normal direction map for every G-fixed zero.
The iterated and direct constructions agree throughout the cylinder. -/
theorem exists_nestedDirection (d : C(sphere (0 : R) 1 × I, W)) (hb : ∀ p, ‖d p‖ ≤ 1)
    (u : C(U, sphere (0 : ↥Wᗮ) 1))
    (hu : ∀ (q : G ⧸ H) (x y : U), fixedQuotient ρ H q x.val.val = y.val.val →
      fixedQuotient μ H q (u x).val.val = (u y).val.val)
    (w : C(Y, sphere (0 : ↥Qᗮ) 1))
    (hw : ∀ (g : G) (x y : Y), ρ g x.val.val = y.val.val →
      μ g (w x).val.val = (w y).val.val) :
    ∃ v : C(D, T), (∀ (g : G) (x y : D), ρ g x.val.val = y.val.val →
      μ g (v x).val.val = (v y).val.val) ∧
      normalModel (ρ.comp H.subtype) (μ.comp H.subtype)
        (normalModel (fixedQuotient ρ H) (fixedQuotient μ H) d hb u)
        (normalModel_norm_le _ _ d hb u) w =
      normalModel ρ μ (ambientFixedMap ρ μ H d) (ambientFixedMap_norm_le ρ μ H d hb) v := by
  refine ⟨nestedDirection ρ μ H u w, ?_, normalModel_nestedDirection ρ μ H u w d hb⟩
  intro g x y he
  let a : sphere (0 : E) 1 := ⟨x.val.val, x.property⟩
  let b : sphere (0 : E) 1 := ⟨y.val.val, y.property⟩
  have eq : orthogonalSphereMap ρ g a = b := Subtype.ext he
  have hu' := normalModel_equivariant (fixedQuotient ρ H) (fixedQuotient μ H) d hb u hu
  have h := subgroupNormalModel_equivariant ρ μ H _ (normalModel_norm_le _ _ d hb u) w
    (quotientCylinder_equivariant ρ μ H _ hu') hw g a 0
  have hfixed : fixedModel ρ μ (ambientFixedMap ρ μ H d) (ambientFixedMap_norm_le ρ μ H d hb)
      (orthogonalSphereMap ρ g a, 0) =
      μ g (fixedModel ρ μ (ambientFixedMap ρ μ H d) (ambientFixedMap_norm_le ρ μ H d hb) (a, 0)) :=
    fixedModel_equivariant ρ μ _ _ g a 0
  rw [normalModel_nestedCone, normalModel_nestedCone, hfixed, eq, map_add] at h
  exact (add_left_cancel h).symm

end KushkuleyBalanov
