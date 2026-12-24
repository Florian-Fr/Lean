module

public import KushkuleyBalanov.Chapter3.ChainDirection

/-!
# Chapter 3. Restricting the normal model to an intermediate fixed sphere

Suppose H is normal in G. Projecting an H-fixed vector onto the G-fixed
space agrees with projecting inside the H-fixed space for the quotient
action. Thus whenever an ambient direction map extends the direction
map on that smaller sphere, the two normal models agree on its cylinder.
-/

@[expose] public section

noncomputable section

open Metric Set Submodule TauCeti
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
local notation "W" => sphereFixedSpace (fixedQuotient μ H)
local notation "A" => sphereFixedSpace ρ
local notation "C₀" => sphereFixedSpace μ
local notation "B" => sphere (0 : R) 1

/-- The sphere of the quotient fixed space identifies with the G-fixed sphere. -/
def ambientFixedSphereEquiv : B ≃ₜ sphere (0 : A) 1 where
  toFun x := ⟨fixedQuotientEquiv ρ H x.val, x.property⟩
  invFun x := ⟨(fixedQuotientEquiv ρ H).symm x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((fixedQuotientEquiv ρ H).continuous.comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((fixedQuotientEquiv ρ H).symm.continuous.comp
    continuous_subtype_val).subtype_mk _

theorem fixedSphereIncl_ambientFixedSphereEquiv (x : B) :
    fixedSphereIncl ρ (ambientFixedSphereEquiv ρ H x) =
      fixedSphereIncl (ρ.comp H.subtype) (fixedSphereIncl (fixedQuotient ρ H) x) := rfl

variable (d : C(sphere (0 : sphereFixedSpace (fixedQuotient ρ H)) 1 × I,
  sphereFixedSpace (fixedQuotient μ H)))

/-- Transport the fixed cylinder data to the ambient fixed spaces. -/
def ambientFixedMap : C(sphere (0 : A) 1 × I, C₀) where
  toFun p := fixedQuotientEquiv μ H (d ((ambientFixedSphereEquiv ρ H).symm p.1, p.2))
  continuous_toFun := (fixedQuotientEquiv μ H).continuous.comp (d.continuous.comp
    (((ambientFixedSphereEquiv ρ H).symm.continuous.comp continuous_fst).prodMk continuous_snd))

theorem ambientFixedMap_apply (x : B) (t : I) :
    ambientFixedMap ρ μ H d (ambientFixedSphereEquiv ρ H x, t) =
      fixedQuotientEquiv μ H (d (x, t)) := rfl

theorem ambientFixedMap_eq_zero_iff (x : B) (t : I) :
    ambientFixedMap ρ μ H d (ambientFixedSphereEquiv ρ H x, t) = 0 ↔ d (x, t) = 0 := by
  rw [ambientFixedMap_apply, map_eq_zero_iff _ (fixedQuotientEquiv μ H).injective]

theorem ambientFixedMap_norm_le (hb : ∀ p, ‖d p‖ ≤ 1) :
    ∀ p, ‖ambientFixedMap ρ μ H d p‖ ≤ 1 :=
  fun p => hb ((ambientFixedSphereEquiv ρ H).symm p.1, p.2)

variable [FiniteDimensional ℝ E]

/-- The orthogonal projection onto the full fixed space respects the
identification of fixed spaces for the quotient action. -/
theorem fixedQuotient_project (x : P) :
    (A).orthogonalProjectionOnto x.val =
      fixedQuotientEquiv ρ H ((R).orthogonalProjectionOnto x) := by
  apply Subtype.ext
  apply eq_starProjection_of_mem_orthogonal (Subtype.property _)
  intro y hy
  exact sub_starProjection_mem_orthogonal x _ ((fixedQuotientEquiv ρ H).symm ⟨y, hy⟩).property

omit [FiniteDimensional ℝ E] in
private theorem restrict_cone
    {U X Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : U →ₗᵢ[ℝ] E) (φ : sphere (0 : U) 1 → X) (ψ : sphere (0 : E) 1 → Y)
    (j : X →ₗ[ℝ] V) (k : Y →ₗ[ℝ] V)
    (e : sphere (0 : U) 1 → sphere (0 : E) 1) (he : ∀ x, (e x).val = i x.val)
    (h : ∀ x, k (ψ (e x)) = j (φ x)) (x : U) :
    k (sphereCone ψ (i x)) = j (sphereCone φ x) := by
  rcases eq_zero_or_exists_eq_smul_coe_sphere x with rfl | ⟨r, hr, u, rfl⟩
  · simp
  rw [map_smul, ← he, sphereCone_smul_coe hr.le, sphereCone_smul_coe hr.le,
    map_smul, map_smul, h]

/-- Compatibility for the homogeneous extension of the fixed cylinder data. -/
theorem fixedModel_restrict (hb : ∀ p, ‖d p‖ ≤ 1) (x : sphere (0 : P) 1) (t : I) :
    fixedModel ρ μ (ambientFixedMap ρ μ H d) (ambientFixedMap_norm_le ρ μ H d hb)
      (fixedSphereIncl (ρ.comp H.subtype) x, t) =
      (fixedModel (fixedQuotient ρ H) (fixedQuotient μ H) d hb (x, t) : V) := by
  simp only [fixedModel, ContinuousMap.coe_mk, fixedSphereIncl, fixedQuotient_project]
  exact restrict_cone (fixedQuotientEquiv ρ H).toLinearIsometry d.curry
    (ambientFixedMap ρ μ H d).curry
    ((Q).subtype.comp ((W).subtype.comp (ContinuousMap.evalCLM ℝ t).toLinearMap))
    ((C₀).subtype.comp (ContinuousMap.evalCLM ℝ t).toLinearMap)
    (ambientFixedSphereEquiv ρ H) (fun _ => rfl) (fun _ => rfl) _

/-- In the complementary summand the identification is by inclusion. -/
theorem fixedQuotient_normalProject (x : P) :
    Aᗮ.orthogonalProjectionOnto x.val =
      subgroupNormalIncl ρ H (Rᗮ.orthogonalProjectionOnto x) := by
  apply Subtype.ext
  have h : (A).starProjection x.val = ((R).starProjection x).val :=
    congrArg Subtype.val (fixedQuotient_project ρ H x)
  rw [subgroupNormalIncl_apply, coe_orthogonalProjectionOnto_apply,
    coe_orthogonalProjectionOnto_apply, starProjection_orthogonal_val,
    starProjection_orthogonal_val, h]
  rfl

/-- If the direction map on the ambient sphere extends the map on the
H-fixed normal sphere, the normal model at the top stratum of Lemma 3.8
restricts to the model for the quotient action on the H-fixed cylinder. -/
theorem normalModel_restrict (hb : ∀ p, ‖d p‖ ≤ 1)
    (u : C(sphere (0 : ↥Rᗮ) 1, sphere (0 : ↥Wᗮ) 1))
    (v : C(sphere (0 : ↥Aᗮ) 1, sphere (0 : ↥C₀ᗮ) 1))
    (huv : ∀ y, v (subgroupNormalSphereIncl ρ H y) = subgroupNormalSphereIncl μ H (u y))
    (x : sphere (0 : P) 1) (t : I) :
    normalModel ρ μ (ambientFixedMap ρ μ H d) (ambientFixedMap_norm_le ρ μ H d hb) v
      (fixedSphereIncl (ρ.comp H.subtype) x, t) =
      (normalModel (fixedQuotient ρ H) (fixedQuotient μ H) d hb u (x, t) : V) := by
  simp only [normalModel, ContinuousMap.coe_mk, Submodule.coe_add]
  refine congrArg₂ (· + ·) (fixedModel_restrict ρ μ H d hb x t) ?_
  simp only [fixedSphereIncl, ContinuousMap.coe_mk, fixedQuotient_normalProject]
  exact restrict_cone (subgroupNormalIncl ρ H) (fun y => (u y).val) (fun y => (v y).val)
    ((Q).subtype.comp Wᗮ.subtype) C₀ᗮ.subtype
    (subgroupNormalSphereIncl ρ H) (fun _ => rfl)
    (fun y => congrArg (fun z => z.val.val) (huv y)) _

end KushkuleyBalanov
