module

public import KushkuleyBalanov.Chapter3.SphereTube
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Chapter 3. A normal model at zeros on a fixed cylinder

Extend the data on the fixed sphere and a choice of normal sphere map
by positive homogeneity on the two orthogonal summands. The first cone
takes values in the space of paths on the time interval, so continuity
also holds on the pure normal sphere. The second cone preserves the
normal radius and detects the intersection with the fixed cylinder.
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

local notation "P" => sphereFixedSpace ρ
local notation "Q" => sphereFixedSpace μ
local notation "S" => sphere (0 : E) 1
local notation "B" => sphere (0 : P) 1
local notation "D" => sphere (0 : ↥Pᗮ) 1
local notation "T" => sphere (0 : ↥Qᗮ) 1

/-- Inclusion of the fixed sphere in the representation sphere. -/
def fixedSphereIncl : C(B, S) :=
  ⟨fun x => ⟨x.val.val, x.property⟩, continuous_subtype_val.subtype_val.subtype_mk _⟩

theorem fixedSphereIncl_injective : Function.Injective (fixedSphereIncl ρ) :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : S → E) h))

theorem mem_range_fixedSphereIncl (x : S) : x ∈ range (fixedSphereIncl ρ) ↔ x.val ∈ P := by
  constructor
  · rintro ⟨y, rfl⟩
    exact y.val.property
  · intro hx
    exact ⟨⟨⟨x, hx⟩, x.property⟩, rfl⟩

variable [FiniteDimensional ℝ E]
  (f : C(sphere (0 : sphereFixedSpace ρ) 1 × I, sphereFixedSpace μ)) (hb : ∀ p, ‖f p‖ ≤ 1)
  (ψ : C(sphere (0 : ↥(sphereFixedSpace ρ)ᗮ) 1, sphere (0 : ↥(sphereFixedSpace μ)ᗮ) 1))

/-- The fixed component of the cylinder, homogeneous in the fixed directions. -/
def fixedModel : C(S × I, V) where
  toFun p := ((sphereCone f.curry ((P).orthogonalProjectionOnto p.1.val) p.2 : Q) : V)
  continuous_toFun := by
    have h := continuous_sphereCone f.curry.continuous
      (fun x => (ContinuousMap.norm_le (f.curry x) zero_le_one).mpr fun t => hb (x, t))
    exact ((h.comp ((P).orthogonalProjectionOnto.continuous.comp
      continuous_fst.subtype_val)).eval continuous_snd).subtype_val

local notation "H" => fixedModel ρ μ f hb

/-- On the fixed cylinder the conical extension agrees with f. -/
theorem fixedModel_fixed (x : B) (t : I) :
    H (fixedSphereIncl ρ x, t) = (f (x, t) : V) := by
  simp only [fixedModel, ContinuousMap.coe_mk, fixedSphereIncl,
    orthogonalProjectionOnto_mem_subspace_eq_self, sphereCone_coe, ContinuousMap.curry_apply]

/-- The fixed component is invariant, with values fixed by the action on V. -/
theorem fixedModel_equivariant :
    letI := orthogonalSphereMulAction ρ
    ∀ (g : G) x t, H (g • x, t) = μ g (H (x, t)) := by
  let _ := orthogonalSphereMulAction ρ
  intro g x t
  have h : (P).orthogonalProjectionOnto (g • x : S).val = (P).orthogonalProjectionOnto x.val :=
    Subtype.ext (sphereFixedSpace_project ρ g x.val)
  have hv : H (x, t) ∈ Q := Subtype.property _
  rw [show μ g (H (x, t)) = H (x, t) from hv g]
  simp only [fixedModel, ContinuousMap.coe_mk, h]

theorem fixedModel_norm_le_projection (p : S × I) :
    ‖H p‖ ≤ ‖(P).starProjection p.1.val‖ := by
  change ‖sphereCone f.curry ((P).orthogonalProjectionOnto p.1.val) p.2‖ ≤
    ‖(P).orthogonalProjectionOnto p.1.val‖
  rcases eq_zero_or_exists_eq_smul_coe_sphere ((P).orthogonalProjectionOnto p.1.val) with
    h | ⟨r, hr, u, h⟩
  · rw [h, sphereCone_zero]
    exact le_of_eq (norm_zero.trans (norm_zero (E := ↥P)).symm)
  rw [h, sphereCone_smul_coe hr.le, ContinuousMap.smul_apply, ContinuousMap.curry_apply,
    norm_smul, norm_smul, norm_eq_of_mem_sphere]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

theorem fixedModel_norm_le (p : S × I) : ‖H p‖ ≤ 1 := by
  have h := pythagoras P p.1.val
  rw [norm_eq_of_mem_sphere] at h
  refine (fixedModel_norm_le_projection ρ μ f hb p).trans ?_
  nlinarith [sq_nonneg (radius P p.1.val)]

/-- The two cones defining the normal model on the entire cylinder. -/
def normalModel : C(S × I, V) where
  toFun p := H p +
    ((sphereCone (fun u => (ψ u).val) (Pᗮ.orthogonalProjectionOnto p.1.val) : Qᗮ) : V)
  continuous_toFun := by
    have h := continuous_sphereCone ψ.continuous.subtype_val
      (fun x => (norm_eq_of_mem_sphere (ψ x)).le)
    exact (H).continuous.add
      (h.comp (Pᗮ.orthogonalProjectionOnto.continuous.comp continuous_fst.subtype_val)).subtype_val

local notation "F" => normalModel ρ μ f hb ψ

/-- Restriction to the fixed sphere recovers the given cylinder data. -/
theorem normalModel_fixed (x : B) (t : I) :
    F (fixedSphereIncl ρ x, t) = (f (x, t) : V) := by
  have h : Pᗮ.orthogonalProjectionOnto (fixedSphereIncl ρ x).val = 0 := by
    apply Subtype.ext
    rw [coe_orthogonalProjectionOnto_apply, starProjection_orthogonal_val,
      starProjection_eq_self_iff.mpr (show (fixedSphereIncl ρ x).val ∈ P from x.val.property),
      sub_self]
    rfl
  simp only [normalModel, ContinuousMap.coe_mk, fixedModel_fixed, h, sphereCone_zero,
    Submodule.coe_zero, add_zero]

variable [FiniteDimensional ℝ V]

/-- The tangential component is a cone with values in paths. -/
theorem normalModel_tangent (p : S × I) : (Q).starProjection (F p) = H p := by
  apply eq_starProjection_of_mem_orthogonal (show H p ∈ Q from Subtype.property _)
  simp only [normalModel, ContinuousMap.coe_mk, add_sub_cancel_left]
  exact Subtype.property _

/-- The normal component is the time-independent cone over ψ. -/
theorem normalModel_normal (p : S × I) :
    Qᗮ.starProjection (F p) =
      ((sphereCone (fun u => (ψ u).val) (Pᗮ.orthogonalProjectionOnto p.1.val) : Qᗮ) : V) := by
  rw [starProjection_orthogonal_val, normalModel_tangent]
  exact add_sub_cancel_left _ _

/-- The normal radius is unchanged throughout the cylinder. -/
theorem normalModel_radius (p : S × I) :
    radius Q (F p) = radius P p.1.val := by
  rw [radius, normalModel_normal, Submodule.norm_coe,
    norm_sphereCone (fun u => norm_eq_of_mem_sphere (ψ u))]
  rfl

/-- The model maps the entire cylinder into the closed ball. -/
theorem normalModel_norm_le (p : S × I) : ‖F p‖ ≤ 1 := by
  have h := pythagoras Q (F p)
  rw [normalModel_tangent, normalModel_radius] at h
  have hs := pythagoras P p.1.val
  rw [norm_eq_of_mem_sphere] at hs
  nlinarith [fixedModel_norm_le_projection ρ μ f hb p, norm_nonneg (H p),
    norm_nonneg ((P).starProjection p.1.val)]

/-- Every sphere-valued time slice of the fixed cylinder extends to a
sphere-valued time slice of the representation sphere. -/
theorem normalModel_norm_eq (t : I) (ht : ∀ x, ‖f (x, t)‖ = 1) (x : S) :
    ‖F (x, t)‖ = 1 := by
  have h : ‖H (x, t)‖ = ‖(P).starProjection x.val‖ := by
    change ‖sphereCone f.curry ((P).orthogonalProjectionOnto x.val) t‖ =
      ‖(P).orthogonalProjectionOnto x.val‖
    rcases eq_zero_or_exists_eq_smul_coe_sphere ((P).orthogonalProjectionOnto x.val) with
      hz | ⟨r, hr, u, hu⟩
    · rw [hz, sphereCone_zero, ContinuousMap.zero_apply, norm_zero, norm_zero]
    rw [hu, sphereCone_smul_coe hr.le, ContinuousMap.smul_apply, ContinuousMap.curry_apply,
      norm_smul, norm_smul, ht, norm_eq_of_mem_sphere]
  have hq := pythagoras Q (F (x, t))
  rw [normalModel_tangent, normalModel_radius, h] at hq
  have hp := pythagoras P x.val
  rw [norm_eq_of_mem_sphere] at hp
  nlinarith [norm_nonneg (F (x, t))]

theorem normalModel_mem_fixed_iff (p : S × I) : F p ∈ Q ↔ p.1.val ∈ P := by
  rw [← radius_zero_iff, normalModel_radius, radius_zero_iff]

/-- The only zeros are those on the original fixed cylinder. -/
theorem normalModel_eq_zero_iff (p : S × I) :
    F p = 0 ↔ ∃ x, fixedSphereIncl ρ x = p.1 ∧ f (x, p.2) = 0 := by
  rcases p with ⟨x, t⟩
  constructor
  · intro h
    have hm := (normalModel_mem_fixed_iff ρ μ f hb ψ (x, t)).mp (h ▸ (Q).zero_mem)
    obtain ⟨y, hy⟩ := (mem_range_fixedSphereIncl ρ x).mpr hm
    subst x
    exact ⟨y, rfl, Submodule.coe_eq_zero.mp ((normalModel_fixed ρ μ f hb ψ y t).symm.trans h)⟩
  · rintro ⟨y, hy, hz⟩
    change fixedSphereIncl ρ y = x at hy
    subst x
    rw [normalModel_fixed, show f (y, t) = 0 from hz, Submodule.coe_zero]

theorem normalModel_zeroSet :
    (F ⁻¹' {0}) = Prod.map (fixedSphereIncl ρ) id '' (f ⁻¹' {0}) := by
  ext ⟨x, t⟩
  change F (x, t) = 0 ↔ _
  rw [normalModel_eq_zero_iff]
  constructor
  · rintro ⟨y, hy, hz⟩
    exact ⟨(y, t), hz, Prod.ext hy rfl⟩
  · rintro ⟨⟨y, s⟩, hz, he⟩
    change (fixedSphereIncl ρ y, s) = (x, t) at he
    cases he
    exact ⟨y, rfl, hz⟩

omit [FiniteDimensional ℝ V] in
private theorem normalSphereCone_equivariant
    (hψ : ∀ (g : G) (x y : D), ρ g x.val.val = y.val.val →
      μ g (ψ x).val.val = (ψ y).val.val)
    (g : G) (x y : ↥Pᗮ) (h : ρ g x.val = y.val) :
    (sphereCone (fun u => (ψ u).val) y : Qᗮ).val =
      μ g (sphereCone (fun u => (ψ u).val) x : Qᗮ).val := by
  rcases eq_zero_or_exists_eq_smul_coe_sphere x with rfl | ⟨r, hr, u, rfl⟩
  · have hy : y = 0 := Subtype.ext (h.symm.trans (map_zero _))
    rw [hy, sphereCone_zero, Submodule.coe_zero, map_zero]
  have hm : ρ g u.val.val ∈ Pᗮ := by
    apply starProjection_eq_self_iff.mp
    rw [sphereFixedSpace_normal, starProjection_eq_self_iff.mpr u.val.property]
  let v : D := ⟨⟨ρ g u.val.val, hm⟩, mem_sphere_zero_iff_norm.mpr
    ((ρ g).norm_map u.val.val |>.trans (norm_eq_of_mem_sphere u))⟩
  have hy : y = r • v.val := by
    apply Subtype.ext
    rw [← h, Submodule.coe_smul, map_smul]
    rfl
  rw [hy, sphereCone_smul_coe hr.le, sphereCone_smul_coe hr.le, Submodule.coe_smul,
    Submodule.coe_smul, map_smul, hψ g u v rfl]

omit [FiniteDimensional ℝ V] in
/-- Equivariance requires only the given map on the normal spheres to
intertwine the two orthogonal actions. -/
theorem normalModel_equivariant
    (hψ : ∀ (g : G) (x y : D), ρ g x.val.val = y.val.val →
      μ g (ψ x).val.val = (ψ y).val.val) :
    letI := orthogonalSphereMulAction ρ
    ∀ (g : G) x t, F (g • x, t) = μ g (F (x, t)) := by
  let _ := orthogonalSphereMulAction ρ
  intro g x t
  have h := normalSphereCone_equivariant ρ μ ψ hψ g (Pᗮ.orthogonalProjectionOnto x.val)
    (Pᗮ.orthogonalProjectionOnto (g • x : S).val) (sphereFixedSpace_normal ρ g x.val).symm
  simp only [normalModel, ContinuousMap.coe_mk, fixedModel_equivariant ρ μ f hb g x t, h, map_add]

end KushkuleyBalanov
