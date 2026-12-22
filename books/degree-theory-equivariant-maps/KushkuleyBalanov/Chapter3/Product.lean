module

public import TopComb.TransformationGroups.NormSqProduct
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TopComb.TransformationGroups.PrincipalOrbit
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Chapter 3, §3.3. A defining function for the nonfree locus on a sphere

For a finite group of linear isometries, take the product of the squared
displacements by the nonidentity elements. Conjugation permutes the factors.
The product vanishes precisely where the stabilizer is nontrivial. The linear
product estimate gives a tangent vector of positive derivative at each point
on a sufficiently small positive level of the sphere restriction. Applying
the construction to the image group gives the nonprincipal locus even when
the action has a kernel.
-/

@[expose] public section

noncomputable section

open TopComb Metric Module Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace

namespace KushkuleyBalanov

variable {G E : Type*} [Group G] [Finite G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ρ : G →* E ≃ₗᵢ[ℝ] E)

/-- The factors are indexed by nonidentity elements. -/
def displacementIndices (G : Type*) [Group G] [Finite G] : Finset G :=
  letI := Fintype.ofFinite G
  Finset.univ.erase 1

@[simp] theorem mem_displacementIndices (g : G) :
    g ∈ displacementIndices G ↔ g ≠ 1 := by
  simp [displacementIndices]

/-- Displacement by a group element as a continuous linear operator. -/
def displacement (g : G) : E →L[ℝ] E :=
  (ρ g).toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E

omit [Finite G] in
@[simp] theorem displacement_apply (g : G) (x : E) :
    displacement ρ g x = ρ g x - x := rfl

/-- Product of squared displacements for a finite orthogonal action. -/
def displacementProduct : E → ℝ :=
  normSqProduct (displacement ρ) (displacementIndices G)

theorem displacementProduct_apply (x : E) :
    displacementProduct ρ x = ∏ g ∈ displacementIndices G, ‖ρ g x - x‖ ^ 2 := rfl

theorem displacementProduct_eq_zero_iff (x : E) :
    displacementProduct ρ x = 0 ↔ ∃ g : G, g ≠ 1 ∧ ρ g x = x := by
  simp only [displacementProduct, normSqProduct_eq_zero_iff, mem_displacementIndices,
    displacement_apply, sub_eq_zero]

/-- The displacement of a translate by a conjugate is the translate of the
original displacement. Hence conjugation permutes the factors in the product. -/
theorem displacementProduct_invariant (h : G) (x : E) :
    displacementProduct ρ (ρ h x) = displacementProduct ρ x := by
  rw [displacementProduct_apply, displacementProduct_apply]
  symm
  refine Finset.prod_equiv (MulAut.conj h).toEquiv ?_ ?_
  · intro g
    change g ∈ displacementIndices G ↔ MulAut.conj h g ∈ displacementIndices G
    simp
  · intro g _
    have he : ρ (MulAut.conj h g) (ρ h x) = ρ h (ρ g x) := by
      change (ρ (MulAut.conj h g) * ρ h) x = (ρ h * ρ g) x
      rw [← map_mul, ← map_mul, MulAut.conj_apply, mul_assoc, inv_mul_cancel, mul_one]
    change ‖ρ g x - x‖ ^ 2 = ‖ρ (MulAut.conj h g) (ρ h x) - ρ h x‖ ^ 2
    rw [he, ← map_sub, LinearIsometryEquiv.norm_map]

/-- **Lemma 3.7 in part** (p. 59), a product estimate for orthogonal actions.
At a nonfree unit vector `z`, all nearby free points have positive directional
derivative along `⟪x,z⟫ x - z`. This vector is tangent when `x` is a unit
vector. The estimate concerns the product of squared displacements, not the
book's function, and takes the place of items (iii) and (iv). -/
theorem lemma_3_7_orthogonal {z : E} (hz : ‖z‖ = 1)
    (hfix : ∃ g : G, g ≠ 1 ∧ ρ g z = z) :
    ∀ᶠ x in 𝓝 z, (∀ g : G, ρ g x = x → g = 1) →
      0 < fderiv ℝ (displacementProduct ρ) x (⟪x, z⟫ • x - z) := by
  have he := (displacementProduct_eq_zero_iff ρ z).mpr hfix
  filter_upwards [eventually_fderiv_normSqProduct_pos (displacement ρ)
    (displacementIndices G) hz he] with x hx hfree
  refine hx ((normSqProduct_nonneg _ _ _).lt_of_ne fun h => ?_)
  obtain ⟨g, hg, hfx⟩ := (displacementProduct_eq_zero_iff ρ x).mp h.symm
  exact hg (hfree g hfx)

/-- The action of `g` restricted to the unit sphere. -/
def orthogonalSphereMap (g : G) (x : sphere (0 : E) 1) : sphere (0 : E) 1 :=
  ⟨ρ g x, by simp⟩

/-- The sphere action induced by the orthogonal representation. -/
abbrev orthogonalSphereMulAction : MulAction G (sphere (0 : E) 1) where
  smul := orthogonalSphereMap ρ
  one_smul x := Subtype.ext (by change ρ 1 x = (x : E); rw [map_one]; rfl)
  mul_smul g h x := Subtype.ext (by
    change ρ (g * h) x = ρ g (ρ h x)
    rw [map_mul]
    rfl)

/-- The principal points are exactly the points whose stabilizer acts trivially
on the representation. A finite union of proper fixed subspaces cannot cover
the ambient real vector space. -/
theorem isPrincipalOrbit_orthogonalSphere_iff (x : sphere (0 : E) 1) :
    letI := orthogonalSphereMulAction ρ
    IsPrincipalOrbit G x ↔ ∀ g : G, g • x = x → ρ g = 1 := by
  let _ := orthogonalSphereMulAction ρ
  constructor
  · intro hx
    let I := {g : G // ρ g ≠ 1}
    let F (g : I) := LinearMap.ker (displacement ρ g.val).toLinearMap
    have hproper (g : I) : F g ≠ ⊤ := by
      intro h
      refine g.property (LinearIsometryEquiv.ext fun y => ?_)
      have hy : y ∈ F g := h.ge Submodule.mem_top
      exact sub_eq_zero.mp (show ρ g.val y - y = 0 from LinearMap.mem_ker.mp hy)
    obtain ⟨z, hz⟩ := Submodule.exists_forall_notMem_of_forall_ne_top F hproper
    by_cases hz0 : z = 0
    · intro g _
      by_contra h
      exact hz ⟨g, h⟩ (hz0 ▸ Submodule.zero_mem _)
    let y : sphere (0 : E) 1 :=
      ⟨NormedSpace.normalize z, mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hz0)⟩
    obtain ⟨h, hh⟩ := hx.2 y
    intro g hg
    have hfix : MulAut.conj h g • y = y := MulAction.mem_stabilizer_iff.mp
      (hh (Subgroup.mem_map_of_mem _ (MulAction.mem_stabilizer_iff.mpr hg)))
    have hker : ρ (MulAut.conj h g) = 1 := by
      by_contra hn
      refine hz ⟨_, hn⟩ (LinearMap.mem_ker.mpr ?_)
      change ρ (MulAut.conj h g) z - z = 0
      have hzy : ‖z‖ • (y : E) = z := NormedSpace.norm_smul_normalize z
      have hfix' : ρ (MulAut.conj h g) y = (y : E) := congrArg Subtype.val hfix
      exact sub_eq_zero.mpr (by conv_lhs => rw [← hzy, map_smul, hfix', hzy])
    rw [MulAut.conj_apply, map_mul, map_mul, map_inv, mul_inv_eq_one] at hker
    exact mul_left_cancel (hker.trans (mul_one _).symm)
  · intro hx
    refine ⟨⟨x, rfl⟩, fun y => ⟨1, ?_⟩⟩
    rintro _ ⟨g, hg, rfl⟩
    apply MulAction.mem_stabilizer_iff.mpr
    apply Subtype.ext
    change ρ (MulAut.conj 1 g) y = (y : E)
    simp [hx g (MulAction.mem_stabilizer_iff.mp hg)]

variable {n : ℕ} [Fact (finrank ℝ E = n + 1)]

omit [Finite G] in
/-- Each group element acts smoothly on the sphere. -/
theorem contMDiff_orthogonalSphereMap (g : G) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (orthogonalSphereMap ρ g) := by
  apply ContMDiff.codRestrict_sphere
  exact (ρ g).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff.comp
    contMDiff_coe_sphere

/-- A tangent direction of positive derivative in the ambient space witnesses
a nonzero manifold differential of the restriction. -/
private theorem mfderiv_restrict_sphere_ne_zero {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : sphere (0 : E) 1) (v : E) (hv : ⟪(x : E), v⟫ = 0) (hp : 0 < fderiv ℝ f x v) :
    mfderiv (𝓡 n) 𝓘(ℝ) (f ∘ Subtype.val) x ≠ 0 := by
  have hv' : v ∈ (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x).range := by
    rw [range_mvfderiv_subtypeVal, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hv
  obtain ⟨w, hw⟩ := hv'
  have hcoe := (contMDiff_coe_sphere (m := 1) (n := n) x).mdifferentiableAt one_ne_zero
  intro hz
  have hz' : mvfderiv (𝓡 n) (f ∘ Subtype.val) x = 0 := by simp [mvfderiv, hz]
  rw [mvfderiv_comp x (hf.contMDiff.mdifferentiableAt (by simp)) hcoe,
    mvfderiv_eq_fderiv] at hz'
  apply hp.ne'
  rw [← hw]
  exact congrArg (fun L => L w) hz'

/-- **Lemma 3.6** (pp. 58–60) on representation spheres for finite groups.
The smooth invariant function is defined on the entire sphere. Its zero set
is the nonfree locus, and its manifold differential is nonzero on every
sufficiently small positive level. -/
theorem lemma_3_6_orthogonal_sphere :
    ∃ (f : sphere (0 : E) 1 → ℝ) (c : ℝ), 0 < c ∧ ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f ∧
      (∀ g x, f (orthogonalSphereMap ρ g x) = f x) ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, f x = 0 ↔ ∃ g : G, g ≠ 1 ∧ orthogonalSphereMap ρ g x = x) ∧
      ∀ x, 0 < f x → f x ≤ c → mfderiv (𝓡 n) 𝓘(ℝ) f x ≠ 0 := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have hf : ContDiff ℝ ∞ (displacementProduct ρ) := contDiff_normSqProduct _ _
  obtain ⟨c, hc, hreg⟩ := exists_regular_levels_normSqProduct (displacement ρ)
    (displacementIndices G)
  refine ⟨displacementProduct ρ ∘ Subtype.val, c, hc, hf.contMDiff.comp contMDiff_coe_sphere,
    fun g x => displacementProduct_invariant ρ g x, fun x => normSqProduct_nonneg _ _ _,
    fun x => ?_, fun x hp hle => ?_⟩
  · simp only [Function.comp_apply, displacementProduct_eq_zero_iff, Subtype.ext_iff,
      orthogonalSphereMap]
  · obtain ⟨v, hv, hvp⟩ := hreg x (norm_eq_of_mem_sphere x) hp hle
    exact mfderiv_restrict_sphere_ne_zero hf x v hv hvp

/-- **Lemma 3.6** for finite orthogonal actions on spheres, including actions
with a kernel. Passing to the image group counts each nonidentity
isometry once. -/
theorem lemma_3_6_orthogonal_principal :
    letI := orthogonalSphereMulAction ρ
    ∃ (f : sphere (0 : E) 1 → ℝ) (c : ℝ), 0 < c ∧ ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f ∧
      (∀ (g : G) x, f (g • x) = f x) ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, f x = 0 ↔ ¬ IsPrincipalOrbit G x) ∧
      ∀ x, 0 < f x → f x ≤ c → mfderiv (𝓡 n) 𝓘(ℝ) f x ≠ 0 := by
  let _ := orthogonalSphereMulAction ρ
  have : Finite ρ.range := Finite.of_surjective _ ρ.rangeRestrict_surjective
  obtain ⟨f, c, hc, hf, hi, hp, hz, hr⟩ :=
    lemma_3_6_orthogonal_sphere (n := n) ρ.range.subtype
  refine ⟨f, c, hc, hf, fun g x => hi (ρ.rangeRestrict g) x, hp, fun x => ?_, hr⟩
  rw [hz, isPrincipalOrbit_orthogonalSphere_iff ρ x]
  constructor
  · rintro ⟨g, hg, hfix⟩ h
    obtain ⟨k, rfl⟩ := ρ.rangeRestrict_surjective g
    exact hg (Subtype.ext (h k hfix))
  · intro h
    push Not at h
    obtain ⟨g, hfix, hg⟩ := h
    exact ⟨ρ.rangeRestrict g, fun he => hg (congrArg Subtype.val he), hfix⟩

end KushkuleyBalanov
