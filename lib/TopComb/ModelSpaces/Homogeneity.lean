module

public import TopComb.HyperbolicPlane.Homogeneity
public import TopComb.MetricCones.SpaceForms
public import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity

/-!
# Homogeneity of the model spaces

In a model space of finite dimension every isometry between two subsets extends to an isometry of
the space: the model spaces are fully homogeneous (`TopComb.HyperbolicPlane.IsFullyHomogeneous`). In
particular a triangle is determined by its sides up to an isometry of the space, and there is an
isometry that takes a given point to a given point.

* `isFullyHomogeneous_innerProductSpace`, `isFullyHomogeneous_angSphere`,
  `isFullyHomogeneous_hyperbolicSpace`: Euclidean spaces, spheres with the angular metric,
  hyperbolic spaces, of every finite dimension.
* `isFullyHomogeneous_kCone`: the cones `KCone κ (AngSphere E)`, the model spaces for every `κ`.
* `IsFullyHomogeneous.scaledSpace`: scaling of the metric.
* `exists_isometryEquiv_eq_origin`: in every dimension the isometries of a
  hyperbolic space act transitively. The isometry is a reflection for the Lorentz form.
* `exists_isometryEquiv_triangle`: **triangles with the same sides are congruent.**

The proof for families of vectors is the theorem on Gram matrices
`TauCeti.exists_linearIsometryEquiv_of_inner_eq`.
-/

public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.Discontinuity
  TopComb.HyperbolicPlane TopComb.MetricConvergence
open scoped InnerProductSpace RealInnerProductSpace

namespace TopComb.ModelSpaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {κ : ℝ}

/-- Scaling of the metric of a fully homogeneous space. -/
theorem _root_.TopComb.HyperbolicPlane.IsFullyHomogeneous.scaledSpace {X : Type*} [MetricSpace X]
    (hX : IsFullyHomogeneous X) (c : ℝ) [NeZero c] : IsFullyHomogeneous (ScaledSpace c X) := by
  intro A f hf
  have hc : |c| ≠ 0 := abs_ne_zero.2 (NeZero.ne c)
  obtain ⟨F, hF⟩ := hX (toScaled c ⁻¹' A)
    (fun a => (toScaled c).symm (f ⟨toScaled c a, a.2⟩)) (Isometry.of_dist_eq fun a b => by
      have h := hf.dist_eq ⟨toScaled c a, a.2⟩ ⟨toScaled c b, b.2⟩
      rw [dist_scaledSpace, Subtype.dist_eq, dist_toScaled] at h
      exact mul_left_cancel₀ hc h)
  exact ⟨scaledCongr c F, fun a => congrArg (toScaled c) (hF ⟨(toScaled c).symm a, a.2⟩)⟩

/-- **Euclidean spaces are fully homogeneous.** -/
theorem isFullyHomogeneous_innerProductSpace [FiniteDimensional ℝ E] : IsFullyHomogeneous E := by
  intro A f hf
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · exact ⟨.refl E, fun a => a.2.elim⟩
  have key (a b : A) : ⟪(a : E) - a₀, (b : E) - a₀⟫ = ⟪f a - f ⟨a₀, ha₀⟩, f b - f ⟨a₀, ha₀⟩⟫ := by
    have h1 := hf.dist_eq a ⟨a₀, ha₀⟩
    have h2 := hf.dist_eq b ⟨a₀, ha₀⟩
    have h3 := hf.dist_eq a b
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm] at h1 h2 h3
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, h1, h2, h3]
  obtain ⟨L, hL⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq key
  refine ⟨((IsometryEquiv.subRight a₀).trans L.toIsometryEquiv).trans
    (IsometryEquiv.addRight (f ⟨a₀, ha₀⟩)), fun a => ?_⟩
  change L ((a : E) - a₀) + f ⟨a₀, ha₀⟩ = f a
  rw [hL, sub_add_cancel]

/-- **Spheres with the angular metric are fully homogeneous.** -/
theorem isFullyHomogeneous_angSphere [FiniteDimensional ℝ E] :
    IsFullyHomogeneous (AngSphere E) := by
  intro A f hf
  have key (a b : A) : ⟪((a : AngSphere E) : E), (b : AngSphere E)⟫ = ⟪(f a : E), f b⟫ := by
    rw [← cos_angDist_angSphere, ← cos_angDist_angSphere, angDist_angSphere, angDist_angSphere,
      hf.dist_eq, Subtype.dist_eq]
  obtain ⟨L, hL⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq key
  exact ⟨AngSphere.mapEquiv L, fun a => AngSphere.ext (hL a)⟩

section Hyperbolic

/-- The reflection for the Lorentz form that exchanges `p` and `q`. -/
private noncomputable def lorentzReflection (p q x : ℝ × E) : ℝ × E :=
  x - (2 * lorentz E x (p - q) / lorentz E (p - q) (p - q)) • (p - q)

private theorem lorentz_lorentzReflection {p q : ℝ × E} (h : lorentz E (p - q) (p - q) ≠ 0)
    (x y : ℝ × E) :
    lorentz E (lorentzReflection p q x) (lorentzReflection p q y) = lorentz E x y := by
  generalize hv : p - q = v at h
  simp only [lorentzReflection, hv, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul]
  rw [lorentz_comm v y]
  field_simp
  ring

private theorem lorentzReflection_involutive {p q : ℝ × E} (h : lorentz E (p - q) (p - q) ≠ 0)
    (x : ℝ × E) : lorentzReflection p q (lorentzReflection p q x) = x := by
  generalize hv : p - q = v at h
  simp only [lorentzReflection, hv, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul]
  rw [sub_sub, ← add_smul, sub_eq_self]
  convert zero_smul ℝ v
  field_simp
  ring

private theorem lorentzReflection_right {p q : ℝ × E} (h : lorentz E (p - q) (p - q) ≠ 0)
    (hpq : lorentz E p p = lorentz E q q) : lorentzReflection p q q = p := by
  have : 2 * lorentz E q (p - q) / lorentz E (p - q) (p - q) = -1 := by
    rw [div_eq_iff h]
    simp only [map_sub, LinearMap.sub_apply]
    rw [lorentz_comm p q]
    linarith
  rw [lorentzReflection, this]
  simp

/-- **The isometries of a hyperbolic space act transitively**, in every dimension. The isometry is
the reflection for the Lorentz form that exchanges `p` and the point `origin`. -/
theorem exists_isometryEquiv_eq_origin (p : HyperbolicSpace E) :
    ∃ F : HyperbolicSpace E ≃ᵢ HyperbolicSpace E, F p = .origin := by
  by_cases hp : p = .origin
  · exact ⟨.refl _, hp⟩
  let o : ℝ × E := ((.origin : HyperbolicSpace E) : ℝ × E)
  have hoo : lorentz E o o = -1 := lorentz_self_of_mem HyperbolicSpace.origin.coe_mem
  have hpp : lorentz E (p : ℝ × E) p = -1 := lorentz_self_of_mem p.coe_mem
  have hne : lorentz E (o - p) (o - p) ≠ 0 := by
    have h1 : 1 < cosh (dist p .origin) := one_lt_cosh.2 (dist_pos.2 hp).ne'
    rw [HyperbolicSpace.cosh_dist] at h1
    change 1 < -lorentz E (p : ℝ × E) o at h1
    simp only [map_sub, LinearMap.sub_apply]
    rw [lorentz_comm o p]
    linarith
  let R := lorentzReflection o (p : ℝ × E)
  have hR (x : ℝ × E) : R (R x) = x := lorentzReflection_involutive hne x
  have hRp : R p = o := lorentzReflection_right hne (hoo.trans hpp.symm)
  have hRB (x y : ℝ × E) : lorentz E (R x) (R y) = lorentz E x y :=
    lorentz_lorentzReflection hne x y
  have fst_eq (x : ℝ × E) : x.1 = -lorentz E x o := by simp [o, lorentz_apply]
  have hmem (x : HyperbolicSpace E) : R x ∈ hyperboloid E := by
    rw [mem_hyperboloid]
    constructor
    · rw [fst_eq, ← hRp, hRB]
      linarith [lorentz_neg_of_mem x.coe_mem p.coe_mem]
    · have := hRB x x
      rw [lorentz_self_of_mem x.coe_mem, lorentz_self] at this
      rw [minkowskiNormSq_def]
      linarith
  let F (x : HyperbolicSpace E) : HyperbolicSpace E := .ofHyperboloid ⟨R x, hmem x⟩
  have hF (x : HyperbolicSpace E) : F (F x) = x := HyperbolicSpace.coe_injective (hR x)
  refine ⟨⟨⟨F, F, hF, hF⟩, Isometry.of_dist_eq fun x y => ?_⟩, HyperbolicSpace.coe_injective hRp⟩
  rw [HyperbolicSpace.dist_eq, HyperbolicSpace.dist_eq]
  exact congrArg (fun r => arcosh (-r)) (hRB x y)

/-- **Hyperbolic spaces are fully homogeneous.** -/
theorem isFullyHomogeneous_hyperbolicSpace [FiniteDimensional ℝ E] :
    IsFullyHomogeneous (HyperbolicSpace E) := by
  intro A f hf
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · exact ⟨.refl _, fun a => a.2.elim⟩
  obtain ⟨F, hF⟩ := exists_isometryEquiv_eq_origin a₀
  obtain ⟨G, hG⟩ := exists_isometryEquiv_eq_origin (f ⟨a₀, ha₀⟩)
  have h1 (a : A) : (F a : ℝ × E).1 = (G (f a) : ℝ × E).1 := by
    rw [HyperbolicSpace.fst_eq_cosh_dist, HyperbolicSpace.fst_eq_cosh_dist]
    nth_rw 1 [← hF]
    rw [← hG, F.dist_eq, G.dist_eq, hf.dist_eq, Subtype.dist_eq]
  have key (a b : A) : ⟪(F a : ℝ × E).2, (F b : ℝ × E).2⟫ =
      ⟪(G (f a) : ℝ × E).2, (G (f b) : ℝ × E).2⟫ := by
    have h : cosh (dist (F a) (F b)) = cosh (dist (G (f a)) (G (f b))) := by
      rw [F.dist_eq, G.dist_eq, hf.dist_eq, Subtype.dist_eq]
    rw [HyperbolicSpace.cosh_dist, HyperbolicSpace.cosh_dist, lorentz_apply, lorentz_apply, h1 a,
      h1 b] at h
    linarith
  obtain ⟨L, hL⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq key
  refine ⟨(F.trans (hyperbolicSpaceCongr L)).trans G.symm, fun a => ?_⟩
  refine G.symm_apply_eq.2 (HyperbolicSpace.coe_injective (Prod.ext (h1 a) (hL a)))

end Hyperbolic

/-- **The model spaces `KCone κ (AngSphere E)` are fully homogeneous**, for every `κ`. -/
theorem isFullyHomogeneous_kCone [FiniteDimensional ℝ E] (κ : ℝ) :
    IsFullyHomogeneous (KCone κ (AngSphere E)) := by
  rcases lt_trichotomy κ 0 with h | rfl | h
  · have : NeZero (1 / √(-κ)) := ⟨(one_div_pos.2 (sqrt_pos.2 (neg_pos.2 h))).ne'⟩
    exact (isFullyHomogeneous_hyperbolicSpace.scaledSpace _).of_isometryEquiv
      (KCone.scaledHyperbolicEquiv E h).symm
  · exact isFullyHomogeneous_innerProductSpace.of_isometryEquiv (KCone.euclideanEquiv E).symm
  · have : NeZero (1 / √κ) := ⟨(one_div_pos.2 (sqrt_pos.2 h)).ne'⟩
    exact (isFullyHomogeneous_angSphere.scaledSpace _).of_isometryEquiv
      (KCone.scaledSphereEquiv E h).symm

/-- **Triangles with the same sides are congruent** in a fully homogeneous space, for example in a
model space. -/
theorem exists_isometryEquiv_triangle {X : Type*} [MetricSpace X] (hX : IsFullyHomogeneous X)
    {a b c a' b' c' : X} (hab : dist a b = dist a' b') (hbc : dist b c = dist b' c')
    (hac : dist a c = dist a' c') : ∃ F : X ≃ᵢ X, F a = a' ∧ F b = b' ∧ F c = c' := by
  obtain ⟨F, hF⟩ := hX.exists_forall_eq (x := ![a, b, c]) (y := ![a', b', c']) (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hab, hbc, hac, dist_comm b a, dist_comm b' a',
      dist_comm c b, dist_comm c' b', dist_comm c a, dist_comm c' a'])
  exact ⟨F, hF 0, hF 1, hF 2⟩

end TopComb.ModelSpaces
