module

public import TopComb.TransformationGroups.EquivariantJoinMapsSkeletonAction
public import TopComb.TransformationGroups.FixedPointRepresentationsFamilies

@[expose] public section

/-!
# Bundles over a suspension with trivial underlying bundle

Let `χ : G → S¹` be an injective character of a compact Lie group, let `G` act on the unit sphere
`S(n)` of `ℂⁿ` through `χ`, and let `ζ` be a `G`-vector bundle over the suspension `S S(n)`. If the
underlying vector bundle of `ζ` is trivial, then the representations of `G` on the fibres of `ζ`
over the vertices `w₀`, `w₁` define isomorphic trivial `G`-vector bundles over the space
`TopComb.CyclicSkeleton χ n`, which is the skeleton of the next dimension of a free contractible
`G`-space: the skeleton `E^{2n}` for `G = ℤ_p`, and `E^{2n+1} = S(n + 1)` for `G = S¹`
(`TopComb.nonempty_trivial_iso_cyclicSkeleton`).

By homotopy invariance there is an equivariant family of isomorphisms `f_v : ζ_{w₀} → ζ_{w₁}`,
`v ∈ S(n)`. The trivialization of the underlying bundle extends it to a family over the disk `D(n)`,
which defines an equivariant family over `CyclicSkeleton χ n`. This is the obstruction argument in
the proofs of G. E. Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.11.3
(p. 361) and Theorem VI.11.8 (p. 365), for the group of linear isomorphisms of the fibres.
-/

noncomputable section

open Metric Set Topology unitInterval Function MulAction CategoryTheory
open scoped Manifold ContDiff

namespace TopComb

open LinearBundle KTheory EquivariantVectorBundle

/-! ### Polar coordinates on the skeleton -/

section Polar

variable {n : ℕ}

/-- The point `s v` of the disk. -/
def radialPoint (p : CSphere n × I) : CDisk n :=
  ⟨((p.2 : ℝ) : ℂ) • (p.1 : EuclideanSpace ℂ (Fin n)), by
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg p.2.2.1]
    exact p.2.2.2⟩

theorem norm_radialPoint (p : CSphere n × I) :
    ‖(radialPoint p : EuclideanSpace ℂ (Fin n))‖ = p.2 := by
  change ‖((p.2 : ℝ) : ℂ) • (p.1 : EuclideanSpace ℂ (Fin n))‖ = _
  rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg p.2.2.1]

theorem continuous_radialPoint : Continuous (radialPoint (n := n)) :=
  .subtype_mk (by fun_prop) _

theorem radialPoint_one (v : CSphere n) : radialPoint (v, 1) = sphereToDisk n v :=
  Subtype.ext (by
    change (((1 : ℝ)) : ℂ) • (v : EuclideanSpace ℂ (Fin n)) = v
    rw [Complex.ofReal_one, one_smul])

theorem surjective_radialPoint (hn : n ≠ 0) : Surjective (radialPoint (n := n)) := by
  intro d
  have hd : ‖(d : EuclideanSpace ℂ (Fin n))‖ ≤ 1 := mem_closedBall_zero_iff.1 d.2
  by_cases h : (d : EuclideanSpace ℂ (Fin n)) = 0
  · have : NeZero n := ⟨hn⟩
    let v : CSphere n := ⟨EuclideanSpace.single 0 1, by simp⟩
    refine ⟨(v, 0), Subtype.ext ?_⟩
    change (((0 : ℝ)) : ℂ) • (v : EuclideanSpace ℂ (Fin n)) = d
    rw [Complex.ofReal_zero, zero_smul, h]
  · have h2 : ‖(d : EuclideanSpace ℂ (Fin n))‖ ≠ 0 := norm_ne_zero_iff.2 h
    refine ⟨(⟨((‖(d : EuclideanSpace ℂ (Fin n))‖⁻¹ : ℝ) : ℂ) • (d : EuclideanSpace ℂ (Fin n)), ?_⟩,
      ⟨‖(d : EuclideanSpace ℂ (Fin n))‖, norm_nonneg _, hd⟩), Subtype.ext ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ h2]
    · change ((‖(d : EuclideanSpace ℂ (Fin n))‖ : ℝ) : ℂ) •
        ((‖(d : EuclideanSpace ℂ (Fin n))‖⁻¹ : ℝ) : ℂ) • (d : EuclideanSpace ℂ (Fin n)) = d
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h2, Complex.ofReal_one, one_smul]

theorem radialPoint_injective {p q : CSphere n × I} (hp : p.2 ≠ 0)
    (h : radialPoint p = radialPoint q) : p = q := by
  obtain ⟨v, s⟩ := p
  obtain ⟨w, s'⟩ := q
  have h1 : s = s' := Subtype.ext ((norm_radialPoint (v, s)).symm.trans
    ((congrArg (fun d : CDisk n => ‖(d : EuclideanSpace ℂ (Fin n))‖) h).trans
      (norm_radialPoint (w, s'))))
  subst h1
  refine Prod.ext (Subtype.ext ?_) rfl
  have h2 : ((s : ℝ) : ℂ) • (v : EuclideanSpace ℂ (Fin n)) = ((s : ℝ) : ℂ) • (w :
      EuclideanSpace ℂ (Fin n)) := congrArg Subtype.val h
  exact smul_right_injective _ (Complex.ofReal_ne_zero.2 fun h => hp (Subtype.ext h)) h2

variable {G : Type} [Group G] [TopologicalSpace G] (χ : G →ₜ* Circle)

/-- The point `g (√(1 - s²), s v)` of the skeleton. -/
def skeletonPoint (a : (CSphere n × I) × G) : CyclicSkeleton χ n :=
  ⟨diskJoinMap n (unitCharacter χ a.2 • radialPoint a.1, unitCharacter χ a.2), ⟨(_, a.2), rfl⟩⟩

theorem continuous_skeletonPoint : Continuous (skeletonPoint (n := n) χ) :=
  .subtype_mk ((diskJoinMap n).continuous.comp ((((continuous_unitCharacter χ).comp
    continuous_snd).smul (continuous_radialPoint.comp continuous_fst)).prodMk
      ((continuous_unitCharacter χ).comp continuous_snd))) _

theorem surjective_skeletonPoint (hn : n ≠ 0) : Surjective (skeletonPoint (n := n) χ) := by
  rintro ⟨_, ⟨d, g⟩, rfl⟩
  obtain ⟨p, hp⟩ := surjective_radialPoint hn ((unitCharacter χ g)⁻¹ • d)
  refine ⟨(p, g), Subtype.ext ?_⟩
  change diskJoinMap n (unitCharacter χ g • radialPoint p, _) = _
  rw [hp, smul_inv_smul]

theorem skeletonPoint_smul (g : G) (p : CSphere n × I) (h : G) :
    skeletonPoint χ (p, g * h) = g • skeletonPoint χ (p, h) :=
  Subtype.ext (by
    change diskJoinMap n (unitCharacter χ (g * h) • radialPoint p, unitCharacter χ (g * h)) =
      unitCharacter χ g • diskJoinMap n (unitCharacter χ h • radialPoint p, unitCharacter χ h)
    rw [map_mul, mul_smul, diskJoinMap_smul])

theorem smul_disk_injective (c : UnitC) : Injective fun v : CDisk n => c • v := fun v w h => by
  have h2 : c⁻¹ • c • v = c⁻¹ • c • w := congrArg (c⁻¹ • ·) h
  rwa [inv_smul_smul, inv_smul_smul] at h2

/-- A function of `(v, s, g)` which only depends on `g v` for `s = 1` and does not depend on `v` for
`s = 0` has the same value at triples with the same image in the skeleton. -/
theorem eq_of_skeletonPoint_eq {χ : G →ₜ* Circle} (hχ : Injective χ) {Z : Type*}
    {f : (CSphere n × I) × G → Z}
    (h1 : ∀ v w g h, unitCharacter χ g • v = unitCharacter χ h • w →
      f ((v, 1), g) = f ((w, 1), h)) (h0 : ∀ v w g, f ((v, 0), g) = f ((w, 0), g))
    {a b : (CSphere n × I) × G} (h : skeletonPoint χ a = skeletonPoint χ b) : f a = f b := by
  obtain ⟨⟨v, s⟩, g⟩ := a
  obtain ⟨⟨w, s'⟩, g'⟩ := b
  obtain ⟨h2, h3⟩ := diskJoinMap_eq_iff.1 (congrArg Subtype.val h)
  have h4 : s = s' := by
    have := congrArg (fun d : CDisk n => ‖(d : EuclideanSpace ℂ (Fin n))‖) h2
    simp only [norm_smul_disk, norm_radialPoint] at this
    exact Subtype.ext this
  subst h4
  rw [norm_smul_disk, norm_radialPoint] at h3
  by_cases hs : s = 1
  · subst hs
    refine h1 _ _ _ _ (Subtype.ext ?_)
    rw [radialPoint_one, radialPoint_one, ← sphereToDisk_smul, ← sphereToDisk_smul] at h2
    exact congrArg (fun d : CDisk n => (d : EuclideanSpace ℂ (Fin n))) h2
  · obtain rfl : g = g' := injective_unitCharacter hχ (h3.resolve_left fun h => hs (Subtype.ext h))
    by_cases hs0 : s = 0
    · subst hs0
      exact h0 _ _ _
    · rw [radialPoint_injective (p := (v, s)) hs0 (smul_disk_injective _ h2)]

end Polar

/-! ### The extension -/

section Extension

variable {𝕜 : Type} [RCLike 𝕜] {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [FiniteDimensional ℝ EG] {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  [J.Boundaryless] {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [LieGroup J ∞ G] [CompactSpace G] {χ : G →ₜ* Circle} {n : ℕ}
  [MulAction G (CSphere n)] [ContinuousSMul G (CSphere n)]

omit [ContinuousSMul G (CSphere n)] in
/-- **Extension of an equivariant family over the next skeleton.** Let `M_{(v, s)} : V₀ → V₁`,
`v ∈ S(n)`, `s ∈ I`, be a continuous family of linear isomorphisms which is equivariant for `s = 1`
and does not depend on `v` for `s = 0`. Then `g (√(1 - s²), s v) ↦ g M_{(v, s)} g⁻¹` is an
isomorphism of the `G`-vector bundles over `CyclicSkeleton χ n` which are defined by `V₀` and
`V₁`. -/
theorem nonempty_skeletonIso_of_family [IsTopologicalGroup G]
    {V₀ V₁ : Type} [AddCommGroup V₀] [Module 𝕜 V₀] [TopologicalSpace V₀]
    [IsTopologicalAddGroup V₀] [ContinuousSMul 𝕜 V₀] [T2Space V₀] [FiniteDimensional 𝕜 V₀]
    [DistribMulAction G V₀] [SMulCommClass G 𝕜 V₀] [ContinuousSMul G V₀]
    [AddCommGroup V₁] [Module 𝕜 V₁] [TopologicalSpace V₁]
    [IsTopologicalAddGroup V₁] [ContinuousSMul 𝕜 V₁] [T2Space V₁] [FiniteDimensional 𝕜 V₁]
    [DistribMulAction G V₁] [SMulCommClass G 𝕜 V₁] [ContinuousSMul G V₁]
    (hχ : Injective χ) (hact : ∀ (g : G) (z : CSphere n), g • z = unitCharacter χ g • z)
    (hn : n ≠ 0) (M : CSphere n × I → V₀ ≃ₗ[𝕜] V₁) (hM : IsContinuousFamily M)
    (hM₁ : ∀ (g : G) v u, M (g • v, 1) (g • u) = g • M (v, 1) u) (c : V₀ → V₁)
    (hM₀ : ∀ v u, M (v, 0) u = c u) :
    Nonempty (trivial 𝕜 G (CyclicSkeleton χ n) V₀ ≅ trivial 𝕜 G (CyclicSkeleton χ n) V₁) := by
  let N : (CSphere n × I) × G → V₀ ≃ₗ[𝕜] V₁ := fun a =>
    (DistribMulAction.toLinearEquiv 𝕜 V₀ a.2⁻¹).trans
      ((M a.1).trans (DistribMulAction.toLinearEquiv 𝕜 V₁ a.2))
  have hNa : ∀ p g u, N (p, g) u = g • M p (g⁻¹ • u) := fun _ _ _ => rfl
  have hN : IsContinuousFamily N := by
    have h2 : Continuous fun q : ((CSphere n × I) × G) × V₀ => q.1.2 • M q.1.1 (q.1.2⁻¹ • q.2) :=
      (continuous_snd.comp continuous_fst).smul (hM.continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).inv.smul continuous_snd)))
    exact h2
  have hNq : ∀ a b, skeletonPoint χ a = skeletonPoint χ b → N a = N b := fun a b hab => by
    have hN1 : ∀ v g u, N ((v, 1), g) u = M (g • v, 1) u := fun v g u => by
      rw [hNa, ← hM₁, smul_inv_smul]
    refine eq_of_skeletonPoint_eq hχ (fun v w g g' hvw => ?_) (fun v w g => ?_) hab
    · rw [← hact, ← hact] at hvw
      exact LinearEquiv.ext fun u => by rw [hN1, hN1, hvw]
    · exact LinearEquiv.ext fun u => by rw [hNa, hNa, hM₀, hM₀]
  choose r hr using surjective_skeletonPoint χ hn
  let L : CyclicSkeleton χ n → V₀ ≃ₗ[𝕜] V₁ := fun z => N (r z)
  have hL : ∀ a, L (skeletonPoint χ a) = N a := fun a => hNq _ _ (hr _)
  refine ⟨trivialIsoOfFamily L ?_ fun g z u => ?_⟩
  · have hq : IsQuotientMap (Prod.map (skeletonPoint (n := n) χ) (id : V₀ → V₀)) :=
      (((continuous_skeletonPoint χ).isProperMap).prodMap isProperMap_id).isClosedMap.isQuotientMap
        ((continuous_skeletonPoint χ).prodMap continuous_id)
          ((surjective_skeletonPoint χ hn).prodMap surjective_id)
    refine hq.continuous_iff.2 (hN.continuous.congr fun q => ?_)
    change N q.1 q.2 = L (skeletonPoint χ q.1) q.2
    rw [hL]
  · obtain ⟨⟨p, k⟩, rfl⟩ := surjective_skeletonPoint χ hn z
    rw [← skeletonPoint_smul, hL, hL, hNa, hNa, mul_inv_rev, mul_smul, mul_smul, inv_smul_smul]

/-- A point `e` of a bundle is determined by its value for a trivialization of the bundle. -/
theorem TopVectorBundle.mk_symm_app_trivialization {S W : Type} [TopologicalSpace S]
    [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul 𝕜 W] [T2Space W] [FiniteDimensional 𝕜 W]
    {D : TopVectorBundle.{0, 0, 0} 𝕜 S} (T : D ≅ .product 𝕜 S W) (y : S) (e : D.Total)
    (he : e.proj = y) : (⟨y, (LinearEquiv.ofBijective (Hom.app T.hom y)
      (bijective_app_of_isIso T.hom y)).symm (Hom.app T.hom e.proj e.2)⟩ : D.Total) = e := by
  subst he
  exact congrArg (Bundle.TotalSpace.mk e.proj) (LinearEquiv.symm_apply_apply
    (LinearEquiv.ofBijective (Hom.app T.hom e.proj) (bijective_app_of_isIso T.hom e.proj)) e.2)

include J in
/-- **Extension over the next skeleton.** Let `ζ` be a `G`-vector bundle over the suspension of the
sphere `S(n)`, `n ≥ 1`, on which `G` acts through the injective character `χ`. If the underlying
vector bundle of `ζ` is trivial, then the representations on the fibres of `ζ` over the two vertices
define isomorphic `G`-vector bundles over `CyclicSkeleton χ n` (compare G. E. Bredon, *Introduction
to Compact Transformation Groups*, proof of Theorem VI.11.3 (p. 361)). -/
theorem nonempty_trivial_iso_cyclicSkeleton (hχ : Injective χ)
    (hact : ∀ (g : G) (z : CSphere n), g • z = unitCharacter χ g • z) (hn : n ≠ 0)
    (ζ : EquivariantVectorBundle.{0, 0, 0, 0} 𝕜 G (Suspension (CSphere n))) {W : Type}
    [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul 𝕜 W] [T2Space W] [FiniteDimensional 𝕜 W]
    (T : ζ.toTopVectorBundle ≅ .product 𝕜 _ W) :
    Nonempty (trivial 𝕜 G (CyclicSkeleton χ n)
        (ζ.fixedFiber .bot Suspension.smul_bot).PointFiber ≅
      trivial 𝕜 G (CyclicSkeleton χ n) (ζ.fixedFiber .top Suspension.smul_top).PointFiber) := by
  have : T2Space G := .of_injective_continuous hχ χ.continuous
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup J ∞
  obtain ⟨h, hc, hG⟩ := exists_transport J ζ
  let F₀ := (ζ.fixedFiber .bot Suspension.smul_bot).PointFiber
  let F₁ := (ζ.fixedFiber .top Suspension.smul_top).PointFiber
  let τ : ∀ y, ζ.Fiber y ≃ₗ[𝕜] W := fun y => LinearEquiv.ofBijective
    (TopVectorBundle.Hom.app T.hom y) (TopVectorBundle.bijective_app_of_isIso T.hom y)
  let τ₀ : F₀ ≃ₗ[𝕜] W := τ .bot
  let τ₁ : F₁ ≃ₗ[𝕜] W := τ .top
  let θ : CSphere n × I → F₀ ≃ₗ[𝕜] W := fun p => (h p).trans (τ _)
  have hθ : IsContinuousFamily θ := continuous_snd.comp
    ((TopVectorBundle.productHomeomorph 𝕜 _ W).continuous.comp
      ((TopVectorBundle.Hom.continuous T.hom).comp hc))
  -- the isomorphisms at the two ends are equivariant
  let B₀ : CSphere n → F₀ ≃ₗ[𝕜] F₀ := fun v => (θ (v, 0)).trans τ₀.symm
  let B₁ : CSphere n → F₀ ≃ₗ[𝕜] F₁ := fun v => (θ (v, 1)).trans τ₁.symm
  have hB₀ : ∀ v u, (⟨.bot, B₀ v u⟩ : ζ.Total) = ⟨.mk v 0, h (v, 0) u⟩ := fun v u =>
    TopVectorBundle.mk_symm_app_trivialization T .bot ⟨.mk v 0, h (v, 0) u⟩ (Suspension.mk_zero v)
  have hB₁ : ∀ v u, (⟨.top, B₁ v u⟩ : ζ.Total) = ⟨.mk v 1, h (v, 1) u⟩ := fun v u =>
    TopVectorBundle.mk_symm_app_trivialization T .top ⟨.mk v 1, h (v, 1) u⟩ (Suspension.mk_one v)
  have hB₀s : ∀ (g : G) v u, B₀ (g • v) (g • u) = g • B₀ v u := fun g v u =>
    Bundle.TotalSpace.mk_injective (F := Unit) (E := ζ.Fiber) Suspension.bot
      ((hB₀ _ _).trans ((hG g v 0 u).trans ((congrArg (g • ·) (hB₀ v u)).symm.trans
        (ζ.fixedFiber_smul .bot Suspension.smul_bot g _).symm)))
  have hB₁s : ∀ (g : G) v u, B₁ (g • v) (g • u) = g • B₁ v u := fun g v u =>
    Bundle.TotalSpace.mk_injective (F := Unit) (E := ζ.Fiber) Suspension.top
      ((hB₁ _ _).trans ((hG g v 1 u).trans ((congrArg (g • ·) (hB₁ v u)).symm.trans
        (ζ.fixedFiber_smul .top Suspension.smul_top g _).symm)))
  -- the family on the disk
  let M : CSphere n × I → F₀ ≃ₗ[𝕜] F₁ := fun p => (B₀ p.1).symm.trans ((θ p).trans τ₁.symm)
  have hM : IsContinuousFamily M := by
    have h2 : IsContinuousFamily B₀ := (hθ.comp (continuous_id.prodMk continuous_const)).trans
      ((LinearMap.continuous_of_finiteDimensional τ₀.symm.toLinearMap).comp continuous_snd)
    exact (h2.symm.comp continuous_fst).trans (hθ.trans
      ((LinearMap.continuous_of_finiteDimensional τ₁.symm.toLinearMap).comp continuous_snd))
  have hM₁ : ∀ (g : G) v u, M (g • v, 1) (g • u) = g • M (v, 1) u := fun g v u => by
    change B₁ (g • v) ((B₀ (g • v)).symm (g • u)) = g • B₁ v ((B₀ v).symm u)
    have h3 : (B₀ (g • v)).symm (g • u) = g • (B₀ v).symm u := by
      rw [LinearEquiv.symm_apply_eq, hB₀s, LinearEquiv.apply_symm_apply]
    rw [h3, hB₁s]
  have hM₀ : ∀ v u, M (v, 0) u = τ₁.symm (τ₀ u) := fun v u => by
    refine congrArg τ₁.symm ?_
    have h3 : τ₀ (B₀ v ((B₀ v).symm u)) = τ₀ u := congrArg τ₀ (LinearEquiv.apply_symm_apply _ _)
    exact (LinearEquiv.apply_symm_apply τ₀ _).symm.trans h3
  exact nonempty_skeletonIso_of_family hχ hact hn M hM hM₁ _ hM₀

end Extension

end TopComb
