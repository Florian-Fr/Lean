module

public import TopComb.LensSpace.SmoothStructure
public import TopComb.TransformationGroups.FoundationExercises.ConformalSphere
public import TopComb.TransformationGroups.FoundationExercises.QuadricSphere
public import TopComb.TransformationGroups.FoundationExercises.SymmetricProductBundle

/-!
# Chapter I, Section 2: lens spaces, symmetric products of the circle, conformal groups

This file belongs to Section I.2 of T. tom Dieck, *Transformation Groups*.

**Lens spaces, (2.7)** (p. 13). For integers `a₀, …, aₙ` prime to `m` the lens space
`L²ⁿ⁺¹(m; a₀, …, aₙ)` is TauCeti's `LensSpace m ℓ`, where `ℓⱼ ∈ (ℤ/m)ˣ` is the class of `aⱼ`. We
write `n + 1` for the number of the coordinates, which is `n` in the book, so that the dimension is
`2 n + 1`.

**Symmetric products of the circle, (2.19), Exercise 11 (i)**, last part (p. 20). The bundle
`d : SPⁿ(S¹) → S¹` is trivial if and only if `n` is odd, and `SP²(S¹)` is the Möbius band. The other
parts of the exercise are in the file on symmetric products.

**The conformal group, (2.19), Exercise 16** (p. 21). The Lorentz group `O(n,1)⁺` acts on the
Poincaré model of the hyperbolic space, on the closed ball and on the sphere `Sⁿ⁻¹`; and the group
of the quadratic form `x₁² + … + xₙ² - 2 x₀ xₙ₊₁` acts on the sphere `Sⁿ`, which is embedded in
`RPⁿ⁺¹` as a quadric. Both actions are conformal. That `O(n,1)⁺` is the whole group of the conformal
automorphisms for `n ≥ 3` is in `TomDieck.ChapterI.Section2Conformal`.
-/

@[expose] public section

open Metric Module Matrix TauCeti TopComb

open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace TomDieck

/-- **Display I.(2.7)**, the lens spaces (p. 13). Let `m ≥ 1`, let `a₀, …, aₙ` be integers prime to
`m` and `ξⱼ = exp(2πi aⱼ/m)`. The group `ℤ/m` acts on `ℂⁿ⁺¹` by the linear isometries
`(k, (zⱼ)) ↦ (ξⱼᵏ zⱼ)`, and the action on the unit sphere `S²ⁿ⁺¹` is free. The orbit space is the
lens space `L = L²ⁿ⁺¹(m; a₀, …, aₙ)`: two points of the sphere have the same image in `L` exactly if
they lie in the same orbit, and `L` has the quotient topology.

`L` is a compact Hausdorff space and an analytic manifold of dimension `2 n + 1`. The projection
`S²ⁿ⁺¹ → L` is a covering map and an analytic local diffeomorphism. Every manifold structure `c` on
`L`, with charts in `ℝ²ⁿ⁺¹`, for which the projection is a local diffeomorphism has the same maximal
atlas. The statements on manifolds hold in every class `C^r`. -/
theorem display_I_2_7_lens_manifold (m n : ℕ) [NeZero m] (a : Fin (n + 1) → ℤ)
    (ha : ∀ j, IsCoprime (a j) m) (r : ℕ∞ω) :
    let ℓ : Fin (n + 1) → (ZMod m)ˣ := fun j => ZMod.unitOfIsCoprime (a j) (ha j)
    let ρ := lensRotation m ℓ
    let S := sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1
    let L := LensSpace m ℓ
    let π : S → L := LensSpace.mk m ℓ
    let A := IsManifold.maximalAtlas (𝓡 (2 * n + 1)) r L
    (∀ (k : ℤ) (z : EuclideanSpace ℂ (Fin (n + 1))) (j : Fin (n + 1)),
        ρ (.ofAdd (k : ZMod m)) z j = Complex.exp (2 * Real.pi * Complex.I * a j / m) ^ k * z j) ∧
      (∀ (g : Multiplicative (ZMod m)) (x : S), ρ g • x = x → g = 1) ∧
      (IsOpenQuotientMap π ∧ ∀ x y : S, π x = π y ↔ ∃ g : Multiplicative (ZMod m), ρ g • y = x) ∧
      (CompactSpace L ∧ T2Space L ∧ IsManifold (𝓡 (2 * n + 1)) r L) ∧
      IsCoveringMap π ∧ IsLocalDiffeomorph (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) r π ∧
      ∀ c : ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + 1))) L,
        (letI := c; IsManifold (𝓡 (2 * n + 1)) r L) →
        (letI := c; IsLocalDiffeomorph (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) r π) →
          (letI := c; IsManifold.maximalAtlas (𝓡 (2 * n + 1)) r L) = A := by
  intro ℓ ρ S L π A
  refine ⟨fun k z j => ?_, fun g x hx => ?_, ⟨LensSpace.isOpenQuotientMap_mk m ℓ, fun x y => ?_⟩,
    ⟨inferInstance, inferInstance, .of_le le_top⟩, LensSpace.isCoveringMap_mk m ℓ,
    isLocalDiffeomorph_lensSpace_mk m ℓ r, maximalAtlas_lensSpace_unique m ℓ r⟩
  · have h : ((ℓ j : ZMod m) * (k : ZMod m)) = ((a j * k : ℤ) : ZMod m) := by
      push_cast
      rfl
    rw [lensRotation_apply, toAdd_ofAdd, h, ZMod.toCircle_intCast, ← Complex.exp_int_mul]
    congr 2
    push_cast
    ring
  · obtain ⟨j, hj⟩ : ∃ j, x.1 j ≠ 0 := by
      by_contra! h
      exact ne_zero_of_mem_sphere one_ne_zero x (PiLp.ext h)
    have h : (lensRotation m ℓ g • x).1 = x.1 := congrArg Subtype.val hx
    rw [LinearIsometryEquiv.coe_smul_unitSphere] at h
    exact (lensRotation_apply_eq_self_iff m ℓ g hj).1 (congrArg (fun y => y j) h)
  · exact (LensSpace.mk_eq_mk_iff m ℓ x y).trans
      (exists_congr fun g => by rw [Subtype.ext_iff, LinearIsometryEquiv.coe_smul_unitSphere])

/-- **Exercise I.(2.19).11 (i)** (p. 20), triviality of the bundle. For `n ≥ 1` the fibre bundle
`d : SPⁿ(S¹) → S¹`, `[z₁, …, zₙ] ↦ z₁ ⋯ zₙ`, with the fibre `F = d⁻¹(1)`, is trivial if and only if
`n` is odd: there is a homeomorphism `SPⁿ(S¹) ≅ S¹ × F` over `S¹` exactly for odd `n`. -/
theorem exercise_I_2_19_11_i_trivial {n : ℕ} (hn : 1 ≤ n) :
    (∃ e : SymmetricProduct (Fin n) Circle ≃ₜ Circle × SymmetricProductDetFiber n,
      ∀ s, (e s).1 = symmetricProductDet n s) ↔ Odd n :=
  isHomeomorphicTrivialFiberBundle_symmetricProductDet_iff (by omega)

/-- **Exercise I.(2.19).11 (i)** (p. 20), the Möbius band. The space `SP²(S¹)` is homeomorphic to
the Möbius band, the quotient of `[0, 1] × [-1, 1]` in which `(0, y)` is identified with `(1, -y)`.
The map `d : SP²(S¹) → S¹` corresponds to `(t, y) ↦ exp 2πi t`. -/
theorem exercise_I_2_19_11_i_moebius :
    ∃ e : Quot (fun p q : Set.Icc (0 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 =>
        p.1 = 0 ∧ q.1 = 1 ∧ q.2.1 = -p.2.1) ≃ₜ SymmetricProduct (Fin 2) Circle,
      ∀ p : Set.Icc (0 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
        symmetricProductDet 2 (e (Quot.mk _ p)) = Circle.exp (2 * Real.pi * p.1) :=
  ⟨closedMoebiusBandHomeomorph, symmetricProductDet_moebiusSquareMap⟩

/-- **Exercise I.(2.19).16** (p. 21), the Poincaré model. The map
`(x, t) ↦ x / (1 + t)` is a homeomorphism `h` from the hyperboloid
`Hⁿ = {(x, t) | |x|² - t² = -1, t > 0}` onto the open unit ball `Bⁿ`, with inverse
`p ↦ (2 p, 1 + |p|²) / (1 - |p|²)`, and the metric of `Hⁿ` corresponds to `4 ⟨u, v⟩ / (1 - |p|²)²`.
The group `O(n,1)⁺` acts continuously on the closed ball and on the sphere `Sⁿ⁻¹` so that:
`h` is equivariant; the action on the closed ball is the only continuous extension of the action on
`Bⁿ`; on the boundary it is the action on `Sⁿ⁻¹`; and `A • x = y` for `x, y ∈ Sⁿ⁻¹` exactly if
`A (x, 1)` is a multiple of `(y, 1)`. In particular every `A` acts on `Sⁿ⁻¹` as a homeomorphism. -/
theorem exercise_I_2_19_16_ball (n : ℕ) :
    let S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    let D := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
    let ι : S → D := fun x => ⟨x.1, sphere_subset_closedBall x.2⟩
    ∃ (h : lorentzSheet n ≃ₜ ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (_ : MulAction (orthochronousGroup n) D) (_ : MulAction (orthochronousGroup n) S),
      let j : lorentzSheet n → D := fun x => ⟨h x, ball_subset_closedBall (h x).2⟩
      (∀ x, (h x).1 = (1 + x.1 (.inr ()))⁻¹ • lorentzSpatialPart n x.1) ∧
      (∀ p, (h.symm p).1 = poincareInverse p.1) ∧
      (∀ (p : ball (0 : EuclideanSpace ℝ (Fin n)) 1) (u v : EuclideanSpace ℝ (Fin n)),
        lorentzForm (fderiv ℝ poincareInverse p.1 u) (fderiv ℝ poincareInverse p.1 v) =
          4 * inner ℝ u v / (1 - ‖p.1‖ ^ 2) ^ 2) ∧
      ContinuousSMul (orthochronousGroup n) D ∧ ContinuousSMul (orthochronousGroup n) S ∧
      (∀ (A : orthochronousGroup n) (x : lorentzSheet n), A • j x = j (A • x)) ∧
      (∀ (A : orthochronousGroup n) (F : D → D), Continuous F → (∀ x, F (j x) = j (A • x)) →
        ∀ p, F p = A • p) ∧
      (∀ (A : orthochronousGroup n) (x : S), A • ι x = ι (A • x)) ∧
      ∀ (A : orthochronousGroup n) (x y : S),
        A • x = y ↔ ∃ t : ℝ, A.1.1 *ᵥ lorentzVector x.1 1 = t • lorentzVector y.1 1 := by
  intro S D ι
  refine ⟨poincareHomeomorph n, poincareBallMulAction, orthochronousSphereMulAction,
    coe_poincareHomeomorph, coe_poincareHomeomorph_symm, fun p u v => ?_,
    continuousSMul_poincareBall, continuousSMul_orthochronousSphere, poincareBall_smul_homeomorph,
    fun A F hF h p => ?_, poincareBall_smul_sphere,
    fun A x y => lorentzSphere_smul_eq_iff (A := orthochronousInclusion n A)⟩
  · refine lorentzForm_fderiv_poincareInverse ?_ u v
    have h1 : ‖p.1‖ < 1 := mem_ball_zero_iff.1 p.2
    nlinarith [norm_nonneg p.1]
  · exact Subtype.ext (poincareBall_smul_unique A (continuous_subtype_val.comp hF)
      (fun x => congrArg Subtype.val (h x)) p)

open Bundle

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- The unit sphere of `ℝⁿ⁺¹`. -/
local notation "𝕊 " n:max => sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- **Exercise I.(2.19).16** (p. 21), conformal automorphisms of spheres. We write `n + 1` for the
`n` of the book. The group `O(n+1,1)⁺` acts on `Sⁿ` by smooth conformal automorphisms: there is a
homomorphism `Φ` into the group of the diffeomorphisms `f` of `Sⁿ` with
`⟨df u, df v⟩ = c(x) ⟨u, v⟩`, `c > 0`, for the Riemannian metric induced from `ℝⁿ⁺¹`. Here
`Φ(A) x = y` exactly if `A (x, 1)` is a multiple of `(y, 1)`, and `c(x) = t⁻²`, where `t` is the
last coordinate of `A (x, 1)`. For `n ≥ 1` the homomorphism `Φ` is injective, and not all `Φ(A)` are
isometries. -/
theorem exercise_I_2_19_16_conformal (n : ℕ) :
    (∀ f : (𝕊 n) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ (𝕊 n), f ∈ conformalGroup (𝓡 n) (𝕊 n) ↔
      ∃ c : (𝕊 n) → ℝ, (∀ x, 0 < c x) ∧ ∀ (x : 𝕊 n) (u v : TangentSpace (𝓡 n) x),
        inner ℝ (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v) = c x * inner ℝ u v) ∧
    ∃ Φ : orthochronousGroup (n + 1) →* conformalGroup (𝓡 n) (𝕊 n),
      (∀ (A : orthochronousGroup (n + 1)) (x y : 𝕊 n), (Φ A).1 x = y ↔
        ∃ t : ℝ, A.1.1 *ᵥ lorentzVector x.1 1 = t • lorentzVector y.1 1) ∧
      (∀ (A : orthochronousGroup (n + 1)) (x : 𝕊 n) (u v : TangentSpace (𝓡 n) x),
        inner ℝ (mfderiv (𝓡 n) (𝓡 n) (Φ A).1 x u) (mfderiv (𝓡 n) (𝓡 n) (Φ A).1 x v) =
          ((A.1.1 *ᵥ lorentzVector x.1 1) (.inr ()) ^ 2)⁻¹ * inner ℝ u v) ∧
      (1 ≤ n → Function.Injective Φ ∧ ∃ A, ¬ Isometry (Φ A).1) :=
  ⟨fun _ => mem_conformalGroup_iff, lorentzConformalHom n,
    fun A _ _ => lorentzSphere_smul_eq_iff (A := orthochronousInclusion (n + 1) A),
    fun A x u v => inner_mfderiv_lorentzSphere_smul (orthochronousInclusion (n + 1) A) x u v,
    fun hn => ⟨lorentzConformalHom_injective hn, exists_not_isometry_orthochronousSphere hn⟩⟩

/-- **Exercise I.(2.19).16** (p. 21), the quadric. Let `i(y) = (x₀, …, xₙ₊₁)` for `y ∈ ℝⁿ⁺¹`, where
`x₀ = (1 + yₙ₊₁) / √2`, `xᵢ = yᵢ` for `1 ≤ i ≤ n` and `xₙ₊₁ = (1 - yₙ₊₁) / √2`. The map
`y ↦ [i(y)]` is an embedding of `Sⁿ` into `RPⁿ⁺¹` with image the quadric `Q` of the form
`q(x) = x₁² + … + xₙ² - 2 x₀ xₙ₊₁`.

The tangent space of `Q` at `[x]` is `{u | b(x, u) = 0} / ℝ x`, for the bilinear form `b` of `q`.
The expression `2 (⟨x, x⟩ ⟨u, u⟩ - ⟨x, u⟩²) / ⟨x, x⟩²` depends only on `[x]` and on the tangent
vector given by `u`. The derivative of `i` maps the tangent space of `Sⁿ` at `y` bijectively onto
the tangent space of `Q`, and it is isometric for this metric.

The group `G` of the linear transformations with `q(B x) = q(x)` acts on `Q`, and conformally for
this metric. Hence `G` acts on `Sⁿ` by smooth conformal automorphisms, and the embedding is
equivariant. -/
theorem exercise_I_2_19_16_quadric (n : ℕ) :
    let q : (Fin (n + 2) → ℝ) → ℝ := fun x =>
      ∑ k : Fin n, x k.castSucc.succ ^ 2 - 2 * x 0 * x (Fin.last (n + 1))
    let b : (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ) → ℝ := fun x u =>
      ∑ k : Fin n, x k.castSucc.succ * u k.castSucc.succ - x 0 * u (Fin.last (n + 1)) -
        x (Fin.last (n + 1)) * u 0
    let g : (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ) → ℝ := fun x u =>
      2 * ((x ⬝ᵥ x) * (u ⬝ᵥ u) - (x ⬝ᵥ u) ^ 2) / (x ⬝ᵥ x) ^ 2
    ∃ (i : EuclideanSpace ℝ (Fin (n + 1)) → Fin (n + 2) → ℝ) (hi : ∀ y, i y ≠ 0),
      (∀ y, i y 0 = 1 / √2 * (1 + y (Fin.last n)) ∧
        (∀ k : Fin n, i y k.castSucc.succ = y k.castSucc) ∧
        i y (Fin.last (n + 1)) = 1 / √2 * (1 - y (Fin.last n))) ∧
      Topology.IsEmbedding (fun y : (𝕊 n) => Projectivization.mk ℝ (i y.1) (hi y.1)) ∧
      (∀ (x : Fin (n + 2) → ℝ) (hx : x ≠ 0), (∃ y : 𝕊 n, Projectivization.mk ℝ (i y.1) (hi y.1) =
        Projectivization.mk ℝ x hx) ↔ q x = 0) ∧
      (∀ (c : ℝ) (_ : c ≠ 0) (a : ℝ) (x u : Fin (n + 2) → ℝ), g (c • x) (c • u + a • x) = g x u) ∧
      (∀ (y : 𝕊 n) (w : Fin (n + 2) → ℝ), b (i y.1) w = 0 ↔
        ∃! p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ, inner ℝ y.1 p.1 = 0 ∧
          w = fderiv ℝ i y.1 p.1 + p.2 • i y.1) ∧
      (∀ (y : 𝕊 n) (u : EuclideanSpace ℝ (Fin (n + 1))), inner ℝ y.1 u = 0 →
        g (i y.1) (fderiv ℝ i y.1 u) = ‖u‖ ^ 2) ∧
      ∃ (G : Subgroup (GL (Fin (n + 2)) ℝ)) (Φ : G →* conformalGroup (𝓡 n) (𝕊 n)),
        (∀ B, B ∈ G ↔ ∀ x, q (B.1 *ᵥ x) = q x) ∧
        (∀ B ∈ G, ∀ x : Fin (n + 2) → ℝ, x ≠ 0 → q x = 0 → ∃ c : ℝ, 0 < c ∧
          ∀ u, b x u = 0 → g (B.1 *ᵥ x) (B.1 *ᵥ u) = c * g x u) ∧
        ∀ (B : G) (y : 𝕊 n), ∃ hB : B.1.1 *ᵥ i y.1 ≠ 0,
          Projectivization.mk ℝ (i ((Φ B).1 y).1) (hi _) = Projectivization.mk ℝ _ hB := by
  intro q b g
  refine ⟨sphereVector, sphereVector_ne_zero, sphereVector_apply, isEmbedding_sphereToQuadric,
    fun x hx => mk_mem_range_sphereToQuadric_iff hx,
    fun c hc a x u => quadricMetric_smul_add_smul hc a x u, fun y w => ?_, fun y u hu => ?_,
    quadricGroup n, quadricConformalHom n, fun B => Iff.rfl,
    fun B hB x hx0 hx => ⟨_, (quadricMetric_mulVec hB (u := 0) hx0 hx (by simp [quadricBilin])).1,
      fun u hu => (quadricMetric_mulVec hB hx0 hx hu).2⟩,
    fun B y => ⟨_, sphereToQuadric_quadricConformalHom B y⟩⟩
  · rw [(hasFDerivAt_sphereVector y.1).fderiv]
    exact quadricBilin_sphereVector_eq_zero_iff y w
  · rw [(hasFDerivAt_sphereVector y.1).fderiv]
    exact quadricMetric_sphereVector y hu

end TomDieck
