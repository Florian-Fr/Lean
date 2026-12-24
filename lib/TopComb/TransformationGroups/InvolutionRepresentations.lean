module

public import TopComb.KTheory.StructuredIndex.InvolutionFamilies
public import TopComb.TransformationGroups.FixedPointRepresentationsSkeleton
public import TopComb.TransformationGroups.FixedPointRepresentationsStable

@[expose] public section

/-!
# The kernel of `RO(ℤ₂) → KO_{ℤ₂}(Sⁿ)`

Let `G` be a compact Lie group with an element `g`, `g² = 1`, which acts on the unit sphere `S` of
the real normed space `E` as the antipodal map, and let `n + 1` be the dimension of `E`. It is shown
that the character of a virtual real representation of `G` which is zero in `KO_G(S)` has a value at
`g` which is divisible by `2 · 2 ^ Φ(n)`, where `Φ(n)` is the number of the integers `1 ≤ i ≤ n`
which are congruent to `0`, `1`, `2` or `4` modulo `8`. For `G = ℤ₂` this is the inclusion of the
kernel of `RO(ℤ₂) → KO_{ℤ₂}(Sⁿ)` in `2 ^ Φ(n) I(ℤ₂)`, where `I(ℤ₂)` is the augmentation ideal.

* `TopComb.exists_traceHom_eq_of_pointPullback`: the statement on the character;
* `TopComb.exists_traceHom_eq_of_forgetGroup`: for `x ∈ KO_G(S S)` such that the underlying class in
  `KO(S S)` is a multiple of `1` the character of `β(x)` at `g` is divisible by `2 · 2 ^ Φ(n + 1)`;
* `TopComb.two_pow_dvd_of_traceHom`: the translation to `R(ℤ₂) = ℤ[t]/(1 - t²)`;
* `TopComb.two_pow_dvd_of_pointPullback_eq_zero`: the kernel of `RO(ℤ₂) → KO_{ℤ₂}(Sⁿ)`.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups*, Section VI.11 (p. 363).
-/

noncomputable section

open TauCeti (adamsCliffordExp)
open Bundle Set Topology CategoryTheory Function Metric Module
open Algebra (GrothendieckAddGroup)
open scoped unitInterval Manifold ContDiff

namespace TopComb

open LinearBundle KTheory EquivariantVectorBundle

/-! ### Isomorphisms of trivial bundles and families -/

section Families

variable {𝕜 : Type} [RCLike 𝕜] {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [FiniteDimensional ℝ EG] {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  [J.Boundaryless] {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [LieGroup J ∞ G] [CompactSpace G] [T2Space G]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X]
  [ContinuousSMul G X]

include J in
/-- An element of the kernel of `K_G(pt) → K_G(X)` is the difference of the classes of two
representations which define isomorphic trivial `G`-vector bundles over `X`. -/
theorem exists_iso_of_pointPullback_eq_zero {a : KGroup.{0, 0, 0, 0} 𝕜 G PUnit}
    (h : pointPullback 𝕜 G X a = 0) : ∃ V W : EquivariantVectorBundle.{0, 0, 0, 0} 𝕜 G PUnit,
      a = GrothendieckAddGroup.of V.cls - GrothendieckAddGroup.of W.cls ∧
        Nonempty (trivial 𝕜 G X V.PointFiber ≅ trivial 𝕜 G X W.PointFiber) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup J ∞
  obtain ⟨b, c, rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of a
  obtain ⟨V, rfl⟩ := cls_surjective b
  obtain ⟨W, rfl⟩ := cls_surjective c
  let q : IsoClasses.{0, 0, 0, 0} 𝕜 G PUnit →+ IsoClasses.{0, 0, 0, 0} 𝕜 G X :=
    pullbackClasses (.const X PUnit.unit) fun _ _ => rfl
  have hq : ∀ R : EquivariantVectorBundle.{0, 0, 0, 0} 𝕜 G PUnit,
      q R.cls = (trivial 𝕜 G X R.PointFiber).cls := fun R => by
    rw [← cls_eq_cls_iff.2 ⟨R.pointIso⟩]
    exact (cls_eq_cls_iff.2 ⟨trivialPullbackIso R.PointFiber _ _⟩).symm
  rw [map_sub, pointPullback_of, pointPullback_of, sub_eq_zero] at h
  obtain ⟨k, hk⟩ := grothendieck_of_eq_of_iff.1 h
  obtain ⟨K, rfl⟩ := cls_surjective k
  obtain ⟨K', hK'⟩ := K.exists_isInverse_of_compactSpace J
  obtain ⟨U, _, _, _, _, _, _, _, _, _, _, i⟩ := hK'
  let R : EquivariantVectorBundle.{0, 0, 0, 0} 𝕜 G PUnit := trivial 𝕜 G PUnit U
  have hR : q R.cls = K.cls + K'.cls := by
    rw [← cls_whitneySum, cls_eq_cls_iff.2 i]
    exact (cls_eq_cls_iff.2 ⟨trivialPullbackIso U _ _⟩).symm
  refine ⟨R.whitneySum V, R.whitneySum W, ?_, cls_eq_cls_iff.1 ?_⟩
  · rw [cls_whitneySum, cls_whitneySum, map_add, map_add, add_sub_add_left_eq_sub]
  · rw [← hq, ← hq, cls_whitneySum, cls_whitneySum, map_add, map_add, hR, hq, hq, add_right_comm,
      hk, add_right_comm]

include J in
/-- **Elements of `K_G(SX)` with stably trivial underlying class.** If the image of `x ∈ K_G(SX)` in
`K(SX)` is a multiple of the class of the trivial line bundle, then `β(x) = β([ζ])` for a
`G`-vector bundle `ζ` over `SX` whose underlying vector bundle is trivial. -/
theorem exists_trivial_of_forgetGroup (x : KGroup.{0, 0, 0, 0} 𝕜 G (Suspension X))
    (hx : ∃ m : ℤ, forgetGroup 𝕜 G _ x =
      m • GrothendieckAddGroup.of (TopVectorBundle.lineClass 𝕜 _)) :
    ∃ (ζ : EquivariantVectorBundle.{0, 0, 0, 0} 𝕜 G (Suspension X)) (d : ℕ),
      Nonempty (ζ.toTopVectorBundle ≅ .product 𝕜 _ (Fin d → 𝕜)) ∧
        suspensionBeta 𝕜 G X x = suspensionBeta 𝕜 G X (GrothendieckAddGroup.of ζ.cls) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup J ∞
  obtain ⟨b, c, rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of x
  obtain ⟨E, rfl⟩ := cls_surjective b
  obtain ⟨F, rfl⟩ := cls_surjective c
  obtain ⟨F', hF'⟩ := F.exists_isInverse_of_compactSpace J
  obtain ⟨V, _, _, _, _, _, _, _, _, _, _, i⟩ := hF'
  let R : EquivariantVectorBundle.{0, 0, 0, 0} 𝕜 G PUnit := trivial 𝕜 G PUnit V
  let D := E.whitneySum F'
  -- `x` is the difference of `[E ⊕ F']` and the class of a representation
  have h1 : (GrothendieckAddGroup.of E.cls - GrothendieckAddGroup.of F.cls :
      KGroup.{0, 0, 0, 0} 𝕜 G (Suspension X)) = GrothendieckAddGroup.of D.cls -
        pointPullback 𝕜 G _ (GrothendieckAddGroup.of R.cls) := by
    rw [pointPullback_trivial, ← cls_eq_cls_iff.2 i, cls_whitneySum, cls_whitneySum, map_add,
      map_add, add_sub_add_right_eq_sub]
  obtain ⟨m, hm⟩ := hx
  obtain ⟨m', hm'⟩ := forgetGroup_pointPullback (X := Suspension X) (GrothendieckAddGroup.of R.cls)
  have h2 : D.toTopVectorBundle.IsStablyTrivial := by
    refine (TopVectorBundle.exists_of_eq_zsmul_iff _).1 ⟨m + m', ?_⟩
    rw [h1, map_sub, hm', sub_eq_iff_eq_add, ← add_smul, forgetGroup_of] at hm
    exact hm
  obtain ⟨a, d, i2⟩ := h2
  let L : EquivariantVectorBundle.{0, 0, 0, 0} 𝕜 G PUnit :=
    (TopVectorBundle.product 𝕜 PUnit (Fin a → 𝕜)).invariantPullback (.id PUnit) fun _ _ => rfl
  let P : EquivariantVectorBundle.{0, 0, 0, 0} 𝕜 G (Suspension X) := trivial 𝕜 G _ L.PointFiber
  let ζ := D.whitneySum P
  have h3 : ζ.toTopVectorBundle.cls =
      (TopVectorBundle.product 𝕜 (Suspension X) (Fin d → 𝕜)).cls := by
    have h4 : P.toTopVectorBundle.cls =
        (TopVectorBundle.product 𝕜 (Suspension X) (Fin a → 𝕜)).cls := by
      have h8 : Module.finrank 𝕜 L.PointFiber = Module.finrank 𝕜 (Fin a → 𝕜) := rfl
      have h9 := TopVectorBundle.cls_product (𝕜 := 𝕜) (X := Suspension X) L.PointFiber
      rw [TopVectorBundle.cls_product, ← h8]
      exact h9
    rw [← TopVectorBundle.cls_eq_cls_iff.2 i2]
    exact congrArg (D.toTopVectorBundle.cls + ·) h4
  refine ⟨ζ, d, TopVectorBundle.cls_eq_cls_iff.1 h3, ?_⟩
  have h7 : (GrothendieckAddGroup.of ζ.cls : KGroup.{0, 0, 0, 0} 𝕜 G (Suspension X)) =
      GrothendieckAddGroup.of D.cls + pointPullback 𝕜 G _ (GrothendieckAddGroup.of L.cls) := by
    rw [pointPullback_of, ← map_add]
    rfl
  rw [h7, h1, map_sub, map_add, suspensionBeta_pointPullback, suspensionBeta_pointPullback,
    sub_zero, add_zero]

include J in
/-- **Bundles over a suspension with trivial underlying bundle.** Let `ζ` be a `G`-vector bundle
over `SX` whose underlying vector bundle is trivial, with the fibres `F₀`, `F₁` over the vertices.
Then there is a continuous family of linear isomorphisms `M_{(x, s)} : F₀ → F₁`, `x ∈ X`,
`0 ≤ s ≤ 1`, which is equivariant for `s = 1` and does not depend on `x` for `s = 0`. -/
theorem exists_family_of_trivial (ζ : EquivariantVectorBundle.{0, 0, 0, 0} 𝕜 G (Suspension X))
    {W : Type} [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul 𝕜 W] [T2Space W] [FiniteDimensional 𝕜 W]
    (T : ζ.toTopVectorBundle ≅ .product 𝕜 _ W) :
    ∃ M : X × I → (ζ.fixedFiber .bot Suspension.smul_bot).PointFiber ≃ₗ[𝕜]
        (ζ.fixedFiber .top Suspension.smul_top).PointFiber, IsContinuousFamily M ∧
      (∀ (g : G) v u, M (g • v, 1) (g • u) = g • M (v, 1) u) ∧
        ∀ v w u, M (v, 0) u = M (w, 0) u := by
  obtain ⟨h, hc, hG⟩ := exists_transport J ζ
  let F₀ := (ζ.fixedFiber .bot Suspension.smul_bot).PointFiber
  let F₁ := (ζ.fixedFiber .top Suspension.smul_top).PointFiber
  let τ : ∀ y, ζ.Fiber y ≃ₗ[𝕜] W := fun y => LinearEquiv.ofBijective
    (TopVectorBundle.Hom.app T.hom y) (TopVectorBundle.bijective_app_of_isIso T.hom y)
  let τ₀ : F₀ ≃ₗ[𝕜] W := τ .bot
  let τ₁ : F₁ ≃ₗ[𝕜] W := τ .top
  let θ : X × I → F₀ ≃ₗ[𝕜] W := fun p => (h p).trans (τ _)
  have hθ : IsContinuousFamily θ := continuous_snd.comp
    ((TopVectorBundle.productHomeomorph 𝕜 _ W).continuous.comp
      ((TopVectorBundle.Hom.continuous T.hom).comp hc))
  let B₀ : X → F₀ ≃ₗ[𝕜] F₀ := fun v => (θ (v, 0)).trans τ₀.symm
  let B₁ : X → F₀ ≃ₗ[𝕜] F₁ := fun v => (θ (v, 1)).trans τ₁.symm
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
  let M : X × I → F₀ ≃ₗ[𝕜] F₁ := fun p => (B₀ p.1).symm.trans ((θ p).trans τ₁.symm)
  have hM₀ : ∀ v u, M (v, 0) u = τ₁.symm (τ₀ u) := fun v u => by
    refine congrArg τ₁.symm ?_
    have h3 : τ₀ (B₀ v ((B₀ v).symm u)) = τ₀ u := congrArg τ₀ (LinearEquiv.apply_symm_apply _ _)
    exact (LinearEquiv.apply_symm_apply τ₀ _).symm.trans h3
  refine ⟨M, ?_, fun g v u => ?_, fun v w u => (hM₀ v u).trans (hM₀ w u).symm⟩
  · have h2 : IsContinuousFamily B₀ := (hθ.comp (continuous_id.prodMk continuous_const)).trans
      ((LinearMap.continuous_of_finiteDimensional τ₀.symm.toLinearMap).comp continuous_snd)
    exact (h2.symm.comp continuous_fst).trans (hθ.trans
      ((LinearMap.continuous_of_finiteDimensional τ₁.symm.toLinearMap).comp continuous_snd))
  · change B₁ (g • v) ((B₀ (g • v)).symm (g • u)) = g • B₁ v ((B₀ v).symm u)
    have h3 : (B₀ (g • v)).symm (g • u) = g • (B₀ v).symm u := by
      rw [LinearEquiv.symm_apply_eq, hB₀s, LinearEquiv.apply_symm_apply]
    rw [h3, hB₁s]

end Families

/-! ### The character of an element of the kernel -/

section Character

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [FiniteDimensional ℝ EG] {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  [J.Boundaryless] {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [LieGroup J ∞ G] [CompactSpace G] [T2Space G]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MulAction G (sphere (0 : E) 1)] [ContinuousSMul G (sphere (0 : E) 1)]

theorem traceHom_complexGroup_sub {G : Type} [Group G] [TopologicalSpace G]
    (V W : EquivariantVectorBundle.{0, 0, 0, 0} ℝ G PUnit) (g : G) :
    traceHom g (complexGroup G (GrothendieckAddGroup.of V.cls - GrothendieckAddGroup.of W.cls)) =
      ((LinearMap.trace ℝ _ (V.pointFiberRep g) - LinearMap.trace ℝ _ (W.pointFiberRep g) : ℝ) :
        ℂ) := by
  rw [map_sub, map_sub, complexGroup_of, complexGroup_of, traceHom_complexRep, traceHom_complexRep,
    Complex.ofReal_sub]

theorem EquivariantVectorBundle.pointFiberRep_involution {G : Type} [Group G] [TopologicalSpace G]
    (V : EquivariantVectorBundle.{0, 0, 0, 0} ℝ G PUnit) {g : G} (hg : g * g = 1)
    (v : V.PointFiber) : V.pointFiberRep g (V.pointFiberRep g v) = v := by
  rw [← mul_apply_eq_comp, ← map_mul, hg, map_one, one_apply_eq_self]

include J in
/-- **The characters of the elements of the kernel of `KO_G(pt) → KO_G(Sⁿ)`.** Let the element `g`
of `G`, `g² = 1`, act on the unit sphere `S` of the real normed space `E` of dimension `n + 1` as
the antipodal map. If a virtual real representation of `G` is zero in `KO_G(S)`, then the value of
its character at `g` is divisible by `2 · 2 ^ Φ(n)` (G. E. Bredon, *Introduction to Compact
Transformation Groups*, p. 363). -/
theorem exists_traceHom_eq_of_pointPullback {n : ℕ} (hE : finrank ℝ E = n + 1) {g : G}
    (hg : g * g = 1) (hact : ∀ x : sphere (0 : E) 1, g • x = -x)
    {a : KGroup.{0, 0, 0, 0} ℝ G PUnit} (h : pointPullback ℝ G (sphere (0 : E) 1) a = 0) :
    ∃ z : ℤ, traceHom g (complexGroup G a) = 2 * 2 ^ adamsCliffordExp n * z := by
  have := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)
  obtain ⟨V, W, rfl, ⟨φ⟩⟩ := exists_iso_of_pointPullback_eq_zero J h
  let L : sphere (0 : E) 1 → V.PointFiber ≃ₗ[ℝ] W.PointFiber := fun x =>
    .ofLinearMap (trivialHomAt φ.hom x) (trivialHomAt φ.inv x)
      (LinearMap.ext (trivialHomAt_hom_inv φ x)) (LinearMap.ext (trivialHomAt_inv_hom φ x))
  obtain ⟨z, hz⟩ := exists_trace_eq_of_family hE (L := L) (continuous_trivialHomAt φ.hom)
    (V.pointFiberRep_involution hg) (W.pointFiberRep_involution hg) fun x u => by
      rw [← hact]
      exact trivialHomAt_smul φ.hom g x u
  refine ⟨z, ?_⟩
  rw [traceHom_complexGroup_sub, hz]
  push_cast
  rfl

include J in
/-- **Elements of `KO_G(S S)` with stably trivial underlying class.** Let the element `g` of `G`,
`g² = 1`, act on the unit sphere `S` of the real normed space `E` of dimension `n ≥ 1` as the
antipodal map. If the image of `x ∈ KO_G(S S)` in `KO(S S)` is a multiple of the class of the
trivial line bundle, then the value of the character of `β(x)` at `g` is divisible by
`2 · 2 ^ Φ(n)` (compare G. E. Bredon, *Introduction to Compact Transformation Groups*, p. 363). -/
theorem exists_traceHom_eq_of_forgetGroup {n : ℕ} (hE : finrank ℝ E = n) (hn : n ≠ 0) {g : G}
    (hg : g * g = 1) (hact : ∀ x : sphere (0 : E) 1, g • x = -x)
    (x : haveI := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)
      KGroup.{0, 0, 0, 0} ℝ G (Suspension (sphere (0 : E) 1)))
    (hx : ∃ m : ℤ, forgetGroup ℝ G _ x =
      m • GrothendieckAddGroup.of (TopVectorBundle.lineClass ℝ _)) :
    haveI := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)
    ∃ z : ℤ, traceHom g (complexGroup G (suspensionBeta ℝ G _ x)) =
      2 * 2 ^ adamsCliffordExp n * z := by
  have := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)
  obtain ⟨ζ, d, ⟨T⟩, hζ⟩ := exists_trivial_of_forgetGroup J x hx
  obtain ⟨M, hM, hM1, hM0⟩ := exists_family_of_trivial J ζ T
  let F₀ := ζ.fixedFiber .bot Suspension.smul_bot
  let F₁ := ζ.fixedFiber .top Suspension.smul_top
  obtain ⟨z, hz⟩ := exists_trace_eq_of_homotopy hE hn hM (F₀.pointFiberRep_involution hg)
    (F₁.pointFiberRep_involution hg) (fun x u => by
      rw [← hact]
      exact hM1 g x u) hM0
  refine ⟨-z, ?_⟩
  have h1 : suspensionBeta ℝ G _ (GrothendieckAddGroup.of ζ.cls) =
      GrothendieckAddGroup.of F₁.cls - GrothendieckAddGroup.of F₀.cls := by
    rw [suspensionBeta_apply, fixedPointPullback_of, fixedPointPullback_of]
  rw [hζ, h1, traceHom_complexGroup_sub, ← neg_sub, hz]
  push_cast
  ring

end Character

/-! ### The representation ring of the group of order two -/

section Ring

/-- If `t² = 1`, then `(1 - t) tⁿ = (-1)ⁿ (1 - t)`. -/
theorem one_sub_mul_pow {R : Type*} [CommRing R] {t : R} (ht : t ^ 2 = 1) (n : ℕ) :
    (1 - t) * t ^ n = (((-1) ^ n : ℤ) : R) * (1 - t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, pow_succ]
    push_cast
    linear_combination -(-1) ^ n * ht

/-- The ideal generated by `1 - t` in `ℤ[t]/(1 - t²)` is the group generated by `1 - t`. -/
theorem CyclicRepRing.one_sub_gen_mul (p : ℕ) (hp : p = 2) (a : CyclicRepRing p) :
    ∃ z : ℤ, (1 - CyclicRepRing.gen p) * a = z * (1 - CyclicRepRing.gen p) := by
  have ht : CyclicRepRing.gen p ^ 2 = 1 :=
    (congrArg (CyclicRepRing.gen p ^ ·) hp.symm).trans (CyclicRepRing.gen_pow p)
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨z, hz⟩ := hf
    obtain ⟨w, hw⟩ := hg
    exact ⟨z + w, by rw [map_add, mul_add, hz, hw]; push_cast; ring⟩
  | monomial n c =>
    have h2 : Ideal.Quotient.mk (Ideal.span {(1 - Polynomial.X ^ p : Polynomial ℤ)})
        (Polynomial.monomial n c) = (c : CyclicRepRing p) * CyclicRepRing.gen p ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      refine congrArg (· * _) ?_
      rw [show (Polynomial.C c : Polynomial ℤ) = (c : Polynomial ℤ) from map_intCast _ c]
      exact map_intCast _ c
    refine ⟨c * (-1) ^ n, ?_⟩
    rw [h2, mul_left_comm, one_sub_mul_pow ht]
    push_cast
    ring

variable {G : Type} [Group G] [TopologicalSpace G] [Finite G] {χ : G →ₜ* Circle}

omit [Finite G] in
/-- The value of an injective character of a group of order two at the element of order two. -/
theorem character_eq_neg_one (hG : Nat.card G = 2) (hχ : Injective χ) {g : G} (hg : g ≠ 1) :
    (χ g : ℂ) = -1 := by
  have h1 : (χ g : ℂ) * χ g = 1 := by
    have h2 : g * g = 1 := by rw [← sq, ← hG, pow_card_eq_one']
    rw [← Circle.coe_mul, ← map_mul, h2, map_one, Circle.coe_one]
  refine (mul_self_eq_one_iff.1 h1).resolve_left fun h => hg (hχ ?_)
  rw [map_one]
  exact Circle.ext h

/-- **Divisibility in `R(ℤ₂)`.** Let `G` be a group of order two, and let `g` be the element of
order two. If the character of an element of `R(G) = ℤ[t]/(1 - t²)` is zero at `1` and is
`2 · 2 ^ e · w` at `g`, then the element is `2 ^ e w (1 - t)`. -/
theorem eq_mul_of_traceHom (hG : Nat.card G = 2) (hχ : Injective χ) {g : G} (hg : g ≠ 1)
    {e : ℕ} (a : CyclicRepRing (Nat.card G)) (h1 : traceHom (1 : G) (cyclicRepEquiv χ hχ a) = 0)
    {w : ℤ} (hw : traceHom g (cyclicRepEquiv χ hχ a) = 2 * 2 ^ e * w) :
    a = 2 ^ e * (1 - CyclicRepRing.gen (Nat.card G)) * w := by
  rw [traceHom_one_cyclicRepEquiv, Int.cast_eq_zero, ← CyclicRepRing.one_sub_gen_dvd_iff] at h1
  obtain ⟨b, rfl⟩ := h1
  obtain ⟨z, hz⟩ := CyclicRepRing.one_sub_gen_mul _ hG b
  have hc := character_eq_neg_one hG hχ hg
  rw [hz, traceHom_cyclicRepEquiv χ hχ g (by rw [hc, hG]; norm_num), map_mul, map_intCast,
    map_sub, map_one,
    CyclicRepRing.liftPow_gen, hc] at hw
  have h3 : z = 2 ^ e * w := by
    have h4 : (z : ℂ) = 2 ^ e * w := by linear_combination hw / 2
    exact_mod_cast h4
  rw [hz, h3]
  push_cast
  ring

/-- If the character of an element of `R(G)`, where `G` is a group of order two, is zero at `1` and
divisible by `2 · 2 ^ e` at the element of order two, then the element is divisible by `2 ^ e`. -/
theorem two_pow_dvd_of_traceHom (hG : Nat.card G = 2) (hχ : Injective χ) {g : G} (hg : g ≠ 1)
    {e : ℕ} (a : CyclicRepRing (Nat.card G)) (h1 : traceHom (1 : G) (cyclicRepEquiv χ hχ a) = 0)
    (h2 : ∃ z : ℤ, traceHom g (cyclicRepEquiv χ hχ a) = 2 * 2 ^ e * z) :
    (2 : CyclicRepRing (Nat.card G)) ^ e ∣ a := by
  obtain ⟨w, hw⟩ := h2
  rw [eq_mul_of_traceHom hG hχ hg a h1 hw, mul_assoc]
  exact dvd_mul_right _ _

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [FiniteDimensional ℝ EG] {HG : Type*} [TopologicalSpace HG]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MulAction G (sphere (0 : E) 1)] [ContinuousSMul G (sphere (0 : E) 1)]

/-- **The kernel of `RO(ℤ₂) → KO_{ℤ₂}(Sⁿ)`.** Let the group `G` of order two act on the unit sphere
`Sⁿ` of a real normed space of dimension `n + 1` by the antipodal map. The complexification of each
element of the kernel of `RO(G) → KO_G(Sⁿ)` is a multiple of `2 ^ Φ(n) (1 - t)` in
`R(G) = ℤ[t]/(1 - t²)`, where `Φ(n)` is the number of the integers `1 ≤ i ≤ n` which are congruent
to `0`, `1`, `2` or `4` modulo `8` (G. E. Bredon, *Introduction to Compact Transformation Groups*,
p. 363). -/
theorem two_pow_mul_dvd_of_pointPullback_eq_zero (hG : Nat.card G = 2) (hχ : Injective χ) {n : ℕ}
    (hE : finrank ℝ E = n + 1)
    (hact : ∀ g : G, g ≠ 1 → ∀ x : sphere (0 : E) 1, g • x = -x)
    {a : KGroup.{0, 0, 0, 0} ℝ G PUnit} (h : pointPullback ℝ G (sphere (0 : E) 1) a = 0) :
    2 ^ adamsCliffordExp n * (1 - CyclicRepRing.gen (Nat.card G)) ∣
      (cyclicRepEquiv χ hχ).symm (complexGroup G a) := by
  obtain ⟨_, _⟩ := lieGroup_of_injective_character χ hχ
  have : T2Space G := .of_injective_continuous hχ χ.continuous
  have := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨x, hx⟩ : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨w, hw⟩ := exists_traceHom_eq_of_pointPullback (𝓡 0) hE
    (by rw [← sq, ← hG, pow_card_eq_one']) (hact g hg) h
  refine ⟨w, eq_mul_of_traceHom hG hχ hg _ ?_ ?_⟩
  · rw [AddEquiv.apply_symm_apply]
    exact traceHom_one_eq_zero_of_pointPullback ⟨x, hx⟩ (pointPullback_complexGroup_eq_zero (𝓡 0) h)
  · rw [AddEquiv.apply_symm_apply]
    exact hw

/-- The complexification of each element of the kernel of `RO(G) → KO_G(Sⁿ)`, where `G` is the group
of order two with the antipodal action, is divisible by `2 ^ Φ(n)` (G. E. Bredon, *Introduction to
Compact Transformation Groups*, p. 363). -/
theorem two_pow_dvd_of_pointPullback_eq_zero (hG : Nat.card G = 2) (hχ : Injective χ) {n : ℕ}
    (hE : finrank ℝ E = n + 1)
    (hact : ∀ g : G, g ≠ 1 → ∀ x : sphere (0 : E) 1, g • x = -x)
    {a : KGroup.{0, 0, 0, 0} ℝ G PUnit} (h : pointPullback ℝ G (sphere (0 : E) 1) a = 0) :
    (2 : CyclicRepRing (Nat.card G)) ^ adamsCliffordExp n ∣
      (cyclicRepEquiv χ hχ).symm (complexGroup G a) :=
  dvd_of_mul_right_dvd (two_pow_mul_dvd_of_pointPullback_eq_zero hG hχ hE hact h)

end Ring

end TopComb
