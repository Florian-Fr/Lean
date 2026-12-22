module

public import TopComb.GroupTheory.DoubleCosetOrbits
public import TopComb.TransformationGroups.Representation
public import TopComb.TransformationGroups.Mostow
public import TopComb.TransformationGroups.RepresentationSpheres
public import TopComb.TransformationGroups.SphereHomogeneous
public import PaperLib.Geometry.Manifold.CompactLieSlice.OrthogonalSlice
public import TauCeti.AlgebraicTopology.UniversalCover.Quotient
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Bijection
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.FundamentalGroupAction

/-!
# Chapter I, Section 2: general remarks and examples

Statements of Section 2 of Chapter I of T. tom Dieck, *Transformation Groups* (pp. 10–19) that are
proved here. A representation of a compact group on a finite-dimensional real vector space `V` is
a continuous `ContRepresentation ℝ G V`; an orthogonal representation on `ℝᵐ` is a continuous
homomorphism `ρ : G → O(m)` acting by `TopComb.orthogonalOp ρ`. Compact Lie groups are Mathlib's
`LieGroup I ∞ G` with `CompactSpace G`. A smooth `G`-manifold is as in Section 5.

For (2.9), the universal covering of `X` (path connected, locally path connected and semilocally
simply connected) is TauCeti's `TauCeti.UniversalCover x₀` of homotopy classes of paths from
`x₀`, with projection `proj` and the action of `π₁(X, x₀)` by covering transformations; the
covering attached to a subgroup `H` is the orbit space `X̃/H`
(`TauCeti.UniversalCover.SubgroupQuotient`).
-/

@[expose] public section

open Set Topology MulAction TopComb

open scoped ContDiff Manifold InnerProductSpace

namespace TomDieck

/-- **Display I.(2.6)**, first part (p. 12). A representation of a compact group `G` on a
finite-dimensional real vector space `V` admits an invariant inner product: in suitable linear
coordinates `V ≅ ℝⁿ`, every `g ∈ G` acts orthogonally. -/
theorem display_I_2_6 {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (π : ContRepresentation ℝ G V) (hπ : Continuous π) :
    ∃ e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)), ∀ (g : G)
      (v w : EuclideanSpace ℝ (Fin (Module.finrank ℝ V))),
        ⟪e (π g (e.symm v)), e (π g (e.symm w))⟫_ℝ = ⟪v, w⟫_ℝ :=
  exists_orthogonal_congr_euclideanSpace π hπ

/-- **Theorem I.(2.6)** (Mostow–Palais, p. 12–13), the direction "if". Let `G` be a compact Lie
group and `X` a separable metrizable `G`-space of finite (covering) dimension with finitely many
orbit types. Then `X` embeds equivariantly in an orthogonal representation. -/
theorem theorem_I_2_6 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
    {G : Type*} [TopologicalSpace G] [ChartedSpace MG G] [Group G] [LieGroup I ∞ G]
    [CompactSpace G] {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [TopologicalSpace.SeparableSpace X] [MulAction G X] [ContinuousSMul G X] {d : ℕ}
    (hX : HasCoveringDimLE X d) (hfin : (range (orbitTypeOf G : X → OrbitType G)).Finite) :
    ∃ (m : ℕ) (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (f : X → EuclideanSpace ℝ (Fin m)),
      Continuous ρ ∧ IsEmbedding f ∧ ∀ (g : G) (x : X), f (g • x) = orthogonalOp ρ g (f x) :=
  exists_isEmbedding_orthogonal_of_lieGroup I hX hfin

/-- **Display I.(2.6)**, representation spheres (p. 12). Let `G` act linearly by orthogonal
transformations on a finite-dimensional real inner product space `V`. Then the unit sphere `S(V)`
is invariant, the fixed set `V^H` of a subgroup `H` is a linear subspace, and the fixed set
`S(V)^H` is a sphere: it is homeomorphic to the unit sphere of `ℝᵏ`, `k = dim V^H`, by a
homeomorphism compatible with the inclusions into `V` (through a linear isometry `V^H ≅ ℝᵏ`). -/
theorem display_I_2_6_sphere {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MulAction G V]
    (h : IsLinearIsometricAction G V) (hadd : ∀ (g : G) (u v : V), g • (u + v) = g • u + g • v)
    (H : Subgroup G) :
    (∀ (g : G) (v : V), ‖v‖ = 1 → ‖g • v‖ = 1) ∧
      ((fixedSubspace h hadd H : Set V) = {v | ∀ g ∈ H, g • v = v}) ∧
      ∃ (e : {v : V // ‖v‖ = 1 ∧ ∀ g ∈ H, g • v = v} ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ (fixedSubspace h hadd H)))) 1)
        (L : fixedSubspace h hadd H ≃ₗᵢ[ℝ]
          EuclideanSpace ℝ (Fin (Module.finrank ℝ (fixedSubspace h hadd H)))),
        ∀ w, ((e.symm w : V)) = (L.symm w.1 : V) :=
  ⟨fun g v hv => (h.norm_smul_eq g v).trans hv, rfl, fixedSphereHomeomorph h hadd H,
    (stdOrthonormalBasis ℝ (fixedSubspace h hadd H)).repr,
    coe_fixedSphereHomeomorph_symm_apply h hadd H⟩

/-- **Theorem I.(2.6)** (Mostow–Palais, p. 12–13), the direction "only if". Let `G` be a compact
Lie group and `X` a `G`-space which is `G`-homeomorphic to a `G`-subspace of an orthogonal
representation `ℝᵐ`. Then `X` is a separable metrizable space of finite covering dimension (at
most `m`) with finitely many orbit types (conjugacy classes of isotropy groups). -/
theorem theorem_I_2_6_only_if {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
    {G : Type*} [TopologicalSpace G] [ChartedSpace MG G] [Group G] [LieGroup I ∞ G]
    [CompactSpace G] {X : Type*} [TopologicalSpace X] [MulAction G X] {m : ℕ}
    (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (hρ : Continuous ρ)
    {f : X → EuclideanSpace ℝ (Fin m)} (hf : IsEmbedding f)
    (hfe : ∀ (g : G) (x : X), f (g • x) = orthogonalOp ρ g (f x)) :
    TopologicalSpace.MetrizableSpace X ∧ TopologicalSpace.SeparableSpace X ∧
      HasCoveringDimLE X m ∧ (range (orbitTypeOf G : X → OrbitType G)).Finite :=
  necessary_of_isEmbedding_orthogonal I ρ hρ hf hfe

/-- **Display I.(2.12)**, second part (p. 15). A smooth `G`-manifold `M`, `G` a compact Lie group,
has a `G`-invariant Riemannian metric. -/
theorem display_I_2_12 {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
    {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX) [IX.Boundaryless]
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [CompactSpace G] (M : Type*) [TopologicalSpace M] [ChartedSpace HX M] [IsManifold IX ∞ M]
    [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul IG IX ∞ G M] :
    ∃ g : Bundle.ContMDiffRiemannianMetric IX (⊤ : ℕ∞) EX (TangentSpace IX : M → Type _),
      ∀ (a : G) (y : M) (v w : TangentSpace IX y),
        g.inner (a • y) (mfderiv IX IX (a • ·) y v) (mfderiv IX IX (a • ·) y w) =
          g.inner y v w :=
  Manifold.exists_invariant_contMDiffRiemannianMetric IG IX G M

/-- **Proposition I.(2.18), 1** (p. 19). For subgroups `H`, `K` of `G` there are bijections
between the `G`-orbits of `G/H × G/K`, the `H`-orbits of `G/K` and the double cosets `H g K`:
`G (a H, b K) ↦ H (a⁻¹ b K)` and `H (g K) ↦ H g K`. (The book states this for finite `G`; it holds
for every group.) -/
theorem proposition_I_2_18_1 {G : Type*} [Group G] (H K : Subgroup G) :
    ∃ (e₁ : orbitRel.Quotient G ((G ⧸ H) × (G ⧸ K)) ≃ orbitRel.Quotient H (G ⧸ K))
      (e₂ : orbitRel.Quotient H (G ⧸ K) ≃ DoubleCoset.Quotient (H : Set G) (K : Set G)),
      (∀ a b : G, e₁ (Quotient.mk _ ((a : G ⧸ H), (b : G ⧸ K))) =
        Quotient.mk _ ((a⁻¹ * b : G) : G ⧸ K)) ∧
      ∀ g : G, e₂ (Quotient.mk _ (g : G ⧸ K)) = DoubleCoset.mk H K g :=
  ⟨orbitProdQuotientEquiv H K, orbitQuotientEquivDoubleCoset H K,
    orbitProdQuotientEquiv_mk H K, orbitQuotientEquivDoubleCoset_mk H K⟩

/-! ### Covering spaces -/

section Coverings

universe u

open TauCeti TauCeti.UniversalCover

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [SemilocallySimplyConnectedSpace X] (x₀ : X)

/-- **Display I.(2.9)**, first part (p. 14). The fundamental group `π₁(X, x₀)` acts freely on
the universal covering `X̃ → X` (as the group of covering transformations), and the orbit space
`X̃/π₁(X, x₀)` is canonically homeomorphic to `X`. -/
theorem display_I_2_9_i :
    (∀ (g : FundamentalGroup X x₀) (e : UniversalCover x₀), g • e = e → g = 1) ∧
      IsCoveringMap (proj : UniversalCover x₀ → X) ∧
      ∃ h : orbitRel.Quotient (FundamentalGroup X x₀) (UniversalCover x₀) ≃ₜ X,
        ∀ e : UniversalCover x₀, h (Quotient.mk'' e) = proj e :=
  ⟨fun _ e h => IsCancelSMul.right_cancel _ _ e (h.trans (one_smul _ e).symm),
    (isQuotientCoveringMap (x₀ := x₀)).isCoveringMap,
    ⟨orbitQuotientHomeomorph x₀, orbitQuotientHomeomorph_mk x₀⟩⟩

omit [PathConnectedSpace X] in
/-- **Display I.(2.9)**, second part (p. 14). Every (path connected) covering `p : E → X` is,
over `X`, of the form `X̃/H → X` for a subgroup `H` of `π₁(X, x₀)`. -/
theorem display_I_2_9_ii {E : Type*} [TopologicalSpace E] [PathConnectedSpace E] {p : E → X}
    (hp : IsCoveringMap p) {e₀ : E} (he₀ : p e₀ = x₀) :
    ∃ (H : Subgroup (FundamentalGroup X x₀)) (h : E ≃ₜ SubgroupQuotient x₀ H),
      subgroupQuotientProj x₀ H ∘ h = p :=
  let ⟨H, ⟨h, _, hh⟩, _⟩ := existsUnique_subgroup_homeomorph_subgroupQuotient x₀ hp he₀
  ⟨H, h, hh⟩

/-- **Display I.(2.9)**, third part (p. 14). The category of coverings of `X` is equivalent to the
category of `π₁(X, x₀)`-sets. -/
theorem display_I_2_9_iii :
    Nonempty (CoveringSpace (TopCat.of X) ≌
      Action (Type u) (FundamentalGroup (TopCat.of X) x₀)) :=
  ⟨CoveringSpace.fiberActionEquivalence (X := TopCat.of X) x₀⟩

end Coverings

open Pointwise in
/-- **Display I.(2.9)**, fourth part (p. 14). If a (discrete) group `G` acts on `X` by
homeomorphisms such that every point has an open neighbourhood `U` with `U ∩ g U = ∅` for
`g ≠ e`, then `X → X/G` is a covering. -/
theorem display_I_2_9_iv {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X]
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ g : G, g ≠ 1 → Disjoint U (g • U)) :
    IsCoveringMap (Quotient.mk (orbitRel G X)) := by
  have hq : IsQuotientCoveringMap (Quotient.mk (orbitRel G X)) G :=
    { toIsQuotientMap := isQuotientMap_quotient_mk'
      toContinuousConstSMul := inferInstance
      apply_eq_iff_mem_orbit := Quotient.eq''
      disjoint := fun x => by
        obtain ⟨U, hUo, hxU, hU⟩ := h x
        refine ⟨U, hUo.mem_nhds hxU, fun g hg => ?_⟩
        by_contra hg1
        obtain ⟨y, ⟨u, hu, rfl⟩, hyU⟩ := hg
        exact (hU g hg1).ne_of_mem hyU ⟨u, hu, rfl⟩ rfl }
  exact hq.isCoveringMap

/-- **Display I.(2.13)**, spheres (p. 16). The orthogonal group `O(n + 1)` acts transitively on
the unit sphere `Sⁿ ⊆ ℝⁿ⁺¹`, the isotropy group of the unit vector `e₀` is isomorphic to `O(n)`,
and `A ↦ A e₀` induces an isomorphism of `O(n + 1)`-spaces `O(n + 1)/O(n) ≅ Sⁿ`. -/
theorem display_I_2_13 (n : ℕ) :
    orbit (Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n) = Metric.sphere 0 1 ∧
      Nonempty (stabilizer (Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n) ≃*
        Matrix.orthogonalGroup (Fin n) ℝ) ∧
      ∃ Φ : Matrix.orthogonalGroup (Fin (n + 1)) ℝ ⧸
          stabilizer (Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n) ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (∀ A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ,
          (Φ (A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ ⧸ _) :
            EuclideanSpace ℝ (Fin (n + 1))) = A • sphereBasePoint n) ∧
        ∀ (A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) q,
          (Φ (A • q) : EuclideanSpace ℝ (Fin (n + 1))) =
            A • (Φ q : EuclideanSpace ℝ (Fin (n + 1))) :=
  ⟨orbit_single_zero_eq_sphere n, ⟨stabilizerSphereMulEquiv⟩, sphereHomeomorphQuotient n,
    coe_sphereHomeomorphQuotient_mk n, coe_sphereHomeomorphQuotient_smul n⟩

end TomDieck
