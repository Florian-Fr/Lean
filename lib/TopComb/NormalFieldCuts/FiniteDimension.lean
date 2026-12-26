module

public import TopComb.FramedManifolds.TopClass
public import TopComb.FramedManifolds.PairMaps
public import TopComb.FramedManifolds.AcyclicFibre
public import TopComb.Cech.ConvexUnions
public import TopComb.Cech.ManifoldSingularBase
public import TopComb.NormalFieldCuts.InteriorCut
public import TopComb.NormalFieldCuts.InteriorOrientation

/-!
# Finite dimension of the cohomology of a compact manifold with boundary

* `TopComb.NormalFieldCuts.finiteDimensional_absH_of_compression`: the cohomology of `X` is
  finite-dimensional if the identity of `X` factors, up to homotopy, through a map to an open set in
  a Euclidean space with image in a compact set;
* `TopComb.NormalFieldCuts.finiteDimensional_absH_manifold`: the cohomology of a compact manifold
  with boundary is finite-dimensional;
* `TopComb.NormalFieldCuts.finiteDimensional_pairH_boundary`: the cohomology of a compact manifold
  relative to its boundary is finite-dimensional.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Metric Topology TauCeti Module Manifold
open TopComb.SimplexCochains TopComb.FramedManifolds TopComb.InvolutionSignature TopComb.Cech

open scoped ContDiff

namespace TopComb.NormalFieldCuts

section Compression

variable {k : Type} [Field k] {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Finite dimension by compression.** Let `O` be an open set in a Euclidean space, and let
`θ : X → O` and `r : O → X` be maps such that `r ∘ θ` is homotopic to the identity and `θ(X)` lies
in a compact subset of `O`. Then the cohomology of `X` with coefficients in a field is
finite-dimensional. -/
theorem finiteDimensional_absH_of_compression {O K : Set V} (hO : IsOpen O) (hK : IsCompact K)
    (hKO : K ⊆ O) {θ : X → V} (hθ : Continuous θ) {r : V → X} (hr : ContinuousOn r O)
    {g : C(X, X)} (hrθ : ∀ x, r (θ x) = g x) (H : (ContinuousMap.id X).Homotopic g)
    (hg : ∀ x, θ x ∈ K) (q : ℕ) : FiniteDimensional k (AbsH k X q) := by
  have hball : ∀ v : K, ∃ ε, 0 < ε ∧ closedBall (v : V) ε ⊆ O := fun v =>
    nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds (hKO v.2))
  choose ε hε hεO using hball
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun v : K => ball (v : V) (ε v))
    (fun _ => isOpen_ball) fun v hv => mem_iUnion.2 ⟨⟨v, hv⟩, mem_ball_self (hε _)⟩
  let P : Set V := ⋃ v ∈ s, id '' closedBall (v : V) (ε v)
  have hPO : P ⊆ O := fun x hx => by
    obtain ⟨v, -, y, hy, rfl⟩ := mem_iUnion₂.1 hx
    exact hεO v hy
  have hKP : K ⊆ P := fun x hx => by
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 (hs hx)
    exact mem_iUnion₂.2 ⟨v, hv, x, ball_subset_closedBall hxv, rfl⟩
  let M := ModuleCat.of k k
  have hfin : Module.Finite k (cohomology PUnit.{1} P ∅ M q) :=
    module_finite_cohomology_biUnion_image_convex M (isClosed_empty (X := V))
      Topology.IsEmbedding.id (disjoint_empty _) s (fun v => closedBall (v : V) (ε v))
      (fun v _ => isCompact_closedBall _ _) (fun v _ => convex_closedBall _ _) q
  let f₁ : TopCat.of X ⟶ TopCat.of P := TopCat.ofHom ⟨fun x => ⟨θ x, hKP (hg x)⟩, by fun_prop⟩
  let f₂ : TopCat.of P ⟶ TopCat.of O := TopCat.ofHom ⟨fun x => ⟨x, hPO x.2⟩, by fun_prop⟩
  let f₃ : TopCat.of O ⟶ TopCat.of X := TopCat.ofHom ⟨fun x => r x, hr.domRestrict⟩
  have hf : f₁ ≫ f₂ ≫ f₃ = TopCat.ofHom g := TopCat.ext fun x => hrθ _
  have hgid : singularMap k M q (TopCat.ofHom g) = 𝟙 _ := by
    rw [← singularMap_id k M q (TopCat.of X)]
    exact (TopCat.Homotopy.congr_singularCohomologyMap (f := 𝟙 (TopCat.of X))
      (g := TopCat.ofHom g) H.some M k M q).symm
  have hiso : IsIso (cechToSingular (TopCat.of O) k M q) := isIso_cechToSingular_of_isOpen k M q hO
  have key : (singularMap k M q f₃ ≫ inv (cechToSingular (TopCat.of O) k M q) ≫ cechMap k M q f₂) ≫
      cechToSingular (TopCat.of P) k M q ≫ singularMap k M q f₁ = 𝟙 _ := by
    rw [Category.assoc, Category.assoc, cechMap_comp_cechToSingular_assoc,
      IsIso.inv_hom_id_assoc, ← singularMap_comp, ← singularMap_comp, Category.assoc, hf, hgid]
  exact Module.Finite.of_surjective (cechToSingular (TopCat.of P) k M q ≫ singularMap k M q f₁).hom
    fun y => ⟨_, ConcreteCategory.congr_hom key y⟩

/-- The long exact sequence of a pair. -/
theorem finiteDimensional_pairH (A : Set X) (q : ℕ) [FiniteDimensional k (AbsH k A q)]
    [FiniteDimensional k (AbsH k X (q + 1))] : FiniteDimensional k (PairH k X A (q + 1)) := by
  have h1 : (toAbs (k := k) A (q + 1)).ker ≤ (connecting (k := k) A q).range := fun a ha =>
    exists_connecting_eq A (by exact ha)
  have : FiniteDimensional k (toAbs (k := k) A (q + 1)).ker :=
    Submodule.finiteDimensional_of_le h1
  have : FiniteDimensional k (PairH k X A (q + 1) ⧸ (toAbs (k := k) A (q + 1)).ker) :=
    (toAbs (k := k) A (q + 1)).quotKerEquivRange.symm.finiteDimensional
  exact Module.Finite.of_submodule_quotient (toAbs (k := k) A (q + 1)).ker

end Compression

section Boundary

variable {k : Type} [Field k] {m : ℕ} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W] [T2Space W]
  [CompactSpace W] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M] {i : M → W}

/-- **The cohomology of a compact manifold with boundary** is finite-dimensional. -/
theorem finiteDimensional_absH_manifold (hi : IsSmoothEmbedding (𝓡 m) (𝓡∂ (m + 1)) ∞ i)
    (hib : range i = (𝓡∂ (m + 1)).boundary W) (q : ℕ) : FiniteDimensional k (AbsH k W q) := by
  have h1 : Function.Involutive (id : W → W) := fun _ => rfl
  have h2 : Function.Involutive (id : M → M) := fun _ => rfl
  obtain ⟨c, hc⟩ := exists_isSmoothCollar h1 contMDiff_id h2 contMDiff_id hi hib fun _ => rfl
  obtain ⟨X, _, _, S, e, _, _, _, _, hX⟩ :=
    exists_isInterior h1 contMDiff_id h2 contMDiff_id hi hib fun _ => rfl
  have hr := hX.range_eq_dist hc hib
  have he := hX.isOpenEmbedding
  obtain ⟨n, θ, hθ, hθT⟩ := hX.exists_embedding contMDiff_id h1
  obtain ⟨O, r, hO⟩ := exists_isOrthogonalRetraction hX.invol hX.contMDiff_invol
    (σ := exchange n) (fun _ => rfl) norm_exchange hθ hθT
  let g : C(W, W) := (⟨e, he.continuous⟩ : C(X, W)).comp (c.squeeze he hr)
  have hg : ∀ x, g x = c.pushIn (1, x) := c.apply_squeeze he hr
  let H : (ContinuousMap.id W).Homotopy g :=
    { toFun := c.pushIn
      continuous_toFun := c.continuous_pushIn
      map_zero_left := c.pushIn_zero
      map_one_left := fun x => (hg x).symm }
  have hθc : Continuous fun x => θ (c.squeeze he hr x) :=
    hθ.contMDiff.continuous.comp (c.squeeze he hr).continuous
  exact finiteDimensional_absH_of_compression hO.isOpen (isCompact_range hθc)
    (range_subset_iff.2 fun x => hO.apply_mem _) hθc (r := fun v => e (r v))
    (he.continuous.comp_continuousOn hO.contMDiffOn.continuousOn) (g := g)
    (fun x => congrArg e (hO.retr_apply _)) ⟨H⟩ (fun x => mem_range_self x) q

/-- **The cohomology of a compact manifold relative to its boundary** is finite-dimensional. -/
theorem finiteDimensional_pairH_boundary (hi : IsSmoothEmbedding (𝓡 m) (𝓡∂ (m + 1)) ∞ i)
    (hib : range i = (𝓡∂ (m + 1)).boundary W) (q : ℕ) :
    FiniteDimensional k (PairH k W ((𝓡∂ (m + 1)).boundary W) (q + 1)) := by
  have h1 := finiteDimensional_absH_manifold (k := k) hi hib (q + 1)
  have h2 : FiniteDimensional k (AbsH k ((𝓡∂ (m + 1)).boundary W) q) := by
    rw [← hib]
    have h3 := finiteDimensional_absH k M (EuclideanSpace ℝ (Fin m)) q
    exact (LinearEquiv.ofBijective _
      (bijective_absPull_homeomorph hi.isEmbedding.toHomeomorph q)).symm.finiteDimensional
  exact finiteDimensional_pairH _ q

end Boundary

end TopComb.NormalFieldCuts
