module

public import TopComb.TransformationGroups.TopologicalGroup
public import TopComb.TransformationGroups.HaarIntegral
public import TopComb.TransformationGroups.Representation
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Topology.Algebra.Group.Connected

/-!
# Chapter 0: topological groups and the Haar integral

Statements of Sections 1 and 3 of Chapter 0 of G. E. Bredon, *Introduction to Compact
Transformation Groups*. A topological group is Hausdorff (p. 1): every statement assumes
`[IsTopologicalGroup G] [T2Space G]`, and homomorphisms of topological groups are continuous
(p. 3). The integral `∫ f(g) dg` of Section 3 is the Haar integral `I(f)` of Theorem 0.3.1; in
Propositions 0.3.2–0.3.4 it is written as the integral against TauCeti's normalized Haar measure
`TauCeti.haarProb G` (for the Borel structure of `G`), which is `I` by
`TopComb.haarIntegral_eq_integral`.
-/

@[expose] public section

open Set Filter Topology Pointwise MeasureTheory

namespace CompactTransformationGroups

variable {G : Type*} [Group G] [TopologicalSpace G]

/-! ### Section 1: elementary properties of topological groups -/

/-- **Lemma 0.1.1** (p. 2). For `g ∈ G` and a neighbourhood `U` of `g` there is a neighbourhood `V`
of `e` with `V g V ⊆ U`. -/
theorem lemma_0_1_1 [IsTopologicalGroup G] [T2Space G]
    (g : G) (U : Set G) (hU : U ∈ 𝓝 g) :
    ∃ V ∈ 𝓝 (1 : G), ∀ a ∈ V, ∀ b ∈ V, a * g * b ∈ U :=
  TopComb.exists_nhds_one_mul_mul_subset hU

/-- **Lemma 0.1.2** (p. 2). For a neighbourhood `U` of `e` and an integer `n` there is a
neighbourhood `V` of `e` with `Vⁿ ⊆ U`. -/
theorem lemma_0_1_2 [IsTopologicalGroup G] [T2Space G]
    (U : Set G) (hU : U ∈ 𝓝 (1 : G)) (n : ℕ) : ∃ V ∈ 𝓝 (1 : G), V ^ n ⊆ U :=
  TopComb.exists_nhds_one_pow_subset hU n

/-- **Proposition 0.1.3** (p. 2). The closure of a subgroup `H` is a subgroup, normal if `H` is. -/
theorem proposition_0_1_3 [IsTopologicalGroup G] [T2Space G]
    (H : Subgroup G) :
    ∃ K : Subgroup G, (K : Set G) = closure (H : Set G) ∧ (H.Normal → K.Normal) :=
  ⟨H.topologicalClosure, H.topologicalClosure_coe, fun _ => Subgroup.is_normal_topologicalClosure H⟩

/-- **Proposition 0.1.4** (p. 2). For a closed subgroup `H`, the coset space `G ⧸ H` with the
quotient topology is Hausdorff, and the projection `G → G ⧸ H` is continuous and open. -/
theorem proposition_0_1_4 [IsTopologicalGroup G] [T2Space G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    T2Space (G ⧸ H) ∧ Continuous (QuotientGroup.mk : G → G ⧸ H) ∧
      IsOpenMap (QuotientGroup.mk : G → G ⧸ H) := by
  have : IsClosed (H : Set G) := hH
  exact ⟨inferInstance, QuotientGroup.continuous_mk, QuotientGroup.isOpenMap_coe⟩

/-- **Proposition 0.1.5** (p. 2). For a closed normal subgroup `H`, `G ⧸ H` is a (Hausdorff)
topological group. -/
theorem proposition_0_1_5 [IsTopologicalGroup G] [T2Space G]
    (H : Subgroup G) [H.Normal] (hH : IsClosed (H : Set G)) :
    IsTopologicalGroup (G ⧸ H) ∧ T2Space (G ⧸ H) := by
  have : IsClosed (H : Set G) := hH
  exact ⟨inferInstance, inferInstance⟩

/-- **Proposition 0.1.6** (p. 3). The component `G₀` of `G` containing `e` is a closed normal
subgroup. -/
theorem proposition_0_1_6 [IsTopologicalGroup G] [T2Space G] :
    ∃ G₀ : Subgroup G, (G₀ : Set G) = connectedComponent 1 ∧ IsClosed (G₀ : Set G) ∧ G₀.Normal :=
  ⟨Subgroup.connectedComponentOfOne G, rfl, isClosed_connectedComponent, inferInstance⟩

/-- **Proposition 0.1.7** (p. 3). For a surjective homomorphism `φ : G → H` of topological groups,
`K = ker φ` is a closed normal subgroup and the induced map `G ⧸ K → H` is continuous and bijective;
if `G` is compact, it is an isomorphism of topological groups. -/
theorem proposition_0_1_7 [IsTopologicalGroup G] [T2Space G]
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] (φ : G →* H) (hφ : Continuous φ) (hsurj : Function.Surjective φ) :
    IsClosed (φ.ker : Set G) ∧ φ.ker.Normal ∧
      Continuous (QuotientGroup.quotientKerEquivOfSurjective φ hsurj) ∧
      (CompactSpace G → ∃ e : G ⧸ φ.ker ≃ₜ* H,
        ∀ q, e q = QuotientGroup.quotientKerEquivOfSurjective φ hsurj q) :=
  ⟨isClosed_singleton.preimage hφ, inferInstance,
    TopComb.continuous_quotientKerEquivOfSurjective φ hφ hsurj,
    fun _ => ⟨TopComb.quotientKerContinuousMulEquiv φ hφ hsurj, fun _ => rfl⟩⟩

/-- **Proposition 0.1.8** (p. 3). For `g` in a compact group `G`, the closure `Ā` of
`A = {gⁿ | n = 0, 1, 2, …}` is a subgroup. -/
theorem proposition_0_1_8 [IsTopologicalGroup G] [T2Space G]
    [CompactSpace G] (g : G) :
    ∃ K : Subgroup G, (K : Set G) = closure (range fun n : ℕ => g ^ n) :=
  ⟨_, (TopComb.closure_range_pow_eq_topologicalClosure_zpowers g).symm⟩

/-- **Proposition 0.1.9** (p. 4). For a closed subgroup `H` of a compact group, `g H g⁻¹ = H` (that
is, `g ∈ N(H)`) if and only if `g H g⁻¹ ⊆ H`. -/
theorem proposition_0_1_9 [IsTopologicalGroup G] [T2Space G]
    [CompactSpace G] (H : Subgroup G) (hH : IsClosed (H : Set G)) (g : G) :
    g ∈ Subgroup.normalizer (H : Set G) ↔ ∀ h ∈ H, g * h * g⁻¹ ∈ H :=
  TopComb.mem_normalizer_iff_forall_conj_mem hH

/-- **Proposition 0.1.10** (p. 4). In a compact group every neighbourhood `U` of `e` contains a
neighbourhood `V` of `e` invariant under conjugation. -/
theorem proposition_0_1_10 [IsTopologicalGroup G] [T2Space G]
    [CompactSpace G] (U : Set G) (hU : U ∈ 𝓝 (1 : G)) :
    ∃ V ∈ 𝓝 (1 : G), V ⊆ U ∧ ∀ g : G, ∀ v ∈ V, g * v * g⁻¹ ∈ V :=
  TopComb.exists_nhds_one_conj_invariant_subset hU

/-- **Proposition 0.1.11** (p. 4). A totally disconnected normal subgroup `N` of a connected
topological group `G` is central. -/
theorem proposition_0_1_11 [IsTopologicalGroup G] [T2Space G]
    [ConnectedSpace G] (N : Subgroup G) [N.Normal]
    (hN : IsTotallyDisconnected (N : Set G)) : N ≤ Subgroup.center G :=
  TopComb.le_center_of_isTotallyDisconnected N hN

/-- **Proposition 0.1.12** (p. 5). If `H` is a closed subgroup such that `H` and `G ⧸ H` are
connected, then `G` is connected. -/
theorem proposition_0_1_12 [IsTopologicalGroup G] [T2Space G]
    (H : Subgroup G) (_hH : IsClosed (H : Set G)) [ConnectedSpace H]
    [ConnectedSpace (G ⧸ H)] : ConnectedSpace G :=
  Subgroup.connectedSpace_of_quotient H

/-! ### Section 3: integration on compact groups -/

/-- **Theorem 0.3.1** (the Haar integral, p. 11). On a compact group there is a unique real function
`I` on the continuous functions `f : G → ℝ` that is additive and homogeneous (a linear map),
nonnegative on nonnegative functions, takes the value `1` at `1`, and is invariant under
`R_h f = f(· h)` and `L_h f = f(h⁻¹ ·)`. -/
theorem theorem_0_3_1 [IsTopologicalGroup G] [T2Space G]
    [CompactSpace G] :
    ∃! I : C(G, ℝ) →ₗ[ℝ] ℝ, (∀ f : C(G, ℝ), (∀ g, 0 ≤ f g) → 0 ≤ I f) ∧ I 1 = 1 ∧
      ∀ (h : G) (f : C(G, ℝ)), I (f.comp (ContinuousMap.mulRight h)) = I f ∧
        I (f.comp (ContinuousMap.mulLeft h⁻¹)) = I f :=
  TopComb.existsUnique_haarIntegral

/-- **Proposition 0.3.2** (p. 12). For a compact group `G`, any space `A` and continuous
`f : G × A → ℝ`, the function `a ↦ ∫ f(g, a) dg` is continuous. -/
theorem proposition_0_3_2 [IsTopologicalGroup G] [T2Space G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {A : Type*}
    [TopologicalSpace A] (f : G × A → ℝ) (hf : Continuous f) :
    Continuous fun a : A => ∫ g, f (g, a) ∂TauCeti.haarProb G :=
  TopComb.continuous_integral_of_compactSpace f hf

/-- **Theorem 0.3.3** (p. 12). For a compact group `G` and continuous `f : G × ℝ → ℝ` that is
differentiable in `t` with derivative `∂f/∂t` continuous on `G × ℝ`, the function
`F(t) = ∫ f(g, t) dg` is differentiable with `F'(t) = ∫ ∂f/∂t(g, t) dg`. -/
theorem theorem_0_3_3 [IsTopologicalGroup G] [T2Space G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (f f' : G × ℝ → ℝ)
    (hf : Continuous f) (hf' : Continuous f')
    (hderiv : ∀ g t, HasDerivAt (fun s => f (g, s)) (f' (g, t)) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ g, f (g, s) ∂TauCeti.haarProb G)
      (∫ g, f' (g, t) ∂TauCeti.haarProb G) t :=
  TopComb.hasDerivAt_integral_of_compactSpace f f' hf hf' hderiv t

/-- **Proposition 0.3.4** (p. 13). For continuous `f : G × G → ℝ` on a compact group,
`∫∫ f(g, h) dg dh = ∫∫ f(g, h) dh dg`. -/
theorem proposition_0_3_4 [IsTopologicalGroup G] [T2Space G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (f : G × G → ℝ)
    (hf : Continuous f) :
    ∫ h, ∫ g, f (g, h) ∂TauCeti.haarProb G ∂TauCeti.haarProb G =
      ∫ g, ∫ h, f (g, h) ∂TauCeti.haarProb G ∂TauCeti.haarProb G :=
  (integral_integral_swap_of_hasCompactSupport (f := fun h g => f (g, h))
    (hf.comp continuous_swap) (HasCompactSupport.of_compactSpace _))

/-- **Theorem 0.3.5** (p. 14). A (continuous) representation of a compact group on an
`n`-dimensional real vector space `V` is equivalent to an orthogonal representation on `ℝⁿ`: a
linear isomorphism `e : V → ℝⁿ` makes every `e ∘ π(g) ∘ e⁻¹` preserve the euclidean inner
product. -/
theorem theorem_0_3_5 [IsTopologicalGroup G] [T2Space G]
    [CompactSpace G] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (π : ContRepresentation ℝ G V) (hπ : Continuous π) :
    ∃ e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)), ∀ (g : G)
      (v w : EuclideanSpace ℝ (Fin (Module.finrank ℝ V))),
        inner ℝ (e (π g (e.symm v))) (e (π g (e.symm w))) = inner ℝ v w :=
  TopComb.exists_orthogonal_congr_euclideanSpace π hπ

/-- **Proposition 0.3.6** (p. 15). Every finite-dimensional real (continuous) representation of a
compact group is completely reducible: its module over the group algebra `ℝ[G]` is the internal
direct sum (an independent set of submodules with supremum `⊤`) of simple submodules, the
irreducible subrepresentations. -/
theorem proposition_0_3_6 [IsTopologicalGroup G] [T2Space G]
    [CompactSpace G] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (π : ContRepresentation ℝ G V) (hπ : Continuous π) :
    ∃ s : Set (Submodule (MonoidAlgebra ℝ G) π.toRepresentation.asModule),
      sSupIndep s ∧ sSup s = ⊤ ∧ ∀ W ∈ s, IsSimpleModule (MonoidAlgebra ℝ G) W :=
  TopComb.exists_isInternal_isSimpleModule_of_continuous π hπ

end CompactTransformationGroups
