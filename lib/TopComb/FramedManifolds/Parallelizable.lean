module

public import TopComb.FramedManifolds.FramedTube
public import TopComb.FramedManifolds.StableStems
public import TopComb.FramedManifolds.TubeIndex

@[expose] public section

/-!
# The index of a stably parallelizable manifold

Let `M` be a closed smooth oriented manifold of dimension `d = 4n`, `n ≥ 1`, with a stably trivial
tangent bundle. The index of `M`, the signature of the form `(a, b) ↦ ⟨a ⌣ b, [M]⟩` on
`H²ⁿ(M; ℝ)`, is `0` (`TopComb.FramedManifolds.cupIndex_eq_zero_of_isStablyTrivial`). This holds for
every linear functional on `H⁴ⁿ(M; ℝ)` in place of the evaluation on `[M]`, and `M` need not be
connected.

For a connected manifold this follows from the existence of a framed tube, the finite order of the
elements of the homotopy groups of odd spheres and the vanishing of the index of a manifold that is
the end of a null-bordism. The index of `M` is the sum of the indices of the components
(`TopComb.FramedManifolds.cupIndex_eq_sum`).
-/

noncomputable section

open Bundle CategoryTheory Limits Function Set Topology TopologicalSpace Module TauCeti
open scoped ContDiff Manifold

namespace TopComb.FramedManifolds

section Sum

variable {k : Type} [CommRing k] {ι : Type} {M : ι → Type} [∀ i, TopologicalSpace (M i)]

/-- The restriction of the classes of a space to the spaces `M i`. -/
def familyPull {X : Type} [TopologicalSpace X] (s : ∀ i, C(M i, X)) (n : ℕ) :
    AbsH k X n →ₗ[k] ∀ i, AbsH k (M i) n :=
  LinearMap.pi fun i => absPull (s i) n

/-- The cohomology of a disjoint union is the product of the cohomology groups. -/
theorem bijective_familyPull_sigma (n : ℕ) :
    Function.Bijective (familyPull (k := k) (ContinuousMap.sigmaMk (X := M)) n) := by
  have h := isLimitFanSingularCohomology (fun i => TopCat.of (M i)) (ModuleCat.{0} k)
    (ModuleCat.of k k) k (ModuleCat.of k k) n
  let e := h.conePointUniqueUpToIso
    (ModuleCat.productConeIsLimit fun i => ModuleCat.of k (AbsH k (M i) n))
  have he (x : AbsH k (Σ i, M i) n) :
      e.hom x = familyPull (ContinuousMap.sigmaMk (X := M)) n x :=
    funext fun j => ConcreteCategory.congr_hom (h.conePointUniqueUpToIso_hom_comp
      (ModuleCat.productConeIsLimit fun i => ModuleCat.of k (AbsH k (M i) n)) ⟨j⟩) x
  have hb := (ConcreteCategory.isIso_iff_bijective e.hom).1 inferInstance
  exact (show ⇑(e.hom) = _ from funext he) ▸ hb

/-- A space with a partition into the images of open embeddings is a disjoint union. -/
theorem bijective_familyPull {X : Type} [TopologicalSpace X] (s : ∀ i, C(M i, X))
    (hs : ∀ i, IsOpenEmbedding (s i)) (hb : Function.Bijective fun z : Σ i, M i => s z.1 z.2)
    (n : ℕ) : Function.Bijective (familyPull (k := k) s n) := by
  have hc : Continuous fun z : Σ i, M i => s z.1 z.2 := continuous_sigma fun i => (s i).continuous
  let e : (Σ i, M i) ≃ₜ X := (Equiv.ofBijective _ hb).toHomeomorphOfContinuousOpen hc
    (isOpenMap_sigma.2 fun i => (hs i).isOpenMap)
  let S : C(Σ i, M i, X) := (e : C(Σ i, M i, X))
  have hS : Function.Bijective (absPull (k := k) S n) := bijective_absPull_homeomorph e n
  have h (i) : S.comp (ContinuousMap.sigmaMk (X := M) i) = s i := rfl
  have key : ⇑(familyPull (k := k) s n) =
      familyPull (ContinuousMap.sigmaMk (X := M)) n ∘ absPull S n := by
    refine funext fun x => funext fun i => ?_
    exact (congrArg (fun f => absPull (k := k) f n x) (h i)).symm.trans
      (absPull_absPull (ContinuousMap.sigmaMk (X := M) i) S n x).symm
  rw [key]
  exact (bijective_familyPull_sigma (k := k) (M := M) n).comp hS

/-- **The index of a disjoint union** is the sum of the indices of the parts. -/
theorem cupIndex_eq_sum [Fintype ι] {X : Type} [TopologicalSpace X] (s : ∀ i, C(M i, X))
    (hs : ∀ i, IsOpenEmbedding (s i)) (hb : Function.Bijective fun z : Σ i, M i => s z.1 z.2)
    {m d : ℕ} (h : m + m = d) [∀ i, FiniteDimensional ℝ (AbsH ℝ (M i) m)]
    (μ : AbsH ℝ X d →ₗ[ℝ] ℝ) : ∃ ν : ∀ i, AbsH ℝ (M i) d →ₗ[ℝ] ℝ,
      (∀ a, μ a = ∑ i, ν i (absPull (s i) d a)) ∧ cupIndex h μ = ∑ i, cupIndex h (ν i) := by
  classical
  let e := LinearEquiv.ofBijective _ (bijective_familyPull (k := ℝ) s hs hb d)
  let ν (i : ι) : AbsH ℝ (M i) d →ₗ[ℝ] ℝ :=
    μ ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.single ℝ (fun i => AbsH ℝ (M i) d) i
  have hν (a) : μ a = ∑ i, ν i (absPull (s i) d a) := by
    have h₁ : e a = ∑ i, Pi.single i (absPull (s i) d a) :=
      (Finset.univ_sum_single (e a)).symm
    conv_lhs => rw [← e.symm_apply_apply a, h₁, map_sum, map_sum]
    rfl
  refine ⟨ν, hν, ?_⟩
  refine Eq.trans ?_ (quadIndex_pi fun i => cupForm h (ν i))
  refine quadIndex_eq_of_linearEquiv
    (LinearEquiv.ofBijective _ (bijective_familyPull (k := ℝ) s hs hb m)) fun a => ?_
  refine (QuadraticMap.pi_apply _ _).trans (Eq.trans ?_ (hν (cohomologyCup h a a)).symm)
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (ν i) (cohomologyMap_cup (TopCat.ofHom (s i)) h a a).symm

end Sum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {m d : ℕ}

/-- **Connected framed manifolds** have index `0`. -/
theorem cupIndex_eq_zero_of_hasFraming_of_connected [ConnectedSpace M]
    (o : HomologicalOrientation M E d) (hE : finrank ℝ E = d) (hm : Even m) (hm₀ : 0 < m)
    (h : m + m = d) (hM : HasFraming 𝓘(ℝ, E) M V W) (μ : AbsH ℝ M d →ₗ[ℝ] ℝ) :
    cupIndex h μ = 0 := by
  obtain ⟨r₀, hr₀⟩ := exists_framedTube hM
  let r := 2 * r₀ + 3
  have : Nonempty (Fin (d + r)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨e, he, hs⟩ := hr₀ r (by omega) (d + r) (by rw [hE])
  exact cupIndex_eq_zero_of_tube o hE hm h (by omega) rfl
    (fun a => exists_pow_eq_one_homotopyGroup_onePoint ⟨r₀ + 1, by omega⟩ (by omega) (by omega) a)
    e he hs μ

/-- The component of a manifold with the index `c`, as an open subset. -/
def componentOpens [LocallyConnectedSpace M] (c : ConnectedComponents M) : Opens M :=
  ⟨ConnectedComponents.mk ⁻¹' {c}, (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩

/-- **Framed manifolds have index `0`.** Let `M` be a closed smooth oriented manifold of dimension
`2m`, `m > 0` even, with a framing `T_x M ⊕ V ≅ W`. The index of `M` with respect to each linear
functional on `H²ᵐ(M; ℝ)` is `0`. -/
theorem cupIndex_eq_zero_of_hasFraming (o : HomologicalOrientation M E d) (hE : finrank ℝ E = d)
    (hm : Even m) (hm₀ : 0 < m) (h : m + m = d) (hM : HasFraming 𝓘(ℝ, E) M V W)
    (μ : AbsH ℝ M d →ₗ[ℝ] ℝ) : cupIndex h μ = 0 := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  have : Finite (ConnectedComponents M) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents M)
  let U : ConnectedComponents M → Opens M := componentOpens
  have hc (c) : IsCompact (U c : Set M) :=
    ((isClosed_discrete _).preimage ConnectedComponents.continuous_coe).isCompact
  have h₁ (c) : CompactSpace (U c) := isCompact_iff_compactSpace.1 (hc c)
  have h₂ (c) : ConnectedSpace (U c) := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    refine isConnected_iff_connectedSpace.1 ?_
    change IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
    rw [connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent
  have h₃ (c) : FiniteDimensional ℝ (AbsH ℝ (U c) m) := finiteDimensional_absH ℝ (U c) E m
  let s (c) : C(U c, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hs : Function.Bijective fun z : Σ c, U c => s z.1 z.2 := by
    refine ⟨?_, fun x => ⟨⟨ConnectedComponents.mk x, x, rfl⟩, rfl⟩⟩
    rintro ⟨c, x, hx⟩ ⟨c', x', hx'⟩ hzw
    obtain rfl : x = x' := hzw
    obtain rfl : c = c' := hx.symm.trans hx'
    rfl
  obtain ⟨ν, -, hν⟩ := cupIndex_eq_sum s (fun c => (U c).isOpenEmbedding') hs h μ
  rw [hν]
  exact Finset.sum_eq_zero fun c _ => cupIndex_eq_zero_of_hasFraming_of_connected
    (o.comap (U c).isOpenEmbedding') hE hm hm₀ h
    (hM.of_isLocalDiffeomorph isLocalDiffeomorph_subtype_val) (ν c)

/-- **Stably parallelizable manifolds have index `0`.** Let `M` be a closed smooth oriented
manifold of dimension `4n`, `n ≥ 1`, with a stably trivial tangent bundle. The index of `M` with
respect to each linear functional on `H⁴ⁿ(M; ℝ)` is `0`. -/
theorem cupIndex_eq_zero_of_isStablyTrivial {n : ℕ} (hn : 0 < n)
    (o : HomologicalOrientation M E (4 * n)) (hE : finrank ℝ E = 4 * n)
    (hM : (tangentBundleOf 𝓘(ℝ, E) M).IsStablyTrivial) (h : 2 * n + 2 * n = 4 * n)
    (μ : AbsH ℝ M (4 * n) →ₗ[ℝ] ℝ) : cupIndex h μ = 0 := by
  obtain ⟨a, b, hM⟩ := exists_hasFraming hM
  exact cupIndex_eq_zero_of_hasFraming o hE (even_two_mul n) (by omega) h hM μ

/-- **The index of a closed stably parallelizable manifold is `0`**: the form
`(a, b) ↦ ⟨a ⌣ b, [M]⟩` on `H²ⁿ(M; ℝ)` has signature `0`. -/
theorem cupIndex_topEval_eq_zero {n : ℕ} (hn : 0 < n) (o : HomologicalOrientation M E (4 * n))
    (hE : finrank ℝ E = 4 * n) (hM : (tangentBundleOf 𝓘(ℝ, E) M).IsStablyTrivial)
    (h : 2 * n + 2 * n = 4 * n) : cupIndex h (topEval o hE) = 0 :=
  cupIndex_eq_zero_of_isStablyTrivial hn o hE hM h _

end TopComb.FramedManifolds
