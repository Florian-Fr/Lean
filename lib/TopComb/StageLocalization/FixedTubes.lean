module

public import TauCeti.Geometry.Manifold.LocallyContractible
public import TauCeti.Topology.Algebra.Module.LocallyContractible
public import TopComb.StageLocalization.FixedSets
public import TopComb.StageLocalization.SmoothTubes
public import TopComb.StageLocalization.StageBundles
public import TopComb.StageLocalization.WeightSplitting

/-!
# Tubes of the fixed point components of a smooth circle action

The fixed set of a smooth circle action on a closed manifold has finitely many components, and they
have equivariant tubes with disjoint images. The normal bundle of each component is a finite sum of
complex vector bundles `ν_m`, `m ≥ 1`, such that `g` acts on `ν_m` as the multiplication by `gᵐ`.

These tubes satisfy the hypotheses of the localization formula
`TopComb.StageLocalization.exists_sum_integral_eq`, and the components satisfy the hypotheses of
`TopComb.StageLocalization.exists_existsUnique_cup_chernClass`.

* `TopComb.StageLocalization.exists_weightModel`: the splitting of the tube of a submanifold with
  trivial action;
* `TopComb.StageLocalization.exists_fixedPoint_weightModels`: the tubes of the fixed point
  components with the splittings of their normal bundles;
* `TopComb.StageLocalization.exists_fixedPoint_tubes`: the tubes alone.
-/

@[expose] public section

noncomputable section

open Set Function Manifold MulAction TauCeti Module

open scoped Topology ContDiff Manifold

namespace TopComb.StageLocalization

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [MulAction Circle M]

section Model

variable {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  {I : ModelWithCorners ℝ EC HC} [ChartedSpace HC Circle]
  {EA : Type} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type} [TopologicalSpace HA]
  {IA : ModelWithCorners ℝ EA HA} {A : Type} [TopologicalSpace A] [ChartedSpace HA A]
  [MulAction Circle A]

/-- **The splitting of the normal bundle by weights.** Let `A` be a compact invariant submanifold of
`M` with trivial circle action and with the normal bundle `ξ`, such that the vectors `v ≠ 0` of `ξ`
are not fixed by the circle. Then `ξ` is the sum of finitely many complex vector bundles `ν_j` of
the weights `j + 1`. If the ranks of the `ν_j` are `r_j`, then the real rank of `ξ` is
`2 ∑_j r_j`. -/
theorem exists_weightModel [CompactSpace A] [T2Space A]
    (ξ : SmoothGVectorBundle.{0, 0, 0} I IA Circle A) {f : A → M} {φ : ξ.Total → M}
    (hφ : IsInvariantTube Circle IA IM f φ) (hf : IsClosed (range f))
    (hA : ∀ (g : Circle) (x : A), g • x = x)
    (hξ : ∀ x (v : ξ.Fiber x), (∀ g : Circle, g • (⟨x, v⟩ : ξ.Total) = ⟨x, v⟩) → v = 0) :
    ∃ (n m : ℕ) (ν : Fin m → ComplexProjectionBundle A (EuclideanSpace ℂ (Fin n))),
      Nonempty (WeightModel (smoothTube ξ hφ hf) (fun j : Fin m ↦ (j : ℕ) + 1) ν) ∧
        ∀ r : Fin m → ℕ, (∀ j, (ν j).HasRank (r j)) →
          ∀ x, finrank ℝ (ξ.Fiber x) = 2 * ∑ j, r j := by
  obtain ⟨n, m, ν, T, hT, hTν, hTg, hTu⟩ := exists_weight_splitting ξ hA hξ
  refine ⟨n, m, ν, ⟨⟨T, hTν, hTg, fun j x ↦ (hT j x).map_zero, fun x w hw ↦ ?_⟩⟩, fun r hr x ↦ ?_⟩
  · obtain ⟨v, hv, hu⟩ := hTu x w hw
    refine ⟨⟨x, v⟩, ⟨rfl, hv⟩, ?_⟩
    rintro ⟨y, v'⟩ ⟨hy, hv'⟩
    obtain rfl : y = x := hy
    exact congrArg _ (hu v' hv')
  · let e : ξ.Fiber x →ₗ[ℝ] ∀ j, (ν j).fiber x := LinearMap.pi fun j ↦
      ((hT j x).mk' _).codRestrict (((ν j).fiber x).restrictScalars ℝ) fun v ↦ hTν j ⟨x, v⟩
    have he : Bijective e := by
      refine ⟨fun v v' h ↦ (hTu x _ fun j ↦ hTν j ⟨x, v⟩).unique (fun _ ↦ rfl) fun j ↦ ?_,
        fun w ↦ ?_⟩
      · exact (congrArg Subtype.val (congrFun h j)).symm
      · obtain ⟨v, hv, -⟩ := hTu x (fun j ↦ w j) fun j ↦ (w j).2
        exact ⟨v, funext fun j ↦ Subtype.ext (hv j)⟩
    rw [(LinearEquiv.ofBijective e he).finrank_eq, finrank_pi_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [finrank_real_of_complex, hr j x]

/-- The dimension of a submanifold and the rank of its normal bundle have the sum `dim M`. -/
theorem finrank_add_finrank_fiber [FiniteDimensional ℝ EA]
    (ξ : SmoothGVectorBundle.{0, 0, 0} I IA Circle A) {f : A → M} {φ : ξ.Total → M}
    (hφ : IsInvariantTube Circle IA IM f φ) (x : A) :
    finrank ℝ EA + finrank ℝ (ξ.Fiber x) = finrank ℝ EM := by
  have h := ((hφ.isLocalDiffeomorph ⟨x, 0⟩).mfderivToContinuousLinearEquiv
    (by simp)).toLinearEquiv.finrank_eq
  change finrank ℝ (EA × ξ.Model) = finrank ℝ EM at h
  rw [← h, finrank_prod,
    (VectorBundle.continuousLinearEquivAt ℝ ξ.Model ξ.Fiber x).toLinearEquiv.finrank_eq]

end Model

/-- **The fixed point components and their normal bundles.** Let the circle act smoothly on the
closed manifold `M`. There are finitely many disjoint, connected and compact submanifolds `B_j` of
`M`, whose union is the fixed set, and equivariant tubes of the `B_j` in `M` with disjoint images.
The normal bundle of `B_j` in `M` is the sum of finitely many complex vector bundles `ν_{j,i}` of
the weights `i + 1`, and `dim B_j + 2 ∑_i rank ν_{j,i} = dim M`. The `B_j` are locally contractible,
and the circle acts trivially on them. -/
theorem exists_fixedPoint_weightModels [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [IsManifold IM ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [ContMDiffSMul (𝓡 1) IM ∞ Circle M] :
    ∃ (J : Type) (_ : Fintype J) (d : J → ℕ) (B : J → SubMulAction Circle M)
      (_ : ∀ j, ChartedSpace (EuclideanSpace ℝ (Fin (d j))) (B j))
      (τ : ∀ j, EquivariantTube M (B j)) (n m : J → ℕ)
      (ν : ∀ j, Fin (m j) → ComplexProjectionBundle (B j) (EuclideanSpace ℂ (Fin (n j))))
      (r : ∀ j, Fin (m j) → ℕ),
      (∀ j, IsManifold (𝓡 (d j)) ∞ (B j)) ∧
      (∀ j, Nonempty (WeightModel (τ j) (fun i : Fin (m j) ↦ (i : ℕ) + 1) (ν j))) ∧
      (∀ j i, (ν j i).HasRank (r j i)) ∧ (∀ j, d j + 2 * ∑ i, r j i = finrank ℝ EM) ∧
      Pairwise (Function.onFun Disjoint fun j ↦ range (τ j).embed) ∧
        fixedPoints Circle M ⊆ ⋃ j, range (τ j).embed ∧ (∀ j x, (τ j).core x = x) ∧
        ⋃ j, (B j : Set M) = fixedPoints Circle M ∧ (∀ j (g : Circle) (x : B j), g • x = x) ∧
        ∀ j, ConnectedSpace (B j) ∧ CompactSpace (B j) ∧
          StronglyLocallyContractibleSpace (B j) := by
  obtain ⟨h1, h2, h3⟩ := fixedPoints_circle (IM := IM) (M := M) (𝓡 1)
  obtain ⟨J, _, d, B, _, hman, _, f, hf, hBc, hcon, hd, hU⟩ :=
    exists_component_embeddings (𝓡 1) h1 h2 h3
  have hr (j : J) : range (f j) = B j := by
    rw [show ⇑(f j) = Subtype.val from funext (hf j)]
    exact Subtype.range_coe
  have hcl (j : J) : IsClosed (range (f j)) := by rw [hr]; exact hBc j
  obtain ⟨ξ, φ, hφ, hdis⟩ := exists_disjoint_isInvariantTube (I := 𝓡 1) f
    (fun j g x ↦ by rw [hf, hf]; rfl) hcl
    (fun i j hij ↦ by simpa [Function.onFun, hr] using hd hij)
  have hc (j : J) (x) : (smoothTube (ξ j) (hφ j) (hcl j)).core x = x :=
    (smoothTube_core _ _ _ x).trans (hf j x)
  have hA (j) (g : Circle) (x : B j) : g • x = x :=
    Subtype.ext (hU.le (mem_iUnion.2 ⟨j, x.2⟩) g)
  have hcpt (j) : CompactSpace (B j) := isCompact_iff_compactSpace.1 (hBc j).isCompact
  have hξ (j) (x : B j) (v : (ξ j).Fiber x)
      (hv : ∀ g : Circle, g • (⟨x, v⟩ : (ξ j).Total) = ⟨x, v⟩) : v = 0 := by
    have h₁ : φ j ⟨x, v⟩ ∈ ⋃ i, (B i : Set M) := by
      rw [hU]
      exact fun g ↦ ((hφ j).map_smul g _).symm.trans (congrArg _ (hv g))
    obtain ⟨i, hi⟩ := mem_iUnion.1 h₁
    obtain ⟨y, h₂⟩ : ∃ y : B i, φ i ⟨y, 0⟩ = φ j ⟨x, v⟩ :=
      ⟨⟨_, hi⟩, ((hφ i).map_zero _).trans (hf i _)⟩
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hdis hij) ⟨_, h₂⟩ ⟨_, rfl⟩
    have h₃ := (hφ i).injective h₂
    obtain ⟨h₄, h₅⟩ := Bundle.TotalSpace.mk.inj h₃
    subst h₄
    exact (eq_of_heq h₅).symm
  choose n m ν hν hrk using fun j ↦ exists_weightModel (ξ j) (hφ j) (hcl j) (hA j) (hξ j)
  choose r hr' using fun j i ↦ (ν j i).exists_hasRank
  have hloc (n : ℕ) : StronglyLocallyContractibleSpace (EuclideanSpace ℝ (Fin n)) :=
    inferInstance
  refine ⟨J, inferInstance, d, B, inferInstance, fun j ↦ smoothTube (ξ j) (hφ j) (hcl j), n, m, ν,
    r, hman, hν, hr', fun j ↦ ?_, hdis, ?_, hc, hU, hA, fun j ↦ ⟨hcon j, hcpt j,
      ChartedSpace.stronglyLocallyContractibleSpace (EuclideanSpace ℝ (Fin (d j))) _⟩⟩
  · obtain ⟨x⟩ := (hcon j).toNonempty
    rw [← hrk j _ (hr' j) x, ← finrank_add_finrank_fiber (ξ j) (hφ j) x, finrank_euclideanSpace_fin]
  · rw [← hU]
    exact iUnion_mono fun j x hx ↦ ⟨(smoothTube (ξ j) (hφ j) (hcl j)).zero ⟨x, hx⟩, hc j ⟨x, hx⟩⟩

/-- **Tubes of the fixed point components.** Let the circle act smoothly on the closed manifold `M`.
There are finitely many disjoint, connected and compact subsets `B_j` of `M`, whose union is the
fixed set, and equivariant tubes of the `B_j` in `M` with disjoint images. The `B_j` are locally
contractible, and the circle acts trivially on them. -/
theorem exists_fixedPoint_tubes [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [IsManifold IM ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [ContMDiffSMul (𝓡 1) IM ∞ Circle M] :
    ∃ (J : Type) (_ : Fintype J) (B : J → SubMulAction Circle M)
      (τ : ∀ j, EquivariantTube M (B j)),
      Pairwise (Function.onFun Disjoint fun j ↦ range (τ j).embed) ∧
        fixedPoints Circle M ⊆ ⋃ j, range (τ j).embed ∧ (∀ j x, (τ j).core x = x) ∧
        ⋃ j, (B j : Set M) = fixedPoints Circle M ∧ (∀ j (g : Circle) (x : B j), g • x = x) ∧
        ∀ j, ConnectedSpace (B j) ∧ CompactSpace (B j) ∧
          StronglyLocallyContractibleSpace (B j) := by
  obtain ⟨J, hJ, _, B, _, τ, _, _, _, _, -, -, -, -, h⟩ :=
    exists_fixedPoint_weightModels (IM := IM) (M := M)
  exact ⟨J, hJ, B, τ, h⟩

end TopComb.StageLocalization
