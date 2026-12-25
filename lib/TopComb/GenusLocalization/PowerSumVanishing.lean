module

public import TopComb.GenusLocalization.ComponentSums
public import TopComb.StageTangent.AlmostParallelizable
public import TopComb.StageTangent.TangentTubes

/-!
# The vanishing of the top power sum of an almost parallelizable manifold with a circle action

Let `M` be a closed connected smooth manifold of dimension `4n`, `n ≥ 1`, with a non-trivial smooth
circle action, such that the tangent bundle of the complement of a point is stably trivial. Then the
power sum `s_{2n}(TM ⊗ ℂ) ∈ H^{4n}(M; ℂ)` is zero. No orientation of `M` is needed.

The contributions of the components of the fixed set to the localization formula of the class
`f_1(TM ⊗ ℂ)^{1/2}` are values at `s = 1` of rational functions, whose sum has no poles by the
localization formula for the components of the fixed sets of the elements `z²`, where `z` has finite
order. So the sum of the contributions is zero, and it is a non-zero multiple of the value of
`s_{2n}(TM ⊗ ℂ)`.

* `TopComb.GenusLocalization.sum_localCoeff_fixedPoints_eq_zero`: the coefficients of `u⁻ˡ`,
  `l > 0`, of the contributions of all components add up to zero;
* `TopComb.GenusLocalization.powerSum_tangentModel_eq_zero`: the vanishing of the power sum.
-/

@[expose] public section

noncomputable section

open Set Function Manifold MulAction TauCeti Module Bundle Topology TopologicalSpace

open scoped ContDiff Manifold

namespace TopComb.GenusLocalization

open StageLocalization StageTangent CircleSigns ComplexProjectionBundle

/-- A connected set in the union of finitely many disjoint closed sets lies in one of them. -/
theorem subset_of_isPreconnected {X ι : Type} [TopologicalSpace X] [Finite ι] {A : ι → Set X}
    (hA : ∀ i, IsClosed (A i)) (hd : Pairwise (Function.onFun Disjoint A)) {S : Set X}
    (hS : IsPreconnected S) (h : S ⊆ ⋃ i, A i) {i : ι} {x : X} (hx : x ∈ S) (hxi : x ∈ A i) :
    S ⊆ A i := by
  let C : Set X := ⋃ l : {l // l ≠ i}, A l
  have hC : IsClosed C := isClosed_iUnion_of_finite fun l ↦ hA l
  have hdC : Disjoint (A i) C := disjoint_iUnion_right.2 fun l ↦ hd l.2.symm
  have h₁ : S ⊆ A i ∪ C := fun y hy ↦ by
    obtain ⟨l, hl⟩ := mem_iUnion.1 (h hy)
    by_cases hli : l = i
    · exact .inl (hli ▸ hl)
    · exact .inr (mem_iUnion.2 ⟨⟨l, hli⟩, hl⟩)
  refine ((isPreconnected_iff_subset_of_disjoint_closed.1 hS) _ _ (hA i) hC h₁ ?_).resolve_right
    fun h₂ ↦ disjoint_left.1 hdC hxi (h₂ hx)
  rw [hdC.inter_eq, inter_empty]

/-- The map of stages depends only on the map. -/
theorem stageMap_congr {S X Y : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction Circle S] [MulAction Circle X] [MulAction Circle Y] {f g : C(X, Y)} (h : f = g)
    (hf : ∀ (a : Circle) x, f (a • x) = a • f x) (hg : ∀ (a : Circle) x, g (a • x) = a • g x) :
    stageMap S f hf = stageMap S g hg := by
  subst h
  rfl

/-- A complex number of finite order is an element of the circle of finite order. -/
theorem exists_toUnits_eq {c : ℂˣ} (hc : IsOfFinOrder c) :
    ∃ z : Circle, IsOfFinOrder z ∧ Circle.toUnits z = c := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hc
  have h₁ : (c : ℂ) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  let z : Circle := ⟨c, mem_sphere_zero_iff_norm.2 (Complex.norm_eq_one_of_pow_eq_one h₁ hn.ne')⟩
  refine ⟨z, isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, Circle.coe_injective ?_⟩, Units.ext rfl⟩
  rw [Circle.coe_pow, Circle.coe_one]
  exact h₁

section Components

variable {n : ℕ} {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M]
  [ChartedSpace HM M] [MulAction Circle M] {E : CircleBundle M n}
  [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] [T2Space M] [CompactSpace M]
  [SecondCountableTopology M] [ConnectedSpace M] [ContinuousSMul Circle M]
  [ContMDiffConstSMul IM ∞ Circle M] [ContMDiffSMul (𝓡 1) IM ∞ Circle M] {V V' : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] {y₀ : M} {U : Opens M} (hU : (U : Set M) = {y₀}ᶜ)
  (hfr : HasFraming IM U V V') (hd : 3 ≤ finrank ℝ EM) (T : TangentModel IM E)
  {q m : ℕ} (hq : finrank ℝ EM = 2 * q) (hm : ∀ l, |E.weight l| ≤ m) {J : Type} [Fintype J]
  {B : J → SubMulAction Circle M} [∀ j, PathConnectedSpace (B j)] {τ : ∀ j, EquivariantTube M (B j)}
  (hB : ∀ j (g : Circle) (x : B j), g • x = x)
  (W : ∀ j, WeightModel (τ j) (fun i : Fin m ↦ (i : ℕ) + 1) fun i ↦
    ((E.restrict (B j)).weightPart (hB j) ((i : ℕ) + 1 : ℕ)).bundle) {r : J → Fin m → ℕ}
  (hr : ∀ j (i : Fin m), ((E.restrict (B j)).weightPart (hB j)
    ((i : ℕ) + 1 : ℕ)).bundle.HasRank (r j i))
  (hdis : Pairwise (Function.onFun Disjoint fun j ↦ range (τ j).embed))
  (hfix : fixedPoints Circle M ⊆ ⋃ j, range (τ j).embed) (hcore : ∀ j x, (τ j).core x = x)
  {k : J → ℕ} (hk : ∀ j, 2 * k j + 2 * ∑ i, r j i = finrank ℝ EM)
  (ε : CohomologyGroup ℂ (TopCat.of M) (finrank ℝ EM) →ₗ[ℂ] ℂ)
  (hlow : ∀ j i, k j < i → ∀ a ∈ evenDegree ℂ (TopCat.of (B j)) i, a = 0)
  (hn : ∀ j, ∃ i, r j i ≠ 0) (t : ∀ j, EvenCohomology ℂ (TopCat.of (B j)))
  (ht : ∀ j, gradedHom (evenDegree ℂ (TopCat.of (B j))) (t j) =
    tangentSeries ((E.restrict (B j)).weightPart (hB j) 0).bundle)

include hU hfr hd T hq hm hdis hfix hcore ht in
/-- **The sum of the contributions of all fixed point components.** For an element `z` of finite
order of the circle, the coefficients of `u⁻ˡ`, `l > 0`, of the contributions at `z eᵘ` add up to
zero. -/
theorem sum_localCoeff_fixedPoints_eq_zero {z : Circle} (hz : IsOfFinOrder z) {l : ℕ}
    (hl : l ≠ 0) :
    ∑ j, (fixedComponent (hB j) (E.restrict (B j)) (W j) (hr j) (hk j) ε (hlow j) (hn j)
      (t j)).localCoeff (fun i : Fin m ↦ signOf z ((i : ℕ) + 1)) (rootFactor m (z ^ 2)) l = 0 := by
  classical
  let H := Subgroup.zpowers (z ^ 2)
  have hH : Finite H := finite_zpowers.2 hz.pow
  have hHfix (y : M) : y ∈ fixedPoints H M ↔ z ^ 2 • y = y := by
    refine ⟨fun h ↦ h ⟨_, Subgroup.mem_zpowers _⟩, fun h ↦ ?_⟩
    rintro ⟨_, a, rfl⟩
    exact (stabilizer Circle y).zpow_mem (mem_stabilizer_iff.2 h) a
  obtain ⟨h1, h2, h3⟩ := fixedPoints_finite_subgroup (IM := IM) (M := M) (𝓡 1) H
  obtain ⟨K, _, d, A, _, hman, _, f, hf, hAc, hcon, hAd, hAU⟩ :=
    exists_component_embeddings (𝓡 1) h1 h2 h3
  have hrange (i : K) : range (f i) = A i := by
    rw [show ⇑(f i) = Subtype.val from funext (hf i)]
    exact Subtype.range_coe
  have hcl (i : K) : IsClosed (range (f i)) := by rw [hrange]; exact hAc i
  obtain ⟨ξ, φ, hφ, hφd⟩ := exists_disjoint_isInvariantTube (I := 𝓡 1) f
    (fun i g x ↦ by rw [hf, hf]; rfl) hcl
    (fun i j hij ↦ by simpa [Function.onFun, hrange] using hAd hij)
  have hf' (i : K) : ⇑(f i) = subInclusion (A i) := funext (hf i)
  have hφ' (i : K) : IsInvariantTube Circle (𝓡 (d i)) IM (subInclusion (A i)) (φ i) :=
    hf' i ▸ hφ i
  have hcl' (i : K) : IsClosed (range (subInclusion (A i))) := hf' i ▸ hcl i
  have hrange' (i : K) : range (subInclusion (A i)) = A i := Subtype.range_coe
  have hw (i : K) (x : A i) : z ^ 2 • (x : M) = x :=
    (hHfix _).1 (hAU.le (mem_iUnion.2 ⟨i, x.2⟩))
  have hξ (i : K) (x : A i) (v : (ξ i).Fiber x)
      (hv : z ^ 2 • (⟨x, v⟩ : (ξ i).Total) = ⟨x, v⟩) : v = 0 := by
    have h₁ : φ i ⟨x, v⟩ ∈ ⋃ i, (A i : Set M) := by
      rw [hAU]
      exact (hHfix _).2 (((hφ i).map_smul _ _).symm.trans (congrArg _ hv))
    obtain ⟨i', hi⟩ := mem_iUnion.1 h₁
    obtain ⟨y, h₂⟩ : ∃ y : A i', φ i' ⟨y, 0⟩ = φ i ⟨x, v⟩ :=
      ⟨⟨_, hi⟩, ((hφ i').map_zero _).trans (hf i' _)⟩
    obtain rfl : i' = i := by
      by_contra hij
      exact disjoint_left.1 (hφd hij) ⟨_, h₂⟩ ⟨_, rfl⟩
    have h₃ := (hφ i').injective h₂
    obtain ⟨h₄, h₅⟩ := Bundle.TotalSpace.mk.inj h₃
    subst h₄
    exact (eq_of_heq h₅).symm
  -- the component of a point
  have hBA (j : J) (x : B j) : (x : M) ∈ ⋃ i, (A i : Set M) := by
    rw [hAU]
    exact (hHfix _).2 (congrArg Subtype.val (hB j (z ^ 2) x))
  have hBpre (j : J) : IsPreconnected (B j : Set M) :=
    isPreconnected_iff_preconnectedSpace.2 inferInstance
  have hsub (j : J) (i : K) (x : B j) (hx : (x : M) ∈ A i) : (B j : Set M) ⊆ A i :=
    subset_of_isPreconnected hAc hAd (hBpre j) (fun y hy ↦ hBA j ⟨y, hy⟩) x.2 hx
  choose c hc using fun j ↦ mem_iUnion.1 (hBA j (Classical.arbitrary _))
  have hc' (j : J) (i : K) : (B j : Set M) ⊆ range (subInclusion (A i)) ↔ c j = i := by
    rw [hrange']
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hsub j _ _ (hc j)⟩
    by_contra hij
    exact disjoint_left.1 (hAd hij) (hc j) (h (Classical.arbitrary (B j)).2)
  have key (i : K) := by
    have : LocallyPathConnectedSpace (A i) :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (d i))) (A i)
    have : PathConnectedSpace (A i) := pathConnectedSpace_iff_connectedSpace.2 (hcon i)
    refine sum_localCoeff_eq_zero hU hfr hd (f := subInclusion (A i)) .subtypeVal
      (fun _ _ ↦ rfl) T (hφ' i) (hcl' i) (hw i) (fun x ↦ Subtype.ext (hw i x)) (hξ i) (fun h ↦ ?_)
        hz hq hm hB W hr hdis hfix hcore hk ε hlow hn t ht (fun j ↦ ?_) hl
    · have h₁ : (univ : Set M) ⊆ A i := subset_of_isPreconnected hAc hAd isPreconnected_univ
        (fun y _ ↦ by rw [hAU]; exact (hHfix y).2 (h y)) (mem_univ _)
          (Classical.arbitrary (A i)).2
      exact fun y ↦ ⟨⟨y, h₁ (mem_univ y)⟩, rfl⟩
    · by_cases hj : (B j : Set M) ⊆ range (subInclusion (A i))
      · exact .inl hj
      · refine .inr (disjoint_left.2 fun y hy hy' ↦ hj ?_)
        rw [hrange'] at hy' ⊢
        exact hsub j i ⟨y, hy⟩ hy'
  rw [← Finset.sum_fiberwise Finset.univ c]
  refine Finset.sum_eq_zero fun i _ ↦ Eq.trans ?_ (key i)
  exact (Finset.sum_subtype (Finset.univ.filter fun j ↦ c j = i) (fun j ↦ by
    rw [Finset.mem_filter, hc', and_iff_right (Finset.mem_univ j)]) _)

omit [CompactSpace M] [T2Space M] [SecondCountableTopology M] [ContinuousSMul Circle M] in
/-- If the action is not trivial, then the normal bundle of every component is not zero. -/
theorem exists_rank_ne_zero (hact : ∃ (g : Circle) (y : M), g • y ≠ y) {B : SubMulAction Circle M}
    [Nonempty B] {τ : EquivariantTube M B} (hB : ∀ (g : Circle) (x : B), g • x = x)
    (W : WeightModel τ (fun i : Fin m ↦ (i : ℕ) + 1) fun i ↦
      ((E.restrict B).weightPart hB ((i : ℕ) + 1 : ℕ)).bundle) {r : Fin m → ℕ}
    (hr : ∀ i : Fin m, ((E.restrict B).weightPart hB ((i : ℕ) + 1 : ℕ)).bundle.HasRank (r i))
    (hcore : ∀ x, τ.core x = x) : ∃ i, r i ≠ 0 := by
  by_contra! h
  have h₁ (p : τ.Total) : τ.embed p ∈ range τ.core := (τ.toTube.embed_mem_range_core p).2
    (W.mem_support_of_map_eq_zero fun i ↦ by
      have h₂ := Submodule.finrank_eq_zero.1 ((hr i (τ.proj p)).trans (h i))
      exact (Submodule.mem_bot ℂ).1 (h₂ ▸ W.map_mem i p))
  have h₂ : range τ.embed = range τ.core := subset_antisymm (range_subset_iff.2 h₁)
    (range_subset_iff.2 fun x ↦ ⟨τ.zero x, rfl⟩)
  have h₃ : IsClopen (range τ.core) := ⟨τ.isClosed_range, h₂ ▸ τ.isOpenEmbedding.isOpen_range⟩
  have h₄ := h₃.eq_univ (range_nonempty _)
  obtain ⟨g, y, hy⟩ := hact
  obtain ⟨x, rfl⟩ := h₄.ge (mem_univ y)
  rw [hcore] at hy
  exact hy (congrArg Subtype.val (hB g x))

end Components

section Main

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] [MulAction Circle M]
  [ContMDiffSMul (𝓡 1) IM ∞ Circle M] {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The vanishing of the top power sum.** Let `M` be a closed connected smooth manifold of
dimension `4n`, `n ≥ 1`, with a non-trivial smooth circle action, such that the tangent bundle of
the complement of a point is stably trivial. Then `s_{2n}(TM ⊗ ℂ) = 0` in `H^{4n}(M; ℂ)`. -/
theorem powerSum_tangentModel_eq_zero {n : ℕ} (hn : n ≠ 0) (hd : finrank ℝ EM = 4 * n)
    (hact : ∃ (g : Circle) (y : M), g • y ≠ y) {y₀ : M} {U : Opens M}
    (hU : (U : Set M) = {y₀}ᶜ) (h : HasFraming IM U V W) {m : ℕ} {E : CircleBundle M m}
    (T : TangentModel IM E) {r : ℕ} (hr : E.bundle.HasRank r) :
    hr.powerSum ℂ (2 * n) = 0 := by
  have : ContinuousSMul Circle M := ContMDiffSMul.continuousSMul (I := 𝓡 1) (I' := IM) ∞
  have : ContMDiffConstSMul IM ∞ Circle M :=
    ⟨fun g ↦ ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) (n := ∞) g⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, ∀ i, |E.weight i| ≤ b := by
    refine ⟨∑ i, (E.weight i).natAbs, fun i ↦ ?_⟩
    rw [Int.abs_eq_natAbs]
    exact Int.ofNat_le.2 (Finset.single_le_sum (f := fun i ↦ (E.weight i).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  obtain ⟨J, _, d, B, _, τ, hB, ρ, hman, hW, hρ, hdim, hdis, hfix, hcore, -, htop⟩ :=
    exists_fixedPoint_tangentModels T hb
  have hc (j : J) : ConnectedSpace (B j) := (htop j).1
  have hcp (j : J) : CompactSpace (B j) := (htop j).2.1
  have hp (j : J) : PathConnectedSpace (B j) := by
    have : LocallyPathConnectedSpace (B j) :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (d j))) (B j)
    exact pathConnectedSpace_iff_connectedSpace.2 (hc j)
  let k (j : J) : ℕ := d j / 2
  have hdk (j : J) : d j = 2 * k j := by
    have := hdim j
    simp only [k]
    omega
  have hk (j : J) : 2 * k j + 2 * ∑ i, ρ j i = finrank ℝ EM := by rw [← hdk, hdim]
  have hlow (j : J) (i : ℕ) (hi : k j < i) (a) (ha : a ∈ evenDegree ℂ (TopCat.of (B j)) i) :
      a = 0 := by
    obtain ⟨a, rfl⟩ := ha
    rw [eq_zero_of_finrank_lt (𝓡 (d j)) (by rw [finrank_euclideanSpace_fin, hdk]; omega) a,
      map_zero]
  have hne (j : J) := exists_rank_ne_zero hact (hB j) (hW j).some (hρ j) (hcore j)
  choose t ht using fun j ↦ exists_gradedHom_eq (evenDegree ℂ (TopCat.of (B j))) (M := k j + 1)
    (fun i hi ↦ (Submodule.eq_bot_iff _).2 (hlow j i hi)) (coeff_tangentSeries_mem
      ((E.restrict (B j)).weightPart (hB j) 0).bundle)
  -- the localization formula for `w = 1`
  obtain ⟨N, hN⟩ := exists_sum_integral_eq τ hdis hfix (finrank ℝ EM)
  let z₀ : ScalarSphere N := Classical.arbitrary _
  have h2 : 2 * (2 * n) = finrank ℝ EM := by omega
  have hmem : ∃ α : CohomologyGroup ℂ (TopCat.of (Stage (ScalarSphere N) M)) (2 * (2 * n)),
      ∀ he, evenClass he α = PowerSeries.coeff (2 * n) (E.localClass 1 (fun x ↦ one_smul _ x) N) :=
    let ⟨α, hα⟩ := E.coeff_localClass_mem 1 (fun x ↦ one_smul _ x) N (2 * n)
    ⟨α, fun _ ↦ hα⟩
  rw [h2] at hmem
  obtain ⟨α, hα⟩ := hmem
  have hG (j : J) := hasRank_stageBundle (hB j) (hρ j) (fun i ↦ (i : ℕ) + 1) N
  have he : Even (finrank ℝ EM) := h2 ▸ even_two_mul _
  have h1p (i : Fin b) : (1 : Circle) ^ ((i : ℕ) + 1) = 1 := one_pow _
  have hrk (j : J) : fixedPartRank (ρ j) 1 = ∑ i, ρ j i := by
    rw [fixedPartRank]
    exact Finset.sum_congr rfl fun i _ ↦ ite_eq_left (h1p i)
  have hfd (j : J) : fixedDim (k j) (ρ j) 1 - 0 = 2 * n := by
    have := hk j
    rw [fixedDim, hrk]
    omega
  have hprod (j : J) : fixedStageEuler (hB j) (E.restrict (B j)) (hρ j) N 1 =
      ∏ i, WeightModel.eulerFactor (hB j) (hρ j) N ℂ (fun i ↦ (i : ℕ) + 1) i := by
    rw [fixedStageEuler]
    exact Finset.prod_congr rfl fun i _ ↦ ite_eq_left (h1p i)
  have key (ε : CohomologyGroup ℂ (TopCat.of M) (finrank ℝ EM) →ₗ[ℂ] ℂ) :
      ε (pull (fiberIncl M z₀) (finrank ℝ EM) α) = 0 := by
    let Φ (j : J) := fixedComponent (hB j) (E.restrict (B j)) (hW j).some (hρ j) (hk j) ε
      (hlow j) (hne j) (t j)
    have h₁ := sum_localCoeff_one_eq_zero Φ fun c hc ↦ by
      obtain ⟨z, hz, rfl⟩ := exists_toUnits_eq hc
      exact ⟨fun j ↦ fun i : Fin b ↦ signOf z ((i : ℕ) + 1), fun j ↦ rootFactor b (z ^ 2),
        fun j ↦ isLocalFactor_fixedComponent _ _ _ _ _ _ _ _ _ z, fun l hl ↦
          sum_localCoeff_fixedPoints_eq_zero hU h (by omega) T (q := 2 * n) (by omega) hb hB
            (fun j ↦ (hW j).some) hρ hdis hfix hcore hk ε hlow hne t ht hz hl⟩
    -- the constant coefficients are integrals over the stage
    choose b' hb' hbt using fun j ↦ exists_localCoeff_eq (hB j) (E.restrict (B j)) (hW j).some
      (hρ j) (hk j) ε (hlow j) (hne j) (t j) N 1 (ht j) (hG j) z₀ (Nat.zero_le _)
    have h₂ := hN ℂ (fun _ h a ↦ eq_zero_of_finrank_lt IM h a) N le_rfl ε z₀
      (fun j ↦ (hW j).some.thom (hB j) N (hG j) ℂ) (fun j ↦ hk j) α b' (fun j ↦ ?_)
    · rw [← h₂]
      refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h₁
      have h₃ := hbt j 1
      have h₄ : rootFactor b 1 = 1 := funext fun i ↦ by
        rw [rootFactor, h1p, rootOf_one]
        rfl
      rw [h₄] at h₃
      refine Eq.trans ?_ h₃.symm
      have h₅ : ∏ i : Fin b, (1 : Fin b → ℂ) i ^ ρ j i = 1 :=
        Finset.prod_eq_one fun i _ ↦ one_pow _
      rw [h₅, one_mul]
    · refine evenClass_injective he ?_
      rw [← evenClass_mul (even_two_mul _) (even_two_mul _),
        (hW j).some.evenClass_euler_thom (hB j) (hρ j) N ℂ, ← hprod j, hb' j, pow_zero, mul_one,
        hfd j]
      have h₃ := congrArg (PowerSeries.coeff (2 * n)) (T.toRealStructure.map_localClass
        (fun x ↦ one_smul Circle x) (hB j) (subInclusion (B j)) (fun _ _ ↦ rfl) N hb (hρ j))
      have h₄ : ∑ i : Fin b, (if (((1 : Circle) ^ ((i : ℕ) + 1) : Circle) : ℂ).im < 0 then
          ρ j i else 0) = 0 := Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by
        rw [h1p, Circle.coe_one, Complex.one_im]
        exact lt_irrefl _)
      rw [h₄, pow_zero, one_mul, PowerSeries.coeff_map, PowerSeries.coeff_map, ← hα he] at h₃
      refine h₃.symm.trans ((evenMap_evenClass _ _ _).trans ?_)
      have h₅ : stageMap (ScalarSphere N) (subInclusion (B j)) (fun _ _ ↦ rfl) =
          ((τ j).stage (ScalarSphere N)).core :=
        (stageMap_congr (ContinuousMap.ext fun x ↦ (hcore j x).symm) _ (τ j).core_smul).trans
          (τ j).stage_core.symm
      exact congrArg (fun g ↦ evenClass he (pull g (finrank ℝ EM) α)) h₅
  -- the coefficient of the class of `M`
  have h₁ : pull (fiberIncl M z₀) (finrank ℝ EM) α = 0 :=
    (Module.forall_dual_apply_eq_zero_iff ℂ _).1 key
  have h₂ := congrArg (PowerSeries.coeff (2 * n)) (E.map_fiberIncl_localClass_one (N := N) z₀)
  have h₃ : evenMap (TopCat.ofHom (fiberIncl M z₀)) (evenClass he α) = 0 :=
    (evenMap_evenClass _ _ _).trans ((congrArg _ h₁).trans (map_zero _))
  rw [PowerSeries.coeff_map, ← hα he] at h₂
  have h₄ := (T.coeff_tangentSeries hU h hn hd le_rfl).symm.trans (h₂.symm.trans h₃)
  rw [ite_eq_right (by omega), ite_eq_left rfl, smul_eq_zero_iff_right
    (bernoulli_coefficient_ne_zero hn), polyOf_eq ℂ hr] at h₄
  exact (congrArg (fun a ↦ a.val (2 * (2 * n))) h₄).trans rfl

end Main

end TopComb.GenusLocalization
