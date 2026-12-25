module

public import TopComb.TransformationGroups.BrieskornManifolds.AdaptedCharts
public import TopComb.TransformationGroups.HomotopySphereInvolutions.FixedSets
public import TopComb.TransformationGroups.InvolutionOrder.SumsTheorem

@[expose] public section

/-!
# Page data of sums of involutions of homotopy spheres

The theorem on page data of connected sums, `TopComb.IsSumGluing.hasPageData`, for the connected
sums of smooth involutions with oriented fixed sets.

* `TopComb.SmoothInvolution.IsSumAlong.hasPageData`: the statement for sums along invariant charts;
* `TopComb.HomotopySphereInvolution.exists_isConnectedSum_hasPageData`: the step of an induction,
  a sum `A # B` with page data and an invariant chart for the next sum;
* `TopComb.HomotopySphereInvolution.exists_iterated_hasPageData`: `r`-fold sums of `B` have page
  data with `r` copies of the index set of `B`;
* `TopComb.lastPlaneMap`: the linear map `ℝᵏ⁺² → ℂ` of the charts, the pair of the last two
  coordinates or its complex conjugate, with the properties that are used for the sums.
-/

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

open SphereInvolution (inversion)

/-! ### The pair of the last two coordinates -/

section LastPlane

variable {k : ℕ}

/-- The pair of the last two coordinates of `ℝᵏ⁺²`, followed by a linear isometry of `ℂ`. -/
def lastPlaneMap (k : ℕ) (s : ℂ ≃ₗᵢ[ℝ] ℂ) : Euc (k + 2) →L[ℝ] ℂ :=
  (s.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ).comp (lastPlane k)

theorem surjective_lastPlaneMap (s : ℂ ≃ₗᵢ[ℝ] ℂ) : Function.Surjective (lastPlaneMap k s) :=
  s.surjective.comp fun z => ⟨_, lastPlane_replacePlane (0, z)⟩

theorem lastPlaneMap_reflectFirst (hk : k ≠ 0) (s : ℂ ≃ₗᵢ[ℝ] ℂ) (v : Euc (k + 2)) :
    lastPlaneMap k s (reflectFirst (k + 2) v) = lastPlaneMap k s v := by
  refine congrArg s (Complex.ext ?_ ?_)
  · change -(linInvolution (k + 2) 1 v (Fin.natAdd k 0)) = v (Fin.natAdd k 0)
    rw [linInvolution_apply, ite_eq_right (by simp; omega), neg_neg]
  · change -(linInvolution (k + 2) 1 v (Fin.natAdd k 1)) = v (Fin.natAdd k 1)
    rw [linInvolution_apply, ite_eq_right (by simp), neg_neg]

/-- There is a unit vector that is fixed by the linear involution. -/
theorem exists_norm_eq_one_lastPlaneMap (hk : k ≠ 0) (s : ℂ ≃ₗᵢ[ℝ] ℂ) :
    ∃ c : Euc (k + 2), ‖c‖ = 1 ∧ linInvolution (k + 2) k c = c ∧ lastPlaneMap k s c = 0 := by
  obtain ⟨c, hc, hc1⟩ := SphereInvolution.exists_norm_eq_linInvolution hk
    (show k ≤ k + 2 by omega) (R := 1) zero_le_one
  exact ⟨c, hc1, hc, (congrArg s ((linInvolution_eq_iff_lastPlane c).1 hc)).trans (map_zero s)⟩

end LastPlane

/-! ### Sums of involutions -/

namespace SmoothInvolution

variable {n k : ℕ} {M N P : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
  [TopologicalSpace P] [ChartedSpace (Euc n) P] [IsManifold (𝓡 n) ∞ P] {A : SmoothInvolution n k M}
  {B : SmoothInvolution n k N} {C : SmoothInvolution n k P} {φ₁ : Euc n → M} {φ₂ χ : Euc n → N}
  {j₁ : M → P} {j₂ : N → P}

/-- The gluing data of a connected sum of involutions. -/
theorem IsSumAlong.isSumGluing (h : A.IsSumAlong B C φ₁ φ₂ j₁ j₂) : IsSumGluing φ₁ φ₂ j₁ j₂ where
  isLocalDiffeomorph₁ := h.chart₁.isLocalDiffeomorph
  isLocalDiffeomorph₂ := h.chart₂.isLocalDiffeomorph
  injective₁ := h.chart₁.injective
  injective₂ := h.chart₂.injective
  isLocalDiffeomorphAt₁ := h.emb₁.isLocalDiffeomorphAt
  isLocalDiffeomorphAt₂ := h.emb₂.isLocalDiffeomorphAt
  injOn₁ := h.emb₁.injOn
  injOn₂ := h.emb₂.injOn
  glue := h.glue
  exists_of_eq := h.eq_imp
  union_eq_univ := h.cover

/-- An equivariant orientation-preserving embedding maps invariant charts to invariant charts. -/
theorem IsPositiveChart.comp_embedding (hχ : B.IsPositiveChart χ) {U : Set N} {j : N → P}
    (hj : B.IsEmbeddingOn C U j) (hU : ∀ v, χ v ∈ U) : C.IsPositiveChart (j ∘ χ) := by
  have hd : ∀ v w, mfderiv (𝓡 n) (𝓡 n) (j ∘ χ) v w =
      mfderiv (𝓡 n) (𝓡 n) j (χ v) (mfderiv (𝓡 n) (𝓡 n) χ v w) := fun v w =>
    mfderiv_comp_apply v ((hj.isLocalDiffeomorphAt _ (hU v)).mdifferentiableAt (by simp))
      ((hχ.isLocalDiffeomorph v).mdifferentiableAt (by simp)) w
  refine ⟨fun v => (hχ.isLocalDiffeomorph v).comp _ _ (hj.isLocalDiffeomorphAt _ (hU v)),
    fun v w hvw => hχ.injective (hj.injOn (hU v) (hU w) hvw), fun v => ?_, fun v => ?_,
    fun v hv => ?_⟩
  · exact (congrArg j (hχ.apply_eq v)).trans (hj.apply_eq _ (hU v))
  · exact (hj.positive _ (hU v) _ (hχ.positive v)).congr_point rfl fun i => hd v _
  · exact (hj.fixedPositive _ (hU v) _ (hχ.fixedPositive v hv)).congr_point rfl fun i => hd v _

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [T2Space P] [CompactSpace P]
  {ℓ : Euc n →L[ℝ] ℂ} {m : ℕ} {a : ℝ} {V : Type*} [AddCommGroup V] [Module ℚ V]
  {θ : V →ₗ[ℚ] V} {β : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- **Page data of connected sums of involutions of homotopy spheres.** Let `C` be the connected sum
of `A` and `B` along the invariant charts `φ₁` and `φ₂`, for homotopy spheres of dimension
`n = 2m + 1`, `m ≥ 2`. Page data of `A` with the chart `φ₁` and index set `ι₁` and page data of `B`
with the charts `φ₂` and `χ` and index set `ι₂` give page data of `C` with the chart `j₂ ∘ χ` and
index set `ι₁ ⊕ ι₂`, if the images of `φ₂` and `χ` are disjoint. -/
theorem IsSumAlong.hasPageData (hm : 2 ≤ m) (hn : n = 2 * m + 1) (hk0 : k ≠ 0) (hk : k < n)
    (hM : Nonempty (ContinuousMap.HomotopyEquiv M (USph n)))
    (hN : Nonempty (ContinuousMap.HomotopyEquiv N (USph n)))
    (h : A.IsSumAlong B C φ₁ φ₂ j₁ j₂) (hℓ : Function.Surjective ℓ)
    (hℓ' : ∀ v, ℓ (reflectFirst n v) = ℓ v)
    {ν : FieldCohomology ℚ (m + m + 1) (USph n) →ₗ[ℚ] ℚ}
    (H₁ : HasPageData A ℓ m a θ β ν ι₁ {φ₁}) (H₂ : HasPageData B ℓ m a θ β ν ι₂ {φ₂, χ})
    (hd : Disjoint (range χ) (range φ₂)) :
    HasPageData C ℓ m a θ β ν (ι₁ ⊕ ι₂) {j₂ ∘ χ} := by
  have hP := h.nonempty_homotopyEquiv (by omega) hM hN
  have hP' := isModCohomologySphere_of_homotopySphere hP
  have hn0 : n ≠ 0 := by omega
  have := (isModCohomologySphere_of_homotopySphere hM).preconnectedSpace hn0
  have := (isModCohomologySphere_of_homotopySphere hN).preconnectedSpace hn0
  have := hP'.preconnectedSpace hn0
  refine h.isSumGluing.hasPageData hm hn hP (fun x hx => ⟨fun h0 => hx ?_, h.emb₁.apply_eq x hx⟩)
    (fun y hy => ⟨fun h0 => hy ?_, h.emb₂.apply_eq y hy⟩)
    ⟨C.exists_apply_eq, C.isPreconnected_fixed hP' hk0 hk⟩ hℓ hℓ' H₁ H₂ hd
  · rw [← A.involutive x]
    exact (congrArg A h0).trans h.chart₁.apply_zero
  · rw [← B.involutive y]
    exact (congrArg B h0).trans h.chart₂.apply_zero

end SmoothInvolution

namespace HomotopySphereInvolution

variable {n k : ℕ} {ℓ : Euc n →L[ℝ] ℂ} {m : ℕ} {a : ℝ} {V : Type*} [AddCommGroup V] [Module ℚ V]
  {θ : V →ₗ[ℚ] V} {β : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {ν : FieldCohomology ℚ (m + m + 1) (USph n) →ₗ[ℚ] ℚ}

/-- **Page data of a sum with one more copy.** Let `A` have page data with an invariant chart `φ₁`,
and `B` page data with invariant charts `φ₂` and `χ` with disjoint images. There is a connected sum
of `A` and `B` that has page data with an invariant chart and the sum of the two index sets. -/
theorem exists_isConnectedSum_hasPageData (hm : 2 ≤ m) (hn : n = 2 * m + 1) (hk0 : k ≠ 0)
    (hk : k < n) (hℓ : Function.Surjective ℓ) (hℓ' : ∀ v, ℓ (reflectFirst n v) = ℓ v)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (A B : HomotopySphereInvolution n k)
    {φ₁ : Euc n → A.Carrier} {φ₂ χ : Euc n → B.Carrier} (h₁ : A.involution.IsPositiveChart φ₁)
    (h₂ : B.involution.IsPositiveChart φ₂) (hχ : B.involution.IsPositiveChart χ)
    (hd : Disjoint (range χ) (range φ₂)) (H₁ : HasPageData A.involution ℓ m a θ β ν ι₁ {φ₁})
    (H₂ : HasPageData B.involution ℓ m a θ β ν ι₂ {φ₂, χ}) :
    ∃ C : HomotopySphereInvolution n k, A.IsConnectedSum B C ∧ ∃ φ : Euc n → C.Carrier,
      C.involution.IsPositiveChart φ ∧ HasPageData C.involution ℓ m a θ β ν (ι₁ ⊕ ι₂) {φ} := by
  obtain ⟨C, j₁, j₂, h⟩ := A.exists_isSumAlong (by omega) hk0 hk.le B h₁ h₂
  refine ⟨C, h.isConnectedSum, j₂ ∘ χ, hχ.comp_embedding h.emb₂ fun v hv => ?_,
    h.hasPageData hm hn hk0 hk A.nonempty_homotopyEquiv B.nonempty_homotopyEquiv hℓ hℓ' H₁ H₂ hd⟩
  exact hd.le_bot ⟨mem_range_self v, hv ▸ mem_range_self 0⟩

/-- **Page data of iterated sums.** Let `B` have page data with index set `ι` and two invariant
charts with disjoint images, and let `Q r C` be a property of `r` and `C` that holds for `1` and `B`
and that is passed from `r`, `A` to `r + 1` and each connected sum of `A` and `B`, for example that
`C` represents `r` times the class of `B`. Then for all `r ≥ 1` there is `C` with the property
`Q r C` that has page data with an index set of `r · |ι|` elements. -/
theorem exists_iterated_hasPageData (hm : 2 ≤ m) (hn : n = 2 * m + 1) (hk0 : k ≠ 0) (hk : k < n)
    (hℓ : Function.Surjective ℓ) (hℓ' : ∀ v, ℓ (reflectFirst n v) = ℓ v) {ι : Type} [Fintype ι]
    (B : HomotopySphereInvolution n k) {φ χ : Euc n → B.Carrier}
    (hφ : B.involution.IsPositiveChart φ) (hχ : B.involution.IsPositiveChart χ)
    (hd : Disjoint (range χ) (range φ)) (H : HasPageData B.involution ℓ m a θ β ν ι {φ, χ})
    {Q : ℕ → HomotopySphereInvolution n k → Prop} (hQ : Q 1 B)
    (hQ' : ∀ r A C, Q r A → A.IsConnectedSum B C → Q (r + 1) C) (r : ℕ) (hr : 1 ≤ r) :
    ∃ C, Q r C ∧ ∃ (κ : Type) (_ : Fintype κ) (ψ : Euc n → C.Carrier),
      Fintype.card κ = r * Fintype.card ι ∧ C.involution.IsPositiveChart ψ ∧
        HasPageData C.involution ℓ m a θ β ν κ {ψ} := by
  induction r, hr using Nat.le_induction with
  | base => exact ⟨B, hQ, ι, _, φ, (one_mul _).symm, hφ, H.mono (by simp)⟩
  | succ r _ ih =>
    obtain ⟨A, hA, κ, _, ψ, hκ, hψ, HA⟩ := ih
    obtain ⟨C, hC, ψ', hψ', HC⟩ := exists_isConnectedSum_hasPageData hm hn hk0 hk hℓ hℓ' A B hψ hφ
      hχ hd HA H
    exact ⟨C, hQ' r A C hA hC, κ ⊕ ι, inferInstance, ψ',
      by rw [Fintype.card_sum, hκ, add_mul, one_mul], hψ', HC⟩

end HomotopySphereInvolution

end TopComb
