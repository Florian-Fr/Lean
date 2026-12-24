module

public import TopComb.TransformationGroups.SmoothKnots.OrbitChartsOff
public import TauCeti.Geometry.Manifold.Boundary.SmoothMap
public import TopComb.TransformationGroups.SmoothKnots.SubmanifoldStructure

/-!
# Charts of the orbit space near the fixed points

Let `O(n)`, `n ≥ 2`, act on a manifold `M`, let `φ : M → X` be an orbit map and let
`τ : ℂⁿ × N → M` be an equivariant diffeomorphism onto an open subset of `M`, where `N` is a
manifold of dimension `k`. The map `θ : ℂⁿ → ℝ₊ × ℂ` identifies the orbit space of `ℂⁿ × N` with
`(ℝ₊ × ℂ) × N`, so that there is a homeomorphism `κ` of `(ℝ₊ × ℂ) × N` onto an open subset of `X`
with `φ(τ(v, y)) = κ(θ(v), y)`. The charts of `(ℝ₊ × ℂ) × N` define charts of `X`. This is the
differentiable structure of G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic
Press, 1972, p. 334, near the fixed points.

* `TopComb.coneCoord`: the coordinates `(ℝ₊ × ℂ) × ℝᵏ → ℝᵏ⁺³₊`;
* `TopComb.contMDiffOn_of_comp_coneCoord`: a function of `(θ(v), y)` that is smooth in `(v, y)` is
  smooth off the points with `θ(v) = 0`;
* `TopComb.IsOrbitMap.exists_tubeChart`: the charts of `X`.
-/

@[expose] public section

noncomputable section

open Set Filter Function MulAction Matrix Manifold Topology Module TauCeti

open scoped ContDiff Manifold

namespace TopComb

open Whitney

/-! ### Coordinates of the half-space -/

section Coordinates

variable {n k : ℕ}

variable (k) in
/-- An isomorphism `(ℝ × ℂ) × ℝᵏ ≅ ℝ × ℝᵏ⁺²` that preserves the first coordinate. -/
def coneSplit : ((ℝ × ℂ) × EuclideanSpace ℝ (Fin k)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin (k + 2)) :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℂ (EuclideanSpace ℝ (Fin k))).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin, add_comm])))

@[simp] theorem coneSplit_fst (q : (ℝ × ℂ) × EuclideanSpace ℝ (Fin k)) :
    (coneSplit k q).1 = q.1.1 := rfl

@[simp] theorem coneSplit_symm_fst (p : ℝ × EuclideanSpace ℝ (Fin (k + 2))) :
    ((coneSplit k).symm p).1.1 = p.1 := rfl

variable (k) in
/-- The coordinates of `(ℝ₊ × ℂ) × ℝᵏ` in the model half-space `ℝᵏ⁺³₊`. -/
def coneCoord (q : (ℝ × ℂ) × EuclideanSpace ℝ (Fin k)) : EuclideanHalfSpace (k + 2 + 1) :=
  halfSpacePoint (coneSplit k q)

variable (k) in
/-- The point of `(ℝ₊ × ℂ) × ℝᵏ` with given coordinates. -/
def coneCoordInv (z : EuclideanHalfSpace (k + 2 + 1)) : (ℝ × ℂ) × EuclideanSpace ℝ (Fin k) :=
  (coneSplit k).symm (splitFirst (k + 2) ((𝓡∂ (k + 2 + 1)) z))

theorem continuous_coneCoord : Continuous (coneCoord k) :=
  continuous_halfSpacePoint.comp (coneSplit k).continuous

theorem contMDiff_coneCoordInv :
    ContMDiff (𝓡∂ (k + 2 + 1)) 𝓘(ℝ, (ℝ × ℂ) × EuclideanSpace ℝ (Fin k)) ∞ (coneCoordInv k) :=
  (coneSplit k).symm.contDiff.contMDiff.comp contMDiff_splitFirst

theorem coneCoordInv_nonneg (z : EuclideanHalfSpace (k + 2 + 1)) : 0 ≤ (coneCoordInv k z).1.1 :=
  splitFirst_nonneg z

theorem coneCoordInv_coneCoord {q : (ℝ × ℂ) × EuclideanSpace ℝ (Fin k)} (hq : 0 ≤ q.1.1) :
    coneCoordInv k (coneCoord k q) = q := by
  rw [coneCoordInv, coneCoord, splitFirst_halfSpacePoint hq, ContinuousLinearEquiv.symm_apply_apply]

theorem coneCoord_coneCoordInv (z : EuclideanHalfSpace (k + 2 + 1)) :
    coneCoord k (coneCoordInv k z) = z := by
  rw [coneCoordInv, coneCoord, ContinuousLinearEquiv.apply_symm_apply, halfSpacePoint_splitFirst]

/-- `coneCoord` is smooth on `(ℝ₊ × ℂ) × ℝᵏ`. -/
theorem contMDiffOn_coneCoord :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℂ) × EuclideanSpace ℝ (Fin k)) (𝓡∂ (k + 2 + 1)) ∞ (coneCoord k)
      {q | 0 ≤ q.1.1} := by
  have h1 : ContMDiffOn 𝓘(ℝ, (ℝ × ℂ) × EuclideanSpace ℝ (Fin k))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2 + 1))) ∞
      (fun q ↦ (𝓡∂ (k + 2 + 1)) (coneCoord k q)) {q | 0 ≤ q.1.1} :=
    (((splitFirst (k + 2)).symm.contDiff.comp (coneSplit k).contDiff).contMDiff.contMDiffOn).congr
      fun q hq ↦ coe_halfSpacePoint (show 0 ≤ (coneSplit k q).1 from hq)
  exact ((𝓡∂ (k + 2 + 1)).contMDiffOn_symm.comp h1 fun q _ ↦ mem_range_self _).congr
    fun q _ ↦ ((𝓡∂ (k + 2 + 1)).left_inv _).symm

theorem coneCoordInv_zero_iff (z : EuclideanHalfSpace (k + 2 + 1)) :
    (coneCoordInv k z).1.1 = 0 ↔ (𝓡∂ (k + 2 + 1)).IsBoundaryPoint z := by
  rw [ModelWithCorners.isBoundaryPoint_iff, extChartAt_self_eq,
    frontier_range_modelWithCornersEuclideanHalfSpace, coneCoordInv, coneSplit_symm_fst,
    splitFirst_apply_fst]
  exact eq_comm

/-- **The coordinates `(ℝ₊ × ℂ)` of the half-space** are a regular family. -/
theorem isRegularFamily_coneCoordInv :
    IsRegularFamily (k + 2) fun z : EuclideanHalfSpace (k + 2 + 1) ↦ (coneCoordInv k z).1 := by
  let ℓ : EuclideanSpace ℝ (Fin (k + 2 + 1)) →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℂ) (EuclideanSpace ℝ (Fin k))).comp
      ((coneSplit k).symm.toContinuousLinearMap.comp (splitFirst (k + 2)).toContinuousLinearMap)
  have h1 : ∀ z, mfderiv (𝓡∂ (k + 2 + 1)) 𝓘(ℝ, ℝ × ℂ)
      (fun z : EuclideanHalfSpace (k + 2 + 1) ↦ (coneCoordInv k z).1) z = ℓ := fun z ↦ by
    have h2 := (ℓ.hasMFDerivAt (x := (𝓡∂ (k + 2 + 1)) z)).comp z
      (𝓡∂ (k + 2 + 1)).hasMFDerivAt
    exact h2.mfderiv.trans (ContinuousLinearMap.comp_id ℓ)
  have h3 : ∀ c, ∃ u, ℓ u = c := fun c ↦ ⟨(splitFirst (k + 2)).symm (coneSplit k (c, 0)), by
    change ((coneSplit k).symm (splitFirst (k + 2) ((splitFirst (k + 2)).symm _))).1 = c
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]⟩
  refine ⟨contDiff_fst.contMDiff.comp contMDiff_coneCoordInv, coneCoordInv_nonneg,
    coneCoordInv_zero_iff, fun z _ ↦ ?_, fun z _ c ↦ ?_⟩
  · obtain ⟨u, hu⟩ := h3 (1, 0)
    refine ⟨u, ?_⟩
    rw [h1]
    exact (congrArg Prod.fst hu).trans_ne one_ne_zero
  · obtain ⟨u, hu⟩ := h3 c
    exact ⟨u, by rw [h1]; exact hu⟩

/-- The model `M(s)` for the coordinates of the half-space is `ℂⁿ × ℝᵏ`. -/
def coneModelMap (q : FramePair n × EuclideanSpace ℝ (Fin k)) :
    KnotModel n fun z : EuclideanHalfSpace (k + 2 + 1) ↦ (coneCoordInv k z).1 :=
  KnotModel.mk (coneCoord k (gramTheta q.1, q.2)) q.1
    (by rw [coneCoordInv_coneCoord (gramTheta_nonneg q.1)])

theorem continuous_coneModelMap : Continuous (coneModelMap (n := n) (k := k)) := by
  refine KnotModel.isEmbedding_incl.continuous_iff.2 ?_
  exact (continuous_coneCoord.comp ((contDiff_gramTheta.continuous.comp continuous_fst).prodMk
    continuous_snd)).prodMk continuous_fst

theorem coneModelMap_vec (p : KnotModel n fun z : EuclideanHalfSpace (k + 2 + 1) ↦
    (coneCoordInv k z).1) : coneModelMap (p.vec, (coneCoordInv k p.proj).2) = p := by
  refine KnotModel.ext ?_ rfl
  change coneCoord k (gramTheta p.vec, _) = p.proj
  rw [p.gramTheta_vec]
  exact coneCoord_coneCoordInv _

/-- The map `(v, y) ↦ (θ(v), y)`, `ℂⁿ × ℝᵏ → ℝᵏ⁺³₊`, is an open quotient map. -/
theorem isOpenQuotientMap_coneCoord_gramTheta (hn : 2 ≤ n) :
    IsOpenQuotientMap fun q : FramePair n × EuclideanSpace ℝ (Fin k) ↦
      coneCoord k (gramTheta q.1, q.2) := by
  have hs := isRegularFamily_coneCoordInv (k := k)
  have h1 := (KnotModel.isOrbitMap_proj hn hs.contMDiff.continuous hs.nonneg).isOpenQuotientMap
  let e : FramePair n × EuclideanSpace ℝ (Fin k) ≃ₜ
      KnotModel n fun z : EuclideanHalfSpace (k + 2 + 1) ↦ (coneCoordInv k z).1 :=
    { toFun := coneModelMap
      invFun := fun p ↦ (p.vec, (coneCoordInv k p.proj).2)
      left_inv := fun q ↦ Prod.ext rfl (by
        change (coneCoordInv k (coneCoord k (gramTheta q.1, q.2))).2 = q.2
        rw [coneCoordInv_coneCoord (gramTheta_nonneg q.1)])
      right_inv := coneModelMap_vec
      continuous_toFun := continuous_coneModelMap
      continuous_invFun := KnotModel.continuous_vec.prodMk (continuous_snd.comp
        (contMDiff_coneCoordInv.continuous.comp KnotModel.continuous_proj)) }
  exact h1.comp e.isOpenQuotientMap

/-- **Smooth functions of `(θ(v), y)`.** A function `f` on an open subset `U` of the half-space
`(ℝ₊ × ℂ) × ℝᵏ` without points `(0, y)`, for which `f(θ(v), y)` is a smooth function of `(v, y)`, is
smooth. -/
theorem contMDiffOn_of_comp_coneCoord (hn : 2 ≤ n) {U : Set (EuclideanHalfSpace (k + 2 + 1))}
    (hU : IsOpen U) (hU0 : ∀ z ∈ U, (coneCoordInv k z).1 ≠ 0)
    {f : EuclideanHalfSpace (k + 2 + 1) → ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, FramePair n × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ) ∞
      (fun q : FramePair n × EuclideanSpace ℝ (Fin k) ↦ f (coneCoord k (gramTheta q.1, q.2)))
      {q | coneCoord k (gramTheta q.1, q.2) ∈ U}) :
    ContMDiffOn (𝓡∂ (k + 2 + 1)) 𝓘(ℝ, ℝ) ∞ f U := by
  have hs := isRegularFamily_coneCoordInv (k := k)
  obtain ⟨cs, hman, hM⟩ := hs.exists_isSmoothlyEmbedded (n := n) (d := 2 * n + k) (by omega)
  refine ((hs.isSmoothOrbitMapOff_proj hM hn).smooth_iff U hU
    (disjoint_left.2 fun z hz ↦ hU0 z hz) f).2 ?_
  have h1 : ContMDiff (𝓡 (2 * n + k)) 𝓘(ℝ, FramePair n × EuclideanSpace ℝ (Fin k)) ∞
      fun p : KnotModel n fun z : EuclideanHalfSpace (k + 2 + 1) ↦ (coneCoordInv k z).1 ↦
        (p.vec, (coneCoordInv k p.proj).2) :=
    hM.contMDiff_vec.prodMk_space (contDiff_snd.contMDiff.comp
      (contMDiff_coneCoordInv.comp hM.contMDiff_proj))
  have h2 : ∀ p : KnotModel n fun z : EuclideanHalfSpace (k + 2 + 1) ↦ (coneCoordInv k z).1,
      coneCoord k (gramTheta p.vec, (coneCoordInv k p.proj).2) = p.proj := fun p ↦
    congrArg KnotModel.proj (coneModelMap_vec p)
  refine (hf.comp h1.contMDiffOn fun p hp ↦ ?_).congr fun p _ ↦ ?_
  · change coneCoord k (gramTheta p.vec, (coneCoordInv k p.proj).2) ∈ U
    rw [h2]
    exact hp
  · exact congrArg f (h2 p).symm

end Coordinates

/-! ### The charts of a tube -/

section Tube

/-- **Smoothness is tested in local diffeomorphisms.** If `F ∘ τ` is smooth at `q` and `τ` is a
local diffeomorphism at `q`, then `F` is smooth at `τ(q)`. -/
theorem contMDiffAt_of_comp_isLocalDiffeomorphAt
    {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {J' : ModelWithCorners ℝ E'' H''}
    {Y M P : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [TopologicalSpace M]
    [ChartedSpace H' M] [TopologicalSpace P] [ChartedSpace H'' P] {τ : Y → M} {q : Y}
    (hτ : IsLocalDiffeomorphAt I J ∞ τ q) {F : M → P} (hF : ContMDiffAt I J' ∞ (F ∘ τ) q) :
    ContMDiffAt J J' ∞ F (τ q) := by
  obtain ⟨Φ, hq, hΦ⟩ := exists_partialDiffeomorph hτ
  have h1 : Φ.symm (τ q) = q := by
    rw [hΦ hq]
    exact Φ.left_inv hq
  have ht : Φ.target ∈ 𝓝 (τ q) := Φ.open_target.mem_nhds (hΦ hq ▸ Φ.map_source hq)
  have h2 : ContMDiffAt J I ∞ Φ.symm (τ q) := Φ.contMDiffOn_invFun.contMDiffAt ht
  have h3 : ContMDiffAt J J' ∞ ((F ∘ τ) ∘ Φ.symm) (τ q) := ContMDiffAt.comp _ (h1.symm ▸ hF) h2
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [ht] with p hp
  have h4 : Φ.symm p ∈ Φ.source := Φ.map_target hp
  change F p = F (τ (Φ.symm p))
  rw [hΦ h4]
  exact congrArg F (Φ.right_inv hp).symm

variable {n k : ℕ} {X : Type*} [TopologicalSpace X]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M] {φ : M → X}
  {N : Type*} [TopologicalSpace N] {τ : FramePair n × N → M}

omit [TopologicalSpace N] in
/-- **The orbit space of a tube.** For an injective equivariant map `τ : ℂⁿ × N → M` there is a
bijection `κ` of `(ℝ₊ × ℂ) × N` onto the image of `τ` in the orbit space, with
`φ(τ(v, y)) = κ(θ(v), y)`. -/
theorem IsOrbitMap.exists_tubeBase [Nonempty N] (hφ : IsOrbitMap (orthogonalGroup (Fin n) ℝ) φ)
    (hn : 2 ≤ n) (hτi : Injective τ)
    (hτg : ∀ (g : orthogonalGroup (Fin n) ℝ) v y, τ (g • v, y) = g • τ (v, y)) :
    ∃ (κ : (ℝ × ℂ) × N → X) (κ' : X → (ℝ × ℂ) × N),
      (∀ v y, φ (τ (v, y)) = κ (gramTheta v, y)) ∧ ∀ q, 0 ≤ q.1.1 → κ' (κ q) = q := by
  have h1 : ∀ p : ℝ × ℂ, ∃ v : FramePair n, 0 ≤ p.1 → gramTheta v = p := fun p ↦ by
    by_cases hp : 0 ≤ p.1
    · obtain ⟨v, hv⟩ := exists_gramTheta_eq hn hp
      exact ⟨v, fun _ ↦ hv⟩
    · exact ⟨0, fun h ↦ (hp h).elim⟩
  choose σ hσ using h1
  let κ : (ℝ × ℂ) × N → X := fun q ↦ φ (τ (σ q.1, q.2))
  have hκ : InjOn κ {q | 0 ≤ q.1.1} := fun q hq q' hq' h ↦ by
    obtain ⟨g, hg⟩ := hφ.exists_smul_eq h.symm
    rw [← hτg] at hg
    have h2 := hτi hg
    have h3 : g • σ q.1 = σ q'.1 := congrArg Prod.fst h2
    refine Prod.ext ?_ (congrArg (fun r : FramePair n × N ↦ r.2) h2)
    rw [← hσ q.1 hq, ← hσ q'.1 hq', ← h3, gramTheta_smul]
  refine ⟨κ, Function.invFunOn κ {q | 0 ≤ q.1.1}, fun v y ↦ ?_, fun q hq ↦
    hκ.leftInvOn_invFunOn hq⟩
  obtain ⟨g, hg⟩ := gramTheta_eq_iff.1 (hσ (gramTheta v) (gramTheta_nonneg v))
  change _ = φ (τ (σ (gramTheta v), y))
  rw [← hg, hτg, hφ.map_smul]

variable [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]

/-- **The charts of the orbit space near the fixed points** (Bredon, *Introduction to Compact
Transformation Groups*, p. 334). Let `τ : ℂⁿ × N → M` be an equivariant diffeomorphism onto an open
subset of `M`, and let `κ` be the induced map of `(ℝ₊ × ℂ) × N` to the orbit space `X`. A chart `e`
of `N` defines the chart `κ(p, y) ↦ (p, e(y))` of `X` in the half-space `ℝᵏ⁺³₊`. It is an orbit
chart off every set that contains the points `κ(0, y)`. -/
theorem IsOrbitMap.exists_tubeChart
    (hφ : IsOrbitMap (orthogonalGroup (Fin n) ℝ) φ)
    (hn : 2 ≤ n) (hτ : IsLocalDiffeomorph (𝓘(ℝ, FramePair n).prod (𝓡 k)) IM ∞ τ)
    (hτg : ∀ (g : orthogonalGroup (Fin n) ℝ) v y, τ (g • v, y) = g • τ (v, y))
    {κ : (ℝ × ℂ) × N → X} (hκ : ∀ v y, φ (τ (v, y)) = κ (gramTheta v, y))
    {κ' : X → (ℝ × ℂ) × N} (hκ' : ∀ q, 0 ≤ q.1.1 → κ' (κ q) = q)
    {Z : Set X} (hZ : ∀ y, κ (0, y) ∈ Z)
    {e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin k))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 k) ∞ N) :
    ∃ c : OpenPartialHomeomorph X (EuclideanHalfSpace (k + 2 + 1)),
      c.source = κ '' {q | 0 ≤ q.1.1 ∧ q.2 ∈ e.source} ∧
      c.target = {z | (coneCoordInv k z).2 ∈ e.target} ∧
      (∀ q : (ℝ × ℂ) × N, 0 ≤ q.1.1 → q.2 ∈ e.source → c (κ q) = coneCoord k (q.1, e q.2)) ∧
      (∀ z, c.symm z = κ ((coneCoordInv k z).1, e.symm (coneCoordInv k z).2)) ∧
      IsOrbitSpaceChartOff IM (𝓡∂ (k + 2 + 1)) Z φ c := by
  have hτc : Continuous τ := hτ.contMDiff.continuous
  -- The image of the points over the domain of `e`.
  have hS : κ '' {q | 0 ≤ q.1.1 ∧ q.2 ∈ e.source} = φ '' (τ '' {q | q.2 ∈ e.source}) := by
    ext x
    constructor
    · rintro ⟨⟨p, y⟩, ⟨hp, hy⟩, rfl⟩
      obtain ⟨v, rfl⟩ := exists_gramTheta_eq hn hp
      exact ⟨_, ⟨(v, y), hy, rfl⟩, hκ v y⟩
    · rintro ⟨_, ⟨⟨v, y⟩, hy, rfl⟩, rfl⟩
      exact ⟨(gramTheta v, y), ⟨gramTheta_nonneg v, hy⟩, (hκ v y).symm⟩
  have hSo : IsOpen (κ '' {q | 0 ≤ q.1.1 ∧ q.2 ∈ e.source}) := by
    rw [hS]
    exact hφ.isOpenQuotientMap.isOpenMap _ (hτ.isOpenMap _
      (e.open_source.preimage continuous_snd))
  have hT : IsOpen {z | (coneCoordInv k z).2 ∈ e.target} := e.open_target.preimage
    (continuous_snd.comp contMDiff_coneCoordInv.continuous)
  have hq : ∀ v y, κ' (φ (τ (v, y))) = (gramTheta v, y) := fun v y ↦ by
    rw [hκ, hκ' _ (gramTheta_nonneg v)]
  have hsymm : ∀ (v : FramePair n) (y : EuclideanSpace ℝ (Fin k)),
      κ ((coneCoordInv k (coneCoord k (gramTheta v, y))).1,
        e.symm (coneCoordInv k (coneCoord k (gramTheta v, y))).2) = φ (τ (v, e.symm y)) :=
    fun v y ↦ by rw [coneCoordInv_coneCoord (gramTheta_nonneg v), hκ]
  have hesymm : ContMDiffOn 𝓘(ℝ, FramePair n × EuclideanSpace ℝ (Fin k))
      (𝓘(ℝ, FramePair n).prod (𝓡 k)) ∞
      (fun q : FramePair n × EuclideanSpace ℝ (Fin k) ↦ (q.1, e.symm q.2))
      {q | q.2 ∈ e.target} :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk ((contMDiffOn_symm_of_mem_maximalAtlas he).comp
      contDiff_snd.contMDiff.contMDiffOn fun q hq ↦ hq)
  have hfwd : ∀ (v : FramePair n) (y : N), y ∈ e.source →
      ContMDiffAt (𝓘(ℝ, FramePair n).prod (𝓡 k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2 + 1))) ∞
        (fun q : FramePair n × N ↦
          (𝓡∂ (k + 2 + 1)) (coneCoord k ((κ' (φ (τ q))).1, e (κ' (φ (τ q))).2)))
        (v, y) := fun v y hy ↦ by
    have h1 : ContMDiffAt (𝓘(ℝ, FramePair n).prod (𝓡 k))
        𝓘(ℝ, (ℝ × ℂ) × EuclideanSpace ℝ (Fin k)) ∞
        (fun q : FramePair n × N ↦ (gramTheta q.1, e q.2)) (v, y) :=
      (contDiff_gramTheta.contMDiff.contMDiffAt.comp _ contMDiffAt_fst).prodMk_space
        (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hy)).comp _
          contMDiffAt_snd)
    refine (((splitFirst (k + 2)).symm.contDiff.comp
      (coneSplit k).contDiff).contMDiff.contMDiffAt.comp _ h1).congr_of_eventuallyEq
        (Eventually.of_forall fun q ↦ ?_)
    change (𝓡∂ (k + 2 + 1)) (coneCoord k ((κ' (φ (τ (q.1, q.2)))).1,
      e (κ' (φ (τ (q.1, q.2)))).2)) = _
    rw [hq]
    exact coe_halfSpacePoint (gramTheta_nonneg q.1)
  have hsm : ∀ p, φ p ∈ κ '' {q | 0 ≤ q.1.1 ∧ q.2 ∈ e.source} →
      ContMDiffAt IM 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2 + 1))) ∞
        (fun p ↦ (𝓡∂ (k + 2 + 1)) (coneCoord k ((κ' (φ p)).1, e (κ' (φ p)).2))) p := by
    intro p hp
    rw [hS] at hp
    obtain ⟨_, ⟨⟨v, y⟩, hy, rfl⟩, hp⟩ := hp
    obtain ⟨g, rfl⟩ := hφ.exists_smul_eq hp.symm
    rw [← hτg]
    exact contMDiffAt_of_comp_isLocalDiffeomorphAt (hτ _) (hfwd _ y hy)
  let c : OpenPartialHomeomorph X (EuclideanHalfSpace (k + 2 + 1)) :=
    { toFun := fun x ↦ coneCoord k ((κ' x).1, e (κ' x).2)
      invFun := fun z ↦ κ ((coneCoordInv k z).1, e.symm (coneCoordInv k z).2)
      source := κ '' {q | 0 ≤ q.1.1 ∧ q.2 ∈ e.source}
      target := {z | (coneCoordInv k z).2 ∈ e.target}
      map_source' := by
        rintro _ ⟨q, ⟨hq0, hq⟩, rfl⟩
        rw [mem_ofPred_eq, hκ' q hq0, coneCoordInv_coneCoord hq0]
        exact e.map_source hq
      map_target' := fun z hz ↦ ⟨_, ⟨coneCoordInv_nonneg z, e.map_target hz⟩, rfl⟩
      left_inv' := by
        rintro _ ⟨q, ⟨hq0, hq⟩, rfl⟩
        rw [hκ' q hq0, coneCoordInv_coneCoord hq0]
        change κ (q.1, e.symm (e q.2)) = κ q
        rw [e.left_inv hq]
      right_inv' := fun z hz ↦ by
        rw [hκ' _ (coneCoordInv_nonneg z)]
        change coneCoord k ((coneCoordInv k z).1, e (e.symm (coneCoordInv k z).2)) = z
        rw [e.right_inv hz]
        exact coneCoord_coneCoordInv z
      open_source := hSo
      open_target := hT
      continuousOn_toFun := by
        intro x hx
        obtain ⟨p, rfl⟩ := hφ.surjective x
        refine ContinuousAt.continuousWithinAt ?_
        refine (hφ.isOpenQuotientMap.continuousAt_comp_iff).1 ?_
        refine (𝓡∂ (k + 2 + 1)).isClosedEmbedding.isInducing.continuousAt_iff.2 ?_
        exact (hsm p hx).continuousAt
      continuousOn_invFun := by
        intro z hz
        obtain ⟨⟨v, y⟩, rfl⟩ := (isOpenQuotientMap_coneCoord_gramTheta hn).surjective z
        refine ContinuousAt.continuousWithinAt ?_
        refine ((isOpenQuotientMap_coneCoord_gramTheta hn).continuousAt_comp_iff).1 ?_
        have hy : y ∈ e.target := by
          rw [mem_ofPred_eq, coneCoordInv_coneCoord (gramTheta_nonneg v)] at hz
          exact hz
        have h1 : ContinuousAt (fun q : FramePair n × EuclideanSpace ℝ (Fin k) ↦
            φ (τ (q.1, e.symm q.2))) (v, y) :=
          (hφ.continuous.comp hτc).continuousAt.comp (hesymm.contMDiffAt
            ((e.open_target.preimage continuous_snd).mem_nhds hy)).continuousAt
        exact h1.congr (Eventually.of_forall fun q ↦ (hsymm q.1 q.2).symm) }
  refine ⟨c, rfl, rfl, fun q hq0 _ ↦ ?_, fun z ↦ rfl, ⟨fun p hp ↦ ?_, fun U hU hUZ f hf ↦ ?_⟩⟩
  · change coneCoord k ((κ' (κ q)).1, e (κ' (κ q)).2) = _
    rw [hκ' q hq0]
  · exact (hsm p hp.1).contMDiffWithinAt
  · refine contMDiffOn_of_comp_coneCoord hn (c.isOpen_inter_preimage_symm hU)
      (fun z hz h0 ↦ disjoint_left.1 hUZ hz.2 ?_) ?_
    · change κ ((coneCoordInv k z).1, _) ∈ Z
      rw [h0]
      exact hZ _
    · have h1 : ∀ q : FramePair n × EuclideanSpace ℝ (Fin k),
          coneCoord k (gramTheta q.1, q.2) ∈ c.target ∩ c.symm ⁻¹' U →
            q.2 ∈ e.target ∧ φ (τ (q.1, e.symm q.2)) ∈ U := fun q hq ↦ by
        have h2 : (coneCoordInv k (coneCoord k (gramTheta q.1, q.2))).2 ∈ e.target := hq.1
        rw [coneCoordInv_coneCoord (gramTheta_nonneg q.1)] at h2
        exact ⟨h2, (hsymm q.1 q.2) ▸ hq.2⟩
      refine (hf.comp (hτ.contMDiff.comp_contMDiffOn (hesymm.mono fun q hq ↦ (h1 q hq).1))
        fun q hq ↦ (h1 q hq).2).congr fun q _ ↦ congrArg f (hsymm q.1 q.2)

/-- **The differentiable structure of the orbit space** (Bredon, *Introduction to Compact
Transformation Groups*, p. 334). Let `τ : ℂⁿ × N → M` be an equivariant diffeomorphism onto an open
subset of `M`, let the closed set `Z ⊆ X` be the image of `0 × N`, and let the points of `X - Z`
have orbit charts. Then `X` has a smooth structure for which `φ` is an orbit map that is smooth off
`Z`, and for which the map `κ` of `(ℝ₊ × ℂ) × N` to `X` with `φ(τ(v, y)) = κ(θ(v), y)` is a
diffeomorphism onto an open subset. -/
theorem IsOrbitMap.exists_tubeStructure [IsManifold (𝓡 k) ∞ N] [Nonempty N]
    (hφ : IsOrbitMap (orthogonalGroup (Fin n) ℝ) φ)
    (hn : 2 ≤ n) (hτ : IsLocalDiffeomorph (𝓘(ℝ, FramePair n).prod (𝓡 k)) IM ∞ τ)
    (hτi : Injective τ)
    (hτg : ∀ (g : orthogonalGroup (Fin n) ℝ) v y, τ (g • v, y) = g • τ (v, y))
    {Z : Set X} (hZc : IsClosed Z) (hZ : range (fun y ↦ φ (τ (0, y))) = Z)
    (hoff : ∀ x ∉ Z, ∃ e : OpenPartialHomeomorph X (EuclideanHalfSpace (k + 2 + 1)),
      x ∈ e.source ∧ IsOrbitSpaceChart IM (𝓡∂ (k + 2 + 1)) φ e) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X, IsManifold (𝓡∂ (k + 2 + 1)) ∞ X ∧
      IsSmoothOrbitMapOff (orthogonalGroup (Fin n) ℝ) IM (𝓡∂ (k + 2 + 1)) Z φ ∧
      ∃ (κ : (ℝ × ℂ) × N → X) (κ' : X → (ℝ × ℂ) × N),
        (∀ v y, φ (τ (v, y)) = κ (gramTheta v, y)) ∧ (∀ q, 0 ≤ q.1.1 → κ' (κ q) = q) ∧
        IsOpen (κ '' {q | 0 ≤ q.1.1}) ∧
        ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) (𝓡∂ (k + 2 + 1)) ∞ κ {q | 0 ≤ q.1.1} ∧
        ContMDiffOn (𝓡∂ (k + 2 + 1)) (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) ∞ κ' (κ '' {q | 0 ≤ q.1.1}) ∧
        ∀ q, 0 ≤ q.1.1 → (κ q ∈ (𝓡∂ (k + 2 + 1)).boundary X ↔ q.1.1 = 0) := by
  obtain ⟨κ, κ', hκ, hκ'⟩ := hφ.exists_tubeBase hn hτi hτg
  have hκ0 : ∀ y, φ (τ (0, y)) = κ (0, y) := fun y ↦ by
    rw [hκ, gramTheta_eq_zero_iff.2 rfl]
  have hZ' : ∀ y, κ (0, y) ∈ Z := fun y ↦ hκ0 y ▸ hZ ▸ mem_range_self y
  let e : N → OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin k)) := fun y ↦ chartAt _ y
  have he : ∀ y, e y ∈ IsManifold.maximalAtlas (𝓡 k) ∞ N := fun y ↦
    IsManifold.chart_mem_maximalAtlas y
  have hey : ∀ y, y ∈ (e y).source := mem_chart_source _
  choose c hcs hct hc hc' hcφ using fun y ↦ hφ.exists_tubeChart hn hτ hτg hκ hκ' hZ' (he y)
  choose a ha haφ using hoff
  let b : N ⊕ {x // x ∉ Z} → OpenPartialHomeomorph X (EuclideanHalfSpace (k + 2 + 1)) :=
    Sum.elim c fun x ↦ (a x.1 x.2).restrOpen Zᶜ hZc.isOpen_compl
  obtain ⟨cs, hman, hsm, hatlas⟩ := exists_isSmoothOrbitMapOff_of_charts hφ hZc (c := b)
    (fun x ↦ by
      by_cases hx : x ∈ Z
      · obtain ⟨y, rfl⟩ := hZ ▸ hx
        refine ⟨Sum.inl y, ?_⟩
        change φ (τ (0, y)) ∈ (c y).source
        rw [hcs, hκ0]
        exact ⟨(0, y), ⟨le_rfl, hey y⟩, rfl⟩
      · exact ⟨Sum.inr ⟨x, hx⟩, ha x hx, hx⟩)
    (by
      rintro (y | x)
      · exact hcφ y
      · exact (haφ x.1 x.2).restr_off Z hZc.isOpen_compl)
    (by
      rintro (y | x) (y' | x') z hz hzi hzj
      · -- The change of coordinates is `(p, u) ↦ (p, e'(e⁻¹(u)))`.
        change z ∈ (c y).source at hzi
        change z ∈ (c y').source at hzj
        rw [hcs] at hzi hzj
        obtain ⟨⟨p, w⟩, ⟨hp, hw⟩, rfl⟩ := hzi
        obtain ⟨⟨p', w'⟩, ⟨hp', hw'⟩, hpw⟩ := hzj
        have h1 : (p', w') = (p, w) := by rw [← hκ' _ hp', hpw, hκ' _ hp]
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        change ContMDiffAt _ _ _ ((𝓡∂ (k + 2 + 1)) ∘ c y' ∘ (c y).symm) (c y (κ (p', w')))
        rw [hc y _ hp hw]
        have h2 : (coneCoordInv k (coneCoord k (p', e y w'))) = (p', e y w') :=
          coneCoordInv_coneCoord hp
        have h3 : (e y).symm (e y w') = w' := (e y).left_inv hw
        have h4 : ContMDiffAt (𝓡∂ (k + 2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
            (fun z ↦ (coneCoordInv k z).2) (coneCoord k (p', e y w')) :=
          contDiff_snd.contMDiff.contMDiffAt.comp _ contMDiff_coneCoordInv.contMDiffAt
        have h5 : ContMDiffAt (𝓡∂ (k + 2 + 1)) (𝓡 k) ∞
            (fun z ↦ (e y).symm (coneCoordInv k z).2) (coneCoord k (p', e y w')) := by
          refine ContMDiffAt.comp (x := coneCoord k (p', e y w')) (g := (e y).symm) ?_ h4
          rw [h2]
          exact (contMDiffOn_symm_of_mem_maximalAtlas (he y)).contMDiffAt
            ((e y).open_target.mem_nhds ((e y).map_source hw))
        have h6 : ContMDiffAt (𝓡∂ (k + 2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
            (fun z ↦ e y' ((e y).symm (coneCoordInv k z).2)) (coneCoord k (p', e y w')) := by
          refine ContMDiffAt.comp (x := coneCoord k (p', e y w')) (g := e y') ?_ h5
          rw [h2, h3]
          exact (contMDiffOn_of_mem_maximalAtlas (he y')).contMDiffAt
            ((e y').open_source.mem_nhds hw')
        have h7 : ContMDiffAt (𝓡∂ (k + 2 + 1)) 𝓘(ℝ, (ℝ × ℂ) × EuclideanSpace ℝ (Fin k)) ∞
            (fun z ↦ ((coneCoordInv k z).1, e y' ((e y).symm (coneCoordInv k z).2)))
            (coneCoord k (p', e y w')) :=
          (contDiff_fst.contMDiff.contMDiffAt.comp _
            contMDiff_coneCoordInv.contMDiffAt).prodMk_space h6
        refine (((splitFirst (k + 2)).symm.contDiff.comp
          (coneSplit k).contDiff).contMDiff.contMDiffAt.comp _ h7).congr_of_eventuallyEq ?_
        have h8 := h5.continuousAt.preimage_mem_nhds (by
          rw [h2, h3]
          exact (e y').open_source.mem_nhds hw')
        filter_upwards [h8] with z hz
        change (𝓡∂ (k + 2 + 1)) (c y' ((c y).symm z)) = _
        rw [hc' y, hc y' ((coneCoordInv k z).1, (e y).symm (coneCoordInv k z).2)
          (coneCoordInv_nonneg z) hz]
        exact coe_halfSpacePoint (coneCoordInv_nonneg z)
      · exact (hzj.2 hz).elim
      · exact (hzi.2 hz).elim
      · exact (hzi.2 hz).elim)
  refine ⟨cs, hman, hsm, κ, κ', hκ, hκ', ?_, ?_, ?_, ?_⟩
  · have h1 : κ '' {q | 0 ≤ q.1.1} = ⋃ y, (c y).source := by
      ext x
      rw [mem_iUnion]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.2, hcs q.2 ▸ ⟨q, ⟨hq, hey q.2⟩, rfl⟩⟩
      · rintro ⟨y, hy⟩
        obtain ⟨q, hq, rfl⟩ := hcs y ▸ hy
        exact ⟨q, hq.1, rfl⟩
    rw [h1]
    exact isOpen_iUnion fun y ↦ (c y).open_source
  all_goals
    have hcm : ∀ y, c y ∈ IsManifold.maximalAtlas (𝓡∂ (k + 2 + 1)) ∞ X := fun y ↦
      IsManifold.subset_maximalAtlas (hatlas (Sum.inl y))
  · rintro ⟨p, y⟩ hp
    have hp' : 0 ≤ p.1 := hp
    have h1 : ContMDiffWithinAt (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k))
        𝓘(ℝ, (ℝ × ℂ) × EuclideanSpace ℝ (Fin k)) ∞ (fun q : (ℝ × ℂ) × N ↦ (q.1, e y q.2))
        {q | 0 ≤ q.1.1} (p, y) :=
      (contMDiffAt_fst.prodMk_space (((contMDiffOn_of_mem_maximalAtlas (he y)).contMDiffAt
        ((e y).open_source.mem_nhds (hey y))).comp _ contMDiffAt_snd)).contMDiffWithinAt
    have h2 := (contMDiffOn_coneCoord (p, e y y) hp').comp (p, y) h1 fun q hq ↦ hq
    have h3 : coneCoord k (p, e y y) ∈ (c y).target := by
      rw [hct, mem_ofPred_eq, coneCoordInv_coneCoord hp']
      exact (e y).map_source (hey y)
    have h4 := ((contMDiffOn_symm_of_mem_maximalAtlas (hcm y)).contMDiffAt
      ((c y).open_target.mem_nhds h3)).comp_contMDiffWithinAt (p, y) h2
    refine h4.congr_of_eventuallyEq ?_ ?_
    · have h5 : ∀ᶠ q : (ℝ × ℂ) × N in 𝓝 (p, y), q.2 ∈ (e y).source :=
        continuous_snd.continuousAt.eventually ((e y).open_source.mem_nhds (hey y))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h5] with q hq hq'
      change κ q = (c y).symm (coneCoord k (q.1, e y q.2))
      rw [hc', coneCoordInv_coneCoord hq, (e y).left_inv hq']
    · change κ (p, y) = (c y).symm (coneCoord k (p, e y y))
      rw [hc', coneCoordInv_coneCoord hp', (e y).left_inv (hey y)]
  · rintro _ ⟨⟨p, y⟩, hp, rfl⟩
    have hp' : 0 ≤ p.1 := hp
    have h0 : κ (p, y) ∈ (c y).source := hcs y ▸ ⟨(p, y), ⟨hp, hey y⟩, rfl⟩
    have h1 : ContMDiffAt (𝓡∂ (k + 2 + 1)) 𝓘(ℝ, (ℝ × ℂ) × EuclideanSpace ℝ (Fin k)) ∞
        (fun x ↦ coneCoordInv k (c y x)) (κ (p, y)) :=
      contMDiff_coneCoordInv.contMDiffAt.comp _
        ((contMDiffOn_of_mem_maximalAtlas (hcm y)).contMDiffAt ((c y).open_source.mem_nhds h0))
    have h2 : (coneCoordInv k (c y (κ (p, y)))).2 = e y y := by
      rw [hc y _ hp (hey y), coneCoordInv_coneCoord hp']
    have h3 : ContMDiffAt (𝓡∂ (k + 2 + 1)) (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) ∞
        (fun x ↦ ((coneCoordInv k (c y x)).1, (e y).symm (coneCoordInv k (c y x)).2))
        (κ (p, y)) := by
      refine (contDiff_fst.contMDiff.contMDiffAt.comp _ h1).prodMk (ContMDiffAt.comp
        (x := κ (p, y)) (g := (e y).symm) ?_ (contDiff_snd.contMDiff.contMDiffAt.comp _ h1))
      rw [h2]
      exact (contMDiffOn_symm_of_mem_maximalAtlas (he y)).contMDiffAt
        ((e y).open_target.mem_nhds ((e y).map_source (hey y)))
    refine (h3.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(c y).open_source.mem_nhds h0] with x hx
    obtain ⟨q, hq, rfl⟩ := hcs y ▸ hx
    rw [hκ' q hq.1, hc y q hq.1 hq.2, coneCoordInv_coneCoord hq.1, (e y).left_inv hq.2]
  · rintro ⟨p, y⟩ hp
    have hp' : 0 ≤ p.1 := hp
    have h0 : κ (p, y) ∈ (c y).source := hcs y ▸ ⟨(p, y), ⟨hp, hey y⟩, rfl⟩
    rw [ModelWithCorners.mem_boundary_euclideanHalfSpace_iff h0, hc y _ hp (hey y)]
    have h1 := congrArg Prod.fst (splitFirst_halfSpacePoint (m := k + 2)
      (p := coneSplit k (p, e y y)) hp')
    rw [splitFirst_apply_fst] at h1
    exact h1.congr_left

/-- **The fixed point set in the boundary** (Bredon, *Introduction to Compact Transformation
Groups*, p. 334). Let `κ` be a diffeomorphism of `(ℝ₊ × ℂ) × N` onto an open subset of the manifold
with boundary `X`. The image of `0 × N` is a submanifold of `∂X` of the dimension of `N`. -/
theorem isSubmanifoldAt_of_tubeBase [IsManifold (𝓡 k) ∞ N]
    [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X]
    {κ : (ℝ × ℂ) × N → X} {κ' : X → (ℝ × ℂ) × N} (hκ' : ∀ q, 0 ≤ q.1.1 → κ' (κ q) = q)
    (ho : IsOpen (κ '' {q | 0 ≤ q.1.1}))
    (hκs : ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) (𝓡∂ (k + 2 + 1)) ∞ κ {q | 0 ≤ q.1.1})
    (hκs' : ContMDiffOn (𝓡∂ (k + 2 + 1)) (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) ∞ κ' (κ '' {q | 0 ≤ q.1.1}))
    (hb : ∀ q, 0 ≤ q.1.1 → (κ q ∈ (𝓡∂ (k + 2 + 1)).boundary X ↔ q.1.1 = 0))
    {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)} (hZ : range (fun y ↦ κ (0, y)) = Subtype.val '' Z)
    {z : (𝓡∂ (k + 2 + 1)).boundary X} (hz : z ∈ Z) : IsSubmanifoldAt (𝓡 (k + 2)) Z z k := by
  classical
  obtain ⟨y₀, hy₀⟩ : (z : X) ∈ range (fun y ↦ κ (0, y)) := hZ ▸ ⟨z, hz, rfl⟩
  let e := chartAt (EuclideanSpace ℝ (Fin k)) y₀
  have he : e ∈ IsManifold.maximalAtlas (𝓡 k) ∞ N := IsManifold.chart_mem_maximalAtlas y₀
  let S : Set X := κ '' {q | 0 ≤ q.1.1} ∩ κ' ⁻¹' (Prod.snd ⁻¹' e.source)
  have hS : IsOpen S := hκs'.continuousOn.isOpen_inter_preimage ho
    (e.open_source.preimage continuous_snd)
  have hSb : ∀ x ∈ S, x ∈ (𝓡∂ (k + 2 + 1)).boundary X →
      ∃ c y, y ∈ e.source ∧ κ ((0, c), y) = x := by
    rintro _ ⟨⟨⟨⟨t, c⟩, y⟩, hq, rfl⟩, hy⟩ hx
    obtain rfl : t = 0 := (hb _ hq).1 hx
    rw [mem_preimage, hκ' _ hq] at hy
    exact ⟨c, y, hy, rfl⟩
  let f : (𝓡∂ (k + 2 + 1)).boundary X → EuclideanSpace ℝ (Fin (k + 2)) := fun x ↦
    (coneSplit k ((κ' x).1, e (κ' x).2)).2
  let r : EuclideanSpace ℝ (Fin (k + 2)) → (ℝ × ℂ) × EuclideanSpace ℝ (Fin k) := fun u ↦
    (coneSplit k).symm (0, u)
  have hr0 : ∀ u, (r u).1.1 = 0 := fun u ↦ rfl
  have hr : ContDiff ℝ ∞ r :=
    (coneSplit k).symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hrf : ∀ c y, r (coneSplit k ((0, c), y)).2 = ((0, c), y) := fun c y ↦ by
    change (coneSplit k).symm (0, (coneSplit k ((0, c), y)).2) = _
    rw [ContinuousLinearEquiv.symm_apply_eq]
    exact Prod.ext rfl rfl
  have hfr : ∀ u, (coneSplit k (r u)).2 = u := fun u ↦ by
    change (coneSplit k ((coneSplit k).symm (0, u))).2 = u
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hbd : ∀ u, κ ((r u).1, e.symm (r u).2) ∈ (𝓡∂ (k + 2 + 1)).boundary X := fun u ↦
    (hb _ (hr0 u).ge).2 (hr0 u)
  let g : EuclideanSpace ℝ (Fin (k + 2)) → (𝓡∂ (k + 2 + 1)).boundary X := fun u ↦ ⟨_, hbd u⟩
  let Φ : PartialDiffeomorph (𝓡 (k + 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2)))
      ((𝓡∂ (k + 2 + 1)).boundary X) (EuclideanSpace ℝ (Fin (k + 2))) ∞ :=
    { toFun := f
      invFun := g
      source := Subtype.val ⁻¹' S
      target := {u | (r u).2 ∈ e.target}
      map_source' := fun x hx ↦ by
        obtain ⟨c, y, hy, hcy⟩ := hSb x hx x.2
        change (r (coneSplit k ((κ' x).1, e (κ' x).2)).2).2 ∈ e.target
        rw [← hcy, hκ' _ le_rfl, hrf]
        exact e.map_source hy
      map_target' := fun u hu ↦ by
        refine ⟨⟨_, (hr0 u).ge, rfl⟩, ?_⟩
        change (κ' (κ ((r u).1, e.symm (r u).2))).2 ∈ e.source
        rw [hκ' _ (hr0 u).ge]
        exact e.map_target hu
      left_inv' := fun x hx ↦ by
        obtain ⟨c, y, hy, hcy⟩ := hSb x hx x.2
        refine Subtype.ext ?_
        change κ ((r (coneSplit k ((κ' x).1, e (κ' x).2)).2).1,
          e.symm (r (coneSplit k ((κ' x).1, e (κ' x).2)).2).2) = x
        rw [← hcy, hκ' _ le_rfl, hrf, e.left_inv hy]
      right_inv' := fun u hu ↦ by
        change (coneSplit k ((κ' (κ ((r u).1, e.symm (r u).2))).1,
          e (κ' (κ ((r u).1, e.symm (r u).2))).2)).2 = u
        rw [hκ' _ (hr0 u).ge]
        change (coneSplit k ((r u).1, e (e.symm (r u).2))).2 = u
        rw [e.right_inv hu]
        exact hfr u
      open_source := hS.preimage continuous_subtype_val
      open_target := e.open_target.preimage (continuous_snd.comp hr.continuous)
      contMDiffOn_toFun := by
        have h1 : ContMDiffOn (𝓡 (k + 2)) (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) ∞
            (fun x : (𝓡∂ (k + 2 + 1)).boundary X ↦ κ' x) (Subtype.val ⁻¹' S) :=
          hκs'.comp (isSmoothEmbedding_subtypeVal_boundary (n := k + 2) (k := ∞)
            X).contMDiff.contMDiffOn fun x hx ↦ hx.1
        refine (contDiff_snd.comp (coneSplit k).contDiff).contMDiff.comp_contMDiffOn
          ((contMDiff_fst.comp_contMDiffOn h1).prodMk_space ?_)
        exact (contMDiffOn_of_mem_maximalAtlas he).comp (contMDiff_snd.comp_contMDiffOn h1)
          fun x hx ↦ hx.2
      contMDiffOn_invFun := fun u hu ↦ by
        refine contMDiffWithinAt_iff_comp_subtypeVal_boundary.2 ?_
        refine (hκs _ (hr0 u).ge).comp (t := {q : (ℝ × ℂ) × N | 0 ≤ q.1.1}) u ?_
          fun u _ ↦ (hr0 u).ge
        refine ((contDiff_fst.comp hr).contMDiff.contMDiffAt.contMDiffWithinAt).prodMk ?_
        exact ((contMDiffOn_symm_of_mem_maximalAtlas he).comp
          (contDiff_snd.comp hr).contMDiff.contMDiffOn fun u hu ↦ hu) u hu }
  have hzS : (z : X) ∈ S := by
    rw [← hy₀]
    refine ⟨⟨_, (le_rfl : (0 : ℝ) ≤ 0), rfl⟩, ?_⟩
    rw [mem_preimage, hκ' _ le_rfl]
    exact mem_chart_source _ y₀
  let pr : EuclideanSpace ℝ (Fin (k + 2)) →ₗ[ℝ] ℂ :=
    (LinearMap.snd ℝ ℝ ℂ).comp ((LinearMap.fst ℝ (ℝ × ℂ) (EuclideanSpace ℝ (Fin k))).comp
      ((coneSplit k).symm.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ ℝ _)))
  have hpr : ∀ u, pr u = (r u).1.2 := fun u ↦ rfl
  refine ⟨f, LinearMap.ker pr, Φ.isLocalDiffeomorphAt _ _ _ hzS, ?_, ?_⟩
  · have h1 : LinearMap.range pr = ⊤ := LinearMap.range_eq_top.2 fun c ↦
      ⟨(coneSplit k ((0, c), 0)).2, by rw [hpr, hrf]⟩
    have h2 := pr.finrank_range_add_finrank_ker
    rw [h1, finrank_top, Complex.finrank_real_complex, finrank_euclideanSpace_fin] at h2
    omega
  · filter_upwards [(hS.preimage continuous_subtype_val).mem_nhds hzS] with x hx
    obtain ⟨c, y, hy, hcy⟩ := hSb x hx x.2
    rw [LinearMap.mem_ker, hpr]
    change x ∈ Z ↔ (r (coneSplit k ((κ' x).1, e (κ' x).2)).2).1.2 = 0
    rw [← hcy, hκ' _ le_rfl, hrf]
    constructor
    · intro hxZ
      obtain ⟨y', hy'⟩ : (x : X) ∈ range (fun y ↦ κ (0, y)) := hZ ▸ ⟨x, hxZ, rfl⟩
      have h1 := congrArg κ' (hcy.trans hy'.symm)
      rw [hκ' _ le_rfl, hκ' _ le_rfl] at h1
      exact congrArg (fun q : (ℝ × ℂ) × N ↦ q.1.2) h1
    · rintro (rfl : c = 0)
      obtain ⟨x', hx', hxx'⟩ : (x : X) ∈ Subtype.val '' Z := hZ ▸ ⟨y, hcy⟩
      exact Subtype.ext hxx' ▸ hx'

end Tube

end TopComb
