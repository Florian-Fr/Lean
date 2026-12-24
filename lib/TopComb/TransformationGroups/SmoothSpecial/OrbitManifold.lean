module

public import TopComb.TransformationGroups.SmoothSpecial.NormalForm
public import TopComb.TransformationGroups.SmoothSpecial.OrbitCharts
public import TauCeti.Geometry.Manifold.Boundary.Basic
public import TauCeti.Geometry.Manifold.Boundary.Model
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The orbit space of a special `G`-manifold

The orbit space of a special `G`-manifold is a smooth manifold with boundary (G. E. Bredon,
*Introduction to Compact Transformation Groups*, Academic Press, 1972, Section VI.6, p. 327): there
is a structure of a smooth manifold with boundary on `M/G`, necessarily unique, whose smooth
functions are the functions with smooth composite `M → M/G → ℝ`.

* `TopComb.IsProductSlice.isOrbitChart_boundary`, `TopComb.IsProductSlice.isOrbitChart_interior`:
  the charts given by the slices;
* `TopComb.IsSpecialManifold.exists_isSmoothOrbitMap`: the smooth structure of `M/G`;
* `TopComb.IsSpecialManifold.isBoundaryPoint_iff`: the boundary consists of the singular orbits;
* `TopComb.exists_smoothParam_boundary`, `TopComb.exists_smoothParam_interior`: parametrizations of
  small open subsets of a manifold with boundary.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Module Filter

open scoped ContDiff Manifold

namespace TopComb

open Whitney TauCeti

/-! ### Coordinates of the model half-space -/

section Model

variable {m : ℕ}

/-- The coordinates `(z₀, (z₁, …, zₘ))` of the points of `ℝᵐ⁺¹`. -/
def splitFirst (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin m) :=
  (euclideanHalfSpaceBoundaryNormalEquiv m).symm.trans (ContinuousLinearEquiv.prodComm ℝ _ _)

theorem splitFirst_symm_apply (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    (splitFirst m).symm p = euclideanHalfSpaceBoundaryNormalEquiv m (p.2, p.1) :=
  rfl

@[simp]
theorem splitFirst_symm_apply_zero (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    (splitFirst m).symm p 0 = p.1 := by
  rw [splitFirst_symm_apply, euclideanHalfSpaceBoundaryNormalEquiv_apply_zero]

@[simp]
theorem splitFirst_apply_fst (z : EuclideanSpace ℝ (Fin (m + 1))) : (splitFirst m z).1 = z 0 := by
  conv_rhs => rw [← (splitFirst m).symm_apply_apply z, splitFirst_symm_apply_zero]

/-- The point `(t, y)` of `ℝ₊ × ℝᵐ` as a point of the model half-space; for `t < 0` the point
`(0, y)`. -/
def halfSpacePoint (p : ℝ × EuclideanSpace ℝ (Fin m)) : EuclideanHalfSpace (m + 1) :=
  ⟨(splitFirst m).symm (max p.1 0, p.2), by simp⟩

theorem continuous_halfSpacePoint : Continuous (halfSpacePoint (m := m)) :=
  Continuous.subtype_mk ((splitFirst m).symm.continuous.comp
    ((continuous_fst.max continuous_const).prodMk continuous_snd)) _

theorem coe_halfSpacePoint {p : ℝ × EuclideanSpace ℝ (Fin m)} (hp : 0 ≤ p.1) :
    (𝓡∂ (m + 1)) (halfSpacePoint p) = (splitFirst m).symm p := by
  change (splitFirst m).symm (max p.1 0, p.2) = _
  rw [max_eq_left hp]

theorem splitFirst_halfSpacePoint {p : ℝ × EuclideanSpace ℝ (Fin m)} (hp : 0 ≤ p.1) :
    splitFirst m ((𝓡∂ (m + 1)) (halfSpacePoint p)) = p := by
  rw [coe_halfSpacePoint hp, ContinuousLinearEquiv.apply_symm_apply]

theorem splitFirst_nonneg (z : EuclideanHalfSpace (m + 1)) :
    0 ≤ (splitFirst m ((𝓡∂ (m + 1)) z)).1 := by
  rw [splitFirst_apply_fst]
  exact z.2

theorem halfSpacePoint_splitFirst (z : EuclideanHalfSpace (m + 1)) :
    halfSpacePoint (splitFirst m ((𝓡∂ (m + 1)) z)) = z := by
  refine Subtype.ext ?_
  have h := coe_halfSpacePoint (splitFirst_nonneg z)
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  exact h

theorem contMDiff_splitFirst : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞
    (fun z ↦ splitFirst m ((𝓡∂ (m + 1)) z)) :=
  (splitFirst m).contDiff.contMDiff.comp (𝓡∂ (m + 1)).contMDiff

end Model

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {K : Subgroup G} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [DistribMulAction K V] {X : Type*} [TopologicalSpace X] {φ : M → X} {m : ℕ}

namespace IsProductSlice

/-- **The orbit chart at a singular orbit.** The coordinates of the orbit of `σ(v, y)` are
`(‖v‖², y)`. -/
theorem isOrbitChart_boundary [Nontrivial V]
    {σ : V × EuclideanSpace ℝ (Fin m) → M}
    (hnorm : ∀ (k : K) (v : V), ‖k • v‖ = ‖v‖) (htrans : ∀ v w : V, ‖v‖ = ‖w‖ → ∃ k : K, k • v = w)
    (h : IsProductSlice I IM K σ) (hφ : IsOrbitMap G φ) :
    ∃ e : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1)),
      e.source = range (φ ∘ σ) ∧ e.target = univ ∧ IsOrbitSpaceChart IM (𝓡∂ (m + 1)) φ e ∧
      ∀ v y, e (φ (σ (v, y))) = halfSpacePoint (‖v‖ ^ 2, y) := by
  obtain ⟨τ, hτ, hτσ⟩ := h.exists_coordinate_of_isOrbitMap hφ (θ := normSqMap) contDiff_normSqMap
    fun k v y ↦ by simp only [normSqMap, hnorm]
  obtain ⟨e, he⟩ := exists_norm_eq V zero_le_one
  have hsrc : IsOpen (range (φ ∘ σ)) := h.isOpen_range hφ
  have horb : ∀ (v : V) (y : EuclideanSpace ℝ (Fin m)),
      φ (σ (√(‖v‖ ^ 2) • e, y)) = φ (σ (v, y)) := fun v y ↦ by
    obtain ⟨k, hk⟩ := htrans v (√(‖v‖ ^ 2) • e) (by
      rw [Real.sqrt_sq (norm_nonneg _), norm_smul, he, mul_one, norm_norm])
    rw [← hk, h.smul, hφ.map_smul]
  let ι : ℝ × EuclideanSpace ℝ (Fin m) → V × EuclideanSpace ℝ (Fin m) :=
    fun p ↦ (√p.1 • e, p.2)
  have hι : Continuous ι :=
    ((Real.continuous_sqrt.comp continuous_fst).smul continuous_const).prodMk continuous_snd
  have hιn : ∀ p : ℝ × EuclideanSpace ℝ (Fin m), 0 ≤ p.1 → normSqMap (ι p) = p := fun p hp ↦ by
    refine Prod.ext ?_ rfl
    change ‖√p.1 • e‖ ^ 2 = p.1
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp]
  have hφσι : Continuous fun p ↦ φ (σ (ι p)) :=
    hφ.continuous.comp (h.contMDiff.continuous.comp hι)
  let z : EuclideanHalfSpace (m + 1) → ℝ × EuclideanSpace ℝ (Fin m) :=
    fun w ↦ splitFirst m ((𝓡∂ (m + 1)) w)
  have hz : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞ z := contMDiff_splitFirst
  have hτn : ∀ q, 0 ≤ (τ (φ (σ q))).1 := fun q ↦ by
    rw [hτσ]
    exact normSqMap_nonneg q
  let c : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1)) :=
    { toFun := fun x ↦ halfSpacePoint (τ x)
      invFun := fun w ↦ φ (σ (ι (z w)))
      source := range (φ ∘ σ)
      target := univ
      map_source' := fun x _ ↦ mem_univ _
      map_target' := fun w _ ↦ ⟨ι (z w), rfl⟩
      left_inv' := by
        rintro _ ⟨⟨v, y⟩, rfl⟩
        change φ (σ (ι (splitFirst m ((𝓡∂ (m + 1)) (halfSpacePoint (τ (φ (σ (v, y))))))))) = _
        rw [splitFirst_halfSpacePoint (hτn _), hτσ]
        exact horb v y
      right_inv' := fun w _ ↦ by
        rw [hτσ, hιn _ (splitFirst_nonneg w)]
        exact halfSpacePoint_splitFirst w
      open_source := hsrc
      open_target := isOpen_univ
      continuousOn_toFun := by
        refine continuous_halfSpacePoint.comp_continuousOn fun x hx ↦ ?_
        obtain ⟨p, rfl⟩ := hφ.surjective x
        refine ContinuousAt.continuousWithinAt ?_
        refine (hφ.isOpenQuotientMap.continuousAt_comp_iff).1 ?_
        exact hτ.continuousOn.continuousAt ((hsrc.preimage hφ.continuous).mem_nhds hx)
      continuousOn_invFun := (hφσι.comp hz.continuous).continuousOn }
  refine ⟨c, rfl, rfl, ⟨?_, fun U hU f hf ↦ ?_⟩, fun v y ↦ congrArg halfSpacePoint (hτσ _)⟩
  · refine ((splitFirst m).symm.contDiff.contMDiff.comp_contMDiffOn hτ).congr fun p hp ↦ ?_
    obtain ⟨q, hq⟩ := hp
    refine coe_halfSpacePoint ?_
    rw [← hq]
    exact hτn q
  · have hU' : IsOpen ((fun p ↦ φ (σ (ι p))) ⁻¹' U) := hU.preimage hφσι
    have h1 : SmoothOnHalf (fun p ↦ f (φ (σ (ι p)))) ((fun p ↦ φ (σ (ι p))) ⁻¹' U) := by
      rw [smoothOnHalf_iff_contDiffOn_comp (V := V) hU', ← contMDiffOn_iff_contDiffOn]
      have h2 : ContMDiffOn 𝓘(ℝ, V × EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, ℝ) ∞ ((f ∘ φ) ∘ σ)
          ((φ ∘ σ) ⁻¹' U) := hf.comp h.contMDiff.contMDiffOn fun q hq ↦ hq
      refine (h2.mono fun q hq ↦ ?_).congr fun q _ ↦ congrArg f (horb q.1 q.2)
      have h3 : φ (σ (ι (normSqMap q))) ∈ U := hq
      rwa [show φ (σ (ι (normSqMap q))) = φ (σ q) from horb q.1 q.2] at h3
    have h4 := (h1.contDiffOn hU').contMDiffOn.comp (hz.contMDiffOn (s := univ ∩ c.symm ⁻¹' U))
      fun w hw ↦ ⟨hw.2, splitFirst_nonneg w⟩
    exact h4

/-- **The orbit chart at a regular orbit.** The orbit space is the space `ℝᵐ⁺¹` of coordinates in
the slice, embedded into the interior of the model half-space by `(t, y) ↦ (eᵗ, y)`. -/
theorem isOrbitChart_interior [Subsingleton V] {σ : V × EuclideanSpace ℝ (Fin (m + 1)) → M}
    (h : IsProductSlice I IM K σ) (hφ : IsOrbitMap G φ) :
    ∃ e : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1)),
      e.source = range (φ ∘ σ) ∧ (∀ w ∈ e.target, 0 < w.1 0) ∧
        IsOrbitSpaceChart IM (𝓡∂ (m + 1)) φ e := by
  obtain ⟨τ, hτ, hτσ⟩ := h.exists_coordinate_of_isOrbitMap hφ
    (θ := fun q ↦ splitFirst m q.2) ((splitFirst m).contDiff.comp contDiff_snd) fun k v y ↦ rfl
  have hsrc : IsOpen (range (φ ∘ σ)) := h.isOpen_range hφ
  let z : EuclideanHalfSpace (m + 1) → ℝ × EuclideanSpace ℝ (Fin m) :=
    fun w ↦ splitFirst m ((𝓡∂ (m + 1)) w)
  have hz : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞ z := contMDiff_splitFirst
  let ι : ℝ × EuclideanSpace ℝ (Fin m) → V × EuclideanSpace ℝ (Fin (m + 1)) :=
    fun p ↦ (0, (splitFirst m).symm (Real.log p.1, p.2))
  have hι : ContDiffOn ℝ ∞ ι {p | 0 < p.1} := by
    refine contDiffOn_const.prodMk ((splitFirst m).symm.contDiff.comp_contDiffOn ?_)
    exact (contDiffOn_fst.log fun p hp ↦ (show (0 : ℝ) < p.1 from hp).ne').prodMk contDiffOn_snd
  let T : Set (EuclideanHalfSpace (m + 1)) := {w | 0 < (z w).1}
  have hT : IsOpen T := isOpen_lt continuous_const (continuous_fst.comp hz.continuous)
  have hισ : ContMDiffOn (𝓡∂ (m + 1)) IM ∞ (fun w ↦ σ (ι (z w))) T :=
    h.contMDiff.comp_contMDiffOn (hι.contMDiffOn.comp hz.contMDiffOn fun w hw ↦ hw)
  let δ : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin m) :=
    fun p ↦ (Real.exp p.1, p.2)
  have hδ : ContDiff ℝ ∞ δ := (Real.contDiff_exp.comp contDiff_fst).prodMk contDiff_snd
  have hδn : ∀ p, 0 < (δ p).1 := fun p ↦ Real.exp_pos _
  have hιδ : ∀ p, ι (δ p) = (0, (splitFirst m).symm p) := fun p ↦ by
    change ((0 : V), (splitFirst m).symm (Real.log (Real.exp p.1), p.2)) = _
    rw [Real.log_exp]
  let c : OpenPartialHomeomorph X (EuclideanHalfSpace (m + 1)) :=
    { toFun := fun x ↦ halfSpacePoint (δ (τ x))
      invFun := fun w ↦ φ (σ (ι (z w)))
      source := range (φ ∘ σ)
      target := T
      map_source' := fun x _ ↦ by
        change 0 < (splitFirst m ((𝓡∂ (m + 1)) (halfSpacePoint (δ (τ x))))).1
        rw [splitFirst_halfSpacePoint (hδn _).le]
        exact hδn _
      map_target' := fun w _ ↦ ⟨ι (z w), rfl⟩
      left_inv' := by
        rintro _ ⟨⟨v, y⟩, rfl⟩
        change φ (σ (ι (splitFirst m ((𝓡∂ (m + 1)) (halfSpacePoint (δ (τ (φ (σ (v, y)))))))))) = _
        rw [splitFirst_halfSpacePoint (hδn _).le, hτσ, Subsingleton.elim v 0,
          hιδ, ContinuousLinearEquiv.symm_apply_apply]
        rfl
      right_inv' := fun w hw ↦ by
        have h1 : δ (τ (φ (σ (ι (z w))))) = z w := by
          rw [hτσ]
          have hw' : 0 < (z w).1 := hw
          simp only [ι, δ, ContinuousLinearEquiv.apply_symm_apply, Real.exp_log hw']
        rw [h1]
        exact halfSpacePoint_splitFirst w
      open_source := hsrc
      open_target := hT
      continuousOn_toFun := by
        refine (continuous_halfSpacePoint.comp hδ.continuous).comp_continuousOn fun x hx ↦ ?_
        obtain ⟨p, rfl⟩ := hφ.surjective x
        refine ContinuousAt.continuousWithinAt ?_
        refine (hφ.isOpenQuotientMap.continuousAt_comp_iff).1 ?_
        exact hτ.continuousOn.continuousAt ((hsrc.preimage hφ.continuous).mem_nhds hx)
      continuousOn_invFun := hφ.continuous.comp_continuousOn hισ.continuousOn }
  refine ⟨c, rfl, fun w hw ↦ ?_, ⟨?_, fun U hU f hf ↦ ?_⟩⟩
  · have hw' : 0 < (splitFirst m ((𝓡∂ (m + 1)) w)).1 := hw
    rwa [splitFirst_apply_fst] at hw'
  · refine (((splitFirst m).symm.contDiff.comp hδ).contMDiff.comp_contMDiffOn hτ).congr
      fun p _ ↦ coe_halfSpacePoint (hδn _).le
  · exact hf.comp (hισ.mono inter_subset_left) fun w hw ↦ hw.2

end IsProductSlice

/-! ### Special manifolds -/

variable [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless] [CompactSpace G] [T2Space M]
  [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] [SecondCountableTopology M]

/-- **The orbit space of a special `G`-manifold is a smooth manifold with boundary** (Bredon,
*Introduction to Compact Transformation Groups*, Section VI.6, p. 327). If `φ : M → X` induces a
homeomorphism of `M/G` with `X`, then `X` has a structure of a smooth manifold with boundary such
that `φ` is a smooth orbit map. By `TopComb.IsSmoothOrbitMap.contMDiff_of_comp_eq` this structure is
unique. -/
theorem IsSpecialManifold.exists_isSmoothOrbitMap (hM : IsSpecialManifold I G IM M m)
    (hφ : IsOrbitMap G φ) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace (m + 1)) X,
      IsManifold (𝓡∂ (m + 1)) ∞ X ∧ IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ := by
  refine exists_isSmoothOrbitMap_of_isOrbitChart hφ fun b ↦ ?_
  obtain ⟨x, rfl⟩ := hφ.surjective b
  rcases hM x with hx | hx
  · let _ := orthogonalDistribMulAction (1 : stabilizer G x →* Matrix.orthogonalGroup (Fin 0) ℝ)
    obtain ⟨σ, hσ, hσx⟩ := hx.exists_isProductSlice (IM := IM)
    obtain ⟨e, he, -, heφ⟩ := hσ.isOrbitChart_interior hφ
    exact ⟨e, he ▸ ⟨(0, 0), congrArg φ hσx⟩, heφ⟩
  · obtain ⟨n, ρ, hρ, hn, ht, σ, hσ, hσx⟩ := hx.exists_isProductSlice
    let _ := orthogonalDistribMulAction ρ
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨e, he, -, heφ, -⟩ := hσ.isOrbitChart_boundary
      (fun l v ↦ norm_orthogonalOp_apply ρ l v) (fun v w hvw ↦ ht.exists_eq hvw) hφ
    exact ⟨e, he ▸ ⟨(0, 0), congrArg φ hσx⟩, heφ⟩

/-! ### The boundary of the orbit space -/

omit [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless] [CompactSpace G] [T2Space M]
  [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] [SecondCountableTopology M]
  [LieGroup I ∞ G] [ContMDiffSMul I IM ∞ G M] [TopologicalSpace G] [ChartedSpace HG G] in
/-- Orbit charts belong to the smooth structure. -/
theorem IsOrbitSpaceChart.mem_maximalAtlas {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [FiniteDimensional ℝ EX] {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
    [ChartedSpace HX X] [IsManifold IX ∞ X] (hφ : IsSmoothOrbitMap G IM IX φ)
    {e : OpenPartialHomeomorph X HX} (he : IsOrbitSpaceChart IM IX φ e) :
    e ∈ IsManifold.maximalAtlas IX ∞ X := by
  have hsm : ContMDiffOn IX IX ∞ e e.source := by
    have h1 := (hφ.contMDiffOn_iff_comp (f := IX ∘ e) e.open_source).2 he.smooth
    exact (IX.contMDiffOn_symm.comp h1 fun q _ ↦ mem_range_self _).congr
      fun q _ ↦ (IX.left_inv _).symm
  refine e.mem_maximalAtlas_of_contMDiffOn hsm fun w hw ↦ ?_
  let c := extChartAt IX (e.symm w)
  have hc : IsOpen c.source := isOpen_extChartAt_source (e.symm w)
  have h1 : ContMDiffOn IX 𝓘(ℝ, EX) ∞ (c ∘ e.symm) (e.target ∩ e.symm ⁻¹' c.source) := by
    rw [contMDiffOn_iff_forall_dual]
    intro l
    refine he.smooth_symm _ hc (l ∘ c) ((hφ.smooth_iff _ hc _).1 ?_)
    refine l.contDiff.contMDiff.comp_contMDiffOn ?_
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have h2 := (contMDiffOn_extChartAt_symm (I := IX) (n := ∞) (e.symm w)).comp h1 fun q hq ↦
    c.map_source hq.2
  refine ((h2.congr fun q hq ↦ ?_).contMDiffAt ?_).contMDiffWithinAt
  · exact (c.left_inv hq.2).symm
  · exact (e.continuousOn_symm.isOpen_inter_preimage e.open_target hc).mem_nhds
      ⟨hw, mem_extChartAt_source _⟩

variable [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M]
  [SecondCountableTopology M] in
/-- **The orbits of special singular points are boundary points.** -/
theorem IsSpecialOrbitPoint.isBoundaryPoint {x : M} (hx : IsSpecialOrbitPoint I G IM m x)
    (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ) : (𝓡∂ (m + 1)).IsBoundaryPoint (φ x) := by
  obtain ⟨n, ρ, hρ, hn, ht, σ, hσ, hσx⟩ := hx.exists_isProductSlice
  let _ := orthogonalDistribMulAction ρ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨e, he, -, heφ, hev⟩ := hσ.isOrbitChart_boundary
    (fun l v ↦ norm_orthogonalOp_apply ρ l v) (fun v w hvw ↦ ht.exists_eq hvw) hφ.toIsOrbitMap
  have h1 := hev 0 0
  rw [hσx] at h1
  rw [ModelWithCorners.isBoundaryPoint_iff_mem_frontier_range (k := ∞) (by simp)
    (heφ.mem_maximalAtlas hφ) (he ▸ ⟨(0, 0), congrArg φ hσx⟩), h1,
    frontier_range_modelWithCornersEuclideanHalfSpace, coe_halfSpacePoint (by simp)]
  change 0 = (splitFirst m).symm _ 0
  simp

/-- **The orbits of regular points are interior points.** -/
theorem IsRegularOrbitPoint.isInteriorPoint {x : M} (hx : IsRegularOrbitPoint I G EM m x)
    (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ) : (𝓡∂ (m + 1)).IsInteriorPoint (φ x) := by
  let _ := orthogonalDistribMulAction (1 : stabilizer G x →* Matrix.orthogonalGroup (Fin 0) ℝ)
  obtain ⟨σ, hσ, hσx⟩ := hx.exists_isProductSlice (IM := IM)
  obtain ⟨e, he, hpos, heφ⟩ := hσ.isOrbitChart_interior hφ.toIsOrbitMap
  have hmem : φ x ∈ e.source := he ▸ ⟨(0, 0), congrArg φ hσx⟩
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
    ModelWithCorners.isBoundaryPoint_iff_mem_frontier_range (k := ∞) (by simp)
    (heφ.mem_maximalAtlas hφ) hmem, frontier_range_modelWithCornersEuclideanHalfSpace]
  exact fun h ↦ (hpos _ (e.map_source hmem)).ne h

/-- **The boundary of the orbit space consists of the singular orbits** (Bredon, *Introduction to
Compact Transformation Groups*, Section VI.6, p. 327). -/
theorem IsSpecialManifold.isBoundaryPoint_iff (hM : IsSpecialManifold I G IM M m)
    (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ) (x : M) :
    (𝓡∂ (m + 1)).IsBoundaryPoint (φ x) ↔ IsSpecialOrbitPoint I G IM m x := by
  refine ⟨fun h ↦ (hM x).resolve_left fun h1 ↦ ?_, fun h ↦ h.isBoundaryPoint hφ⟩
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (h1.isInteriorPoint hφ) h

/-! ### Parametrizations of small open sets -/

/-- `t ↦ r t / √(1 + t²)` has the sign of `t`. -/
theorem univBall_zero_nonneg_iff {r : ℝ} (hr : 0 < r) (t : ℝ) :
    0 ≤ OpenPartialHomeomorph.univBall (0 : ℝ) r t ↔ 0 ≤ t := by
  have h1 : OpenPartialHomeomorph.univBall (0 : ℝ) r t = r * (√(1 + ‖t‖ ^ 2))⁻¹ * t := by
    rw [OpenPartialHomeomorph.univBall, dite_eq_left hr]
    simp [OpenPartialHomeomorph.univUnitBall, mul_assoc]
  have h2 : 0 < r * (√(1 + ‖t‖ ^ 2))⁻¹ := by positivity
  rw [h1, mul_nonneg_iff_of_pos_left h2]

/-- The parametrization given by a chart, restricted to a small open set. -/
theorem exists_smoothParam_chart (b : X) {W : Set X}
    (hW : IsOpen W) (hb : b ∈ W) :
    ∃ O : Set (ℝ × EuclideanSpace ℝ (Fin m)), IsOpen O ∧
      ∃ χ : SmoothParam (𝓡∂ (m + 1)) X (halfSpace (EuclideanSpace ℝ (Fin m)) ∩ O),
        χ.toFun '' (halfSpace _ ∩ O) ⊆ W ∧
          splitFirst m ((𝓡∂ (m + 1)) (chartAt (EuclideanHalfSpace (m + 1)) b b)) ∈ O ∧
          χ.toFun (splitFirst m ((𝓡∂ (m + 1)) (chartAt (EuclideanHalfSpace (m + 1)) b b))) = b := by
  let c := chartAt (EuclideanHalfSpace (m + 1)) b
  have hbc : b ∈ c.source := mem_chart_source _ b
  have hO : IsOpen (halfSpacePoint (m := m) ⁻¹' (c.target ∩ c.symm ⁻¹' W)) :=
    (c.continuousOn_symm.isOpen_inter_preimage c.open_target hW).preimage continuous_halfSpacePoint
  have himg : (fun p ↦ c.symm (halfSpacePoint p)) ''
      (halfSpace (EuclideanSpace ℝ (Fin m)) ∩ halfSpacePoint ⁻¹' (c.target ∩ c.symm ⁻¹' W)) =
        c.source ∩ W := by
    ext x
    constructor
    · rintro ⟨p, ⟨-, hp1, hp2⟩, rfl⟩
      exact ⟨c.map_target hp1, hp2⟩
    · rintro ⟨hx, hxW⟩
      refine ⟨splitFirst m ((𝓡∂ (m + 1)) (c x)), ⟨splitFirst_nonneg _, ?_⟩, ?_⟩
      · rw [mem_preimage, halfSpacePoint_splitFirst]
        refine ⟨c.map_source hx, ?_⟩
        rwa [mem_preimage, c.left_inv hx]
      · beta_reduce
        rw [halfSpacePoint_splitFirst, c.left_inv hx]
  have hhp : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) (𝓡∂ (m + 1)) ∞ halfSpacePoint
      (halfSpace (EuclideanSpace ℝ (Fin m))) := by
    refine ((𝓡∂ (m + 1)).contMDiffOn_symm.comp
      ((splitFirst m).symm.contDiff.contMDiff.contMDiffOn) fun p hp ↦ ?_).congr fun p hp ↦ ?_
    · rw [mem_preimage, ← coe_halfSpacePoint hp]
      exact mem_range_self _
    · rw [comp_apply, ← coe_halfSpacePoint hp]
      exact ((𝓡∂ (m + 1)).left_inv _).symm
  refine ⟨_, hO, ⟨fun p ↦ c.symm (halfSpacePoint p), fun x ↦ splitFirst m ((𝓡∂ (m + 1)) (c x)),
    himg ▸ c.open_source.inter hW, fun p hp ↦ ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · beta_reduce
    rw [c.right_inv hp.2.1, splitFirst_halfSpacePoint hp.1]
  · exact (contMDiffOn_chart_symm (I := 𝓡∂ (m + 1)) (x := b)).comp (hhp.mono inter_subset_left)
      fun p hp ↦ hp.2.1
  · rw [himg]
    exact contMDiff_splitFirst.comp_contMDiffOn
      ((contMDiffOn_chart (I := 𝓡∂ (m + 1)) (x := b)).mono inter_subset_left)
  · exact himg.subset.trans inter_subset_right
  · rw [mem_preimage, halfSpacePoint_splitFirst]
    refine ⟨c.map_source hbc, ?_⟩
    rwa [mem_preimage, c.left_inv hbc]
  · change c.symm (halfSpacePoint (splitFirst m ((𝓡∂ (m + 1)) (c b)))) = b
    rw [halfSpacePoint_splitFirst, c.left_inv hbc]

/-- **Parametrizations at boundary points.** Every neighbourhood of a boundary point `b` of an
`(m + 1)`-manifold contains an open neighbourhood parametrized by `ℝ₊ × ℝᵐ`, such that `(0, 0)`
corresponds to `b`. -/
theorem exists_smoothParam_boundary {b : X}
    (hb : (𝓡∂ (m + 1)).IsBoundaryPoint b) {W : Set X} (hW : W ∈ 𝓝 b) :
    ∃ χ : SmoothParam (𝓡∂ (m + 1)) X (halfSpace (EuclideanSpace ℝ (Fin m))),
      χ.toFun '' halfSpace _ ⊆ W ∧ χ.toFun (0, 0) = b := by
  obtain ⟨W', hW'W, hW', hbW'⟩ := mem_nhds_iff.1 hW
  obtain ⟨O, hO, χ, hχW, hbO, hχb⟩ := exists_smoothParam_chart (m := m) b hW' hbW'
  have h0 : (splitFirst m ((𝓡∂ (m + 1)) (chartAt (EuclideanHalfSpace (m + 1)) b b))).1 = 0 := by
    rw [splitFirst_apply_fst]
    rw [ModelWithCorners.isBoundaryPoint_iff_mem_frontier_range (k := ∞) (by simp)
      (IsManifold.chart_mem_maximalAtlas b) (mem_chart_source _ b),
      frontier_range_modelWithCornersEuclideanHalfSpace] at hb
    exact hb.symm
  set y₀ := (splitFirst m ((𝓡∂ (m + 1)) (chartAt (EuclideanHalfSpace (m + 1)) b b))).2
  have hp₀ : splitFirst m ((𝓡∂ (m + 1)) (chartAt (EuclideanHalfSpace (m + 1)) b b)) = (0, y₀) :=
    Prod.ext h0 rfl
  rw [hp₀] at hbO hχb
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO _ hbO
  rw [← ball_prod_same] at hrO
  let u := OpenPartialHomeomorph.univBall (0 : ℝ) r
  let w := OpenPartialHomeomorph.univBall y₀ r
  have hu : ∀ t, u t ∈ Metric.ball (0 : ℝ) r := fun t ↦ by
    rw [← OpenPartialHomeomorph.univBall_target 0 hr]
    exact u.map_source (by simp [u])
  have hw : ∀ y, w y ∈ Metric.ball y₀ r := fun y ↦ by
    rw [← OpenPartialHomeomorph.univBall_target y₀ hr]
    exact w.map_source (by simp [w])
  have hus : ∀ t, u.symm (u t) = t := fun t ↦ u.left_inv (by simp [u])
  have hws : ∀ y, w.symm (w y) = y := fun y ↦ w.left_inv (by simp [w])
  have hsu : ∀ t ∈ Metric.ball (0 : ℝ) r, u (u.symm t) = t := fun t ht ↦ u.right_inv (by
    rwa [OpenPartialHomeomorph.univBall_target 0 hr])
  have hsw : ∀ y ∈ Metric.ball y₀ r, w (w.symm y) = y := fun y hy ↦ w.right_inv (by
    rwa [OpenPartialHomeomorph.univBall_target y₀ hr])
  have himg : (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ (u p.1, w p.2)) ''
      halfSpace (EuclideanSpace ℝ (Fin m)) =
        (halfSpace (EuclideanSpace ℝ (Fin m)) ∩ O) ∩ Metric.ball (0 : ℝ) r ×ˢ Metric.ball y₀ r := by
    ext ⟨t, y⟩
    constructor
    · rintro ⟨⟨t', y'⟩, hp, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact ⟨⟨(univBall_zero_nonneg_iff hr t').2 hp, hrO ⟨hu _, hw _⟩⟩, hu _, hw _⟩
    · rintro ⟨⟨hp, -⟩, ht, hy⟩
      refine ⟨(u.symm t, w.symm y), ?_, Prod.ext (hsu t ht) (hsw y hy)⟩
      refine (univBall_zero_nonneg_iff hr _).1 ?_
      change 0 ≤ u (u.symm t)
      rw [hsu t ht]
      exact hp
  have hsm : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ (u.symm p.1, w.symm p.2))
      ((halfSpace (EuclideanSpace ℝ (Fin m)) ∩ O) ∩ Metric.ball (0 : ℝ) r ×ˢ Metric.ball y₀ r) :=
    ContDiffOn.prodMk
      (ContDiffOn.comp (g := u.symm) (t := Metric.ball 0 r)
        OpenPartialHomeomorph.contDiffOn_univBall_symm contDiffOn_fst fun p hp ↦ hp.2.1)
      (ContDiffOn.comp (g := w.symm) (t := Metric.ball y₀ r)
        OpenPartialHomeomorph.contDiffOn_univBall_symm contDiffOn_snd fun p hp ↦ hp.2.2)
  have hsm' : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ (u p.1, w p.2)) :=
    (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_fst).prodMk
      (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)
  let χ' := χ.comp (Metric.isOpen_ball.prod Metric.isOpen_ball)
    (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ (u p.1, w p.2))
    (fun p ↦ (u.symm p.1, w.symm p.2))
    hsm'.contDiffOn hsm himg fun p _ ↦ Prod.ext (hus _) (hws _)
  refine ⟨χ', ?_, ?_⟩
  · change (χ.toFun ∘ fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ (u p.1, w p.2)) '' _ ⊆ W
    rw [image_comp, himg]
    exact (image_mono inter_subset_left).trans (hχW.trans hW'W)
  · change χ.toFun (u 0, w 0) = b
    rw [OpenPartialHomeomorph.univBall_apply_zero, OpenPartialHomeomorph.univBall_apply_zero, hχb]

/-- **Parametrizations at interior points.** Every neighbourhood of an interior point `b` of an
`(m + 1)`-manifold contains an open neighbourhood parametrized by `ℝᵐ⁺¹`, such that `0` corresponds
to `b`. -/
theorem exists_smoothParam_interior {b : X}
    (hb : (𝓡∂ (m + 1)).IsInteriorPoint b) {W : Set X} (hW : W ∈ 𝓝 b) :
    ∃ χ : SmoothParam (𝓡∂ (m + 1)) X (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      χ.toFun '' univ ⊆ W ∧ χ.toFun 0 = b := by
  obtain ⟨W', hW'W, hW', hbW'⟩ := mem_nhds_iff.1 hW
  obtain ⟨O, hO, χ, hχW, hbO, hχb⟩ := exists_smoothParam_chart (m := m) b hW' hbW'
  set z₀ := (𝓡∂ (m + 1)) (chartAt (EuclideanHalfSpace (m + 1)) b b)
  have h0 : 0 < (splitFirst m z₀).1 := by
    refine lt_of_le_of_ne (splitFirst_nonneg _) fun h ↦ ?_
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
      ModelWithCorners.isBoundaryPoint_iff_mem_frontier_range (k := ∞) (by simp)
      (IsManifold.chart_mem_maximalAtlas b) (mem_chart_source _ b),
      frontier_range_modelWithCornersEuclideanHalfSpace] at hb
    refine hb ?_
    rw [splitFirst_apply_fst] at h
    exact h
  have hO' : IsOpen (splitFirst m ⁻¹' (O ∩ {p | 0 < p.1})) :=
    (hO.inter (isOpen_lt continuous_const continuous_fst)).preimage (splitFirst m).continuous
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO' z₀ ⟨hbO, h0⟩
  let w := OpenPartialHomeomorph.univBall z₀ r
  have hw : ∀ y, w y ∈ Metric.ball z₀ r := fun y ↦ by
    rw [← OpenPartialHomeomorph.univBall_target z₀ hr]
    exact w.map_source (by simp [w])
  have himg : (fun y ↦ splitFirst m (w y)) '' univ =
      (halfSpace (EuclideanSpace ℝ (Fin m)) ∩ O) ∩ (splitFirst m).symm ⁻¹' Metric.ball z₀ r := by
    ext p
    constructor
    · rintro ⟨y, -, rfl⟩
      have h1 : 0 < (splitFirst m (w y)).1 := (hrO (hw y)).2
      refine ⟨⟨h1.le, (hrO (hw y)).1⟩, ?_⟩
      rw [mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
      exact hw y
    · rintro ⟨-, hp⟩
      refine ⟨w.symm ((splitFirst m).symm p), mem_univ _, ?_⟩
      beta_reduce
      rw [w.right_inv (by rwa [OpenPartialHomeomorph.univBall_target z₀ hr]),
        ContinuousLinearEquiv.apply_symm_apply]
  let χ' := χ.comp (Metric.isOpen_ball.preimage (splitFirst m).symm.continuous)
    (fun y ↦ splitFirst m (w y)) (fun p ↦ w.symm ((splitFirst m).symm p))
    ((splitFirst m).contDiff.comp OpenPartialHomeomorph.contDiff_univBall).contDiffOn
    (OpenPartialHomeomorph.contDiffOn_univBall_symm.comp (splitFirst m).symm.contDiff.contDiffOn
      fun p hp ↦ hp.2)
    himg fun y _ ↦ by rw [ContinuousLinearEquiv.symm_apply_apply, w.left_inv (by simp [w])]
  refine ⟨χ', ?_, ?_⟩
  · change (χ.toFun ∘ fun y ↦ splitFirst m (w y)) '' _ ⊆ W
    rw [image_comp, himg]
    exact (image_mono inter_subset_left).trans (hχW.trans hW'W)
  · change χ.toFun (splitFirst m (w 0)) = b
    rw [OpenPartialHomeomorph.univBall_apply_zero, hχb]

end TopComb
