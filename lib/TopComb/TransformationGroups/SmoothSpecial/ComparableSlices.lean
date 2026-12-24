module

public import TopComb.TransformationGroups.SmoothSpecial.SliceLine
public import TopComb.TransformationGroups.SmoothSpecial.OrbitManifold
public import TauCeti.Geometry.Manifold.Boundary.Basic

/-!
# Smoothing of equivariant maps between special `G`-manifolds

Let `φ : M → X` and `ψ : N → X` be smooth special `G`-manifolds over the manifold `X` with boundary.
The manifolds are *comparable* (`TopComb.HasComparableSlices`) if over every boundary point of `X`
they have slices for the same representation `ρ : K → O(n)`, such that the group `N(H) ∩ N(K)` acts
linearly for `ρ` (`TopComb.HasLinearSphereConjugations`), and if they have the same orbits over the
interior points. Then equivariant maps `M → N` over `X` can be smoothed near a closed subset of `X`,
relative to a closed subset near which they are smooth
(`TopComb.HasComparableSlices.exists_isSmoothNear`), and the same holds for equivariant maps
`M × ℝ → N × ℝ` over `X × ℝ` (Section VI.6 of G. E. Bredon, *Introduction to Compact
Transformation Groups*, Academic Press, 1972).
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Filter TauCeti

open scoped ContDiff Manifold

namespace TopComb

/-! ### The linearity condition -/

section Linearity

variable {G : Type*} [Group G] {K : Subgroup G} {n : ℕ}

/-- **The condition on the representation** (Bredon, *Introduction to Compact Transformation
Groups*, Section VI.6, p. 326). For a unit vector `v₀ ∈ ℝⁿ` with isotropy group `H = K_{v₀}` and for
every `s ∈ N(H) ∩ N(K)` the map `ρ(k) v₀ ↦ ρ(s⁻¹ k s) v₀` of the unit sphere is linear. -/
def HasLinearSphereConjugations (ρ : K →* Matrix.orthogonalGroup (Fin n) ℝ) : Prop :=
  ∃ v₀ : EuclideanSpace ℝ (Fin n), ‖v₀‖ = 1 ∧
    letI := orthogonalDistribMulAction ρ
    HasLinearConjugations K ((stabilizer K v₀).map K.subtype) v₀

variable [TopologicalSpace G]

/-- A transitive orthogonal representation with a unit vector `v₀`. -/
theorem IsSphereTransitive.isSphereRep {ρ : K →* Matrix.orthogonalGroup (Fin n) ℝ}
    (h : IsSphereTransitive ρ) (hK : IsClosed (K : Set G)) {v₀ : EuclideanSpace ℝ (Fin n)}
    (hv₀ : ‖v₀‖ = 1) :
    letI := orthogonalDistribMulAction ρ
    IsSphereRep K ((stabilizer K v₀).map K.subtype) v₀ :=
  letI := orthogonalDistribMulAction ρ
  { isClosed := hK
    norm_smul := fun k v ↦ norm_orthogonalOp_apply ρ k v
    norm_eq_one := hv₀
    exists_smul_eq := fun u hu ↦ h v₀ u hv₀ hu
    smul_eq_iff := fun k ↦ by
      refine ⟨fun h ↦ ⟨k, h, rfl⟩, ?_⟩
      rintro ⟨k', hk', hkk'⟩
      rwa [← Subtype.ext hkk']
    le := Subgroup.map_subtype_le _ }

end Linearity

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [MulAction G N] [ContMDiffSMul I IN ∞ G N]
  {X : Type*} [TopologicalSpace X] {φ : M → X} {ψ : N → X} {m : ℕ}

variable (I G IM IN) in
/-- **A common slice** of `M` at `x` and of `N` at `x'`: both have product slices for the group
`K = G_x` and the same transitive representation `ρ : K → O(n)`, `n ≥ 1`, and `ρ` satisfies the
condition `TopComb.HasLinearSphereConjugations`. -/
def HasCommonSlice (m : ℕ) (x : M) (x' : N) : Prop :=
  ∃ (n : ℕ) (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin n) ℝ),
    Continuous ρ ∧ 0 < n ∧ IsSphereTransitive ρ ∧ HasLinearSphereConjugations ρ ∧
      letI := orthogonalDistribMulAction ρ
      (∃ σ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → M,
        IsProductSlice I IM (stabilizer G x) σ ∧ σ (0, 0) = x) ∧
      ∃ σ' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → N,
        IsProductSlice I IN (stabilizer G x) σ' ∧ σ' (0, 0) = x'

variable [FiniteDimensional ℝ EG] [T2Space G]

omit [ContMDiffSMul I IM ∞ G M] [ContMDiffSMul I IN ∞ G N] in
variable (I G IM IN φ ψ) in
/-- **Comparable special `G`-manifolds over `X`.** For every point `x` of `M` there is a point `x'`
of `N` over the same point of `X` such that both points are regular with the same isotropy group, or
they have a common slice. -/
def HasComparableSlices (m : ℕ) : Prop :=
  ∀ x : M, ∃ x' : N, ψ x' = φ x ∧
    ((IsRegularOrbitPoint I G EM m x ∧ IsRegularOrbitPoint I G EN m x' ∧
      stabilizer G x' = stabilizer G x) ∨ HasCommonSlice I G IM IN m x x')

variable [I.Boundaryless] [CompactSpace G] [T2Space M]
  [T2Space N]

omit [LieGroup I ∞ G] [ContMDiffSMul I IM ∞ G M] [FiniteDimensional ℝ EG] [T2Space G]
  [I.Boundaryless]
  [CompactSpace G] [T2Space M] in
theorem IsProductSlice.congr_subgroup {K K' : Subgroup G} (h : K' = K) {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : EuclideanSpace ℝ (Fin n) × E → M}
    (hσ : letI := orthogonalDistribMulAction (1 : K' →* Matrix.orthogonalGroup (Fin n) ℝ)
      IsProductSlice I IM K' σ) :
    letI := orthogonalDistribMulAction (1 : K →* Matrix.orthogonalGroup (Fin n) ℝ)
    IsProductSlice I IM K σ := by
  subst h
  exact hσ

variable [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M]
  [SecondCountableTopology M] [FiniteDimensional ℝ EN] [IN.Boundaryless] [IsManifold IN ∞ N]
  [SecondCountableTopology N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X] [T2Space X]

omit [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless] [CompactSpace G] [T2Space M]
  [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] [SecondCountableTopology M]
  [T2Space X] in
/-- The boundary points in the coordinates of a slice at a singular orbit are the points of
`0 × ℝᵐ`. -/
theorem IsProductSlice.isBoundaryPoint_iff {K : Subgroup G} {n : ℕ}
    {ρ : K →* Matrix.orthogonalGroup (Fin n) ℝ} (hn : 0 < n) (ht : IsSphereTransitive ρ)
    {σ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → M}
    (hσ : letI := orthogonalDistribMulAction ρ; IsProductSlice I IM K σ)
    (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ) (v : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    (𝓡∂ (m + 1)).IsBoundaryPoint (φ (σ (v, y))) ↔ v = 0 := by
  let _ := orthogonalDistribMulAction ρ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨e, hes, -, he, heσ⟩ := hσ.isOrbitChart_boundary
    (fun l v ↦ norm_orthogonalOp_apply ρ l v) (fun v w hvw ↦ ht.exists_eq hvw) hφ.toIsOrbitMap
  have hmem := he.mem_maximalAtlas hφ
  rw [ModelWithCorners.isBoundaryPoint_iff_mem_frontier_range (k := ∞) (by simp) hmem
    (by rw [hes]; exact mem_range_self (v, y)), heσ,
    frontier_range_modelWithCornersEuclideanHalfSpace, coe_halfSpacePoint (sq_nonneg _)]
  change 0 = (splitFirst m).symm _ 0 ↔ _
  rw [splitFirst_symm_apply_zero, eq_comm]
  simp

omit [T2Space X] in
/-- **Slices with the same coordinates.** Comparable special manifolds `M` and `N` over `X` have, at
every point `b` of `X`, product slices `σ` and `σ'` for the same representation `ρ : K → O(n)` and
with the same coordinates in `X`. Here `n = 0`, or `ρ` is transitive on the unit sphere and
satisfies the condition of linearity. If `b` is a boundary point, only the points `σ(0, y)` lie over
the boundary. -/
theorem HasComparableSlices.exists_slices (h : HasComparableSlices I G IM IN φ ψ m)
    (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ) (hψ : IsSmoothOrbitMap G IN (𝓡∂ (m + 1)) ψ)
    (b : X) : ∃ (K : Subgroup G) (n d : ℕ) (ρ : K →* Matrix.orthogonalGroup (Fin n) ℝ),
      IsClosed (K : Set G) ∧ Continuous ρ ∧
        (n = 0 ∨ IsSphereTransitive ρ ∧ HasLinearSphereConjugations ρ) ∧
        letI := orthogonalDistribMulAction ρ
        ∃ (σ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) → M)
          (σ' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) → N),
          IsProductSlice I IM K σ ∧ IsProductSlice I IN K σ' ∧ (∀ q, ψ (σ' q) = φ (σ q)) ∧
          φ (σ (0, 0)) = b ∧ ∀ v y, ((𝓡∂ (m + 1)).IsBoundaryPoint b →
            (𝓡∂ (m + 1)).IsBoundaryPoint (φ (σ (v, y)))) → v = 0 := by
  obtain ⟨x, rfl⟩ := hφ.surjective b
  have hK := isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x
  obtain ⟨x', hx', ⟨hx, hxN, hxx'⟩ | ⟨n, ρ, hρ, hn, ht, hlin, ⟨σ₀, hσ₀, hσ₀x⟩, σ₀', hσ₀', hσ₀x'⟩⟩ :=
    (show ∀ x : M, _ from h) x
  · have hint := hx.isInteriorPoint hφ
    obtain ⟨W, hW, hxW, hWχ⟩ := hx.exists_normalForm hφ
    obtain ⟨W', hW', hxW', hWχ'⟩ := hxN.exists_normalForm hψ
    rw [hx'] at hxW'
    obtain ⟨χ, hχW, hχ0⟩ := exists_smoothParam_interior hint ((hW.inter hW').mem_nhds ⟨hxW, hxW'⟩)
    obtain ⟨σ, hσ, hσχ, hσx⟩ := hWχ χ (hχW.trans inter_subset_left)
    obtain ⟨σ', hσ', hσχ', -⟩ := hWχ' χ (hχW.trans inter_subset_right)
    exact ⟨stabilizer G x, 0, m + 1, 1, hK, continuous_const, Or.inl rfl, σ, σ', hσ,
      hσ'.congr_subgroup hxx', fun q ↦ by rw [hσχ' q.1 q.2, hσχ q.1 q.2], by rw [hσx 0 hχ0],
      fun v y _ ↦ Subsingleton.elim _ _⟩
  · have hb : (𝓡∂ (m + 1)).IsBoundaryPoint (φ x) := by
      rw [← hσ₀x]
      exact (hσ₀.isBoundaryPoint_iff hn ht hφ 0 0).2 rfl
    obtain ⟨W, hW, hxW, hWχ⟩ := hσ₀.exists_normalForm hn ht hσ₀x hφ
    obtain ⟨W', hW', hxW', hWχ'⟩ := hσ₀'.exists_normalForm hn ht hσ₀x' hψ
    rw [hx'] at hxW'
    obtain ⟨χ, hχW, hχ0⟩ := exists_smoothParam_boundary hb ((hW.inter hW').mem_nhds ⟨hxW, hxW'⟩)
    obtain ⟨σ, hσ, hσχ, hσx⟩ := hWχ χ (hχW.trans inter_subset_left)
    obtain ⟨σ', hσ', hσχ', -⟩ := hWχ' χ (hχW.trans inter_subset_right)
    exact ⟨stabilizer G x, n, m, ρ, hK, hρ, Or.inr ⟨ht, hlin⟩, σ, σ', hσ, hσ',
      fun q ↦ by rw [hσχ' q.1 q.2, hσχ q.1 q.2], by rw [hσx 0 hχ0],
      fun v y hvy ↦ (hσ.isBoundaryPoint_iff hn ht hφ v y).1 (hvy hb)⟩

/-- **Local smoothing near the points of the orbit space**, for comparable special manifolds: near
interior points without a restriction, and near boundary points relative to the boundary; over `X`
and over `X × ℝ`. -/
theorem HasComparableSlices.isLocallySmoothable (h : HasComparableSlices I G IM IN φ ψ m)
    (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ) (hψ : IsSmoothOrbitMap G IN (𝓡∂ (m + 1)) ψ)
    (b : X) :
    IsLocallySmoothable G IM IN φ ψ
        {x | (𝓡∂ (m + 1)).IsBoundaryPoint b → (𝓡∂ (m + 1)).IsBoundaryPoint x} b ∧
      letI := trivialMulActionReal G
      ∀ t : ℝ, IsLocallySmoothable G (IM.prod 𝓘(ℝ, ℝ)) (IN.prod 𝓘(ℝ, ℝ)) (Prod.map φ (id : ℝ → ℝ))
        (Prod.map ψ (id : ℝ → ℝ))
        ({x | (𝓡∂ (m + 1)).IsBoundaryPoint b → (𝓡∂ (m + 1)).IsBoundaryPoint x} ×ˢ univ) (b, t) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G N := ContMDiffSMul.continuousSMul (I := I) (I' := IN) ∞
  obtain ⟨K, n, d, ρ, hK, hρ, hn, σ, σ', hσ, hσ', hσσ', hσb, hbd⟩ := h.exists_slices hφ hψ b
  let _ := orthogonalDistribMulAction ρ
  have := smulCommClass_orthogonalDistribMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  have hV : Subsingleton (EuclideanSpace ℝ (Fin n)) ∨ ∃ (H : Subgroup G)
      (v₀ : EuclideanSpace ℝ (Fin n)), IsSphereRep K H v₀ ∧ HasLinearConjugations K H v₀ := by
    rcases hn with rfl | ⟨ht, v₀, hv₀, hlin⟩
    · exact Or.inl inferInstance
    · exact Or.inr ⟨_, v₀, ht.isSphereRep hK hv₀, hlin⟩
  have h1 := hσ.isLocallySmoothable_and_line hK hσ' hφ.toIsOrbitMap hψ.toIsOrbitMap hσσ' hV
    (T := {y : X | (𝓡∂ (m + 1)).IsBoundaryPoint b → (𝓡∂ (m + 1)).IsBoundaryPoint y}) hbd 0
  rwa [hσb] at h1

/-! ### Smoothing of equivariant maps -/

omit [LieGroup I ∞ G] [ChartedSpace HG G] [ContMDiffSMul I IM ∞ G M] [ChartedSpace HM M]
  [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless] [CompactSpace G] [T2Space M]
  [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M]
  [IsManifold (𝓡∂ (m + 1)) ∞ X] [T2Space X] [TopologicalSpace G] in
include m in
/-- The orbit space is locally compact and `σ`-compact. -/
theorem IsOrbitMap.sigmaCompactSpace (hφ : IsOrbitMap G φ) :
    LocallyCompactSpace X ∧ SigmaCompactSpace X := by
  have h0 : LocallyCompactSpace (EuclideanHalfSpace (m + 1)) := (𝓡∂ (m + 1)).locallyCompactSpace
  have h1 : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace (m + 1)) X
  have h2 : SecondCountableTopology X :=
    hφ.isOpenQuotientMap.secondCountableTopology
  exact ⟨h1, inferInstance⟩

/-- **Smoothing of equivariant maps over `X`.** Let `M` and `N` be comparable special `G`-manifolds
over `X`, let `h : M → N` be an equivariant map over `X` that is smooth near the closed set
`C ⊆ X`, and let `W` be an open neighbourhood of the closed set `T ⊆ X`. There is an equivariant map
`h'` over `X` that agrees with `h` off `W` and that is smooth near `C ∪ T`. -/
theorem HasComparableSlices.exists_isSmoothNear (hMN : HasComparableSlices I G IM IN φ ψ m)
    (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ) (hψ : IsSmoothOrbitMap G IN (𝓡∂ (m + 1)) ψ)
    {h : M → N} (hh : IsMapOver G φ ψ h) {T W C : Set X} (hT : IsClosed T) (hW : IsOpen W)
    (hTW : T ⊆ W) (hC : IsClosed C) (hhC : IsSmoothNear IM IN φ h C) :
    ∃ h' : M → N, IsMapOver G φ ψ h' ∧ IsSmoothNear IM IN φ h' (C ∪ T) ∧
      ∀ p, φ p ∉ W → h' p = h p := by
  obtain ⟨h1, h2⟩ := hφ.toIsOrbitMap.sigmaCompactSpace (m := m)
  exact hh.exists_isSmoothNear_of_boundary hφ.toIsOrbitMap
    ((𝓡∂ (m + 1)).isClosed_boundary (n := ∞) (by simp))
    (fun b ↦ (hMN.isLocallySmoothable hφ hψ b).1) hT hW hTW hC hhC

/-- **Smoothing of equivariant maps over `X × ℝ`.** The statement of
`TopComb.HasComparableSlices.exists_isSmoothNear` for equivariant maps `M × ℝ → N × ℝ` over
`X × ℝ`, that is, for homotopies through equivariant maps over `X`. -/
theorem HasComparableSlices.exists_isSmoothNear_line (hMN : HasComparableSlices I G IM IN φ ψ m)
    (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ) (hψ : IsSmoothOrbitMap G IN (𝓡∂ (m + 1)) ψ) :
    letI := trivialMulActionReal G
    ∀ {h : M × ℝ → N × ℝ}, IsMapOver G (Prod.map φ (id : ℝ → ℝ)) (Prod.map ψ (id : ℝ → ℝ)) h →
      ∀ {T W C : Set (X × ℝ)}, IsClosed T → IsOpen W → T ⊆ W → IsClosed C →
      IsSmoothNear (IM.prod 𝓘(ℝ, ℝ)) (IN.prod 𝓘(ℝ, ℝ)) (Prod.map φ (id : ℝ → ℝ)) h C →
      ∃ h' : M × ℝ → N × ℝ,
        IsMapOver G (Prod.map φ (id : ℝ → ℝ)) (Prod.map ψ (id : ℝ → ℝ)) h' ∧
        IsSmoothNear (IM.prod 𝓘(ℝ, ℝ)) (IN.prod 𝓘(ℝ, ℝ)) (Prod.map φ (id : ℝ → ℝ)) h' (C ∪ T) ∧
        ∀ p, Prod.map φ (id : ℝ → ℝ) p ∉ W → h' p = h p := by
  let _ := trivialMulActionReal G
  intro h hh T W C hT hW hTW hC hhC
  obtain ⟨h1, h2⟩ := hφ.toIsOrbitMap.sigmaCompactSpace (m := m)
  refine hh.exists_isSmoothNear_of_boundary hφ.toIsOrbitMap.prod_real
    (((𝓡∂ (m + 1)).isClosed_boundary (M := X) (n := ∞) (by simp)).prod isClosed_univ)
    (fun b ↦ ((hMN.isLocallySmoothable hφ hψ b.1).2 b.2).mono ?_) hT hW hTW hC hhC
  exact fun x hx ↦ ⟨fun hb ↦ (hx ⟨hb, mem_univ _⟩).1, mem_univ _⟩

end TopComb
