module

public import TopComb.TransformationGroups.SmoothActions.SliceTheorem
public import TopComb.TransformationGroups.OrbitTypeSets
public import TopComb.TransformationGroups.SmoothSpecial.TubeSlice
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Special `G`-manifolds

Let `G` be a compact Lie group. A smooth `G`-manifold `M` is **special** (G. E. Bredon,
*Introduction to Compact Transformation Groups*, Academic Press, 1972, Section VI.6, p. 326) if
near every orbit there are at most two orbit types, and if the orbits `G/K` with exactly two orbit
types in their vicinity have smooth tubes `G ×_K (ℝⁿ × ℝᵐ)`, `n ≥ 1`, for which `K` acts trivially
on `ℝᵐ` and orthogonally on `ℝⁿ`, transitively on the unit sphere `Sⁿ⁻¹`.

* `TopComb.specialDistribMulAction ρ m`: the action of `K` on `ℝⁿ × ℝᵐ` for `ρ : K → O(n)`;
* `TopComb.IsRegularOrbitPoint`: near `x` there is one orbit type;
* `TopComb.IsSpecialOrbitPoint`: the orbit of `x` has a tube of the form above;
* `TopComb.IsSpecialManifold`: special `G`-manifolds with orbit space of dimension `m + 1`;
* `TopComb.IsSmoothTube.isProductSlice`: smooth tubes and product slices;
* `TopComb.IsRegularOrbitPoint.exists_isProductSlice`,
  `TopComb.IsSpecialOrbitPoint.exists_isProductSlice`: the slices of a special manifold.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Module TauCeti

open scoped ContDiff Manifold

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

open TwistedProduct

/-! ### The linear action on `ℝⁿ × ℝᵐ` -/

section LinearAction

variable {L : Type*} [Group L] {n : ℕ}

/-- The action of `L` on `ℝⁿ × ℝᵐ` for an orthogonal representation `ρ : L → O(n)`: `L` acts on
`ℝⁿ` through `ρ` and trivially on `ℝᵐ`. It is a definition, to be used through `letI`. -/
abbrev specialDistribMulAction (ρ : L →* Matrix.orthogonalGroup (Fin n) ℝ) (m : ℕ) :
    DistribMulAction L (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) where
  smul l q := (orthogonalOp ρ l q.1, q.2)
  one_smul q := Prod.ext (by change orthogonalOp ρ 1 q.1 = q.1; rw [orthogonalOp_one]; rfl) rfl
  mul_smul l l' q := Prod.ext (orthogonalOp_mul_apply ρ l l' q.1) rfl
  smul_zero l := Prod.ext (map_zero (orthogonalOp ρ l)) rfl
  smul_add l q q' := Prod.ext (map_add (orthogonalOp ρ l) q.1 q'.1) rfl

/-- The action on `ℝⁿ × ℝᵐ` is `l (v, y) = (ρ(l) v, y)`. -/
theorem specialDistribMulAction_smul (ρ : L →* Matrix.orthogonalGroup (Fin n) ℝ) {m : ℕ} (l : L)
    (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    letI := specialDistribMulAction ρ m
    l • q = (orthogonalOp ρ l q.1, q.2) :=
  rfl

/-- `ρ` is transitive on the unit sphere of `ℝⁿ`. -/
def IsSphereTransitive (ρ : L →* Matrix.orthogonalGroup (Fin n) ℝ) : Prop :=
  ∀ u w : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → ‖w‖ = 1 → ∃ l : L, orthogonalOp ρ l u = w

end LinearAction

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] [T2Space G]

/-- The action of a closed subgroup `K` on `ℝⁿ × ℝᵐ` is smooth. -/
theorem isSmoothSubgroupAction_special {K : Subgroup G} (hK : IsClosed (K : Set G)) {n : ℕ}
    (ρ : K →* Matrix.orthogonalGroup (Fin n) ℝ) (hρ : Continuous ρ) (m : ℕ) :
    letI := specialDistribMulAction ρ m
    IsSmoothSubgroupAction I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) hK := by
  let _ := specialDistribMulAction ρ m
  have : SMulCommClass K ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    ⟨fun l c q ↦ Prod.ext (map_smul (orthogonalOp ρ l) c q.1) rfl⟩
  have : ContinuousSMul K (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    ⟨(((continuous_orthogonalOp ρ hρ).comp continuous_fst).clm_apply
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)⟩
  exact isSmoothSubgroupAction_linear I hK _

/-! ### Special manifolds -/

variable [I.Boundaryless] [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M]

omit [I.Boundaryless] [CompactSpace G] [T2Space M] [T2Space G] [ContMDiffSMul I IM ∞ G M] in
variable (G EM) in
/-- **Regular points.** All orbits near the orbit of `x` have the type of the orbit of `x`, and the
orbit space has dimension `m + 1` near this orbit: `dim M = dim G/G_x + m + 1`. -/
def IsRegularOrbitPoint (m : ℕ) (x : M) : Prop :=
  (∀ᶠ y in 𝓝 x, orbitTypeOf G y = orbitTypeOf G x) ∧
    finrank ℝ EM + finrank ℝ (SubgroupModelSpace I (stabilizer G x)) = finrank ℝ EG + (m + 1)

variable (G) in
/-- **Special singular points** (Bredon, *Introduction to Compact Transformation Groups*, Section
VI.6, p. 326). The orbit of `x`, of type `G/K` with `K = G_x`, has a smooth tube
`φ : G ×_K (ℝⁿ × ℝᵐ) → M` with `φ[e, 0] = x`, where `n ≥ 1` and `K` acts trivially on `ℝᵐ` and
through a representation `ρ : K → O(n)` on `ℝⁿ` that is transitive on the unit sphere. -/
def IsSpecialOrbitPoint (m : ℕ) (x : M) : Prop :=
  ∃ (n : ℕ) (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin n) ℝ) (hρ : Continuous ρ),
    0 < n ∧ IsSphereTransitive ρ ∧
      letI := specialDistribMulAction ρ m
      ∃ φ : TwistedProduct (stabilizer G x)
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → M,
        IsSmoothTube I IM (isSmoothSubgroupAction_special I
          (isClosed_stabilizer_of_contMDiffSMul I IM x) ρ hρ m) φ ∧ φ (TwistedProduct.mk 1 0) = x

variable (G M) in
/-- **Special `G`-manifolds** (Bredon, *Introduction to Compact Transformation Groups*, Section
VI.6, p. 326), with orbit space of dimension `m + 1`: near every orbit there is only one orbit type,
or the orbit has a smooth tube `G ×_K (ℝⁿ × ℝᵐ)`, where `K` is transitive on the unit sphere of `ℝⁿ`
and acts trivially on `ℝᵐ`. -/
def IsSpecialManifold (m : ℕ) : Prop :=
  ∀ x : M, IsRegularOrbitPoint I G EM m x ∨ IsSpecialOrbitPoint I G IM m x

/-! ### Slices -/

variable {I IM}

section Tube

variable {K : Subgroup G} {hK : IsClosed (K : Set G)}
  {ES : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
  {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [IS.Boundaryless]
  {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S] [T2Space S]
  [MulAction K S] {hS : IsSmoothSubgroupAction I IS S hK} {φ : TwistedProduct K S → M}

omit [ContMDiffSMul I IM ∞ G M] [T2Space M] in
/-- A smooth tube `G ×_K S → M` has smooth local sections into `G × S`. -/
theorem IsSmoothTube.exists_section (hφ : IsSmoothTube I IM hS φ) (q : S) :
    ∃ U ∈ 𝓝 (φ (TwistedProduct.mk 1 q)), ∃ s : M → G × S, s (φ (TwistedProduct.mk 1 q)) = (1, q) ∧
      ContMDiffOn IM (I.prod IS) ∞ s U ∧
        ∀ p ∈ U, (s p).1 • φ (TwistedProduct.mk 1 (s p).2) = p := by
  let _ := smoothChartedSpace I hS
  have := isManifold_smooth I hS
  have hmk := isSubmersion_mk' I hS
  have hloc := hφ.isLocalDiffeomorph (TwistedProduct.mk 1 q)
  set Φ := hloc.localInverse
  obtain ⟨U, hU, hqU, s, hs, hsm, hsec⟩ := hmk.exists_contMDiffOn_section ((1 : G), q)
  have hzt : φ (TwistedProduct.mk 1 q) ∈ Φ.source := hloc.localInverse_mem_source
  have hinv : Φ (φ (TwistedProduct.mk 1 q)) = TwistedProduct.mk 1 q :=
    hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hW : IsOpen (Φ.source ∩ Φ ⁻¹' U) :=
    Φ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage Φ.open_source hU
  refine ⟨Φ.source ∩ Φ ⁻¹' U, hW.mem_nhds ⟨hzt, ?_⟩, s ∘ Φ, ?_, ?_, fun p hp ↦ ?_⟩
  · rw [mem_preimage, hinv]
    exact hqU
  · rw [comp_apply, hinv]
    exact hs
  · exact hsm.comp (Φ.contMDiffOn_toFun.mono inter_subset_left) fun p hp ↦ hp.2
  · have h1 : TwistedProduct.mk (s (Φ p)).1 (s (Φ p)).2 = Φ p := hsec _ hp.2
    rw [comp_apply, ← hφ.apply_mk, h1]
    exact hloc.localInverse_right_inv hp.1

omit [ContMDiffSMul I IM ∞ G M] [T2Space M] in
/-- In a smooth tube `φ`, `g φ[e, q] = φ[e, q']` holds only for `g ∈ K` and `q' = g q`. -/
theorem IsSmoothTube.exists_smul_eq (hφ : IsSmoothTube I IM hS φ) {g : G} {q q' : S}
    (h : g • φ (TwistedProduct.mk 1 q) = φ (TwistedProduct.mk 1 q')) :
    ∃ k : K, (k : G) = g ∧ k • q = q' := by
  rw [← hφ.apply_mk, hφ.injective.eq_iff, mk_eq_mk_iff] at h
  obtain ⟨k, hk, hq⟩ := h
  refine ⟨k⁻¹, ?_, by rw [hq, inv_smul_smul]⟩
  rw [Subgroup.coe_inv]
  exact (eq_inv_of_mul_eq_one_left hk.symm).symm

omit [ContMDiffSMul I IM ∞ G M] [T2Space M] in
/-- **Smooth tubes give product slices.** -/
theorem IsSmoothTube.isProductSlice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MulAction K V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MulAction K (V × E)] (hact : ∀ (k : K) (v : V) (y : E), k • (v, y) = (k • v, y))
    {hS : IsSmoothSubgroupAction I 𝓘(ℝ, V × E) (V × E) hK} {φ : TwistedProduct K (V × E) → M}
    (hφ : IsSmoothTube I IM hS φ) : IsProductSlice I IM K (fun q ↦ φ (TwistedProduct.mk 1 q)) where
  contMDiff := by
    let _ := smoothChartedSpace I hS
    exact hφ.contMDiff.comp ((contMDiff_mk' I hS).comp (contMDiff_const.prodMk contMDiff_id))
  smul k v y := by rw [← hact, ← mk_mul_smul, one_mul, hφ.apply_mk]
  inj g q q' h := by
    obtain ⟨k, hk, hq⟩ := hφ.exists_smul_eq h
    exact ⟨k, hk, by rw [← hq, ← hact]⟩
  exists_section := hφ.exists_section

end Tube

/-- **The slice at a special singular point.** -/
theorem IsSpecialOrbitPoint.exists_isProductSlice {m : ℕ} {x : M}
    (hx : IsSpecialOrbitPoint I G IM m x) :
    ∃ (n : ℕ) (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin n) ℝ),
      Continuous ρ ∧ 0 < n ∧ IsSphereTransitive ρ ∧
      letI := orthogonalDistribMulAction ρ
      ∃ σ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → M,
        IsProductSlice I IM (stabilizer G x) σ ∧ σ (0, 0) = x := by
  obtain ⟨n, ρ, hρ, hn, ht, φ, hφ, hφx⟩ := hx
  let _ := specialDistribMulAction ρ m
  let _ := orthogonalDistribMulAction ρ
  exact ⟨n, ρ, hρ, hn, ht, _, hφ.isProductSlice fun k v y ↦ rfl, hφx⟩

variable [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M]
  [SecondCountableTopology M]

/-- **The slice at a regular point.** At a regular point `x` with `K = G_x` there is a smooth tube
`G ×_K ℝᵐ⁺¹ → M` with trivial action of `K` on `ℝᵐ⁺¹`. It is given as a product slice with
`V = ℝ⁰`. -/
theorem IsRegularOrbitPoint.exists_isProductSlice {m : ℕ} {x : M}
    (hx : IsRegularOrbitPoint I G EM m x) :
    letI := orthogonalDistribMulAction (1 : stabilizer G x →* Matrix.orthogonalGroup (Fin 0) ℝ)
    ∃ σ : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (m + 1)) → M,
      IsProductSlice I IM (stabilizer G x) σ ∧ σ (0, 0) = x := by
  obtain ⟨htype, hdim⟩ := hx
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have hK := isClosed_stabilizer_of_contMDiffSMul I IM (G := G) x
  obtain ⟨d, ρ, hρ, φ, hφ, hφx⟩ := exists_isSmoothTube I IM (G := G) x
  let _ := orthogonalDistribMulAction ρ
  have hS := isSmoothSubgroupAction_orthogonal I hK ρ hρ
  let _ := smoothChartedSpace I hS
  -- The dimension of the slice.
  have hd : d = m + 1 := by
    have h1 := (hφ.isLocalDiffeomorph (TwistedProduct.mk 1 0)).finrank_eq (by simp)
    have h2 := finrank_smoothModelSpace_add (ES := EuclideanSpace ℝ (Fin d)) I hK
    have h3 := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)
    omega
  subst hd
  -- The isotropy group acts trivially near the origin, hence everywhere.
  have hcont : Continuous fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ φ (TwistedProduct.mk 1 v) :=
    hφ.contMDiff.continuous.comp ((contMDiff_mk' I hS).continuous.comp
      (continuous_const.prodMk continuous_id))
  have hstab : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin (m + 1))),
      ∀ k : stabilizer G x, k • v = v := by
    have h1 := hcont.continuousAt (x := 0)
    rw [ContinuousAt, hφx] at h1
    filter_upwards [h1.eventually htype] with v hv
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 hv.symm
    have hle : stabilizer G (φ (TwistedProduct.mk 1 v)) ≤ stabilizer G x := by
      rw [hφ.stabilizer_apply_mk_one]
      exact Subgroup.map_subtype_le _
    have heq : stabilizer G (φ (TwistedProduct.mk 1 v)) = stabilizer G x :=
      (eq_of_le_of_map_conj_eq (isClosed_stabilizer_of_contMDiffSMul I IM _) hle ha).symm
    intro k
    have h3 : (k : G) ∈ stabilizer G (φ (TwistedProduct.mk 1 v)) := by
      rw [heq]
      exact k.2
    rw [hφ.stabilizer_apply_mk_one] at h3
    obtain ⟨k', hk', hkk'⟩ := h3
    rwa [Subtype.ext hkk'] at hk'
  have htriv : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin (m + 1))), k • v = v := by
    intro k v
    obtain ⟨c, hc, hc0⟩ : ∃ c : ℝ, (∀ k : stabilizer G x, k • (c • v) = c • v) ∧ c ≠ 0 := by
      have h1 : Filter.Tendsto (fun c : ℝ ↦ c • v) (𝓝[≠] 0) (𝓝 0) := by
        have h2 : Continuous fun c : ℝ ↦ c • v := continuous_id.smul continuous_const
        simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
      exact ((h1.eventually hstab).and self_mem_nhdsWithin).exists
    have h3 : c • k • v = c • v := (map_smul (orthogonalOp ρ k) c v).symm.trans (hc k)
    exact smul_right_injective _ hc0 h3
  let _ := orthogonalDistribMulAction (1 : stabilizer G x →* Matrix.orthogonalGroup (Fin 0) ℝ)
  refine ⟨fun q ↦ φ (TwistedProduct.mk 1 q.2), ⟨?_, fun k v y ↦ ?_, fun g q q' h ↦ ?_,
    fun q ↦ ?_⟩, hφx⟩
  · exact hφ.contMDiff.comp ((contMDiff_mk' I hS).comp
      (contMDiff_const.prodMk contDiff_snd.contMDiff))
  · rw [← hφ.apply_mk, ← one_mul (k : G), mk_mul_smul, htriv]
  · obtain ⟨k, hk, hq⟩ := hφ.exists_smul_eq h
    rw [htriv] at hq
    exact ⟨k, hk, Prod.ext (Subsingleton.elim _ _) hq⟩
  · obtain ⟨U, hU, s, hs, hsm, hsec⟩ := hφ.exists_section q.2
    refine ⟨U, hU, fun p ↦ ((s p).1, (0, (s p).2)), ?_, ?_, hsec⟩
    · beta_reduce
      rw [hs]
      exact Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) rfl)
    · refine (contMDiff_fst.comp_contMDiffOn hsm).prodMk ?_
      have h1 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
          ((0 : EuclideanSpace ℝ (Fin 0)), y) := contDiff_const.prodMk contDiff_id
      exact h1.contMDiff.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hsm)

end TopComb
