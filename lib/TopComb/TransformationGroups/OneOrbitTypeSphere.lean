module

public import TopComb.Cech.TopDegreeComponents
public import TopComb.Dimension.OrbitSpace
public import TopComb.Dimension.PaperLib
public import TopComb.TransformationGroups.OneOrbitTypeSphereRank
public import TopComb.TransformationGroups.OneOrbitTypeSphereSection
public import TopComb.TransformationGroups.OneOrbitTypeSphereTori
public import TopComb.TransformationGroups.ToralFinitistic

/-!
# Actions on spheres with one orbit type

Bredon, *Introduction to Compact Transformation Groups*, Section IV.6 (pp. 196–200). Let a compact
Lie group `G` act effectively and locally smoothly on a compact simply connected
`n`-manifold `M` which is a rational cohomology `n`-sphere, and suppose that all orbits have the
same type.

* `TopComb.isTransitive_or_free_of_isConnected_orbit`: then `G` is transitive on `M`, or `G` acts
  freely and has rank at most one. The group `G` may be disconnected if its orbits are connected.
* `TopComb.isTransitive_or_free_of_isOrbitOfType`: the same for every compact Lie group `G`
  (Theorem IV.6.2, p. 198), by the open subgroup `G₀H`.

If `G` is not transitive, let `H` be an isotropy group, `P` a component of `M^H` and `K₀` the
identity component of `N(H)/H`. Over the simply connected orbit space `M/G` the space `M^H` is a
union of copies of `P`, and `M` is the orbit space `(G/H × P)/K₀`
(`TopComb.exists_homeomorph_orbit_prod`). The rank of `K₀` is at most one by Borel's formula, and by
the Gysin sequence `(G/H × P)/K₀` is not a rational cohomology sphere if `G/H` and `P` are proper
subsets of `M`. So `P = M`, that is, `H` acts trivially, and `H = 1`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory TopComb.Cech

open scoped Pointwise

namespace TopComb

universe u

/-! ### Closed subsets of a manifold which is a sphere -/

section Closed

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] {n : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- **Vanishing for proper closed subsets.** Let `M` be a compact connected `n`-manifold and
`C ≠ M` a closed subset. Then `Ȟⁱ(C; k) = 0` for `i ≥ n`. -/
theorem subsingleton_cohomology_of_isClosed_of_ne_univ [PreconnectedSpace M]
    {R : Type} [CommRing R] (N : ModuleCat.{u} R) {C : Set M} (hC : IsClosed C) (hCu : C ≠ univ)
    {i : ℕ} (hi : n ≤ i) : Subsingleton (cohomology PUnit.{1} C ∅ N i) := by
  have := (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt (X := M) fun x =>
    ⟨_, isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x⟩).2
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
  have : ConnectedSpace M := ⟨by
    by_contra h
    exact hCu (eq_univ_of_forall fun x => (h ⟨x⟩).elim)⟩
  have hdim : CoveringDimLE M n :=
    coveringDimLE_iff_hasCoveringDimLE.2 hasCoveringDimLE_of_chartedSpace_euclidean
  -- the restriction is onto, and zero
  have hs : Function.Surjective (cohomologyRestriction C N i).hom := fun z =>
    have := subsingleton_cohomology_of_coveringDimLE hdim C N (Nat.lt_succ_of_le hi)
    (exact_closedPair₂ C N i hC z).1 (Subsingleton.elim _ _)
  rcases hi.eq_or_lt with rfl | hi
  · have h0 := cohomologyRestriction_eq_zero_of_ne_univ N
      (isLocallyEuclidean_of_chartedSpace (n := n) (X := M)) hC hCu
    rw [h0] at hs
    refine ⟨fun x y => ?_⟩
    obtain ⟨x, rfl⟩ := hs x
    obtain ⟨y, rfl⟩ := hs y
    rfl
  · have := subsingleton_cohomology_of_coveringDimLE hdim ∅ N hi
    exact hs.subsingleton

/-- **Orbit spaces of free actions on closed subsets.** For a compact Lie group `K` acting freely on
a space `X` which embeds into a compact connected `n`-manifold, `Ȟⁱ(X/K) = 0` for
`i > n`. -/
theorem subsingleton_cohomology_orbitRel_of_isEmbedding [ConnectedSpace M] {K : Type*} [Group K]
    [TopologicalSpace K] [CompactSpace K] (hK : TopologicalGroup.IsFiniteDimRealLieGroup K)
    {X : Type u} [TopologicalSpace X] [MulAction K X] [ContinuousSMul K X]
    (hfree : ∀ (g : K) (x : X), g • x = x → g = 1) {f : X → M} (hf : IsEmbedding f)
    {R : Type} [CommRing R] (N : ModuleCat.{u} R) {i : ℕ} (hi : n < i) :
    Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient K X) ∅ N i) := by
  have := hK.isTopologicalGroup
  have := metrizableSpace_of_chartedSpace_euclidean (M := M) n
  have := hf.metrizableSpace
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := K) (X := X)
  have hX : HasCoveringDimLE X n :=
    hf.hasCoveringDimLE hasCoveringDimLE_of_chartedSpace_euclidean
  have ht : ∀ x y : X, orbitTypeOf K x = orbitTypeOf K y := by
    have h : ∀ x : X, stabilizer K x = ⊥ := fun x => (Subgroup.eq_bot_iff_forall _).2 (hfree · x)
    intro x y
    rw [orbitTypeOf, orbitTypeOf, h, h]
  have hc : (range (orbitTypeOf K : X → OrbitType K)).Countable :=
    Set.Subsingleton.countable (by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ht x y)
  exact subsingleton_cohomology_of_coveringDimLE
    (coveringDimLE_iff_hasCoveringDimLE.2 (hasCoveringDimLE_orbitRel_quotient hK hc hX)) ∅ N hi

end Closed

/-! ### The space as an orbit space of a product -/

section Product

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M]
  {H : Subgroup G}

/-- **The presentation `M = (G/H × P)/K₀`.** Let a compact Lie group `G` act on a compact Hausdorff
space `M` with all orbits of type `G/H` and with simply connected, locally path connected orbit
space. Then for every point `y₀` with isotropy group `H` there are compact connected Lie group `K`,
the identity component of `N(H)/H`, a closed set `P ⊆ M` containing `y₀` and fixed by `H`,
connected and meeting every orbit, and free actions of `K` on the orbit `G y₀` and on `P`, such that
`(G y₀ × P)/K ≅ M`. -/
theorem exists_homeomorph_orbit_prod (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [SimplyConnectedSpace (orbitRel.Quotient G M)]
    [LocallyPathConnectedSpace (orbitRel.Quotient G M)]
    (hH : ∀ x : M, IsOrbitOfType (orbit G x) H) {y₀ : M} (hy₀ : ∀ h ∈ H, h • y₀ = y₀) :
    ∃ P : Set M, IsClosed P ∧ IsConnected P ∧ y₀ ∈ P ∧ (∀ x ∈ P, ∀ h ∈ H, h • x = x) ∧
      ∃ (_ : MulAction (Subgroup.connectedComponentOfOne (NormalizerQuotient H)) (orbit G y₀))
        (_ : MulAction (Subgroup.connectedComponentOfOne (NormalizerQuotient H)) P),
        ContinuousSMul (Subgroup.connectedComponentOfOne (NormalizerQuotient H)) (orbit G y₀) ∧
        ContinuousSMul (Subgroup.connectedComponentOfOne (NormalizerQuotient H)) P ∧
        (∀ (k : Subgroup.connectedComponentOfOne (NormalizerQuotient H)) (x : orbit G y₀),
          k • x = x → k = 1) ∧
        (∀ (k : Subgroup.connectedComponentOfOne (NormalizerQuotient H)) (x : P),
          k • x = x → k = 1) ∧
        Nonempty (orbitRel.Quotient (Subgroup.connectedComponentOfOne (NormalizerQuotient H))
          (orbit G y₀ × P) ≃ₜ M) := by
  have := hG.t2Space
  have hHc : IsClosed (H : Set G) := isClosed_of_isOrbitOfType hH y₀
  obtain ⟨hKc, hK⟩ := compactSpace_isFiniteDimRealLieGroup_normalizerQuotient hG hHc
  have := hK.t2Space
  set Y := fixedSubMulAction H M with hY
  have hYc : IsClosed (Y : Set M) := isClosed_fixedSubMulAction
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hYc.isCompact
  have : T2Space (orbitRel.Quotient G M) := t2Space_orbitRel_quotient
  set K₀ := Subgroup.connectedComponentOfOne (NormalizerQuotient H) with hK₀
  have hK₀c : IsClosed (K₀ : Set (NormalizerQuotient H)) := isClosed_connectedComponent
  have : CompactSpace K₀ := isCompact_iff_compactSpace.1 hK₀c.isCompact
  let y₁ : Y := ⟨y₀, hy₀⟩
  let q : Y → orbitRel.Quotient G M := fun y => Quotient.mk _ (y : M)
  have hq : Continuous q := continuous_quotient_mk'.comp continuous_subtype_val
  have hqs : Function.Surjective q := fun b => by
    induction b using Quotient.inductionOn with | h x =>
    obtain ⟨g, hg⟩ := exists_smul_mem_fixedSubMulAction hH x
    exact ⟨⟨g • x, hg⟩, Quotient.sound (orbitRel_apply.2 ⟨g, rfl⟩)⟩
  have hfib : ∀ y y' : Y, q y = q y' ↔ y ∈ orbit (NormalizerQuotient H) y' := by
    intro y y'
    constructor
    · intro h
      obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact h))
      have hgN := mem_normalizer_of_smul_mem hH y'.2 (hg ▸ y.2 : g • (y' : M) ∈ Y)
      exact ⟨((⟨g, hgN⟩ : Subgroup.normalizer (H : Set G)) : NormalizerQuotient H),
        Subtype.ext hg⟩
    · rintro ⟨k, rfl⟩
      induction k using QuotientGroup.induction_on with | H m =>
      exact Quotient.sound (orbitRel_apply.2 ⟨(m : G), rfl⟩)
  obtain ⟨P, hPc, hPconn, hyP, hPinv, hPs, hPo⟩ := exists_connected_reduction hK
    (fun k y h => eq_one_of_smul_eq hH h) hq hqs hfib y₁
  -- the action on `P`, a subset of `M`
  let P' : Set M := Subtype.val '' P
  have hP' : ∀ x : P', ∃ h : (x : M) ∈ Y, (⟨x, h⟩ : Y) ∈ P := by
    rintro ⟨_, y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  let ι : P' → Y := fun x => ⟨x, (hP' x).1⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  have hιP : ∀ x, ι x ∈ P := fun x => (hP' x).2
  have hιi : Function.Injective ι := fun x y h =>
    Subtype.ext (congrArg (fun z : Y => (z : M)) h)
  let sP : SMul K₀ P' := ⟨fun k x => ⟨((k • ι x : Y) : M), _, hPinv k k.2 _ (hιP x), rfl⟩⟩
  have hιs : ∀ (k : K₀) (x : P'), ι (k • x) = k • ι x := fun _ _ => rfl
  let aP : MulAction K₀ P' := hιi.mulAction ι hιs
  have hPcont : ContinuousSMul K₀ P' :=
    ⟨(continuous_subtype_val.comp (continuous_fst.smul (hι.comp continuous_snd))).subtype_mk _⟩
  -- the action on the orbit
  let ψ : G ⧸ H → orbit G y₀ := fun a => ⟨cosetSMul a y₁, by
    induction a using QuotientGroup.induction_on with | H g =>
    exact ⟨g, rfl⟩⟩
  have hψ : Continuous ψ :=
    (continuous_cosetSMul.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  have hbal : ∀ {a a' : G ⧸ H} {y y' : Y}, cosetSMul a y = cosetSMul a' y' →
      ∃ k : NormalizerQuotient H, k • a = a' ∧ k • y = y' := fun h =>
    TauCeti.BalancedProduct.mk_eq_mk_iff.mp ((fixedBalancedHomeomorph hH).injective h.symm)
  have hψb : Function.Bijective ψ := by
    refine ⟨fun a a' h => ?_, ?_⟩
    · obtain ⟨k, hk, hk'⟩ := hbal (congrArg Subtype.val h)
      rw [eq_one_of_smul_eq hH hk', one_smul] at hk
      exact hk
    · rintro ⟨_, g, rfl⟩
      exact ⟨(g : G ⧸ H), rfl⟩
  let e : G ⧸ H ≃ₜ orbit G y₀ := hψ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hψb)
  have he : ∀ a, ((e a : orbit G y₀) : M) = cosetSMul a y₁ := fun _ => rfl
  let aA : MulAction K₀ (orbit G y₀) := e.symm.toEquiv.mulAction K₀
  have hAs : ∀ (k : K₀) (x : orbit G y₀), e.symm (k • x) = k • e.symm x := fun k x =>
    e.symm_apply_apply _
  have hAcont : ContinuousSMul K₀ (orbit G y₀) :=
    ⟨e.continuous.comp (continuous_fst.smul (e.symm.continuous.comp continuous_snd))⟩
  have hPfree : ∀ (k : K₀) (x : P'), k • x = x → k = 1 := fun k x h =>
    Subtype.ext (eq_one_of_smul_eq hH (x := ι x) (congrArg ι h))
  refine ⟨P', (hYc.isClosedEmbedding_subtypeVal.isClosedMap P hPc),
    hPconn.image _ continuous_subtype_val.continuousOn, ⟨y₁, hyP, rfl⟩,
    fun x hx => (hP' ⟨x, hx⟩).1, aA, aP, hAcont, hPcont, fun k x h => ?_, hPfree, ?_⟩
  · -- the action on `G/H` is free
    have h1 : k • e.symm x = e.symm x := by rw [← hAs, h]
    generalize e.symm x = a at h1
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨⟨m, hm⟩, hk⟩ := QuotientGroup.mk_surjective (k : NormalizerQuotient H)
    refine Subtype.ext ?_
    have h2 : (k : NormalizerQuotient H) • (g : G ⧸ H) = (g : G ⧸ H) := h1
    rw [← hk, normalizerQuotient_smul_mk, QuotientGroup.eq] at h2
    rw [← hk]
    refine (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 ?_)
    simpa using h2
  · -- the homeomorphism
    let Φ : orbitRel.Quotient K₀ (orbit G y₀ × P') → M :=
      Quotient.lift (fun z => cosetSMul (e.symm z.1) (ι z.2)) fun z z' h => by
        obtain ⟨k, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 h)
        change cosetSMul (e.symm (k • z'.1)) (ι (k • z'.2)) = _
        rw [hAs, hιs]
        exact cosetSMul_smul_smul (k : NormalizerQuotient H) _ _
    have hΦ : Continuous Φ := (continuous_cosetSMul.comp
      ((e.symm.continuous.comp continuous_fst).prodMk (hι.comp continuous_snd))).quotient_lift _
    have hPcomp : CompactSpace P' := isCompact_iff_compactSpace.1
      (hYc.isClosedEmbedding_subtypeVal.isClosedMap P hPc).isCompact
    have hAcomp : CompactSpace (orbit G y₀) := e.symm.symm.compactSpace
    have hbij : Function.Bijective Φ := by
      constructor
      · intro z z' h
        induction z using Quotient.inductionOn with | h z =>
        induction z' using Quotient.inductionOn with | h z' =>
        obtain ⟨k, hk, hk'⟩ := hbal h
        have hqq : q (ι z.2) = q (ι z'.2) := (hfib _ _).2 ⟨k⁻¹, by
          rw [← hk']; exact inv_smul_smul _ _⟩
        obtain ⟨k₀, hk₀, hk₀'⟩ := hPo _ (hιP z.2) _ (hιP z'.2) hqq
        have hkk : k₀ = k := by
          have : (k₀⁻¹ * k) • ι z.2 = ι z.2 := by rw [mul_smul, hk', ← hk₀', inv_smul_smul]
          exact inv_mul_eq_one.1 (eq_one_of_smul_eq hH this)
        subst hkk
        refine (Quotient.sound (orbitRel_apply.2 ⟨⟨k₀, hk₀⟩, Prod.ext ?_ ?_⟩)).symm
        · exact e.symm.injective ((hAs _ _).trans hk)
        · exact hιi hk'
      · intro x
        obtain ⟨y, hy, hyx⟩ := hPs (Quotient.mk _ x)
        obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hyx.symm))
        refine ⟨Quotient.mk _ (e (g : G ⧸ H), ⟨y, y, hy, rfl⟩), ?_⟩
        change cosetSMul (e.symm (e (g : G ⧸ H))) _ = x
        rw [e.symm_apply_apply]
        exact hg
    exact ⟨hΦ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hbij)⟩

end Product

/-! ### Theorem IV.6.1 -/

/-- A rational cohomology `n`-sphere which is connected has `n > 0`. -/
theorem pos_of_isRatCohomologySphere {M : Type u} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] {n : ℕ} (hS : IsRatCohomologySphere M n) :
    0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exfalso
    have h := hS 0
    obtain ⟨v, hv⟩ := exists_generator_cohomology_zero (X := M) (k := ℚ)
    have h1 : rankENat ℚ (cohomology PUnit.{1} M ∅ (Smith.fieldCoeff.{0, u} ℚ) 0) ≤ 1 := by
      rw [rankENat]
      exact Cardinal.toENat_le_one.2 (rank_le_one v hv)
    rw [h] at h1
    norm_num at h1
  · exact h

section Main

/-- **Free actions on spheres have rank at most one.** Let a compact Lie group `G` act freely and
locally smoothly on a compact Hausdorff space `X`, locally Euclidean of dimension `n`, which is a
rational cohomology `n`-sphere. Then `rank G ≤ 1`. -/
theorem lieRank_le_one_of_free {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
    [ContinuousSMul G X] {n : ℕ} (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) (hn : ∀ x : X, IsLocallyEuclideanAt x n)
    (hS : IsRatCohomologySphere X n) (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    lieRank (⊤ : Subgroup G) ≤ 1 := by
  obtain ⟨T, hT, -, hdim⟩ := exists_isTorus_coveringDim_eq_lieRank hG (⊤ : Subgroup G)
  have hst : ∀ x : X, lieRank (stabilizer G x) = 0 := fun x => by
    have : stabilizer G x = ⊥ := (Subgroup.eq_bot_iff_forall _).2 (hfree · x)
    rw [this, lieRank_bot hG]
  rcases (fixedPoints T X).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · obtain ⟨x, hx⟩ := exists_coveringDim_le_lieRank_stabilizer_add_one hG hX hn hS hT h
    rw [hdim, hst] at hx
    exact_mod_cast hx
  · have h1 := coveringDim_le_lieRank hG hT (K := stabilizer G x) fun t ht => hx ⟨t, ht⟩
    rw [hdim, hst] at h1
    have h1 : lieRank (⊤ : Subgroup G) ≤ 0 := by exact_mod_cast h1
    omega

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] [FaithfulSMul G M] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [SimplyConnectedSpace M] {H : Subgroup G}

/-- **Actions on spheres with one type of connected orbits.** Let a compact Lie group `G` act
effectively and locally smoothly on a compact simply connected `n`-manifold `M` which is a rational
cohomology `n`-sphere. If all orbits have the same type and are connected, then `G` is transitive on
`M`, or `G` acts freely on `M` and has rank at most one. -/
theorem isTransitive_or_free_of_isConnected_orbit (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G M) (hS : IsRatCohomologySphere M n)
    (hH : ∀ x : M, IsOrbitOfType (orbit G x) H) (horb : ∀ x : M, IsConnected (orbit G x)) :
    (∀ x : M, orbit G x = univ) ∨
      ((∀ (g : G) (x : M), g • x = x → g = 1) ∧ lieRank (⊤ : Subgroup G) ≤ 1) := by
  have := hG.t2Space
  have := hG.isTopologicalGroup
  have hn : ∀ x : M, IsLocallyEuclideanAt x n := fun x => by
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨z₀⟩ := nonempty_of_isRatCohomologySphere hS
  obtain ⟨g₀, hg₀⟩ := exists_smul_mem_fixedSubMulAction hH z₀
  set y₀ : M := g₀ • z₀
  have hHc : IsClosed (H : Set G) := isClosed_of_isOrbitOfType hH y₀
  have : SimplyConnectedSpace (orbitRel.Quotient G M) :=
    simplyConnectedSpace_orbitRel_quotient hG ⟨y₀, horb y₀⟩
  set K₀ := Subgroup.connectedComponentOfOne (NormalizerQuotient H) with hK₀
  obtain ⟨P, hPc, hPconn, hyP, hPH, aA, aP, hAcont, hPcont, hAf, hPf, ⟨φ⟩⟩ :=
    exists_homeomorph_orbit_prod hG hH hg₀
  -- transitive actions, and actions for which `H` acts trivially
  by_cases hAu : orbit G y₀ = univ
  · refine Or.inl fun x => ?_
    have hx : x ∈ orbit G y₀ := hAu ▸ mem_univ x
    rw [orbit_eq_iff.2 hx, hAu]
  by_cases hPu : P = univ
  · have hH1 : ∀ h ∈ H, h = 1 := fun h hh => FaithfulSMul.eq_of_smul_eq_smul (α := M) fun x => by
      rw [hPH x (hPu ▸ mem_univ x) h hh, one_smul]
    have hfree : ∀ (g : G) (x : M), g • x = x → g = 1 := fun g x h => by
      obtain ⟨c, hc⟩ := exists_mem_stabilizer_iff hH x
      have := hH1 _ ((hc g).1 h)
      rwa [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at this
    exact Or.inr ⟨hfree, lieRank_le_one_of_free hG hX hn hS hfree⟩
  -- otherwise `G y₀` and `P` have no cohomology in degrees `≥ n`
  exfalso
  have hAc : IsClosed (orbit G y₀) := (isCompact_range
    (continuous_id.smul (continuous_const (y := y₀)) : Continuous fun g : G => g • y₀)).isClosed
  have hn0 := pos_of_isRatCohomologySphere hS
  have hA := fun i (hi : n ≤ i) => subsingleton_cohomology_of_isClosed_of_ne_univ
    (Smith.fieldCoeff.{0, u} ℚ) hAc hAu hi
  have hP := fun i (hi : n ≤ i) => subsingleton_cohomology_of_isClosed_of_ne_univ
    (Smith.fieldCoeff.{0, u} ℚ) hPc hPu hi
  have : CompactSpace (orbit G y₀) := isCompact_iff_compactSpace.1 hAc.isCompact
  have : CompactSpace P := isCompact_iff_compactSpace.1 hPc.isCompact
  have : ConnectedSpace (orbit G y₀) := isConnected_iff_connectedSpace.1 (horb y₀)
  have : ConnectedSpace P := isConnected_iff_connectedSpace.1 hPconn
  obtain ⟨hKc, hK⟩ := compactSpace_isFiniteDimRealLieGroup_normalizerQuotient hG hHc
  have := hK.t2Space
  have hr := lieRank_normalizerQuotient_le_one hG hX hn hS hH
  have hK₀c : IsClosed (K₀ : Set (NormalizerQuotient H)) := isClosed_connectedComponent
  have : CompactSpace K₀ := isCompact_iff_compactSpace.1 hK₀c.isCompact
  have : ConnectedSpace K₀ := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hK₀L := isFiniteDimRealLieGroup_subgroup_of_isClosed hK K₀ hK₀c
  have hr₀ : lieRank (⊤ : Subgroup K₀) ≤ 1 := by
    rw [← lieRank_map_subtype]
    exact (lieRank_mono hK le_top).trans hr
  have hM : ∀ i, 0 < i → i < n →
      Subsingleton (cohomology PUnit.{1} M ∅ (Smith.fieldCoeff.{0, u} ℚ) i) := fun i h0 hi =>
    Smith.subsingleton_of_rankENat_eq_zero (by rw [hS i]; simp [h0.ne', hi.ne])
  rcases subsingleton_or_nontrivial K₀ with hK1 | hK1
  · -- `M = G y₀ × P`, and `G y₀` is acyclic
    let f : orbit G y₀ × P → M := fun z => φ (Quotient.mk _ z)
    have hf : Continuous f := φ.continuous.comp continuous_quotient_mk'
    have hfb : Function.Bijective f := by
      refine φ.bijective.comp ⟨fun a b h => ?_, Quotient.mk_surjective⟩
      obtain ⟨k, hk⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact h))
      rw [← hk, Subsingleton.elim k 1, one_smul]
    let ψ : orbit G y₀ × P ≃ₜ M := hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)
    have hiso : ∀ i, Nonempty (cohomology PUnit.{1} M ∅ (Smith.fieldCoeff.{0, u} ℚ) i ≃ₗ[ℚ]
        cohomology PUnit.{1} (orbit G y₀ × P) ∅ (Smith.fieldCoeff.{0, u} ℚ) i) := fun i =>
      ⟨(cohomologyIsoOfHomeomorph .rel (Smith.fieldCoeff.{0, u} ℚ) i ψ (A := ∅) (B := ∅)
        preimage_empty).toLinearEquiv⟩
    have hA0 : ∀ i, 0 < i → i < n + 1 →
        Subsingleton (cohomology PUnit.{1} (orbit G y₀) ∅ (Smith.fieldCoeff.{0, u} ℚ) i) := by
      intro i h0 _
      rcases lt_or_ge i n with hi | hi
      · have := hM i h0 hi
        obtain ⟨χ⟩ := hiso i
        have := χ.symm.injective.subsingleton
        exact (injective_cohomologyMap_of_leftInverse (Smith.fieldCoeff.{0, u} ℚ)
          (f := fun x : orbit G y₀ => (x, (⟨y₀, hyP⟩ : P))) (g := Prod.fst)
          (continuous_id.prodMk continuous_const) continuous_fst (fun _ => rfl) i).subsingleton
      · exact hA i hi
    have := isIso_cohomologyMap_snd (X := P) (M := Smith.fieldCoeff.{0, u} ℚ) hA0 n.lt_succ_self
    have := hP n le_rfl
    have h1 : Subsingleton
        (cohomology PUnit.{1} (orbit G y₀ × P) ∅ (Smith.fieldCoeff.{0, u} ℚ) n) :=
      (asIso (cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} ℚ) n
        (continuous_snd (X := orbit G y₀) (Y := P)) (fun _ _ => rfl)
          (empty_subset (Prod.snd ⁻¹' (∅ : Set P))))).toLinearEquiv.symm.injective.subsingleton
    obtain ⟨χ⟩ := hiso n
    have := χ.injective.subsingleton
    have h2 := hS n
    rw [rankENat, rank_subsingleton'] at h2
    simp [hn0.ne'] at h2
  · obtain ⟨i, h0, hi, hne⟩ := exists_cohomology_orbit_prod_ne_zero_of_lieRank_le_one hK₀L hr₀
      hAf hPf hA hP
      ⟨n + 1, fun i hi => subsingleton_cohomology_orbitRel_of_isEmbedding hK₀L hAf
        IsEmbedding.subtypeVal (n := n) _ (Nat.lt_of_succ_le hi)⟩
      ⟨n + 1, fun i hi => subsingleton_cohomology_orbitRel_of_isEmbedding hK₀L hPf
        IsEmbedding.subtypeVal (n := n) _ (Nat.lt_of_succ_le hi)⟩
    have := hM i h0 hi
    exact not_subsingleton_iff_nontrivial.2 hne (cohomologyIsoOfHomeomorph .rel
      (Smith.fieldCoeff.{0, u} ℚ) i φ (A := ∅) (B := ∅)
        preimage_empty).toLinearEquiv.symm.injective.subsingleton

omit [CompactSpace M] [FaithfulSMul G M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [SimplyConnectedSpace M] in
/-- **One orbit type for open subgroups.** Let a compact Lie group `G` act locally smoothly on a
connected Hausdorff space `M` with one orbit type, and let `L` be an open subgroup. For `x, y ∈ M`
the isotropy groups `L_x` and `L_y` are conjugate in `L`. Near `x` this holds since the points of a
slice at `x` have isotropy group `G_x`, and `L S` is open for a slice `S`. (Bredon, *Introduction to
Compact Transformation Groups*, proof of Theorem IV.6.2 (p. 199).) -/
theorem exists_mem_forall_mem_stabilizer_iff_of_isOpen [PreconnectedSpace M]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G M)
    (hH : ∀ x : M, IsOrbitOfType (orbit G x) H) {L : Subgroup G} (hL : IsOpen (L : Set G))
    (x y : M) : ∃ c ∈ L, ∀ g ∈ L, g ∈ stabilizer G y ↔ c⁻¹ * g * c ∈ stabilizer G x := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  let r : M → M → Prop := fun x y =>
    ∃ c ∈ L, ∀ g ∈ L, g ∈ stabilizer G y ↔ c⁻¹ * g * c ∈ stabilizer G x
  have hsymm : ∀ {x y}, r x y → r y x := by
    rintro x y ⟨c, hc, h⟩
    refine ⟨c⁻¹, inv_mem hc, fun g hg => ?_⟩
    rw [h _ (mul_mem (mul_mem (inv_mem (inv_mem hc)) hg) (inv_mem hc))]
    simp [mul_assoc]
  have htrans : ∀ {x y z}, r x y → r y z → r x z := by
    rintro x y z ⟨c, hc, h⟩ ⟨d, hd, h'⟩
    refine ⟨d * c, mul_mem hd hc, fun g hg => ?_⟩
    rw [h' g hg, h _ (mul_mem (mul_mem (inv_mem hd) hg) hd)]
    simp [mul_assoc]
  have hnear : ∀ x, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, r x y := by
    intro x
    obtain ⟨S, hS, -⟩ := hX x
    refine ⟨(L : Set G) • S, hS.isOpen_smul hL, ⟨1, one_mem L, x, hS.mem, one_smul G x⟩, ?_⟩
    rintro _ ⟨l, hl, s, hs, rfl⟩
    have hst : stabilizer G s = stabilizer G x := hS.stabilizer_eq_of_mem_pointsOfType hs
      ((orbitTypeOf_eq_mk_iff_isOrbitOfType.2 (hH s)).trans
        (orbitTypeOf_eq_mk_iff_isOrbitOfType.2 (hH x)).symm)
    refine ⟨l, hl, fun g _ => ?_⟩
    change g • l • s = l • s ↔ _
    rw [← hst, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]
  have hopen : ∀ x, IsOpen {y | r x y} := fun x => isOpen_iff_forall_mem_open.2 fun y hy => by
    obtain ⟨U, hU, hyU, h⟩ := hnear y
    exact ⟨U, fun z hz => htrans hy (h z hz), hU, hyU⟩
  have hclosed : IsClosed {y | r x y} := by
    refine ⟨?_⟩
    refine isOpen_iff_forall_mem_open.2 fun y hy => ⟨{z | r y z}, fun z hz hxz => ?_, hopen y,
      ⟨1, one_mem L, fun g _ => by simp⟩⟩
    exact hy (htrans hxz (hsymm hz))
  exact (IsClopen.eq_univ ⟨hclosed, hopen x⟩ ⟨x, 1, one_mem L, fun g _ => by simp⟩).ge (mem_univ y)

/-- **Actions on spheres with one orbit type** (Bredon, *Introduction to Compact Transformation
Groups*, Theorems IV.6.1 (p. 196) and IV.6.2 (p. 198)). Let a compact Lie group `G`, possibly
disconnected, act effectively and locally smoothly on a compact simply connected `n`-manifold `M`
which is a rational cohomology `n`-sphere. If all orbits have the same type, then `G` is transitive
on `M`, or `G` acts freely on `M` and has rank at most one.

With `G₀` the identity component and `H` an isotropy group, the open subgroup `L = G₀H` has one
orbit type, and its orbits are connected; if `L` acts freely, then `H = 1`. -/
theorem isTransitive_or_free_of_isOrbitOfType (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G M) (hS : IsRatCohomologySphere M n)
    (hH : ∀ x : M, IsOrbitOfType (orbit G x) H) :
    (∀ x : M, orbit G x = univ) ∨
      ((∀ (g : G) (x : M), g • x = x → g = 1) ∧ lieRank (⊤ : Subgroup G) ≤ 1) := by
  have := hG.t2Space
  have := hG.isTopologicalGroup
  have hn : ∀ x : M, IsLocallyEuclideanAt x n := fun x => by
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x
  obtain ⟨x₀⟩ := nonempty_of_isRatCohomologySphere hS
  set G₀ := Subgroup.connectedComponentOfOne G
  have := locallyPathConnectedSpace_of_isFiniteDimRealLieGroup hG
  have hG₀ : IsOpen (G₀ : Set G) := isOpen_connectedComponent
  set H₀ := stabilizer G x₀
  set L := G₀ ⊔ H₀ with hL
  have hLo : IsOpen (L : Set G) := Subgroup.isOpen_mono le_sup_left hG₀
  have hLc : IsClosed (L : Set G) := Subgroup.isClosed_of_isOpen _ hLo
  have : CompactSpace L := isCompact_iff_compactSpace.1 hLc.isCompact
  have hconj := exists_mem_forall_mem_stabilizer_iff_of_isOpen hG hX hH hLo x₀
  -- the orbits of `L` have one type
  have hHL : ∀ x : M, IsOrbitOfType (orbit L x) (H₀.subgroupOf L) := by
    intro x
    obtain ⟨c, hc, h⟩ := hconj x
    refine ⟨x, rfl, ⟨c, hc⟩, ?_⟩
    ext g
    rw [mem_map_conj_iff]
    exact h g g.2
  -- the orbits of `L` are orbits of `G₀`
  have horb : ∀ x : M, IsConnected (orbit L x) := by
    intro x
    obtain ⟨c, hc, h⟩ := hconj x
    have hc' : ∀ k ∈ H₀, k • c⁻¹ • x = c⁻¹ • x := fun k hk => by
      have h1 := (h (c * k * c⁻¹) (mul_mem (mul_mem hc (hL ▸ Subgroup.mem_sup_right hk))
        (inv_mem hc))).2 (by simpa [mul_assoc] using (show k • x₀ = x₀ from hk))
      have h1 : (c * k * c⁻¹) • x = x := h1
      rw [mul_smul, mul_smul] at h1
      exact smul_eq_iff_eq_inv_smul c |>.1 h1
    have : orbit L x = range fun g : G₀ => (g : G) • c⁻¹ • x := by
      ext y
      constructor
      · rintro ⟨l, rfl⟩
        obtain ⟨g, hg, k, hk, hgk⟩ := Subgroup.mem_sup_of_normal_left.1
          (show (l : G) * c ∈ G₀ ⊔ H₀ from mul_mem l.2 hc)
        refine ⟨⟨g, hg⟩, ?_⟩
        change g • c⁻¹ • x = (l : G) • x
        rw [← hc' k hk, smul_smul g k, hgk, mul_smul, smul_inv_smul]
      · rintro ⟨g, rfl⟩
        exact ⟨⟨g * c⁻¹, mul_mem (Subgroup.mem_sup_left g.2) (inv_mem hc)⟩, mul_smul _ _ _⟩
    have hconn : ConnectedSpace G₀ :=
      isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    rw [this]
    exact isConnected_range (continuous_subtype_val.smul continuous_const)
  rcases isTransitive_or_free_of_isConnected_orbit
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG L hLc) (hX.subgroup hG L hLc) hS hHL horb with
    h | ⟨h, -⟩
  · refine Or.inl fun x => eq_univ_of_univ_subset ?_
    rw [← h x]
    rintro _ ⟨l, rfl⟩
    exact ⟨l, rfl⟩
  · have hfree : ∀ (g : G) (x : M), g • x = x → g = 1 := by
      have hH1 : ∀ g ∈ H₀, g = 1 := fun g hg =>
        congrArg Subtype.val (h ⟨g, Subgroup.mem_sup_right hg⟩ x₀ hg)
      intro g x hg
      obtain ⟨c, hc⟩ := exists_mem_stabilizer_iff hH x₀
      obtain ⟨d, hd⟩ := exists_mem_stabilizer_iff hH x
      have h1 := hH1 (c * (d⁻¹ * g * d) * c⁻¹) ((hc _).2 (by simpa [mul_assoc] using (hd g).1 hg))
      rw [mul_inv_eq_one, mul_eq_left, mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at h1
      exact h1
    exact Or.inr ⟨hfree, lieRank_le_one_of_free hG hX hn hS hfree⟩

end Main

end TopComb
