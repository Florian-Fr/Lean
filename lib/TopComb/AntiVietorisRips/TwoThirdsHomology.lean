module

public import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
public import TauCeti.AlgebraicTopology.Cohomology.Manifold
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Neighborhood
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import TopComb.AntiVietorisRips.TwoThirds
public import TopComb.TransformationGroups.ComplementaryDimensionSectionCollar

@[expose] public section

/-!
# The homology of anti-Vietoris–Rips metric thickenings of spheres at scale `2π/3`

Let `n ≥ 1`. The singular homology and cohomology of `AVR^m(Sⁿ; 2π/3)` vanish in all degrees
`k ≥ 2n + 2`:

* `TopComb.AntiVietorisRips.isZero_singularHomology_two_pi_div_three`, for homology with
  coefficients in a module over a ring;
* `TopComb.AntiVietorisRips.isZero_singularCohomology_two_pi_div_three`, for cohomology with
  coefficients in every module over a commutative ring for which all modules have projective
  dimension at most one, in particular over every principal ideal domain such as `ℤ` or a field
  (`TopComb.AntiVietorisRips.isZero_singularCohomology_two_pi_div_three_of_isPrincipalIdealRing`).

This is Theorem 7.1 of H. Adams, A. Elchesen, S. Mallick, M. Moy, *Anti-Vietoris–Rips metric
thickenings and Borsuk graphs*, arXiv:2503.08862.

The proof uses the long exact sequence of the pair of `X = AVR^m(Sⁿ; 2π/3)` and the complement
`X ∖ K` of the compact set `K` of centres of the solid triangles. The complement is homotopy
equivalent to `ℝPⁿ`, and `Hₖ(X, X ∖ K)` is the local homology along `K` of the open set of laws with
three atoms, which is a manifold of dimension `2n + 1`. For the cohomology in degree `2n + 2` one
needs that `H₂ₙ₊₁(X)` is projective; it is a submodule of `H₂ₙ₊₁(X, X ∖ K)`, which embeds into a
finite sum of local homology modules at points, as `K` has finitely many components.
-/

noncomputable section

open Real Set Topology Module Metric CategoryTheory Limits TauCeti AlgebraicTopology TopComb.Rips
  TopComb.Examples

namespace TopComb.AntiVietorisRips

/-! ### Local homology along compact sets with finitely many components -/

section Local

variable {Λ : Type} [Ring Λ] (N : ModuleCat.{0} Λ) {V E : Type} [TopologicalSpace V] [T2Space V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E V]

variable (E) in
include E in
/-- Every point of a manifold has arbitrarily small neighbourhoods along which local homology
restricts isomorphically to every point. -/
theorem exists_mem_nhds_isIso_localHomologyRestriction {x : V} {U : Set V} (hU : U ∈ 𝓝 x) (k : ℕ) :
    ∃ B ∈ 𝓝 x, B ⊆ U ∧
      ∀ y (hy : y ∈ B), IsIso (localHomologyRestriction N (singleton_subset_iff.2 hy) k) := by
  let φ := chartAt E x
  have hx := mem_chart_source E x
  have h1 : φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝 (φ x) := by
    refine Filter.inter_mem (φ.open_target.mem_nhds (φ.map_source hx)) ?_
    refine (φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds ?_
    rwa [φ.left_inv hx]
  obtain ⟨ε, hε, hεφ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  have hKc : IsCompact (closedBall (φ x) ε) := isCompact_closedBall _ _
  refine ⟨φ.symm '' closedBall (φ x) ε, ?_, ?_, ?_⟩
  · have h := φ.symm.image_mem_nhds (φ.map_source hx) (closedBall_mem_nhds (φ x) hε)
    rwa [φ.left_inv hx] at h
  · rintro _ ⟨w, hw, rfl⟩
    exact (hεφ hw).2
  · rintro y ⟨w, hw, rfl⟩
    have hw' : w ∈ φ.target := (hεφ hw).1
    have hw'' : φ (φ.symm w) ∈ closedBall (φ x) ε := by rwa [φ.right_inv hw']
    exact isIso_localHomologyRestriction_symm_image N φ ((convex_closedBall _ _).starConvex hw'')
      hKc (fun v hv => (hεφ hv).1) (φ.map_target hw') hw'' k

variable (E) in
include E in
/-- The points of `K` at which a class of the local homology along `K` vanishes form an open and
closed subset of `K`. -/
theorem isClopen_setOf_localHomologyRestriction_eq_zero {K : Set V} {k : ℕ}
    (γ : (localHomology N K k : ModuleCat.{0} Λ)) :
    IsClopen {x : K | localHomologyRestriction N (singleton_subset_iff.2 x.2) k γ = 0} := by
  obtain ⟨U, hU, y, rfl⟩ := exists_mem_nhdsSet_localHomologyRestriction_eq N k γ
  -- the vanishing at a point is locally constant
  have key (x : K) : ∃ W : Set K, IsOpen W ∧ x ∈ W ∧ ∀ z ∈ W, ∀ z' ∈ W,
      localHomologyRestriction N (singleton_subset_iff.2 z.2) k
        (localHomologyRestriction N (subset_of_mem_nhdsSet hU) k y) = 0 →
      localHomologyRestriction N (singleton_subset_iff.2 z'.2) k
        (localHomologyRestriction N (subset_of_mem_nhdsSet hU) k y) = 0 := by
    obtain ⟨B, hB, hBU, hiso⟩ := exists_mem_nhds_isIso_localHomologyRestriction N E
      (mem_nhdsSet_iff_forall.1 hU x x.2) k
    refine ⟨Subtype.val ⁻¹' interior B, isOpen_interior.preimage continuous_subtype_val,
      mem_interior_iff_mem_nhds.2 hB, fun z hz z' hz' h => ?_⟩
    have hz1 : (z : V) ∈ B := interior_subset hz
    have hz1' : (z' : V) ∈ B := interior_subset hz'
    rw [localHomologyRestriction_comp_apply, ← localHomologyRestriction_comp_apply N
      (singleton_subset_iff.2 hz1) hBU] at h
    have := hiso z hz1
    have h0 : localHomologyRestriction N hBU k y = 0 := by
      refine (ConcreteCategory.bijective_of_isIso
        (localHomologyRestriction N (singleton_subset_iff.2 hz1) k)).1 ?_
      rw [h, map_zero]
    rw [localHomologyRestriction_comp_apply, ← localHomologyRestriction_comp_apply N
      (singleton_subset_iff.2 hz1') hBU, h0, map_zero]
  refine ⟨⟨isOpen_iff_forall_mem_open.2 fun x hx => ?_⟩,
    isOpen_iff_forall_mem_open.2 fun x hx => ?_⟩
  · obtain ⟨W, hWo, hxW, hW⟩ := key x
    exact ⟨W, fun z hz hz0 => hx (hW z hz x hxW hz0), hWo, hxW⟩
  · obtain ⟨W, hWo, hxW, hW⟩ := key x
    exact ⟨W, fun z hz => hW x hxW z hz hx, hWo, hxW⟩

/-- **Local homology in the top degree is projective** along a compact subset `K` of a manifold that
is the image of a compact, locally connected space, for coefficients in a projective module over a
ring for which all modules have projective dimension at most one. -/
theorem projective_localHomology_of_range [∀ W : ModuleCat.{0} Λ, HasProjectiveDimensionLE W 1]
    [Projective N] {d : ℕ} (hd : finrank ℝ E = d) {S : Type} [TopologicalSpace S] [CompactSpace S]
    [LocallyConnectedSpace S] {f : S → V} (hf : Continuous f) :
    Projective (localHomology N (range f) d) := by
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun s : S => connectedComponent s)
    (fun s => isOpen_connectedComponent) fun s _ => mem_iUnion.2 ⟨s, mem_connectedComponent⟩
  have (x : V) : Projective (localHomology N ({x} : Set V) d) := by
    subst hd
    exact Projective.of_iso
      (singularHomologyComplSingletonFinrankIso N (chartAt E x) (mem_chart_source E x)).symm
      inferInstance
  let g : localHomology N (range f) d ⟶ ⨁ fun s : F => localHomology N ({f s.1} : Set V) d :=
    biproduct.lift fun s =>
      localHomologyRestriction N (singleton_subset_iff.2 (mem_range_self s.1)) d
  have hg : Mono g := by
    rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
    intro γ hγ
    have h0 (s : F) : localHomologyRestriction N
        (singleton_subset_iff.2 (mem_range_self (f := f) s.1)) d γ = 0 := by
      have h : g ≫ biproduct.π _ s = localHomologyRestriction N
        (singleton_subset_iff.2 (mem_range_self (f := f) s.1)) d := biproduct.lift_π _ _
      rw [← h, ConcreteCategory.comp_apply, hγ, map_zero]
    refine eq_zero_of_forall_localHomologyRestriction_eq_zero N hd (isCompact_range hf) γ ?_
    rintro _ ⟨s, rfl⟩
    obtain ⟨t, ht, hst⟩ := mem_iUnion₂.1 (hF (mem_univ s))
    have hc := (isClopen_setOf_localHomologyRestriction_eq_zero N E γ).preimage
      (hf.subtype_mk (mem_range_self (f := f)))
    exact hc.connectedComponent_subset (x := t) (h0 ⟨t, ht⟩) hst
  exact (forall_hasProjectiveDimensionLE_one_iff_projective_of_mono _).1 inferInstance g

end Local

/-! ### Projective space -/

/-- Local homeomorphisms carry locally Euclidean points to locally Euclidean points. -/
theorem _root_.TopComb.IsLocallyEuclideanAt.map_of_isLocalHomeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsLocalHomeomorph f) {x : X}
    {m : ℕ} (h : IsLocallyEuclideanAt x m) : IsLocallyEuclideanAt (f x) m := by
  obtain ⟨e, hx, rfl⟩ := hf x
  exact IsLocallyEuclideanAt.map e.isOpenEmbedding_restrict (x := ⟨x, hx⟩)
    (.of_map e.open_source.isOpenEmbedding_subtypeVal h)

theorem isLocallyEuclideanAt_projectiveSpace (n : ℕ) (z : RP n) : IsLocallyEuclideanAt z n := by
  obtain ⟨x, rfl⟩ := (projectiveDoubleCover n).onto z
  refine .map_of_isLocalHomeomorph (projectiveDoubleCover n).covering.isLocalHomeomorph ?_
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  have h := isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n))
    (X := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x
  rwa [finrank_euclideanSpace_fin] at h

section Homology

variable {n : ℕ} {Λ : Type} [Ring Λ] (N : ModuleCat.{0} Λ)

/-- The homology of the complement of the centres vanishes above degree `n`. -/
theorem isZero_singularHomology_compl_centers {k : ℕ} (hk : n < k) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} Λ) k).obj N).obj
      (TopCat.of ↥(centers n)ᶜ)) := by
  obtain ⟨_⟩ := nonempty_chartedSpace_of_isLocallyEuclideanAt
    (isLocallyEuclideanAt_projectiveSpace n)
  exact (isZero_singularHomology_of_compactSpace N (E := EuclideanSpace ℝ (Fin n)) (M := RP n)
    (by simp) hk).of_iso ((complCentersHomotopyEquiv n).singularHomologyIso N k)

/-- The laws with three atoms. -/
abbrev ThreeAtoms (n : ℕ) : Type :=
  {μ : Thickening (GeoSphere n) (2 * π / 3) // 2 < μ.1.weights.support.card}

theorem isOpenEmbedding_threeAtoms :
    IsOpenEmbedding (Subtype.val : ThreeAtoms n → Thickening (GeoSphere n) (2 * π / 3)) := by
  have h : IsOpen {μ : Thickening (GeoSphere n) (2 * π / 3) | 2 < μ.1.weights.support.card} :=
    (FiniteProbability.isOpen_lt_card_support (X := GeoSphere n) 2).preimage
      continuous_subtype_val
  exact h.isOpenEmbedding_subtypeVal

theorem nonempty_chartedSpace_threeAtoms (hn : 1 ≤ n) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + 1))) (ThreeAtoms n)) :=
  nonempty_chartedSpace_of_isLocallyEuclideanAt fun μ =>
    .of_map isOpenEmbedding_threeAtoms (isLocallyEuclideanAt_two_pi_div_three hn μ.2)

/-- The centres, as laws with three atoms, are the image of the space of triangles with equal
weights. -/
theorem exists_range_eq_preimage_centers (n : ℕ) :
    ∃ f : ↥(Triangle.offCenter n)ᶜ → ThreeAtoms n, Continuous f ∧
      Subtype.val ⁻¹' centers n = range f := by
  refine ⟨fun p => ⟨p.1.law, centers_subset ⟨p.1, p.2, rfl⟩⟩,
    (Params.continuous_law.comp continuous_subtype_val).subtype_mk _, ?_⟩
  ext μ
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨⟨p, hp⟩, Subtype.ext h⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, p.2, rfl⟩

theorem isCompact_preimage_centers :
    IsCompact (Subtype.val ⁻¹' centers n : Set (ThreeAtoms n)) :=
  isOpenEmbedding_threeAtoms.isInducing.isCompact_preimage' isCompact_centers
    (by rw [Subtype.range_coe_subtype]; exact centers_subset)

/-- The homology of `AVR^m(Sⁿ; 2π/3)` relative to the complement of the centres vanishes above
degree `2n + 1`. -/
theorem isZero_localHomology_centers (hn : 1 ≤ n) {k : ℕ} (hk : 2 * n + 1 < k) :
    IsZero (localHomology N (centers n) k) := by
  obtain ⟨_⟩ := nonempty_chartedSpace_threeAtoms hn
  refine (isZero_localHomology_iff_of_isOpenEmbedding N
    (j := ⟨Subtype.val, continuous_subtype_val⟩) isOpenEmbedding_threeAtoms rfl
    isCompact_centers.isClosed ?_ k).1 (isZero_localHomology_of_isCompact N
      (E := EuclideanSpace ℝ (Fin (2 * n + 1))) (by simp) isCompact_preimage_centers hk)
  rw [ContinuousMap.coe_mk, Subtype.range_coe_subtype]
  exact centers_subset

/-- **Theorem 7.1 of arXiv:2503.08862, homology**: for `n ≥ 1` the singular homology of
`AVR^m(Sⁿ; 2π/3)` with coefficients in every module vanishes in all degrees `k ≥ 2n + 2`. -/
theorem isZero_singularHomology_two_pi_div_three (hn : 1 ≤ n) {k : ℕ} (hk : 2 * n + 2 ≤ k) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} Λ) k).obj N).obj
      (TopCat.of (Thickening (GeoSphere n) (2 * π / 3)))) := by
  let P : TopPair := TopPair.ofSubset
    ((centers n)ᶜ : Set (TopCat.of (Thickening (GeoSphere n) (2 * π / 3))))
  refine (P.singularHomology_exact_space N k).isZero_X₂ ?_ ?_
  · exact (isZero_singularHomology_compl_centers N (by omega : n < k)).eq_of_src _ _
  · exact (isZero_localHomology_centers N hn (by omega : 2 * n + 1 < k)).eq_of_tgt _ _

/-- The triangles with equal weights form a locally connected space. -/
theorem locallyConnectedSpace_compl_offCenter (n : ℕ) :
    LocallyConnectedSpace ↥(Triangle.offCenter n)ᶜ := by
  let w : FiniteProbability.simplexWeights 3 :=
    ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩
  let e : ↥(Triangle.offCenter n)ᶜ ≃ₜ stiefel (EuclideanSpace ℝ (Fin (n + 1))) 2 := {
    toFun p := p.1.frame
    invFun f := ⟨Triangle.ofFrame (f, w), mem_compl_offCenter.2 fun _ => rfl⟩
    left_inv p := Subtype.ext ((Triangle.homeomorph n).injective (Prod.ext
      (Triangle.frame_ofFrame _) (Subtype.ext (funext fun i =>
        (mem_compl_offCenter.1 p.2 i).symm))))
    right_inv f := Triangle.frame_ofFrame _
    continuous_toFun := Triangle.continuous_frame.comp continuous_subtype_val
    continuous_invFun := ((Triangle.homeomorph n).symm.continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk _ }
  have := ChartedSpace.locallyConnectedSpace
    (Fin (2 * finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - (2 + 1).choose 2) → ℝ)
    (stiefel (EuclideanSpace ℝ (Fin (n + 1))) 2)
  exact e.isOpenEmbedding.locallyConnectedSpace

/-- The homology of `AVR^m(Sⁿ; 2π/3)` in degree `2n + 1` is projective. -/
theorem projective_singularHomology_two_pi_div_three (hn : 1 ≤ n)
    [∀ W : ModuleCat.{0} Λ, HasProjectiveDimensionLE W 1] [Projective N] :
    Projective (((singularHomologyFunctor (ModuleCat.{0} Λ) (2 * n + 1)).obj N).obj
      (TopCat.of (Thickening (GeoSphere n) (2 * π / 3)))) := by
  obtain ⟨_⟩ := nonempty_chartedSpace_threeAtoms hn
  obtain ⟨f, hf, hr⟩ := exists_range_eq_preimage_centers n
  have := locallyConnectedSpace_compl_offCenter n
  have : CompactSpace ↥(Triangle.offCenter n)ᶜ := by
    refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
    have h : (Triangle.offCenter n)ᶜ = ⋂ i, {p : Triangle n | p.wt i = 1 / 3} := by
      ext p
      rw [mem_compl_offCenter]
      simp
    rw [h]
    exact isClosed_iInter fun i =>
      isClosed_eq ((continuous_apply i).comp Params.continuous_wt) continuous_const
  have h1 : Projective (localHomology N (Subtype.val ⁻¹' centers n : Set (ThreeAtoms n))
      (2 * n + 1)) := by
    rw [hr]
    exact projective_localHomology_of_range N (E := EuclideanSpace ℝ (Fin (2 * n + 1)))
      (by simp) hf
  let ι : C(ThreeAtoms n, Thickening (GeoSphere n) (2 * π / 3)) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have := isIso_localHomologyMap N ι isOpenEmbedding_threeAtoms
    (S := Subtype.val ⁻¹' centers n) (T := centers n) rfl isCompact_centers.isClosed (by
      change centers n ⊆ range (Subtype.val : ThreeAtoms n → _)
      rw [Subtype.range_coe_subtype]
      exact centers_subset) (2 * n + 1)
  have h2 : Projective (localHomology N (centers n) (2 * n + 1)) :=
    Projective.of_iso (asIso (localHomologyMap N ι
      (S := Subtype.val ⁻¹' centers n) (T := centers n) subset_rfl (2 * n + 1))) h1
  let P : TopPair := TopPair.ofSubset
    ((centers n)ᶜ : Set (TopCat.of (Thickening (GeoSphere n) (2 * π / 3))))
  have h3 : Mono (P.singularHomologyπ N (2 * n + 1)) :=
    (P.singularHomology_exact_space N (2 * n + 1)).mono_g
      ((isZero_singularHomology_compl_centers N (by omega : n < 2 * n + 1)).eq_of_src _ _)
  have key {A B : ModuleCat.{0} Λ} (g : A ⟶ B) (hg : Mono g) (hB : Projective B) : Projective A :=
    (forall_hasProjectiveDimensionLE_one_iff_projective_of_mono _).1 inferInstance g
  exact key _ h3 h2

/-- **Theorem 7.1 of arXiv:2503.08862, cohomology**: let `n ≥ 1`, and let `k` be a commutative ring
for which all modules have projective dimension at most one, for instance `ℤ` or a field. The
singular cohomology of `AVR^m(Sⁿ; 2π/3)` with coefficients in every `k`-module `A` vanishes in all
degrees `m ≥ 2n + 2`. -/
theorem isZero_singularCohomology_two_pi_div_three (hn : 1 ≤ n) {k : Type} [CommRing k]
    [∀ W : ModuleCat.{0} k, HasProjectiveDimensionLE W 1] (A : ModuleCat.{0} k) {m : ℕ}
    (hm : 2 * n + 2 ≤ m) :
    IsZero ((TopCat.of (Thickening (GeoSphere n) (2 * π / 3))).singularCohomology
      (ModuleCat.of k k) k A m) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hp : Projective (ModuleCat.of k k) := inferInstance
  have : Projective (((singularHomologyFunctor (ModuleCat.{0} k) j).obj (ModuleCat.of k k)).obj
      (TopCat.of (Thickening (GeoSphere n) (2 * π / 3)))) := by
    rcases (show 2 * n + 1 ≤ j by omega).eq_or_lt with rfl | hj
    · exact projective_singularHomology_two_pi_div_three _ hn
    · exact Projective.of_iso (isZero_singularHomology_two_pi_div_three _ hn hj).isoZero.symm
        inferInstance
  exact TopCat.isZero_singularCohomology_succ_of_projective_homology _ _ A j
    (isZero_singularHomology_two_pi_div_three _ hn (by omega))

/-- Theorem 7.1 of arXiv:2503.08862 for coefficients in a module over a principal ideal domain, for
instance integral cohomology or cohomology over a field: for `n ≥ 1` the singular cohomology of
`AVR^m(Sⁿ; 2π/3)` vanishes in all degrees `m ≥ 2n + 2`. -/
theorem isZero_singularCohomology_two_pi_div_three_of_isPrincipalIdealRing (hn : 1 ≤ n) {k : Type}
    [CommRing k] [IsDomain k] [IsPrincipalIdealRing k] (A : ModuleCat.{0} k) {m : ℕ}
    (hm : 2 * n + 2 ≤ m) :
    IsZero ((TopCat.of (Thickening (GeoSphere n) (2 * π / 3))).singularCohomology
      (ModuleCat.of k k) k A m) :=
  isZero_singularCohomology_two_pi_div_three hn A hm

end Homology

end TopComb.AntiVietorisRips
