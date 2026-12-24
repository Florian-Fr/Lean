module

public import TopComb.TransformationGroups.EquivariantTubularNeighborhood.InvariantRadius
public import TopComb.TransformationGroups.BasicExamples.OrbitSpaceProperties
public import TauCeti.Geometry.Lie.Basic

/-!
# Invariant neighbourhoods, cut-off functions and exhaustions

Let the compact Lie group `G` act smoothly on the manifold `M`. These are the invariant forms of
three standard constructions, used for equivariant approximation (G. E. Bredon, *Introduction to
Compact Transformation Groups*, Academic Press, 1972, Section VI.4).

* `exists_isCompact_invariant_nhds`: a compact invariant set has compact invariant
  neighbourhoods in every open invariant set that contains it;
* `exists_invariant_contMDiff_cutoff`: smooth invariant functions with values in `[0, 1]` that are
  `1` near a closed invariant set and have their support in a given open invariant neighbourhood;
* `exists_invariant_exhaustion`: an invariant function `f ≥ 0` with compact sets `{f ≤ c}`, for a
  locally compact and `σ`-compact space.
-/

public section

open Set Topology Filter MeasureTheory Manifold Function Pointwise

open scoped ContDiff Manifold

namespace TopComb

section Topological

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]

/-- The interior of an invariant set is invariant. -/
theorem smul_mem_interior [ContinuousConstSMul G X] {C : Set X} (hC : ∀ (g : G), ∀ x ∈ C, g • x ∈ C)
    (g : G) {x : X} (hx : x ∈ interior C) : g • x ∈ interior C := by
  have h1 : g • interior C ⊆ C := by
    rintro _ ⟨y, hy, rfl⟩
    exact hC g y (interior_subset hy)
  exact interior_maximal h1 (isOpen_interior.smul g) (smul_mem_smul_set hx)

omit [TopologicalSpace X] in
/-- The complement of an invariant set is invariant. -/
theorem smul_mem_compl {C : Set X} (hC : ∀ (g : G), ∀ x ∈ C, g • x ∈ C) (g : G) {x : X}
    (hx : x ∈ Cᶜ) : g • x ∈ Cᶜ := fun h ↦ hx (by simpa using hC g⁻¹ _ h)

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X]

omit [IsTopologicalGroup G] in
/-- **Compact invariant neighbourhoods.** For a compact group `G` acting on a locally compact space,
an open invariant set that contains the compact set `K` contains a compact invariant neighbourhood
of `K`. -/
theorem exists_isCompact_invariant_nhds [LocallyCompactSpace X] {K O : Set X} (hK : IsCompact K)
    (hO : IsOpen O) (hOi : ∀ (g : G), ∀ x ∈ O, g • x ∈ O) (hKO : K ⊆ O) :
    ∃ C : Set X, IsCompact C ∧ (∀ (g : G), ∀ x ∈ C, g • x ∈ C) ∧ K ⊆ interior C ∧ C ⊆ O := by
  obtain ⟨C, hC, hKC, hCO⟩ := exists_compact_between hK hO hKO
  refine ⟨(univ : Set G) • C, isCompact_univ.smul_set hC, ?_, ?_, ?_⟩
  · rintro g _ ⟨h, -, y, hy, rfl⟩
    exact ⟨g * h, mem_univ _, y, hy, mul_smul g h y⟩
  · exact hKC.trans (interior_mono fun y hy ↦ ⟨1, mem_univ _, y, hy, one_smul G y⟩)
  · rintro _ ⟨h, -, y, hy, rfl⟩
    exact hOi h y (hCO hy)

/-- The function takes a value on each orbit that is not larger than its average. -/
theorem exists_le_invariantAverage (φ : C(X, ℝ)) (x : X) :
    ∃ g : G, φ (g • x) ≤ invariantAverage G φ x := by
  obtain ⟨g₀, -, hg₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (orbitFunction G φ x).continuous.continuousOn
  have h1 : 0 ≤ haarIntegral G (orbitFunction G φ x - φ (g₀ • x) • (1 : C(G, ℝ))) :=
    haarIntegral_nonneg _ fun g ↦ by
      simpa [orbitFunction] using (hg₀ (mem_univ g) : φ (g₀ • x) ≤ φ (g • x))
  rw [map_sub, map_smul, haarIntegral_one, smul_eq_mul, mul_one, sub_nonneg] at h1
  exact ⟨g₀, h1⟩

/-- The average of a function that is constant on the orbit of `x` has its value at `x`. -/
theorem invariantAverage_eq_of_forall {φ : C(X, ℝ)} {x : X} {c : ℝ} (h : ∀ g : G, φ (g • x) = c) :
    invariantAverage G φ x = c := by
  have h1 : orbitFunction G φ x = c • (1 : C(G, ℝ)) := by
    ext g
    simpa [orbitFunction] using h g
  rw [invariantAverage_apply, h1, map_smul, haarIntegral_one, smul_eq_mul, mul_one]

/-- The average of a function with values at most `1` has values at most `1`. -/
theorem invariantAverage_le_one {φ : C(X, ℝ)} (h : ∀ x, φ x ≤ 1) (x : X) :
    invariantAverage G φ x ≤ 1 := by
  have h1 : 0 ≤ haarIntegral G (1 - orbitFunction G φ x) :=
    haarIntegral_nonneg _ fun g ↦ by simpa [orbitFunction] using h (g • x)
  rwa [map_sub, haarIntegral_one, sub_nonneg] at h1

variable (G X) in
/-- **Invariant exhaustions** (Bredon, *Introduction to Compact Transformation Groups*, p. 319).
For a compact group `G` acting on a locally compact and `σ`-compact Hausdorff space there is a
continuous invariant function `f ≥ 0` for which the sets `{f ≤ c}` are compact. -/
theorem exists_invariant_exhaustion [LocallyCompactSpace X] [SigmaCompactSpace X] [T2Space X] :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧ (∀ (g : G) x, f (g • x) = f x) ∧
      ∀ c, IsCompact {x | f x ≤ c} := by
  classical
  let K : CompactExhaustion X := default
  obtain ⟨p, hp⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun x ↦ {c : ℝ | (K.find x : ℝ) ≤ c}) (fun x ↦ convex_Ici _) fun x ↦ by
      refine ⟨(K.find x + 1 : ℕ), ?_⟩
      have h1 : K (K.find x + 1) ∈ 𝓝 x := mem_interior_iff_mem_nhds.1
        (K.subset_interior_succ _ (K.mem_find x))
      filter_upwards [h1] with y hy
      exact_mod_cast K.mem_iff_find_le.1 hy
  refine ⟨invariantAverage G p, (invariantAverage G p).continuous,
    invariantAverage_nonneg fun x ↦ (Nat.cast_nonneg _).trans (hp x),
    fun g x ↦ invariantAverage_smul p g x, fun c ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge c
  refine (isCompact_univ.smul_set (K.isCompact n) :
    IsCompact ((univ : Set G) • K n)).of_isClosed_subset
    (isClosed_le (invariantAverage G p).continuous continuous_const) fun x hx ↦ ?_
  obtain ⟨g, hg⟩ := exists_le_invariantAverage (G := G) p x
  have h1 : K.find (g • x) ≤ n := by
    exact_mod_cast (((hp (g • x)).trans hg).trans hx).trans hn
  exact ⟨g⁻¹, mem_univ _, g • x, K.mem_iff_find_le.2 h1, inv_smul_smul g x⟩

end Topological

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

include I in
/-- **Smooth invariant cut-off functions.** Let the compact Lie group `G` act smoothly on `M`, and
let the open invariant set `N` contain the closed invariant set `K`. There is a smooth invariant
function `χ : M → [0, 1]` with support in `N` that is `1` on an open invariant set containing
`K`. -/
theorem exists_invariant_contMDiff_cutoff {K N : Set M} (hK : IsClosed K)
    (hKi : ∀ (g : G), ∀ x ∈ K, g • x ∈ K) (hN : IsOpen N) (hNi : ∀ (g : G), ∀ x ∈ N, g • x ∈ N)
    (hKN : K ⊆ N) :
    ∃ χ : M → ℝ, ContMDiff IM 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ (g : G) x, χ (g • x) = χ x) ∧ (∀ x, 0 ≤ χ x) ∧
      (∀ x, χ x ≤ 1) ∧ tsupport χ ⊆ N ∧
        ∃ V : Set M, IsOpen V ∧ (∀ (g : G), ∀ x ∈ V, g • x ∈ V) ∧ K ⊆ V ∧ ∀ x ∈ V, χ x = 1 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have : LocallyCompactSpace HM := IM.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace HM M
  obtain ⟨w, hw, hKw, hwN⟩ := normal_exists_closure_subset hK hN hKN
  obtain ⟨u, hu, hKu, huw⟩ := normal_exists_closure_subset hK hw hKw
  obtain ⟨V, hV, hVi, hKV, hVu⟩ := exists_isOpen_invariant_of_isClosed (G := G) hKi
    (hu.mem_nhdsSet.2 hKu)
  obtain ⟨s, hs0, hs1, hs⟩ := exists_contMDiffMap_zero_one_of_isClosed IM (n := ⊤)
    hw.isClosed_compl isClosed_closure (disjoint_left.2 fun x hx hx' ↦ hx (huw hx'))
  have hsm : ContMDiff IM 𝓘(ℝ, ℝ) ∞ s := s.contMDiff
  let φ : C(M, ℝ) := ⟨s, hsm.continuous⟩
  refine ⟨invariantAverage G φ, contMDiff_invariantAverage I φ hsm,
    fun g x ↦ invariantAverage_smul φ g x, invariantAverage_nonneg fun x ↦ (hs x).1,
    invariantAverage_le_one fun x ↦ (hs x).2, ?_, V, hV, hVi, hKV, fun x hx ↦ ?_⟩
  · refine (tsupport_invariantAverage_subset (G := G) φ).trans ?_
    rintro _ ⟨g, -, y, hy, rfl⟩
    refine hNi g y (hwN (closure_mono (fun z hz ↦ ?_) hy))
    by_contra hzw
    exact hz (hs0 hzw)
  · exact invariantAverage_eq_of_forall fun g ↦ hs1 (subset_closure (hVu (hVi g x hx)))

end Smooth

end TopComb
