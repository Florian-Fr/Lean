module

public import TopComb.TransformationGroups.HaarIntegral
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Invariant partitions of unity

Haar averaging of partitions of unity on a space with an action of a compact group
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, (3.12)):

* `exists_isOpen_superset_finite_of_locallyFinite`: a locally finite family meets only finitely
  many members on some open neighbourhood of a compact set;
* `invariantAverage φ`: the average `x ↦ ∫_G φ(g x) dg` of a continuous function, an invariant
  continuous function (`invariantAverage_smul`) with support in `G · supp φ`;
* `averagePartitionOfUnity φ`: the averages of the members of a partition of unity form an
  invariant partition of unity;
* `exists_invariant_partitionOfUnity_isSubordinate`: on a paracompact Hausdorff `G`-space, every
  open cover by invariant sets has a subordinate partition of unity by invariant functions.
-/

@[expose] public section

open Set Filter Topology Function Pointwise

namespace TopComb

/-- A locally finite family of sets meets only finitely many of its members on some open
neighbourhood of a compact set. -/
theorem exists_isOpen_superset_finite_of_locallyFinite {ι X : Type*} [TopologicalSpace X]
    {f : ι → Set X} (hf : LocallyFinite f) {s : Set X} (hs : IsCompact s) :
    ∃ N, IsOpen N ∧ s ⊆ N ∧ {i | (f i ∩ N).Nonempty}.Finite := by
  refine hs.induction_on
    (p := fun s => ∃ N, IsOpen N ∧ s ⊆ N ∧ {i | (f i ∩ N).Nonempty}.Finite)
    ⟨∅, isOpen_empty, subset_rfl, by simp⟩
    (fun s t hst ⟨N, hN, htN, hfin⟩ => ⟨N, hN, hst.trans htN, hfin⟩)
    (fun s t ⟨N, hN, hsN, hfN⟩ ⟨M, hM, htM, hfM⟩ => ⟨N ∪ M, hN.union hM,
      union_subset_union hsN htM, (hfN.union hfM).subset fun i ⟨y, hy1, hy2⟩ =>
        hy2.elim (fun h => Or.inl ⟨y, hy1, h⟩) fun h => Or.inr ⟨y, hy1, h⟩⟩) ?_
  intro x _
  obtain ⟨t, ht, hfin⟩ := hf x
  exact ⟨interior t, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 ht), interior t,
    isOpen_interior, subset_rfl, hfin.subset fun i ⟨y, hy1, hy2⟩ => ⟨y, hy1, interior_subset hy2⟩⟩

section Average

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

variable (G) in
/-- The function `g ↦ φ(g x)` on `G`. -/
def orbitFunction (φ : C(X, ℝ)) (x : X) : C(G, ℝ) :=
  ⟨fun g => φ (g • x), by fun_prop⟩

variable (G) in
/-- The Haar average `x ↦ ∫_G φ(g x) dg` of a continuous function `φ` (tom Dieck,
*Transformation Groups*, proof of (3.12)). -/
noncomputable def invariantAverage (φ : C(X, ℝ)) : C(X, ℝ) where
  toFun x := haarIntegral G (orbitFunction G φ x)
  continuous_toFun := by
    borelize G
    have h : (fun x => haarIntegral G (orbitFunction G φ x)) =
        fun x => ∫ g, φ (g • x) ∂TauCeti.haarProb G :=
      funext fun x => haarIntegral_eq_integral _
    rw [h]
    exact continuous_integral_of_compactSpace (fun p : G × X => φ (p.1 • p.2)) (by fun_prop)

theorem invariantAverage_apply (φ : C(X, ℝ)) (x : X) :
    invariantAverage G φ x = haarIntegral G (orbitFunction G φ x) :=
  rfl

/-- The average is an invariant function. -/
theorem invariantAverage_smul (φ : C(X, ℝ)) (h : G) (x : X) :
    invariantAverage G φ (h • x) = invariantAverage G φ x := by
  have : orbitFunction G φ (h • x) = (orbitFunction G φ x).comp (ContinuousMap.mulRight h) := by
    ext g
    simp [orbitFunction, mul_smul]
  rw [invariantAverage_apply, this, haarIntegral_comp_mulRight, invariantAverage_apply]

theorem invariantAverage_nonneg {φ : C(X, ℝ)} (hφ : ∀ x, 0 ≤ φ x) (x : X) :
    0 ≤ invariantAverage G φ x :=
  haarIntegral_nonneg _ fun _ => hφ _

/-- If the average is nonzero at `x`, then `φ` is nonzero somewhere on the orbit of `x`. -/
theorem exists_ne_zero_of_invariantAverage_ne_zero {φ : C(X, ℝ)} {x : X}
    (h : invariantAverage G φ x ≠ 0) : ∃ g : G, φ (g • x) ≠ 0 := by
  by_contra hne
  push Not at hne
  apply h
  have : orbitFunction G φ x = 0 := by
    ext g
    exact hne g
  rw [invariantAverage_apply, this, map_zero]

theorem support_invariantAverage_subset (φ : C(X, ℝ)) :
    support (invariantAverage G φ) ⊆ (univ : Set G) • support φ := by
  intro x hx
  obtain ⟨g, hg⟩ := exists_ne_zero_of_invariantAverage_ne_zero hx
  exact ⟨g⁻¹, mem_univ _, g • x, hg, inv_smul_smul g x⟩

theorem tsupport_invariantAverage_subset (φ : C(X, ℝ)) :
    tsupport (invariantAverage G φ) ⊆ (univ : Set G) • tsupport φ :=
  closure_minimal ((support_invariantAverage_subset φ).trans
      (smul_subset_smul_left (subset_tsupport φ)))
    ((isClosed_tsupport φ).smul_left_of_isCompact isCompact_univ)

/-- The averages of the members of a partition of unity sum to `1`. -/
theorem finsum_invariantAverage_eq_one {ι : Type*} (φ : PartitionOfUnity ι X) (x : X) :
    ∑ᶠ i, invariantAverage G (φ i) x = 1 := by
  have hfin := φ.locallyFinite.finite_nonempty_inter_compact
    (isCompact_range (by fun_prop : Continuous fun g : G => g • x))
  have hsupp : support (fun i => invariantAverage G (φ i) x) ⊆ hfin.toFinset := by
    intro i hi
    obtain ⟨g, hg⟩ := exists_ne_zero_of_invariantAverage_ne_zero hi
    exact hfin.mem_toFinset.2 ⟨g • x, hg, g, rfl⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  simp only [invariantAverage_apply]
  rw [← map_sum]
  have : ∑ i ∈ hfin.toFinset, orbitFunction G (φ i) x = 1 := by
    ext g
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.one_apply]
    change ∑ i ∈ hfin.toFinset, φ i (g • x) = 1
    rw [← finsum_eq_sum_of_support_subset (fun i => φ i (g • x)) fun i hi =>
      hfin.mem_toFinset.2 ⟨g • x, hi, g, rfl⟩]
    exact φ.sum_eq_one (mem_univ _)
  rw [this, haarIntegral_one]

/-- **Averaging a partition of unity over a compact group** (tom Dieck, *Transformation Groups*,
proof of (3.12)): the averages of the members of a partition of unity form a partition of unity
by invariant functions. -/
noncomputable def averagePartitionOfUnity {ι : Type*} (φ : PartitionOfUnity ι X) :
    PartitionOfUnity ι X where
  toFun i := invariantAverage G (φ i)
  locallyFinite' := by
    intro x
    obtain ⟨N, hN, hsN, hfin⟩ := exists_isOpen_superset_finite_of_locallyFinite φ.locallyFinite
      (isCompact_range (by fun_prop : Continuous fun g : G => g • x))
    obtain ⟨u, v, -, hv, hu, hxv, huv⟩ := generalized_tube_lemma
      (isCompact_univ : IsCompact (univ : Set G)) isCompact_singleton
      (hN.preimage (continuous_smul : Continuous fun p : G × X => p.1 • p.2)) (by
        rintro ⟨g, y⟩ ⟨-, hy⟩
        rw [mem_singleton_iff] at hy
        subst hy
        exact hsN ⟨g, rfl⟩)
    refine ⟨v, hv.mem_nhds (hxv rfl), hfin.subset ?_⟩
    rintro i ⟨y, hy1, hy2⟩
    obtain ⟨g, hg⟩ := exists_ne_zero_of_invariantAverage_ne_zero hy1
    exact ⟨g • y, hg, huv (mk_mem_prod (hu (mem_univ g)) hy2)⟩
  nonneg' i x := invariantAverage_nonneg (fun y => φ.nonneg i y) x
  sum_eq_one' x _ := finsum_invariantAverage_eq_one φ x
  sum_le_one' x := (finsum_invariantAverage_eq_one φ x).le

theorem averagePartitionOfUnity_apply {ι : Type*} (φ : PartitionOfUnity ι X) (i : ι) (x : X) :
    averagePartitionOfUnity (G := G) φ i x = invariantAverage G (φ i) x :=
  rfl

/-- **Invariant numerations** (tom Dieck, *Transformation Groups*, (3.12)): let a compact group
`G` act on a paracompact Hausdorff space `X`. Every open cover of `X` by invariant sets has a
subordinate partition of unity by invariant functions. -/
theorem exists_invariant_partitionOfUnity_isSubordinate [T2Space X] [ParacompactSpace X]
    {ι : Type*} (U : ι → Set X) (hUo : ∀ i, IsOpen (U i))
    (hUi : ∀ i (g : G) x, x ∈ U i → g • x ∈ U i) (hU : ⋃ i, U i = univ) :
    ∃ ψ : PartitionOfUnity ι X, ψ.IsSubordinate U ∧ ∀ i (g : G) x, ψ i (g • x) = ψ i x := by
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hUo hU.ge
  refine ⟨averagePartitionOfUnity (G := G) φ, fun i => ?_, fun i g x => invariantAverage_smul _ g x⟩
  refine (tsupport_invariantAverage_subset (G := G) (φ i)).trans ?_
  rintro _ ⟨g, -, y, hy, rfl⟩
  exact hUi i g y (hφ i hy)

end Average

end TopComb
