module

public import TopComb.ConfigurationCells.ConnectingSum
public import TopComb.ConfigurationCells.Pairing
public import TopComb.TransformationGroups.OrbitTypeSets

@[expose] public section

/-!
# The connecting maps of the cells

Let `X_j` be the union of the charts of the cells of codimension at most `j`. A cell of type `l` and
codimension `j` is closed in `X_j`, and the cover of `X_j` by the complement of the cell and by the
chart gives a map `cellDelta` from the cohomology of the link of the cell to the cohomology of
`X_j`.

* `iSup_range_cellDelta`: the images of these maps for all cells of codimension `i + 1` generate
  `Hⁱ⁺¹(X_{i+1}; 𝔽₂)`;
* `sum_cellDelta_res`: for a class `x` on `X_j` the sum of the images of the restrictions of `x` to
  the links of all cells of codimension `j + 1` is zero;
* `exists_linkClass`: a class on the link of `l` whose image under `cellDelta` restricts to the
  links of the cells of type `a` and codimension `codim l + 1` according to the parity of the number
  of elements of `rayPerms l a`.
-/

noncomputable section

namespace TopComb.ConfigurationCells

open Module Topology Metric
open TopComb.Height (F R H)
open TopComb.Geometry (Vec Conf UnorderedEuclidean)
open TopComb.Postnikov (pull pull_comp pull_id)

variable {d N : ℕ} {l : Fin N → Fin d} {i j : ℕ}

theorem chartUnion_inter_chartSet {s : Finset (Fin N → Fin d)}
    (h₁ : ∀ m, codim m < codim l → m ∈ s) (h₂ : ∀ m ∈ s, codim m ≤ codim l) (hl : l ∉ s) :
    chartUnion s ∩ chartSet l = chartSet l \ cellSet l := by
  classical
  refine chartUnion_inter (fun m hm m' h ↦ Finset.mem_insert_of_mem (h₁ m' ?_)) hl h₂
  rcases Finset.mem_insert.mp hm with rfl | hm
  · exact h
  · exact h.trans_le (h₂ m hm)

/-- The charts of codimension at most `j` except the chart `l`. -/
def without (j : ℕ) (l : Fin N → Fin d) : Finset (Fin N → Fin d) :=
  (upTo d N j).filter (· ≠ l)

theorem mem_without {m : Fin N → Fin d} : m ∈ without j l ↔ codim m ≤ j ∧ m ≠ l := by
  simp [without]

theorem without_union (h : codim l = j) :
    chartUnion (without j l) ∪ chartSet l = chartUnion (upTo d N j) := by
  classical
  rw [← chartUnion_insert]
  congr 1
  ext m
  rw [Finset.mem_insert, mem_without, mem_upTo]
  refine ⟨?_, fun hm ↦ (eq_or_ne m l).imp_right fun h ↦ ⟨hm, h⟩⟩
  rintro (rfl | hm)
  · exact h.le
  · exact hm.1

theorem without_inter (h : codim l = j) :
    chartUnion (without j l) ∩ chartSet l = chartSet l \ cellSet l :=
  chartUnion_inter_chartSet (fun m hm ↦ mem_without.mpr ⟨by omega, by rintro rfl; omega⟩)
    (fun m hm ↦ h ▸ (mem_without.mp hm).1) fun hl ↦ (mem_without.mp hl).2 rfl

/-- A point of `X_j` lies in the cell of `l` or in one of the other charts. -/
theorem mem_without_iff (h : codim l = j) {z : UnorderedEuclidean d (N + 1)}
    (hz : z ∈ chartUnion (upTo d N j)) : z ∈ chartUnion (without j l) ↔ z ∉ cellSet l := by
  have h₁ := (without_inter h).subset
  have h₂ := (without_inter h).symm.subset
  rcases (without_union h).symm.subset hz with hz | hz
  · exact ⟨fun _ hc ↦ (h₁ ⟨hz, cellSet_subset_chartSet l hc⟩).2 hc, fun _ ↦ hz⟩
  · exact ⟨fun hz' ↦ (h₁ ⟨hz', hz⟩).2, fun hc ↦ (h₂ ⟨hz, hc⟩).1⟩

/-- The connecting map of the cover of `X_j` by the complement of the cell of `l` and by the chart
of `l`, where `l` has codimension `j`. -/
def cellDelta (h : codim l = j) (i : ℕ) :
    H ↥(chartSet l \ cellSet l) i →ₗ[F] H (chartUnion (upTo d N j)) (i + 1) :=
  delta (isOpen_chartUnion (without j l)) (isOpen_chartSet l) (without_union h) (without_inter h) i

/-! ### Generators -/

/-- A class on the union with the chart `l` that vanishes on the union of the charts in `s` is a
restriction of a class of the image of `cellDelta`. -/
theorem exists_res_cellDelta_eq [DecidableEq (Fin N → Fin d)] (h : codim l = j)
    {s : Finset (Fin N → Fin d)} (h₁ : ∀ m, codim m < j → m ∈ s) (h₂ : ∀ m ∈ s, codim m ≤ j)
    (hl : l ∉ s) (hs : insert l s ⊆ upTo d N j) (y : H (chartUnion (insert l s)) (i + 1))
    (hy : res (chartUnion_mono (Finset.subset_insert l s)) (i + 1) y = 0) :
    ∃ t, res (chartUnion_mono hs) (i + 1) (cellDelta h i t) = y := by
  subst h
  have hX : chartUnion s ∪ chartSet l = chartUnion (insert l s) := chartUnion_insert.symm
  have hL := chartUnion_inter_chartSet h₁ h₂ hl
  have hW : chartSet l ⊆ chartUnion (insert l s) := hX ▸ Set.subset_union_right
  obtain ⟨t, ht⟩ := exists_delta_eq (isOpen_chartUnion s) (isOpen_chartSet l) hX hL
    (chartUnion_mono (Finset.subset_insert l s)) hW y hy (by
      have : Subsingleton (H (chartSet l) (i + 1)) := by
        have := finrank_of_contractibleSpace (X := chartSet l) (i + 1)
        have hf := this.1
        exact finrank_zero_iff.mp this.2
      exact Subsingleton.elim _ _)
  refine ⟨t, ?_⟩
  rw [cellDelta, res_delta _ _ _ _ (isOpen_chartUnion s) (isOpen_chartSet l) hX hL
    (chartUnion_mono fun m hm ↦ mem_without.mpr ⟨h₂ m hm, by rintro rfl; exact hl hm⟩)
    subset_rfl _ subset_rfl, res_refl, ht]

/-- The classes of the cells of codimension `i + 1` generate the group of degree `i + 1` of the
union of the charts of codimension at most `i + 1`. -/
theorem iSup_range_cellDelta (d N i : ℕ) :
    ⨆ l : {l : Fin N → Fin d // codim l = i + 1}, LinearMap.range (cellDelta l.2 i) = ⊤ := by
  classical
  have key (T : Finset (Fin N → Fin d)) (hT : ∀ l ∈ T, codim l = i + 1) :
      ∀ (hs : upTo d N i ∪ T ⊆ upTo d N (i + 1)) (y : H (chartUnion (upTo d N i ∪ T)) (i + 1)),
        ∃ z ∈ ⨆ l : {l : Fin N → Fin d // codim l = i + 1}, LinearMap.range (cellDelta l.2 i),
          res (chartUnion_mono hs) (i + 1) z = y := by
    induction T using Finset.induction_on with
    | empty =>
      intro hs y
      refine ⟨0, zero_mem _, ?_⟩
      have : Subsingleton (H (chartUnion (upTo d N i ∪ ∅)) (i + 1)) := by
        rw [Finset.union_empty]
        refine (cellBound_chartUnion _ (saturated_upTo d N i)).subsingleton
          (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun l hl h ↦ ?_))
        have := mem_upTo.mp hl
        omega
      exact Subsingleton.elim _ _
    | insert l T hl ih =>
      rw [Finset.union_insert]
      intro hs y
      have hsub := Finset.subset_insert l (upTo d N i ∪ T)
      have hlj := hT l (Finset.mem_insert_self l T)
      obtain ⟨z, hz, hzy⟩ := ih (fun m hm ↦ hT m (Finset.mem_insert_of_mem hm)) (hsub.trans hs)
        (res (chartUnion_mono hsub) (i + 1) y)
      obtain ⟨t, ht⟩ := exists_res_cellDelta_eq hlj
        (fun m hm ↦ Finset.mem_union_left _ (mem_upTo.mpr (by omega)))
        (fun m hm ↦ mem_upTo.mp (hs (hsub hm)))
        (by simp [hl, hlj]) hs (y - res (chartUnion_mono hs) (i + 1) z)
        (by rw [map_sub, res_res, hzy, sub_self])
      refine ⟨z + cellDelta hlj i t, add_mem hz (Submodule.mem_iSup_of_mem ⟨l, hlj⟩ ⟨t, rfl⟩), ?_⟩
      rw [map_add, ht, add_sub_cancel]
  refine eq_top_iff.mpr fun y _ ↦ ?_
  have hu : upTo d N i ∪ Finset.univ.filter (fun l ↦ codim l = i + 1) = upTo d N (i + 1) := by
    ext l
    simp only [Finset.mem_union, mem_upTo, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  obtain ⟨z, hz, hzy⟩ := key _ (fun l hl ↦ (Finset.mem_filter.mp hl).2) hu.subset
    (res (chartUnion_mono hu.subset) (i + 1) y)
  have := congrArg (res (chartUnion_mono hu.symm.subset) (i + 1)) hzy
  rw [res_res, res_res, res_refl, res_refl] at this
  exact this ▸ hz

/-! ### The relation -/

/-- The space of unordered configurations is metrizable. -/
theorem metrizableSpace_unordered (d n : ℕ) :
    TopologicalSpace.MetrizableSpace (UnorderedEuclidean d n) := by
  let _ : TopologicalSpace (Equiv.Perm (Fin n)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin n)) := ⟨rfl⟩
  have : ContinuousConstSMul (Equiv.Perm (Fin n)) (Conf d n) :=
    ⟨(Geometry.configuration_cover d n).continuous_const_smul⟩
  have : ContinuousSMul (Equiv.Perm (Fin n)) (Conf d n) :=
    ⟨continuous_prod_of_discrete_left.mpr fun σ ↦ continuous_const_smul σ⟩
  exact metrizableSpace_orbitRel_quotient_of_metrizableSpace

/-- Finitely many disjoint closed subsets of a metrizable space have disjoint open
neighbourhoods. -/
theorem exists_disjoint_nhds {Z ι : Type*} [TopologicalSpace Z] [TopologicalSpace.MetrizableSpace Z]
    [Finite ι] {S : ι → Set Z} (hS : ∀ k, IsClosed (S k))
    (hd : Pairwise (Function.onFun Disjoint S)) : ∃ V : ι → Set Z, (∀ k, IsOpen (V k)) ∧
      Pairwise (Function.onFun Disjoint V) ∧ ∀ k, S k ⊆ V k := by
  let := TopologicalSpace.metrizableSpaceMetric Z
  refine ⟨fun k ↦ {z | ∀ m, m ≠ k → infEDist z (S k) < infEDist z (S m)}, fun k ↦ ?_,
    fun k m hkm ↦ Set.disjoint_left.mpr fun z hz hz' ↦ lt_asymm (hz m hkm.symm) (hz' k hkm),
    fun k z hz m hm ↦ ?_⟩
  · simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun m ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt continuous_infEDist continuous_infEDist
  · rw [infEDist_zero_of_mem hz, pos_iff_ne_zero]
    exact fun h ↦ Set.disjoint_left.mp (hd hm.symm) hz
      ((mem_iff_infEDist_zero_of_closed (hS m)).mpr h)

/-- **The relation between the classes of the cells.** For a class `x` on `X_j` the images of the
restrictions of `x` to the links of the cells of codimension `j + 1` have the sum zero. -/
theorem sum_cellDelta_res (x : H (chartUnion (upTo d N j)) i) :
    ∑ l : {l : Fin N → Fin d // codim l = j + 1},
      cellDelta l.2 i (res (link_subset_chartUnion l.2) i x) = 0 := by
  let X := chartUnion (upTo d N (j + 1))
  have := metrizableSpace_unordered d (N + 1)
  let S (l : {l : Fin N → Fin d // codim l = j + 1}) : Set X := {z | z.1 ∈ cellSet l.1}
  have hS (l) : (S l)ᶜ = {z : X | z.1 ∈ chartUnion (without (j + 1) l.1)} :=
    Set.ext fun z ↦ (mem_without_iff l.2 z.2).symm
  have hSo (l) : IsOpen (S l)ᶜ :=
    hS l ▸ (isOpen_chartUnion _).preimage continuous_subtype_val
  have hSd : Pairwise (Function.onFun Disjoint S) := fun l m hlm ↦
    Set.disjoint_left.mpr fun z ⟨p, hp, h⟩ ⟨q, hq, h'⟩ ↦
      hlm (Subtype.ext (eq_of_mem_cell hp hq (h.trans h'.symm)))
  obtain ⟨V, hV, hVd, hSV⟩ := exists_disjoint_nhds (fun l ↦ isOpen_compl_iff.mp (hSo l)) hSd
  let W (l : {l : Fin N → Fin d // codim l = j + 1}) : Set X := V l ∩ {z | z.1 ∈ chartSet l.1}
  have hW (l) : IsOpen (W l) :=
    (hV l).inter ((isOpen_chartSet l.1).preimage continuous_subtype_val)
  have hSW (l) : (S l)ᶜ ∪ W l = Set.univ := Set.eq_univ_of_forall fun z ↦
    or_iff_not_imp_left.mpr fun h ↦ ⟨hSV l (not_not.mp h),
      cellSet_subset_chartSet l.1 (not_not.mp h)⟩
  let U : Set X := {z | z.1 ∈ chartUnion (upTo d N j)}
  have hU : IsOpen U := (isOpen_chartUnion _).preimage continuous_subtype_val
  have hUS (z : X) : z ∈ U ↔ ∀ l, z ∉ S l := by
    constructor
    · rintro hz l ⟨q, hq, h⟩
      obtain ⟨m, hm, p, hp, h'⟩ := mem_chartUnion.mp hz
      have := codim_le_of_proj_eq hp hq (h'.trans h.symm)
      have := mem_upTo.mp hm
      have := l.2
      omega
    · intro hz
      obtain ⟨m, hm⟩ := exists_mem_cellSet z.1
      obtain ⟨m', hm', p, hp, h⟩ := mem_chartUnion.mp z.2
      obtain ⟨q, hq, h'⟩ := hm
      have h₁ := codim_le_of_proj_eq hp hq (h.trans h'.symm)
      have h₂ := mem_upTo.mp hm'
      have h₃ : codim m ≠ j + 1 := fun h₃ ↦ hz ⟨m, h₃⟩ ⟨q, hq, h'⟩
      exact mem_chartUnion.mpr ⟨m, mem_upTo.mpr (by omega), q, cell_subset_chart m hq, h'⟩
  have hsub (l) : (S l)ᶜ ∩ W l ⊆ U ∩ ⋃ m, W m := by
    refine fun z hz ↦ ⟨(hUS z).mpr fun m hm ↦ ?_, Set.mem_iUnion.mpr ⟨l, hz.2⟩⟩
    by_cases hlm : m = l
    · subst hlm
      exact hz.1 hm
    · exact Set.disjoint_left.mp (hVd hlm) (hSV m hm) hz.2.1
  let f : C(U, chartUnion (upTo d N j)) := ⟨fun z ↦ ⟨z.1.1, z.2⟩, by fun_prop⟩
  have h : U ∪ ⋃ m, W m = Set.univ := Set.eq_univ_of_forall fun z ↦ by
    by_cases hz : z ∈ U
    · exact .inl hz
    · obtain ⟨l, hl⟩ := not_forall.mp (mt (hUS z).mpr hz)
      exact .inr (Set.mem_iUnion.mpr ⟨l, (Set.eq_univ_iff_forall.mp (hSW l) z).resolve_left
        fun h ↦ hl h⟩)
  have h₀ := connecting_eq_sum hSo hW
    (fun l m hlm ↦ (hVd hlm).mono Set.inter_subset_left Set.inter_subset_left) hSW hU
    (isOpen_iUnion hW) h hUS rfl hsub (res Set.inter_subset_left i (pull f R i x))
  rw [connecting_res_left] at h₀
  refine Eq.trans (Finset.sum_congr rfl fun l _ ↦ ?_) h₀.symm
  let f' : C(↥((S l)ᶜ ∩ W l), ↥(chartSet l.1 \ cellSet l.1)) :=
    ⟨fun z ↦ ⟨z.1.1, z.2.2.2, z.2.1⟩, by fun_prop⟩
  have h₁ := pull_delta (isOpen_chartUnion (without (j + 1) l.1)) (isOpen_chartSet l.1)
    (without_union l.2) (without_inter l.2) (hSo l) (hW l) (hSW l) (ContinuousMap.id X)
    (fun z hz ↦ (hS l).subset hz) (fun z hz ↦ hz.2) f' (fun _ ↦ rfl)
    (res (link_subset_chartUnion l.2) i x)
  rw [pull_id] at h₁
  refine h₁.trans (congrArg _ ?_)
  rw [res_res]
  exact (pull_comp f' (ContinuousMap.inclusion (link_subset_chartUnion l.2)) R i x).symm.trans
    (pull_comp (ContinuousMap.inclusion ((hsub l).trans Set.inter_subset_left)) f R i x)

end TopComb.ConfigurationCells
