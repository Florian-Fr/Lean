module

public import TopComb.ConfigurationCells.PlaneStability

/-!
# Classes that vanish on the cells with a separated gap

Let `c : Fin N` be a gap between consecutive points. The cells of type `l : Fin N → Fin d` with
`l c = 0` consist of the configurations whose points `0, …, c` have smaller first coordinates than
the points `c + 1, …, N`. The union of the charts of these cells is `splitUnion`.

* `cellSet_inter_chartSet`: a cell with `l c ≠ 0` does not meet a chart with `l c = 0`;
* `exists_cellClassMap_eq_of_res`: a class of degree `i + 1` on the union of the charts of
  codimension at most `i + 1` that vanishes on the charts with `l c = 0` is the class of a cochain
  `z` with `z l = 0` for all `l` with `l c = 0`;
* `ker_cellClassMap`: the kernel of `cellClassMap` is the image of the coboundary map.

In terms of words, the restriction to the cells with `l c = 0` is the deconcatenation of a word at
the place `c`. See Section 4 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Module Topology
open TopComb.Height (F R H)
open TopComb.Geometry (Vec Conf UnorderedEuclidean)
open TopComb.Postnikov (pull)
open TopComb.ConfigurationCells

namespace TopComb.ConfigurationRestriction

variable {d N i : ℕ} {l m : Fin N → Fin d} {c : Fin N}

/-! ### Cells and charts -/

/-- The first coordinate is monotone on the tuples of a cell. -/
theorem monotone_first {x : Tuple d N} (hx : x ∈ cell l) {e : Fin d} (he : e.1 = 0) :
    Monotone fun p ↦ x p e :=
  Fin.monotone_iff_le_succ.2 fun k ↦ by
    rcases (Fin.le_def.2 (he ▸ Nat.zero_le (l k).1) : e ≤ l k).eq_or_lt with h | h
    · exact h ▸ (hx k).2.le
    · exact ((hx k).1 e h).le

/-- In a chart with `l c = 0` the points `0, …, c` have smaller first coordinates than the other
points. -/
theorem first_lt_of_mem_chart {x : Tuple d N} (hx : x ∈ chart m) (hm : (m c).1 = 0)
    {p q : Fin (N + 1)} (hp : p.1 ≤ c.1) (hq : c.1 < q.1) : x p (m c) < x q (m c) :=
  hx p q c hp hq fun _ _ _ ↦ Fin.le_def.2 (hm ▸ Nat.zero_le _)

/-- A cell with `l c ≠ 0` does not meet a chart with `m c = 0`. -/
theorem cellSet_inter_chartSet (hl : (l c).1 ≠ 0) (hm : (m c).1 = 0) :
    Disjoint (cellSet l) (chartSet m) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, h⟩
  obtain ⟨σ, hσ⟩ := ConfigurationCells.proj_eq_iff.1 h
  have hσ' (j) : p.1 j = q.1 (σ j) := congrFun hσ j
  have hmono := monotone_first hq hm
  have hlt {j j' : Fin (N + 1)} (h1 : j.1 ≤ c.1) (h2 : c.1 < j'.1) :
      q.1 (σ j) (m c) < q.1 (σ j') (m c) := by
    rw [← hσ', ← hσ']
    exact first_lt_of_mem_chart hp hm h1 h2
  -- the permutation preserves the points `0, …, c`
  have hmaps : Set.MapsTo σ {j | j.1 ≤ c.1} {j | j.1 ≤ c.1} := fun j hj ↦ by
    by_contra hj'
    obtain ⟨j', h1, h2⟩ : ∃ j' : Fin (N + 1), c.1 < j'.1 ∧ (σ j').1 ≤ c.1 := by
      by_contra! h1
      have h2 : Set.MapsTo σ {j | c.1 < j.1} {j | c.1 < j.1} := fun j hj ↦ h1 j hj
      have h3 : c.1 < j.1 := mem_of_perm_mem (i := j) h2 (show c.1 < (σ j).1 from not_le.1 hj')
      exact absurd h3 (not_lt.2 hj)
    exact (hlt hj h1).not_ge (hmono (Fin.le_def.2 (h2.trans (not_le.1 hj').le)))
  have h1 := hlt (j := σ.symm c.castSucc) (j' := σ.symm c.succ)
    (mem_of_perm_mem hmaps (by simp)) (not_le.1 fun h1 ↦ by
      have := hmaps h1
      simp at this)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
  exact h1.ne ((hq c).1 _ (Fin.lt_def.2 (by omega)))

/-- The intersection of a union of charts with the chart of a further cell. -/
theorem chartUnion_inter_of_split {s : Finset (Fin N → Fin d)}
    (h₁ : ∀ m, codim m < codim l → m ∈ s) (hc : (l c).1 ≠ 0)
    (h₂ : ∀ m ∈ s, codim m ≤ codim l ∨ (m c).1 = 0) (hl : l ∉ s) :
    chartUnion s ∩ chartSet l = chartSet l \ cellSet l := by
  have h3 := chartUnion_inter_chartSet (s := Finset.univ.filter fun m ↦ codim m < codim l)
    (l := l) (by simp) (by simpa using fun m hm ↦ le_of_lt hm) (by simp)
  refine Set.Subset.antisymm ?_ ?_
  · rintro z ⟨hz, hzl⟩
    refine ⟨hzl, fun hzc ↦ ?_⟩
    obtain ⟨m, hm, hzm⟩ := mem_chartUnion.1 hz
    rcases h₂ m hm with h | h
    · obtain ⟨p, hp, rfl⟩ := hzm
      obtain ⟨q, hq, h'⟩ := hzc
      have h4 := codim_le_of_proj_eq hp hq h'.symm
      exact hl (eq_of_proj_eq hp hq h'.symm (h.antisymm h4) ▸ hm)
    · exact Set.disjoint_left.1 (cellSet_inter_chartSet hc h) hzc hzm
  · rw [← h3]
    exact Set.inter_subset_inter_left _ (chartUnion_mono fun m hm ↦
      h₁ m (Finset.mem_filter.1 hm).2)

/-- If the link of `l` has no classes of degree `n`, then a class of degree `n + 1` that vanishes on
the charts in `s` vanishes on the union with the chart `l`. -/
theorem eq_zero_of_res_insert [DecidableEq (Fin N → Fin d)] {s : Finset (Fin N → Fin d)} {n : ℕ}
    (hL : chartUnion s ∩ chartSet l = chartSet l \ cellSet l) (h0 : codim l ≠ 0)
    (hn : codim l ≤ n) (x : H (chartUnion (insert l s)) (n + 1))
    (hx : res (chartUnion_mono (Finset.subset_insert l s)) (n + 1) x = 0) : x = 0 := by
  have hS : Subsingleton (H ↥(chartUnion s ∩ chartSet l) n) := by
    rw [hL]
    have := (isLink_chartSet l).finite n
    exact finrank_zero_iff.1 (by
      rw [(isLink_chartSet l).finrank_eq, linkDim_eq, ite_eq_right h0, ite_eq_right (by omega),
        ite_eq_right (by omega)])
  have hW : Subsingleton (H (chartSet l) (n + 1)) := by
    have := finrank_of_contractibleSpace (X := chartSet l) (n + 1)
    have hf := this.1
    exact finrank_zero_iff.1 this.2
  have e : chartUnion (insert l s) = chartUnion s ∪ chartSet l := chartUnion_insert
  have h := eq_zero_of_res (isOpen_chartUnion s) (isOpen_chartSet l)
    (fun y ↦ ⟨0, Subsingleton.elim _ _⟩) (x := res e.symm.subset (n + 1) x)
    (by rw [res_res]; exact hx) (Subsingleton.elim _ _)
  have h1 := congrArg (res e.subset (n + 1)) h
  rwa [res_res, res_refl, map_zero] at h1

/-! ### Classes that vanish on the charts with a separated gap -/

/-- The types of codimension at most `j` with `l c = 0`. -/
def splitTo (d : ℕ) (c : Fin N) (j : ℕ) : Finset (Fin N → Fin d) :=
  (upTo d N j).filter fun l ↦ (l c).1 = 0

theorem mem_splitTo {j : ℕ} : l ∈ splitTo d c j ↔ codim l ≤ j ∧ (l c).1 = 0 := by
  rw [splitTo, Finset.mem_filter, mem_upTo]

theorem splitTo_subset (d : ℕ) (c : Fin N) (j : ℕ) : splitTo d c j ⊆ upTo d N j :=
  Finset.filter_subset _ _

/-- The classes of the cells of codimension `i + 1` with `l c ≠ 0`. -/
def splitClasses (d : ℕ) (c : Fin N) (i : ℕ) : Submodule F (H (chartUnion (upTo d N (i + 1)))
    (i + 1)) :=
  ⨆ l : {l : CellIndex d N (i + 1) // (l.1 c).1 ≠ 0}, LinearMap.range (cellDelta l.1.2 i)

open Classical in
/-- A class of degree `i + 1` that vanishes on the charts with `l c = 0` vanishes on the union with
the charts of codimension at most `i`. -/
theorem res_eq_zero_of_split
    (y : H (chartUnion (upTo d N (i + 1))) (i + 1))
    (hy : res (chartUnion_mono (splitTo_subset d c (i + 1))) (i + 1) y = 0)
    (hs : splitTo d c (i + 1) ∪ upTo d N i ⊆ upTo d N (i + 1)) :
    res (chartUnion_mono hs) (i + 1) y = 0 := by
  have key (T : Finset (Fin N → Fin d)) : (∀ l ∈ T, codim l ≤ i ∧ (l c).1 ≠ 0) →
      (∀ l ∈ T, ∀ l', codim l' < codim l → l' ∈ splitTo d c (i + 1) ∪ T) →
      ∀ hs : splitTo d c (i + 1) ∪ T ⊆ upTo d N (i + 1),
        res (chartUnion_mono hs) (i + 1) y = 0 := by
    induction T using Finset.induction_on_max_value codim with
    | empty =>
      rw [Finset.union_empty]
      exact fun _ _ _ ↦ hy
    | insert l T hl hmax ih =>
      intro hT hsat
      rw [Finset.union_insert]
      intro hs
      obtain ⟨hli, hlc⟩ := hT l (Finset.mem_insert_self l T)
      have hsub := Finset.subset_insert l (splitTo d c (i + 1) ∪ T)
      have h0 : codim l ≠ 0 := fun h0 ↦
        hlc (Finset.sum_eq_zero_iff.1 h0 c (Finset.mem_univ c))
      have hsat' (l') (hl' : l' ∈ insert l T) (m) (hm : codim m < codim l') :
          m ∈ splitTo d c (i + 1) ∪ T := by
        have h1 := hsat l' hl' m hm
        rw [Finset.union_insert] at h1
        refine (Finset.mem_insert.1 h1).resolve_left ?_
        rintro rfl
        rcases Finset.mem_insert.1 hl' with rfl | h2
        · exact lt_irrefl _ hm
        · exact (hmax _ h2).not_gt hm
      refine eq_zero_of_res_insert (chartUnion_inter_of_split (hsat' l (Finset.mem_insert_self l T))
        hlc (fun m hm ↦ (Finset.mem_union.1 hm).elim (fun h ↦ .inr (mem_splitTo.1 h).2)
          fun h ↦ .inl (hmax m h)) fun h ↦ ?_) h0 hli _ ?_
      · exact (Finset.mem_union.1 h).elim (fun h ↦ hlc (mem_splitTo.1 h).2) hl
      · rw [res_res]
        exact ih (fun m hm ↦ hT m (Finset.mem_insert_of_mem hm))
          (fun m hm ↦ hsat' m (Finset.mem_insert_of_mem hm)) (hsub.trans hs)
  have h : splitTo d c (i + 1) ∪ (upTo d N i).filter (fun l ↦ (l c).1 ≠ 0) =
      splitTo d c (i + 1) ∪ upTo d N i := by
    ext l
    simp only [Finset.mem_union, mem_splitTo, Finset.mem_filter, mem_upTo]
    by_cases h : (l c).1 = 0 <;> simp [h]
    omega
  rw [← h] at hs
  have h1 := key _ (fun l hl ↦ ⟨mem_upTo.1 (Finset.mem_filter.1 hl).1, (Finset.mem_filter.1 hl).2⟩)
    (fun l hl l' hl' ↦ h ▸ Finset.mem_union_right _ (mem_upTo.2
      (hl'.le.trans (mem_upTo.1 (Finset.mem_filter.1 hl).1)))) hs
  have h2 := congrArg (res (chartUnion_mono h.symm.subset) (i + 1)) h1
  rwa [res_res, map_zero] at h2

/-- A class of degree `i + 1` that vanishes on the charts with `l c = 0` is a sum of classes of
cells with `l c ≠ 0`. -/
theorem mem_splitClasses (y : H (chartUnion (upTo d N (i + 1))) (i + 1))
    (hy : res (chartUnion_mono (splitTo_subset d c (i + 1))) (i + 1) y = 0) :
    y ∈ splitClasses d c i := by
  classical
  let s := splitTo d c (i + 1) ∪ upTo d N i
  have hsub₀ : s ⊆ upTo d N (i + 1) :=
    Finset.union_subset (splitTo_subset d c (i + 1)) (upTo_subset i.le_succ)
  have key (T : Finset (Fin N → Fin d)) (hT : ∀ l ∈ T, codim l = i + 1 ∧ (l c).1 ≠ 0) :
      ∀ hs : s ∪ T ⊆ upTo d N (i + 1), ∃ z ∈ splitClasses d c i,
        res (chartUnion_mono hs) (i + 1) z = res (chartUnion_mono hs) (i + 1) y := by
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.union_empty]
      exact fun hs ↦ ⟨0, zero_mem _, by rw [map_zero, res_eq_zero_of_split y hy hs]⟩
    | insert l T hl ih =>
      rw [Finset.union_insert]
      intro hs
      have hsub := Finset.subset_insert l (s ∪ T)
      obtain ⟨hlj, hlc⟩ := hT l (Finset.mem_insert_self l T)
      obtain ⟨z, hz, hzy⟩ := ih (fun m hm ↦ hT m (Finset.mem_insert_of_mem hm)) (hsub.trans hs)
      obtain ⟨t, ht⟩ := exists_res_cellDelta_eq hlj
        (fun m hm ↦ Finset.mem_union_left _ (Finset.mem_union_right _ (mem_upTo.2 (by omega))))
        (fun m hm ↦ mem_upTo.1 (hs (hsub hm)))
        (by simp [hl, hlj, hlc, mem_splitTo, mem_upTo]) hs
        (res (chartUnion_mono hs) (i + 1) (y - z))
        (by rw [res_res, map_sub, hzy, sub_self])
      refine ⟨z + cellDelta hlj i t, add_mem hz (Submodule.mem_iSup_of_mem
        ⟨⟨l, hlj⟩, hlc⟩ ⟨t, rfl⟩), ?_⟩
      rw [map_add, ht, map_sub, add_sub_cancel]
  have hu : s ∪ Finset.univ.filter (fun l ↦ codim l = i + 1 ∧ (l c).1 ≠ 0) =
      upTo d N (i + 1) := by
    refine Finset.Subset.antisymm (Finset.union_subset hsub₀ fun l hl ↦ ?_) fun l hl ↦ ?_
    · exact mem_upTo.2 (Finset.mem_filter.1 hl).2.1.le
    · have h := mem_upTo.1 hl
      simp only [s, Finset.mem_union, mem_splitTo, mem_upTo, Finset.mem_filter, Finset.mem_univ,
        true_and]
      omega
  obtain ⟨z, hz, hzy⟩ := key _ (fun l hl ↦ (Finset.mem_filter.1 hl).2) hu.subset
  have := congrArg (res (chartUnion_mono hu.symm.subset) (i + 1)) hzy
  rw [res_res, res_res, res_refl, res_refl] at this
  exact this ▸ hz

/-- **Classes that vanish on the charts with `l c = 0`.** Such a class of degree `i + 1` on the
union of the charts of codimension at most `i + 1` is the class of a cochain that is zero on all `l`
with `l c = 0`. -/
theorem exists_cellClassMap_eq_of_res (y : H (chartUnion (upTo d N (i + 1))) (i + 1))
    (hy : res (chartUnion_mono (splitTo_subset d c (i + 1))) (i + 1) y = 0) :
    ∃ z : CellIndex d N (i + 1) → F, (∀ l, (l.1 c).1 = 0 → z l = 0) ∧ cellClassMap d N i z = y := by
  classical
  refine Submodule.iSup_induction _ (motive := fun y ↦ ∃ z : CellIndex d N (i + 1) → F,
    (∀ l, (l.1 c).1 = 0 → z l = 0) ∧ cellClassMap d N i z = y) (mem_splitClasses y hy) ?_
    ⟨0, fun _ _ ↦ rfl, map_zero _⟩ ?_
  · rintro l _ ⟨x, rfl⟩
    obtain ⟨b, hb⟩ := exists_isConstant_sub_smul l.1.2 (not_isConstant_linkClass l.1) x
    have h := cellDelta_eq_zero_of_isConstant l.1.2 hb
    rw [map_sub, sub_eq_zero, map_smul] at h
    refine ⟨Pi.single l.1 b, fun m hm ↦ Pi.single_eq_of_ne ?_ _, ?_⟩
    · rintro rfl
      exact l.2 hm
    · rw [h, cellClassMap, Fintype.linearCombination_apply_single]
  · rintro _ _ ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨z + w, fun l hl ↦ by rw [Pi.add_apply, hz l hl, hw l hl, add_zero], map_add _ _ _⟩

/-! ### The kernel of the map to the classes -/

/-- **The relations between the classes of the cells** of codimension `i + 1` are the
coboundaries. -/
theorem ker_cellClassMap (d N i : ℕ) :
    LinearMap.ker (cellClassMap d N i) = LinearMap.range (coboundary d N i) := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rintro _ ⟨x, rfl⟩
    exact cellClassMap_coboundary x
  · have h1 := LinearMap.finrank_range_add_finrank_ker (cellClassMap d N i)
    rw [LinearMap.range_eq_top.2 (cellClassMap_surjective d N i), finrank_top,
      finrank_fintype_fun_eq_card] at h1
    have h2 := finrank_unordered_add_rank d N i
    have h3 : finrank F (H (UnorderedEuclidean d (N + 1)) (i + 1)) +
        finrank F (LinearMap.range (coboundary d N (i + 1))) =
          finrank F (H (chartUnion (upTo d N (i + 1))) (i + 1)) := by
      rw [finrank_unordered_eq_upTo (Nat.lt_succ_self (i + 1)), finrank_upTo_add_two,
        ← range_linkValues, add_comm, LinearMap.finrank_range_add_finrank_ker]
    omega

end TopComb.ConfigurationRestriction
