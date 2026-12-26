module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.Preorder.Finite

/-!
# Building sets and nested sets

A **building set** on a finite set `ι` is a family `ℬ` of nonempty subsets that contains the
singletons and with two intersecting members their union. A subfamily `N` is **nested** if a union of
members of `N` that belongs to `ℬ` is one of these members (`TopComb.Polytopes.IsNested`).
`TopComb.Polytopes.isNested_iff` is the usual form of the definition: two members of `N` are disjoint
or one contains the other, and the union of at least two pairwise disjoint members is not in `ℬ`.

* `TopComb.Polytopes.IsBuildingSet.free_nonempty`: for a nested set `N` and `J ∈ ℬ`, the members of
  `N` that do not contain `J` do not cover `J`.
* `TopComb.Polytopes.IsBuildingSet.exists_free`: a member `I ≠ univ` of `ℬ` that is not in `N` meets
  the free part of some `J ∈ ℬ` that is not a subset of `I`.
* `TopComb.Polytopes.components`: the maximal members of `ℬ` in a set form a partition of the set.
* `TopComb.Polytopes.isNested_biUnion_components`: the components of the members of a chain of sets
  are nested.

## References

* A. Postnikov, *Permutohedra, associahedra, and beyond*, 2009.
* E. M. Feichtner and B. Sturmfels, *Matroid polytopes, nested sets and Bergman fans*, 2005.
-/

@[expose] public section

namespace TopComb.Polytopes

variable {ι : Type*} [DecidableEq ι]

/-- A **building set**: a family of nonempty finite sets that contains the singletons and, with two
intersecting members, their union. -/
structure IsBuildingSet (ℬ : Finset (Finset ι)) : Prop where
  nonempty : ∀ I ∈ ℬ, I.Nonempty
  singleton_mem : ∀ i, {i} ∈ ℬ
  union_mem : ∀ I ∈ ℬ, ∀ J ∈ ℬ, (I ∩ J).Nonempty → I ∪ J ∈ ℬ

/-- `N ⊆ ℬ` is **nested** if a union of members of `N` that belongs to `ℬ` is one of these members. -/
def IsNested (ℬ N : Finset (Finset ι)) : Prop :=
  N ⊆ ℬ ∧ ∀ M ⊆ N, M.sup id ∈ ℬ → M.sup id ∈ M

variable {ℬ N : Finset (Finset ι)}

theorem IsNested.mono (h : IsNested ℬ N) {M : Finset (Finset ι)} (hM : M ⊆ N) : IsNested ℬ M :=
  ⟨hM.trans h.1, fun L hL => h.2 L (hL.trans hM)⟩

theorem isNested_empty (hℬ : IsBuildingSet ℬ) : IsNested ℬ ∅ :=
  ⟨Finset.empty_subset ℬ, fun M hM h => by
    rw [Finset.subset_empty.1 hM] at h
    exact absurd (hℬ.nonempty _ h) (by simp)⟩

theorem isNested_singleton (hℬ : IsBuildingSet ℬ) {I : Finset ι} (hI : I ∈ ℬ) :
    IsNested ℬ {I} :=
  ⟨Finset.singleton_subset_iff.2 hI, fun M hM h => by
    rcases Finset.subset_singleton_iff.1 hM with rfl | rfl
    · exact absurd (hℬ.nonempty _ h) (by simp)
    · simp⟩

theorem IsNested.subset_or_disjoint (hℬ : IsBuildingSet ℬ) (h : IsNested ℬ N) {I J : Finset ι}
    (hI : I ∈ N) (hJ : J ∈ N) : I ⊆ J ∨ J ⊆ I ∨ Disjoint I J := by
  by_cases hd : Disjoint I J
  · exact Or.inr (Or.inr hd)
  · have hU := hℬ.union_mem I (h.1 hI) J (h.1 hJ)
      (Finset.nonempty_iff_ne_empty.2 fun h => hd (Finset.disjoint_iff_inter_eq_empty.2 h))
    have h1 := h.2 {I, J} (by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hI, hJ⟩)
    rw [Finset.sup_insert, Finset.sup_singleton, id, id] at h1
    rcases Finset.mem_insert.1 (h1 hU) with h2 | h2
    · exact Or.inr (Or.inl (Finset.union_eq_left.1 h2))
    · exact Or.inl (Finset.union_eq_right.1 (Finset.mem_singleton.1 h2))

/-- **The usual description of the nested sets.** -/
theorem isNested_iff (hℬ : IsBuildingSet ℬ) :
    IsNested ℬ N ↔ N ⊆ ℬ ∧ (∀ I ∈ N, ∀ J ∈ N, I ⊆ J ∨ J ⊆ I ∨ Disjoint I J) ∧
      ∀ M ⊆ N, 2 ≤ M.card → (M : Set (Finset ι)).PairwiseDisjoint id → M.sup id ∉ ℬ := by
  constructor
  · refine fun h => ⟨h.1, fun I hI J hJ => h.subset_or_disjoint hℬ hI hJ, fun M hM hc hd hU => ?_⟩
    have h1 := h.2 M hM hU
    obtain ⟨J, hJ, hne⟩ := Finset.exists_mem_ne (show 1 < M.card by omega) (M.sup id)
    obtain ⟨j, hj⟩ := hℬ.nonempty J (h.1 (hM hJ))
    exact Finset.disjoint_left.1 (hd hJ h1 hne) hj (Finset.le_sup (f := id) hJ hj)
  · rintro ⟨hN, hcomp, hdis⟩
    refine ⟨hN, fun M hM hU => ?_⟩
    let L := M.filter fun I => ∀ J ∈ M, I ⊆ J → I = J
    have hLM : L ⊆ M := Finset.filter_subset _ _
    have hLU : L.sup id = M.sup id := by
      refine le_antisymm (Finset.sup_mono hLM) (Finset.sup_le fun I hI => ?_)
      obtain ⟨J, hIJ, hJ⟩ := M.finite_toSet.exists_le_maximal hI
      refine le_trans (b := J) hIJ (Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hJ.1, ?_⟩))
      exact fun K hK hJK => Finset.Subset.antisymm hJK (hJ.2 hK hJK)
    have hLd : (L : Set (Finset ι)).PairwiseDisjoint id := fun I hI J hJ hne => by
      have hI' := Finset.mem_filter.1 (Finset.mem_coe.1 hI)
      have hJ' := Finset.mem_filter.1 (Finset.mem_coe.1 hJ)
      rcases hcomp I (hM hI'.1) J (hM hJ'.1) with h | h | h
      · exact absurd (hI'.2 J hJ'.1 h) hne
      · exact absurd (hJ'.2 I hI'.1 h).symm hne
      · exact h
    have hc : L.card < 2 := by
      by_contra hc
      exact hdis L (hLM.trans hM) (not_lt.1 hc) hLd (hLU ▸ hU)
    have hLne : L.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [← hLU, h] at hU
      exact absurd (hℬ.nonempty _ hU) (by simp)
    obtain ⟨I, hI⟩ := Finset.card_eq_one.1 (by have := hLne.card_pos; omega : L.card = 1)
    rw [← hLU, hI, Finset.sup_singleton, id]
    exact hLM (hI ▸ Finset.mem_singleton_self I)

/-! ### Free parts -/

/-- The elements of `J` in no member of `N` other than the ones that contain `J`. -/
def free (N : Finset (Finset ι)) (J : Finset ι) : Finset ι :=
  J.filter fun j => ∀ I ∈ N, j ∈ I → J ⊆ I

theorem mem_free {J : Finset ι} {j : ι} : j ∈ free N J ↔ j ∈ J ∧ ∀ I ∈ N, j ∈ I → J ⊆ I :=
  Finset.mem_filter

private theorem union_sup_mem (hℬ : IsBuildingSet ℬ) {J : Finset ι} (hJ : J ∈ ℬ)
    {M : Finset (Finset ι)} (hM : M ⊆ ℬ) (hne : ∀ I ∈ M, (J ∩ I).Nonempty) : J ∪ M.sup id ∈ ℬ := by
  induction M using Finset.induction_on with
  | empty => simpa using hJ
  | @insert I M _ ih =>
    have h1 := ih ((Finset.subset_insert I M).trans hM) fun K hK =>
      hne K (Finset.mem_insert_of_mem hK)
    have h2 := hℬ.union_mem _ h1 I (hM (Finset.mem_insert_self I M))
      ((hne I (Finset.mem_insert_self I M)).mono
        (Finset.inter_subset_inter_right Finset.subset_union_left))
    rw [Finset.sup_insert, id, Finset.union_left_comm, Finset.union_comm I]
    exact h2

/-- If members of a nested set cover `J ∈ ℬ`, one of them contains `J`. -/
theorem IsNested.exists_superset (hℬ : IsBuildingSet ℬ) (h : IsNested ℬ N) {J : Finset ι}
    (hJ : J ∈ ℬ) {M : Finset (Finset ι)} (hM : M ⊆ N) (hcov : J ⊆ M.sup id) :
    ∃ I ∈ M, J ⊆ I := by
  let L := M.filter fun I => (J ∩ I).Nonempty
  have hLM : L ⊆ M := Finset.filter_subset _ _
  have hJL : J ⊆ L.sup id := fun j hj => by
    obtain ⟨I, hI, hjI⟩ := Finset.mem_sup.1 (hcov hj)
    exact Finset.mem_sup.2 ⟨I, Finset.mem_filter.2 ⟨hI, ⟨j, Finset.mem_inter.2 ⟨hj, hjI⟩⟩⟩, hjI⟩
  have h1 := union_sup_mem hℬ hJ ((hLM.trans hM).trans h.1) fun I hI => (Finset.mem_filter.1 hI).2
  rw [Finset.union_eq_right.2 hJL] at h1
  exact ⟨_, hLM (h.2 L (hLM.trans hM) h1), hJL⟩

/-- The free part of a member of `ℬ` is not empty. -/
theorem IsBuildingSet.free_nonempty (hℬ : IsBuildingSet ℬ) (h : IsNested ℬ N) {J : Finset ι}
    (hJ : J ∈ ℬ) : (free N J).Nonempty := by
  by_contra hcon
  obtain ⟨I, hI, hJI⟩ := h.exists_superset hℬ hJ (Finset.filter_subset (fun I => ¬J ⊆ I) N) (by
    intro j hj
    by_contra hj'
    refine hcon ⟨j, mem_free.2 ⟨hj, fun I hI hjI => ?_⟩⟩
    by_contra hJI
    exact hj' (Finset.mem_sup.2 ⟨I, Finset.mem_filter.2 ⟨hI, hJI⟩, hjI⟩))
  exact (Finset.mem_filter.1 hI).2 hJI

/-- A proper member `I` of `ℬ` outside the nested set `N` meets the free part of a member of `ℬ` that
is not a subset of `I`. -/
theorem IsBuildingSet.exists_free [Fintype ι] (hℬ : IsBuildingSet ℬ) (huniv : Finset.univ ∈ ℬ)
    (h : IsNested ℬ N) {I : Finset ι} (hI : I ∈ ℬ) (hIN : I ∉ N) (hIu : I ≠ Finset.univ) :
    ∃ J ∈ ℬ, ¬J ⊆ I ∧ ∃ i ∈ I, i ∈ free N J := by
  let S := (insert Finset.univ N).filter fun J => I ⊆ J
  have hS : S.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, Finset.subset_univ I⟩⟩
  obtain ⟨J, hJS, hJmin⟩ := S.exists_min_image Finset.card hS
  obtain ⟨hJN, hIJ⟩ := Finset.mem_filter.1 hJS
  have hJℬ : J ∈ ℬ := by
    rcases Finset.mem_insert.1 hJN with rfl | h'
    · exact huniv
    · exact h.1 h'
  have hJI : ¬J ⊆ I := fun hJI => by
    have hEq := Finset.Subset.antisymm hIJ hJI
    rcases Finset.mem_insert.1 hJN with h' | h'
    · exact hIu (hEq.trans h')
    · exact hIN (hEq ▸ h')
  refine ⟨J, hJℬ, hJI, ?_⟩
  by_contra hcon
  obtain ⟨K, hK, hIK⟩ := h.exists_superset hℬ hI (Finset.filter_subset (fun K => ¬J ⊆ K) N) (by
    intro i hi
    by_contra hi'
    refine hcon ⟨i, hi, mem_free.2 ⟨hIJ hi, fun K hK hiK => ?_⟩⟩
    by_contra hJK
    exact hi' (Finset.mem_sup.2 ⟨K, Finset.mem_filter.2 ⟨hK, hJK⟩, hiK⟩))
  obtain ⟨hKN, hJK⟩ := Finset.mem_filter.1 hK
  have hKJ : K ⊆ J := by
    rcases Finset.mem_insert.1 hJN with rfl | h'
    · exact Finset.subset_univ K
    · rcases h.subset_or_disjoint hℬ hKN h' with h1 | h1 | h1
      · exact h1
      · exact absurd h1 hJK
      · obtain ⟨i, hi⟩ := hℬ.nonempty I hI
        exact absurd (hIJ hi) (Finset.disjoint_left.1 h1 (hIK hi))
  have := hJmin K (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hKN, hIK⟩)
  exact hJK (Finset.eq_of_subset_of_card_le hKJ this).ge

/-! ### Components -/

/-- The **components** of `A`: the maximal members of `ℬ` in `A`. -/
def components (ℬ : Finset (Finset ι)) (A : Finset ι) : Finset (Finset ι) :=
  ℬ.filter fun I => I ⊆ A ∧ ∀ J ∈ ℬ, J ⊆ A → I ⊆ J → I = J

theorem mem_components {A I : Finset ι} :
    I ∈ components ℬ A ↔ I ∈ ℬ ∧ I ⊆ A ∧ ∀ J ∈ ℬ, J ⊆ A → I ⊆ J → I = J :=
  Finset.mem_filter

/-- Every element of `A` lies in exactly one component. -/
theorem IsBuildingSet.existsUnique_components (hℬ : IsBuildingSet ℬ) {A : Finset ι} {i : ι}
    (hi : i ∈ A) : ∃! I, I ∈ components ℬ A ∧ i ∈ I := by
  obtain ⟨I, hiI, hI⟩ := (ℬ.filter (· ⊆ A)).finite_toSet.exists_le_maximal
    (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hℬ.singleton_mem i, Finset.singleton_subset_iff.2 hi⟩))
  have hI1 := Finset.mem_filter.1 (Finset.mem_coe.1 hI.1)
  have hiI' : i ∈ I := hiI (Finset.mem_singleton_self i)
  refine ⟨I, ⟨mem_components.2 ⟨hI1.1, hI1.2, fun J hJ hJA hIJ => Finset.Subset.antisymm hIJ
    (hI.2 (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hJ, hJA⟩)) hIJ)⟩, hiI'⟩, ?_⟩
  rintro J ⟨hJ, hiJ⟩
  obtain ⟨hJ1, hJ2, hJ3⟩ := mem_components.1 hJ
  have hU := hℬ.union_mem J hJ1 I hI1.1 ⟨i, Finset.mem_inter.2 ⟨hiJ, hiI'⟩⟩
  have hUA := Finset.union_subset hJ2 hI1.2
  have h1 := hJ3 _ hU hUA Finset.subset_union_left
  have h2 : J ⊆ I := Finset.subset_union_left.trans
    (hI.2 (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hU, hUA⟩)) Finset.subset_union_right)
  exact hJ3 I hI1.1 hI1.2 h2

/-- **The components of the members of a chain are nested.** -/
theorem isNested_biUnion_components (hℬ : IsBuildingSet ℬ) {C : Finset (Finset ι)}
    (hC : IsChain (· ⊆ ·) (C : Set (Finset ι))) : IsNested ℬ (C.biUnion (components ℬ)) := by
  refine ⟨Finset.biUnion_subset.2 fun A _ => Finset.filter_subset _ _, fun M hM hU => ?_⟩
  have hMne : M.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact absurd (hℬ.nonempty _ hU) (by simp)
  choose! A hA using fun I (hI : I ∈ M) => Finset.mem_biUnion.1 (hM hI)
  obtain ⟨I, hI, hmax⟩ := M.exists_max_image (fun I => (A I).card) hMne
  have hsub : M.sup id ⊆ A I := by
    refine Finset.sup_le fun J hJ => (mem_components.1 (hA J hJ).2).2.1.trans ?_
    rcases hC.total (hA J hJ).1 (hA I hI).1 with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h (hmax J hJ)).ge
  rw [← (mem_components.1 (hA I hI).2).2.2 _ hU hsub (Finset.le_sup (f := id) hI)]
  exact hI

end TopComb.Polytopes
