module

public import TopComb.MissingFaces.MinimalFaceNumbers

/-!
# Joins of boundaries of simplices

Let `P` be a finite family of pairwise disjoint finite sets. The complex `boundaryJoin P` has the
sets of elements of the `B ∈ P` that contain no `B ∈ P` as faces. It is the join of the boundaries
of the simplices with the vertex sets `B ∈ P`.

* `TopComb.MissingFaces.facePoly_boundaryJoin`: its face polynomial is the product of the
  polynomials `(1 + X) ^ #B - X ^ #B`;
* `TopComb.MissingFaces.isCycleComplex_boundaryJoin`: if all `B ∈ P` are nonempty and have at most
  `i + 1` elements, then `boundaryJoin P` belongs to the class `IsCycleComplex R i n` for
  `n = ∑ (#B - 1)`. The cycle is the product of the boundaries (`exists_boundary_join_cycle`).
-/

@[expose] public section

open Finset Finsupp TopComb.SetChain TopComb.Leray

namespace TopComb.MissingFaces

variable {α R : Type*} [LinearOrder α] [CommRing R] {i n : ℕ} {P : Finset (Finset α)}

/-- The join of the boundaries of the simplices with the vertex sets `B ∈ P`. -/
def boundaryJoin (P : Finset (Finset α)) : Finset (Finset α) :=
  {s ∈ (P.sup id).powerset | ∀ B ∈ P, ¬ B ⊆ s}

theorem mem_boundaryJoin {s : Finset α} :
    s ∈ boundaryJoin P ↔ s ⊆ P.sup id ∧ ∀ B ∈ P, ¬ B ⊆ s := by
  rw [boundaryJoin, mem_filter, mem_powerset]

theorem mem_boundaryJoin_iff_forall {s : Finset α} :
    s ∈ boundaryJoin P ↔ (∀ x ∈ s, ∃ B ∈ P, x ∈ B) ∧ ∀ B ∈ P, ¬ B ⊆ s := by
  rw [mem_boundaryJoin]
  exact and_congr_left fun _ => forall₂_congr fun x _ => mem_sup

theorem IsBoundaryJoin.eq_boundaryJoin {F : Finset (Finset α)} (h : IsBoundaryJoin F P) :
    F = boundaryJoin P := by
  ext s
  rw [h.mem_iff, mem_boundaryJoin]

theorem subset_mem_boundaryJoin {s t : Finset α} (hs : s ∈ boundaryJoin P) (ht : t ⊆ s) :
    t ∈ boundaryJoin P := by
  rw [mem_boundaryJoin] at hs ⊢
  exact ⟨ht.trans hs.1, fun B hB h => hs.2 B hB (h.trans ht)⟩

/-- The faces of the join with the boundary of one more simplex. -/
theorem union_mem_boundaryJoin_insert {M : Finset α} (hd : ∀ B ∈ P, Disjoint B M) {A G : Finset α}
    (hA : A ⊆ M) (hG : Disjoint G M) :
    A ∪ G ∈ boundaryJoin (insert M P) ↔ A ≠ M ∧ G ∈ boundaryJoin P := by
  rw [mem_boundaryJoin, mem_boundaryJoin, sup_insert, id_eq, forall_mem_insert]
  have h1 : A ∪ G ⊆ M ⊔ P.sup id ↔ G ⊆ P.sup id := by
    constructor
    · intro h x hx
      exact (mem_union.mp (h (mem_union_right _ hx))).resolve_left (disjoint_left.mp hG hx)
    · exact fun h => union_subset_union hA h
  have h2 : M ⊆ A ∪ G ↔ A = M := by
    refine ⟨fun h => hA.antisymm fun x hx => ?_, fun h => h ▸ subset_union_left⟩
    exact (mem_union.mp (h hx)).resolve_right fun hx' => disjoint_left.mp hG hx' hx
  have h3 : ∀ B ∈ P, (B ⊆ A ∪ G ↔ B ⊆ G) := fun B hB => by
    refine ⟨fun h x hx => ?_, fun h => h.trans subset_union_right⟩
    exact (mem_union.mp (h hx)).resolve_left fun hx' => disjoint_left.mp (hd B hB) hx (hA hx')
  rw [h1, h2]
  constructor
  · exact fun h => ⟨h.2.1, h.1, fun B hB h' => h.2.2 B hB ((h3 B hB).mpr h')⟩
  · exact fun h => ⟨h.2.1, h.1, fun B hB h' => h.2.2 B hB ((h3 B hB).mp h')⟩

theorem disjoint_of_mem_boundaryJoin {M : Finset α} (hd : ∀ B ∈ P, Disjoint B M) {G : Finset α}
    (hG : G ∈ boundaryJoin P) : Disjoint G M :=
  (Finset.disjoint_sup_left.mpr hd).mono_left (mem_boundaryJoin.mp hG).1

/-- The face polynomial of a join of boundaries of simplices. -/
theorem facePoly_boundaryJoin (hP : (P : Set (Finset α)).PairwiseDisjoint id) :
    facePoly (boundaryJoin P) = ∏ B ∈ P, boundaryPoly #B := by
  induction P using Finset.induction_on with
  | empty =>
    have h : boundaryJoin (∅ : Finset (Finset α)) = {∅} := by
      ext s
      simp [mem_boundaryJoin]
    rw [h, facePoly, sum_singleton, card_empty, pow_zero, prod_empty]
  | insert M P hM ih =>
    rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (by simpa using hM)] at hP
    have hd : ∀ B ∈ P, Disjoint B M := fun B hB => (hP.2 B hB).symm
    have hMn : M ∉ boundaryJoin (insert M P) := fun h =>
      (mem_boundaryJoin.mp h).2 M (mem_insert_self M P) Subset.rfl
    rw [facePoly_eq_sum_sideFaces (fun s hs t ht => subset_mem_boundaryJoin hs ht) hMn,
      prod_insert hM, ← ih hP.1, ← sum_ssubsets, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [mem_ssubsets] at hA
    congr 2
    ext G
    rw [sideFaces, mem_filter]
    constructor
    · exact fun h => ((union_mem_boundaryJoin_insert hd hA.subset h.2.1).mp h.2.2).2
    · intro h
      have hG := disjoint_of_mem_boundaryJoin hd h
      have h1 := (union_mem_boundaryJoin_insert hd hA.subset hG).mpr ⟨hA.ne, h⟩
      exact ⟨subset_mem_boundaryJoin h1 subset_union_right, hG, h1⟩

/-! ### The product with the boundary of a simplex -/

/-- For a cycle `c` whose faces are disjoint from `M`, a chain on the sets `M ∪ t`, where `t` is in
the support of `c`, whose boundary is supported on the unions of a facet of the boundary of `M` and
a set in the support of `c`. -/
theorem exists_join_chain {c : Finset α →₀ R} (hc : bd R c = 0) {M : Finset α}
    (hM : ∀ t, c t ≠ 0 → Disjoint t M) : ∃ e : Finset α →₀ R,
      (∀ s, e s ≠ 0 → ∃ t, c t ≠ 0 ∧ s = M ∪ t) ∧ (∀ t, c t ≠ 0 → e (M ∪ t) ≠ 0) ∧
      ∀ s, bd R e s ≠ 0 → ∃ x ∈ M, ∃ t, c t ≠ 0 ∧ s = M.erase x ∪ t := by
  induction M using Finset.induction_on with
  | empty =>
    refine ⟨c, fun s hs => ⟨s, hs, (empty_union s).symm⟩, fun t ht => ?_, fun s hs => ?_⟩
    · rwa [empty_union]
    · exact absurd (by rw [hc, Finsupp.zero_apply]) hs
  | insert m M hm ih =>
    have hdis : ∀ t, c t ≠ 0 → m ∉ t ∧ Disjoint t M := fun t ht =>
      disjoint_insert_right.mp (hM t ht)
    obtain ⟨e, h1, h2, h3⟩ := ih fun t ht => (hdis t ht).2
    refine ⟨cone R m e, fun s hs => ?_, fun t ht => ?_, fun s hs => ?_⟩
    · obtain ⟨u, hu, -, rfl⟩ := exists_of_cone_apply_ne_zero R hs
      obtain ⟨t, ht, rfl⟩ := h1 u hu
      exact ⟨t, ht, (insert_union m M t).symm⟩
    · have hmt : m ∉ M ∪ t := fun h => (mem_union.mp h).elim hm (hdis t ht).1
      rw [insert_union, cone_apply_insert R hmt, Rigidity.sgn_mul_ne_zero]
      exact h2 t ht
    · rw [bd_cone_eq, Finsupp.sub_apply] at hs
      by_cases hes : e s = 0
      · rw [hes, zero_sub, neg_ne_zero] at hs
        obtain ⟨u, hu, -, rfl⟩ := exists_of_cone_apply_ne_zero R hs
        obtain ⟨x, hx, t, ht, rfl⟩ := h3 u hu
        refine ⟨x, mem_insert_of_mem hx, t, ht, ?_⟩
        rw [erase_insert_of_ne (by rintro rfl; exact hm hx), insert_union]
      · obtain ⟨t, ht, rfl⟩ := h1 s hes
        exact ⟨m, mem_insert_self m M, t, ht, by rw [erase_insert hm]⟩

/-- **The product of a cycle with the boundary of a simplex**: for a nonzero cycle `c` whose faces
are disjoint from the nonempty set `M` there is a nonzero cycle on the sets `(M \ {x}) ∪ t` for
`x ∈ M` and `t` in the support of `c`. -/
theorem exists_boundary_join_cycle {c : Finset α →₀ R} (hc : bd R c = 0) (hc0 : c ≠ 0)
    {M : Finset α} (hMne : M.Nonempty) (hM : ∀ t, c t ≠ 0 → Disjoint t M) :
    ∃ y : Finset α →₀ R, y ≠ 0 ∧ bd R y = 0 ∧
      ∀ s, y s ≠ 0 → ∃ x ∈ M, ∃ t, c t ≠ 0 ∧ s = M.erase x ∪ t := by
  obtain ⟨e, h1, h2, h3⟩ := exists_join_chain hc hM
  obtain ⟨m, hm⟩ := hMne
  obtain ⟨t, ht⟩ : ∃ t, c t ≠ 0 := by
    by_contra! h
    exact hc0 (Finsupp.ext h)
  refine ⟨bd R e, fun h => ?_, bd_bd R e, h3⟩
  have hme : ∀ s, e s ≠ 0 → m ∈ s := fun s hs => by
    obtain ⟨t, -, rfl⟩ := h1 s hs
    exact mem_union_left _ hm
  have hmt : m ∉ M.erase m ∪ t := fun h => (mem_union.mp h).elim (notMem_erase m M) fun h =>
    disjoint_left.mp (hM t ht) h hm
  have h4 := Rigidity.bd_apply_of_forall_mem hme hmt
  rw [h, Finsupp.zero_apply] at h4
  refine (Rigidity.sgn_mul_ne_zero (R := R)).mpr ?_ h4.symm
  rw [← insert_union, insert_erase hm]
  exact h2 t ht

/-- Joins of boundaries of simplices with at most `i + 1` vertices belong to the class. -/
theorem isCycleComplex_boundaryJoin [Nontrivial R]
    (hP : (P : Set (Finset α)).PairwiseDisjoint id) (hPne : ∀ B ∈ P, B.Nonempty)
    (hPi : ∀ B ∈ P, #B ≤ i + 1) :
    IsCycleComplex R i (∑ B ∈ P, (#B - 1)) (boundaryJoin P) := by
  refine ⟨fun s hs t ht => subset_mem_boundaryJoin hs ht, ?_, fun t ht => ?_, ?_⟩
  · induction P using Finset.induction_on with
    | empty =>
      intro s hs
      have : s = ∅ := by simpa [mem_boundaryJoin] using hs
      simp [this]
    | insert M P hM ih =>
      intro s hs
      rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (by simpa using hM)] at hP
      have hd : ∀ B ∈ P, Disjoint B M := fun B hB => (hP.2 B hB).symm
      have h := (union_mem_boundaryJoin_insert hd (A := s ∩ M) (G := s \ M) inter_subset_right
        sdiff_disjoint).mp (by rwa [union_comm, sdiff_union_inter])
      have h1 := ih hP.1 (fun B hB => hPne B (mem_insert_of_mem hB))
        (fun B hB => hPi B (mem_insert_of_mem hB)) _ h.2
      have h2 := card_lt_card (inter_subset_right.ssubset_of_ne h.1)
      rw [sum_insert hM, ← card_sdiff_add_card_inter s M]
      omega
  · -- a minimal nonface is a block or a single element outside the blocks
    have h := ht.1
    rw [mem_coe, mem_boundaryJoin, not_and_or] at h
    rcases h with h | h
    · obtain ⟨x, hx, hxP⟩ := not_subset.mp h
      rcases (singleton_subset_iff.mpr hx).eq_or_ssubset with h | h
      · rw [← h, card_singleton]
        omega
      · have := (mem_boundaryJoin.mp (mem_coe.mp (ht.2 _ h))).1
        exact absurd (singleton_subset_iff.mp this) hxP
    · push Not at h
      obtain ⟨B, hB, hBt⟩ := h
      rcases hBt.eq_or_ssubset with rfl | h
      · exact hPi _ hB
      · exact absurd Subset.rfl ((mem_boundaryJoin.mp (mem_coe.mp (ht.2 _ h))).2 B hB)
  · induction P using Finset.induction_on with
    | empty =>
      refine ⟨Finsupp.single ∅ 1, by simp, fun s hs => ?_, by simp [bd_single, bdFace]⟩
      have : s = ∅ := by
        by_contra h
        exact hs (Finsupp.single_eq_of_ne h)
      simp [this, mem_boundaryJoin]
    | insert M P hM ih =>
      rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (by simpa using hM)] at hP
      have hd : ∀ B ∈ P, Disjoint B M := fun B hB => (hP.2 B hB).symm
      obtain ⟨c, hc⟩ := ih hP.1 (fun B hB => hPne B (mem_insert_of_mem hB))
        (fun B hB => hPi B (mem_insert_of_mem hB))
      have hcM : ∀ t, c t ≠ 0 → Disjoint t M := fun t ht =>
        disjoint_of_mem_boundaryJoin hd (hc.mem t ht).1
      obtain ⟨y, hy0, hy, hy'⟩ := exists_boundary_join_cycle hc.bd_eq_zero hc.ne_zero
        (hPne M (mem_insert_self M P)) hcM
      refine ⟨y, hy0, fun s hs => ?_, hy⟩
      obtain ⟨x, hx, t, ht, rfl⟩ := hy' s hs
      refine ⟨(union_mem_boundaryJoin_insert hd (erase_subset x M) (hcM t ht)).mpr
        ⟨(erase_ssubset hx).ne, (hc.mem t ht).1⟩, ?_⟩
      rw [card_union_of_disjoint ((hcM t ht).symm.mono_left (erase_subset x M)),
        card_erase_of_mem hx, (hc.mem t ht).2, sum_insert hM]

end TopComb.MissingFaces
