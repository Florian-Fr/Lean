module

public import TopComb.BoundedIndependence.Dodecahedral
public import TopComb.BoundedIndependence.HomologyInOneDegree
public import TopComb.BoundedIndependence.JoinHomology
public import TopComb.Simplicial.Homology.RedHomVanishing

/-!
# The homology of the complex `I₈(G)` for the dodecahedral graph

`TopComb.BoundedIndependence.finrank_redHom_dodecahedralGraph`: for the dodecahedral graph `G` the
reduced homology of `I₈(G)` over a field has dimension `4` in degree `15`, and it vanishes in all
other degrees.

The Alexander dual of `I₈(G)` is the union of the simplices on the complements of the five
independent sets with eight elements. Any three of the complements have a common vertex, and any
four have none. This gives the vanishing, and the dimension is an alternating sum over the faces.

## References

* M. Kim, A. Lew, *Complexes of graphs with bounded independence number*, arXiv:1912.12605,
  Proposition 7.2.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Leray TopComb.SetChain

namespace TopComb.BoundedIndependence

theorem mem_boundedIndepComplex_dodecahedralGraph_iff {s : Finset (Fin 10 ⊕ Fin 10)} :
    s ∈ boundedIndepComplex dodecahedralGraph 8 ↔ ∀ k, ¬ dodecahedralIndepSet k ⊆ s := by
  rw [← not_iff_not, notMem_boundedIndepComplex_iff]
  push Not
  constructor
  · rintro ⟨I, hI, h⟩
    obtain ⟨k, rfl⟩ := isIndepSet_dodecahedralGraph_iff_exists.1 h
    exact ⟨k, hI⟩
  · exact fun ⟨k, hk⟩ => ⟨_, hk, isIndepSet_dodecahedralGraph_iff_exists.2 ⟨k, rfl⟩⟩

/-- The sum of `(-1)^|s|` over the sets that contain none of the sets `A k`. -/
theorem sum_neg_one_pow_card_of_forall_not_subset {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] (A : ι → Finset V) :
    ∑ s : Finset V with ∀ k, ¬ A k ⊆ s, (-1 : ℤ) ^ #s =
      ∑ T : Finset ι, (-1) ^ #T * if T.biUnion A = univ then (-1) ^ Fintype.card V else 0 := by
  classical
  have h1 : ∀ s : Finset V, (if ∀ k, ¬ A k ⊆ s then (-1 : ℤ) ^ #s else 0) =
      ∑ T : Finset ι, (-1) ^ #T * if T.biUnion A ⊆ s then (-1) ^ #s else 0 := by
    intro s
    have h2 : ∏ k, (1 - if A k ⊆ s then (1 : ℤ) else 0) = if ∀ k, ¬ A k ⊆ s then 1 else 0 := by
      split_ifs with h
      · exact prod_eq_one fun k _ => by rw [ite_eq_right (h k), sub_zero]
      · push Not at h
        obtain ⟨k, hk⟩ := h
        exact prod_eq_zero (mem_univ k) (by rw [ite_eq_left hk, sub_self])
    rw [show (if ∀ k, ¬ A k ⊆ s then (-1 : ℤ) ^ #s else 0) =
      (if ∀ k, ¬ A k ⊆ s then 1 else 0) * (-1) ^ #s by split_ifs <;> simp, ← h2, prod_sub,
      powerset_univ, sum_mul]
    refine sum_congr rfl fun T _ => ?_
    rw [prod_const_one, mul_one, mul_assoc]
    congr 1
    by_cases h : T.biUnion A ⊆ s
    · rw [ite_eq_left h, prod_eq_one fun k hk => ite_eq_left ((subset_biUnion_of_mem A hk).trans h),
        one_mul]
    · rw [ite_eq_right h]
      rw [biUnion_subset] at h
      push Not at h
      obtain ⟨k, hk, hks⟩ := h
      rw [prod_eq_zero hk (ite_eq_right hks), zero_mul]
  rw [sum_filter, sum_congr rfl fun s _ => h1 s, sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [← mul_sum, ← sum_filter]
  congr 1
  -- the sum over the sets that contain a given set
  set U := T.biUnion A
  have h3 : ∑ s : Finset V with U ⊆ s, (-1 : ℤ) ^ #s =
      ∑ t ∈ (univ \ U).powerset, (-1 : ℤ) ^ (#U + #t) := by
    symm
    refine sum_bij' (fun t _ => U ∪ t) (fun s _ => s \ U)
      (fun t _ => mem_filter.2 ⟨mem_univ _, subset_union_left⟩)
      (fun s _ => mem_powerset.2 (sdiff_subset_sdiff (subset_univ s) Subset.rfl))
      (fun t ht => ?_) (fun s hs => union_sdiff_of_subset (mem_filter.1 hs).2) fun t ht => ?_
    · exact union_sdiff_cancel_left (disjoint_sdiff.mono_right (mem_powerset.1 ht))
    · rw [card_union_of_disjoint (disjoint_sdiff.mono_right (mem_powerset.1 ht))]
  rw [h3]
  simp only [pow_add]
  rw [← mul_sum, sum_powerset_neg_one_pow_card]
  by_cases hU : U = univ
  · simp [hU, card_univ]
  · rw [ite_eq_right hU, ite_eq_right fun h => hU ?_, mul_zero]
    exact eq_univ_iff_forall.2 fun x => by
      by_contra hx
      exact notMem_empty x (h ▸ mem_sdiff.2 ⟨mem_univ x, hx⟩)

/-- **Vanishing for complexes with few minimal nonfaces.** Let `X` be the complex of the subsets of
a finite set `V` that contain none of the sets `A k`. If any `r` of the sets `A k` do not cover `V`,
and any `r + 1` of them cover `V`, then the homology of `X` vanishes in all degrees except possibly
`|V| - r - 2`. -/
theorem acyc_of_forall_mem_iff_not_subset {V ι : Type*} [LinearOrder V] [Fintype V] [Nonempty V]
    [Fintype ι] (K : Type*) [Field K] {A : ι → Finset V} {X : Set (Finset V)}
    (hX : ∀ s, s ∈ X ↔ ∀ k, ¬ A k ⊆ s) {r : ℕ}
    (h1 : ∀ T : Finset ι, T.Nonempty → #T ≤ r → ∃ x, ∀ i ∈ T, x ∉ A i)
    (h2 : ∀ T : Finset ι, #T = r + 1 → ∀ x, ∃ i ∈ T, x ∈ A i) {n : ℕ}
    (hn : n + r + 1 ≠ Fintype.card V) : Acyc K X n := by
  have hsub : ∀ s ∈ X, s ⊆ univ := fun s _ => subset_univ s
  have hXl : IsLowerSet X := fun s t hts hs => (hX t).2 fun k h => (hX s).1 hs k (h.trans hts)
  rcases le_or_gt (Fintype.card V) n with h | h
  · exact acyc_of_card_le hXl univ_nonempty hsub (by rwa [card_univ])
  rw [← acyc_dualOn_iff K hsub (show (Fintype.card V - 1 - n) + n + 1 = _ by rw [card_univ]; omega)]
  have h3 : dualOn univ X = unionOfSimplices univ fun k => {x | x ∉ A k} := by
    ext s
    change s ⊆ univ ∧ univ \ s ∉ X ↔ ∃ k ∈ univ, s ⊆ _
    rw [hX]
    push Not
    simp only [subset_univ, mem_univ, true_and]
    refine exists_congr fun k => ⟨fun h x hx => ?_, fun h x hx => ?_⟩
    · exact mem_filter.2 ⟨mem_univ x, fun h' => (mem_sdiff.1 (h h')).2 hx⟩
    · exact mem_sdiff.2 ⟨mem_univ x, fun h' => (mem_filter.1 (h h')).2 hx⟩
  rw [h3]
  refine acyc_unionOfSimplices K (r := r) (fun T _ hT hTr => ?_) (fun T _ hT x => ?_) (by omega)
  · obtain ⟨x, hx⟩ := h1 T hT hTr
    exact ⟨x, fun i hi => mem_filter.2 ⟨mem_univ x, hx i hi⟩⟩
  · obtain ⟨i, hi, hx⟩ := h2 T hT x
    exact ⟨i, hi, fun h => (mem_filter.1 h).2 hx⟩

variable (K : Type*) [Field K] (o : LinearOrder (Fin 10 ⊕ Fin 10))

/-- The homology of `I₈(G)` vanishes in all degrees except `15`. -/
theorem acyc_boundedIndepComplex_dodecahedralGraph {n : ℕ} (hn : n ≠ 16) :
    Acyc K (boundedIndepComplex dodecahedralGraph 8) n := by
  have h1 : ∀ T : Finset (Fin 5), T.Nonempty → #T ≤ 3 →
      ∃ x, ∀ i ∈ T, x ∉ dodecahedralIndepSet i := by
    decide +kernel
  have h2 : ∀ T : Finset (Fin 5), #T = 3 + 1 → ∀ x, ∃ i ∈ T, x ∈ dodecahedralIndepSet i := by
    decide +kernel
  refine acyc_of_forall_mem_iff_not_subset K
    (fun s => mem_boundedIndepComplex_dodecahedralGraph_iff) h1 h2 ?_
  rw [Fintype.card_sum, Fintype.card_fin]
  omega

/-- **The homology of `I₈(G)` for the dodecahedral graph** `G` (Proposition 7.2 of
arXiv:1912.12605): over every field, the reduced homology has dimension `4` in degree `15`, and it
vanishes in all other degrees. -/
theorem finrank_redHom_dodecahedralGraph (d : ℕ) :
    Module.finrank K (RedHom K (boundedIndepComplex dodecahedralGraph 8) d) =
      if d = 15 then 4 else 0 := by
  classical
  have hdown : ∀ s ∈ boundedIndepComplex dodecahedralGraph 8, ∀ t ⊆ s,
      t ∈ boundedIndepComplex dodecahedralGraph 8 :=
    fun s hs t hts => isLowerSet_boundedIndepComplex _ 8 hts hs
  split_ifs with hd
  · subst hd
    have h1 := finrank_redHom_of_forall_ne (K := K) hdown (d := 15)
      fun j hj => acyc_boundedIndepComplex_dodecahedralGraph K o hj
    simp only [mem_boundedIndepComplex_dodecahedralGraph_iff] at h1
    replace h1 := h1.trans ((sum_congr (by ext s; simp only [mem_filter]) fun _ _ => rfl).trans
      (sum_neg_one_pow_card_of_forall_not_subset dodecahedralIndepSet))
    have h2 : ∀ T : Finset (Fin 5), T.biUnion dodecahedralIndepSet = univ ↔ 4 ≤ #T := by
      decide +kernel
    have h3 : ∑ T : Finset (Fin 5), (-1 : ℤ) ^ #T *
        (if 4 ≤ #T then (-1) ^ Fintype.card (Fin 10 ⊕ Fin 10) else 0) = 4 := by decide +kernel
    simp only [h2] at h1
    rw [h3] at h1
    norm_num at h1
    exact_mod_cast h1
  · have h1 := acyc_boundedIndepComplex_dodecahedralGraph K o (n := d + 1) (by omega)
    have : Subsingleton (RedHom K (boundedIndepComplex dodecahedralGraph 8) d) :=
      subsingleton_redHom_iff.2 h1
    exact Module.finrank_zero_of_subsingleton

end TopComb.BoundedIndependence
