module

public import TopComb.NearlyNeighborly.EdgeSewing

/-!
# Polytopes and the sewing along two edges

* `TopComb.NearlyNeighborly.exists_beyond_step`: moving a point to a point beyond the facets that
  contain a given set and for which the first point is beneath.
* `TopComb.NearlyNeighborly.exists_facetSystem_edgeSew`: if `Γ` is the set of faces of a simplicial
  `5`-polytope and `a, b, c, d` are as in `TopComb.NearlyNeighborly.IsUniversalEdge` and
  `TopComb.NearlyNeighborly.IsLinkEdge`, then `edgeSew Γ a b c d` is the set of faces of a
  simplicial `5`-polytope.
* `TopComb.NearlyNeighborly.HasPair`: there is a neighborly `5`-polytope with two edges as in
  `TopComb.NearlyNeighborly.HasEdgePair`.
* `TopComb.NearlyNeighborly.HasPair.add`: **the numbers of missing faces that arise in `N` steps.**

## References

* I. Novik, H. Zheng, *Missing faces of neighborly and nearly neighborly polytopes and spheres*,
  arXiv:2505.20699, Section 6.
* I. Shemer, *Neighborly polytopes*, Israel J. Math. 43 (1982), 291–314.
-/

@[expose] public section

open Finset Convex TopComb.Leray TopComb.Polytope TopComb.Polytopes

namespace TopComb.NearlyNeighborly

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ι → E}

private theorem affineMap_centroid (g : E →ᵃ[ℝ] ℝ) {S : Finset ι} (hS : S.Nonempty) :
    g (S.centroid ℝ p) = ∑ i ∈ S, (#S : ℝ)⁻¹ * g (p i) := by
  rw [centroid_def, map_affineCombination _ _ _
    (S.sum_centroidWeights_eq_one_of_nonempty ℝ hS),
    affineCombination_eq_linear_combination _ _ _
      (S.sum_centroidWeights_eq_one_of_nonempty ℝ hS)]
  simp

/-- **Moving a point.** Let `𝓕` be the facets of a simplicial polytope with the supporting functions
`g W`. For a point `y` on no facet hyperplane and a nonempty set `S` some point on no facet
hyperplane is beyond exactly those facets that contain `S` and for which `y` is beneath. -/
theorem exists_beyond_step {𝓕 : Finset (Finset ι)} {g : Finset ι → E →ᵃ[ℝ] ℝ}
    (h0 : ∀ W ∈ 𝓕, ∀ i ∈ W, g W (p i) = 0) (h1 : ∀ W ∈ 𝓕, ∀ i ∉ W, 0 < g W (p i))
    {S : Finset ι} (hS : S.Nonempty) {y : E} (hy : ∀ W ∈ 𝓕, g W y ≠ 0) :
    ∃ x, ∀ W ∈ 𝓕, g W x ≠ 0 ∧ (g W x < 0 ↔ S ⊆ W ∧ 0 < g W y) := by
  classical
  set b := S.centroid ℝ p
  have hzero : ∀ W ∈ 𝓕, S ⊆ W → g W b = 0 := fun W hW hSW => by
    rw [affineMap_centroid _ hS]
    exact sum_eq_zero fun i hi => by rw [h0 W hW i (hSW hi), mul_zero]
  have hpos : ∀ W ∈ 𝓕, ¬S ⊆ W → 0 < g W b := by
    intro W hW hSW
    obtain ⟨i, hi, hiW⟩ := not_subset.1 hSW
    have hc : (0 : ℝ) < (#S : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hS.card_pos)
    rw [affineMap_centroid _ hS]
    refine sum_pos' (fun j _ => mul_nonneg hc.le ?_) ⟨i, hi, mul_pos hc (h1 W hW i hiW)⟩
    by_cases hj : j ∈ W
    · exact (h0 W hW j hj).ge
    · exact (h1 W hW j hj).le
  have hval : ∀ (W : Finset ι) (ε : ℝ), g W (AffineMap.lineMap b y (-ε)) =
      g W b - ε * (g W y - g W b) := fun W ε => by
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module']
    simp only [smul_eq_mul]
    ring
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ W ∈ 𝓕, ¬S ⊆ W →
      0 < g W b - ε * (g W y - g W b) := by
    rw [Filter.eventually_all_finset]
    intro W hW
    by_cases hSW : S ⊆ W
    · exact Filter.Eventually.of_forall fun _ h => absurd hSW h
    · have h2 : Filter.Tendsto (fun ε : ℝ => g W b - ε * (g W y - g W b)) (nhds 0)
          (nhds (g W b - 0 * (g W y - g W b))) := by
        exact (Continuous.tendsto (by fun_prop) 0)
      rw [zero_mul, sub_zero] at h2
      exact ((h2.eventually (lt_mem_nhds (hpos W hW hSW))).filter_mono
        nhdsWithin_le_nhds).mono fun _ h _ => h
  obtain ⟨ε, hε, hε0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hε0 : (0 : ℝ) < ε := hε0
  refine ⟨AffineMap.lineMap b y (-ε), fun W hW => ?_⟩
  rw [hval]
  by_cases hSW : S ⊆ W
  · have h4 : (0 : ℝ) - ε * (g W y - 0) = -(ε * g W y) := by ring
    rw [hzero W hW hSW, h4, neg_ne_zero, neg_neg_iff_pos, mul_pos_iff_of_pos_left hε0]
    exact ⟨mul_ne_zero hε0.ne' (hy W hW), fun h => ⟨hSW, h⟩, fun h => h.2⟩
  · have h4 := hε W hW hSW
    exact ⟨h4.ne', fun h => absurd h h4.not_gt, fun h => absurd h.1 hSW⟩

variable [DecidableEq ι] {a b c d p' q' : ι}

/-- **The sewing for polytopes.** Let `Γ` be the set of faces of a simplicial `5`-polytope, let
`a, b` be as in `IsUniversalEdge`, and let `{c, d}` be an edge of the link of `{a, b}`. Then
`edgeSew Γ a b c d` is the set of faces of a simplicial `5`-polytope. -/
theorem exists_facetSystem_edgeSew [Fintype ι] [FiniteDimensional ℝ E]
    (hd : Module.finrank ℝ E = 5) {𝓕 : Finset (Finset ι)} (h : IsSimplicialFacetSystem p 𝓕)
    (hu : IsUniversalEdge (facesOf (𝓕 : Set (Finset ι))) a b)
    (he : IsLinkEdge (facesOf (𝓕 : Set (Finset ι))) a b c d p' q') :
    ∃ (q : Option ι → E) (𝓖 : Finset (Finset (Option ι))), IsSimplicialFacetSystem q 𝓖 ∧
      facesOf (𝓖 : Set (Finset (Option ι))) = edgeSew (facesOf (𝓕 : Set (Finset ι))) a b c d := by
  obtain ⟨hab, hac, had, hap, haq, hbc, hbd, hbp, hbq, hcd, hcp, hcq, hdp, hdq, hpq⟩ := he.ne
  have hd1 : 1 ≤ Module.finrank ℝ E := by omega
  have hN : HasNeighbors (𝓕 : Set (Finset ι)) := fun W hW i hi => by
    obtain ⟨W', hW', h2, h3⟩ := h.exists_ridge W hW i hi
    exact ⟨W', hW', fun j hj => h2 j (mem_of_mem_erase hj) (ne_of_mem_erase hj), h3⟩
  choose! g h0 h1 using h.exists_support
  have hy0 : ∀ W ∈ 𝓕, 0 < g W ((univ : Finset ι).centroid ℝ p) := by
    intro W hW
    obtain ⟨j, hj⟩ := h.exists_notMem hd1 hW
    have hne : (univ : Finset ι).Nonempty := ⟨j, mem_univ j⟩
    have hc : (0 : ℝ) < (#(univ : Finset ι) : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hne.card_pos)
    rw [affineMap_centroid _ hne]
    refine sum_pos' (fun i _ => mul_nonneg hc.le ?_) ⟨j, mem_univ j, mul_pos hc (h1 W hW j hj)⟩
    by_cases hi : i ∈ W
    · exact (h0 W hW i hi).ge
    · exact (h1 W hW i hi).le
  obtain ⟨y, hy⟩ := exists_beyond_step h0 h1 (S := {a, b, c, d}) ⟨a, by simp⟩
    fun W hW => (hy0 W hW).ne'
  obtain ⟨x, hx⟩ := exists_beyond_step h0 h1 (S := {a, b}) ⟨a, by simp⟩ fun W hW => (hy W hW).1
  set 𝒟 : Finset (Finset ι) := {W ∈ 𝓕 | {a, b} ⊆ W ∧ ¬{c, d} ⊆ W} with h𝒟
  have hsub : 𝒟 ⊆ 𝓕 := filter_subset _ _
  have hx' : ∀ W ∈ 𝓕, g W x ≠ 0 ∧ (g W x < 0 ↔ W ∈ 𝒟) := fun W hW => by
    refine ⟨(hx W hW).1, (hx W hW).2.trans ?_⟩
    have h2 := hy W hW
    have h3 : 0 < g W y ↔ ¬{a, b, c, d} ⊆ W := by
      rw [← not_iff_not, not_not, not_lt, le_iff_lt_or_eq, or_iff_left h2.1, h2.2,
        and_iff_left (hy0 W hW)]
    rw [h3, h𝒟, mem_filter, and_iff_right hW]
    simp only [insert_subset_iff, singleton_subset_iff]
    tauto
  have hnot : ∀ W, W ∈ 𝓕 \ 𝒟 ↔ W ∈ 𝓕 ∧ ({a, b} ⊆ W → {c, d} ⊆ W) := fun W => by
    rw [mem_sdiff, h𝒟, mem_filter]
    tauto
  -- a set that does not contain `a, b` lies in a facet that is not in `𝒟`
  have hout : ∀ s ∈ facesOf (𝓕 : Set (Finset ι)), ¬{a, b} ⊆ s → ∃ W ∈ 𝓕 \ 𝒟, s ⊆ W := by
    intro s hs hab'
    obtain ⟨i, hi, his⟩ := not_subset.1 hab'
    obtain ⟨W, hW, hsW, hiW⟩ := hN.exists_notMem hs his
    exact ⟨W, (hnot W).2 ⟨hW, fun h2 => absurd (h2 hi) hiW⟩, hsW⟩
  have h' : IsSimplicialFacetSystem (fun o : Option ι => o.elim x p) (sewFacets 𝓕 𝒟) := by
    refine isSimplicialFacetSystem_sewFacets h (by omega) h0 h1 hsub hx' (fun i => ?_) ?_
    · obtain ⟨W, hW, hi⟩ := hout {i} (hu.mem_of_subset (hu.pair i i) (by simp)) fun h2 => by
        rw [insert_subset_iff, singleton_subset_iff, mem_singleton, mem_singleton] at h2
        exact hab (h2.1.trans h2.2.symm)
      exact ⟨W, hW, singleton_subset_iff.1 hi⟩
    · obtain ⟨W, hW, hsW⟩ := he.left
      simp only [insert_subset_iff, singleton_subset_iff] at hsW
      obtain ⟨ha, hb, hc, hd', hp⟩ := hsW
      obtain ⟨W', hW', h2, h3⟩ := hN W hW c hc
      refine ⟨W', mem_filter.2 ⟨hW', ?_, fun h4 => h3 (h4 (by simp))⟩, W,
        (hnot W).2 ⟨hW, fun _ => ?_⟩, W.erase c, h2, erase_subset _ _, ?_⟩
      · rw [insert_subset_iff, singleton_subset_iff]
        exact ⟨h2 (mem_erase.2 ⟨hac, ha⟩), h2 (mem_erase.2 ⟨hbc, hb⟩)⟩
      · rw [insert_subset_iff, singleton_subset_iff]
        exact ⟨hc, hd'⟩
      · rw [card_erase_add_one hc, h.card_eq W hW]
  refine ⟨_, _, h', ?_⟩
  rw [facesOf_sewFacets h hd1 h0 h1 hsub hx' h']
  have hmap : ∀ (𝓐 : Set (Finset ι)) (s : Finset ι), s.map Function.Embedding.some ∈
      facesOf ((fun W => W.map Function.Embedding.some) '' 𝓐) ↔ s ∈ facesOf 𝓐 := fun 𝓐 s =>
    map_mem_facesOf_image Function.Embedding.some
  have hcoe : (𝓕 : Set (Finset ι)) \ (𝒟 : Set (Finset ι)) = ((𝓕 \ 𝒟 : Finset (Finset ι)) : Set _) :=
    (coe_sdiff _ _).symm
  -- the faces of the facets that are not in `𝒟`
  have hB : ∀ s : Finset ι, s ∈ facesOf ((𝓕 \ 𝒟 : Finset (Finset ι)) : Set (Finset ι)) ↔
      s ∈ facesOf (𝓕 : Set (Finset ι)) ∧
        ({a, b} ⊆ s → s ∪ {c, d} ∈ facesOf (𝓕 : Set (Finset ι))) := by
    intro s
    constructor
    · rintro ⟨W, hW, hsW⟩
      obtain ⟨h2, h3⟩ := (hnot W).1 hW
      exact ⟨⟨W, h2, hsW⟩, fun h4 => ⟨W, h2, union_subset hsW (h3 (h4.trans hsW))⟩⟩
    · rintro ⟨h2, h3⟩
      by_cases h4 : {a, b} ⊆ s
      · obtain ⟨W, hW, hsW⟩ := h3 h4
        exact ⟨W, (hnot W).2 ⟨hW, fun _ => subset_union_right.trans hsW⟩,
          subset_union_left.trans hsW⟩
      · exact hout s h2 h4
  -- the faces of the facets in `𝒟`
  have hD : ∀ s : Finset ι, s ∈ facesOf (𝒟 : Set (Finset ι)) ↔
      s ∪ {a, b} ∈ facesOf (𝓕 : Set (Finset ι)) ∧ ¬{c, d} ⊆ s := by
    intro s
    constructor
    · rintro ⟨W, hW, hsW⟩
      obtain ⟨h2, h3, h4⟩ := mem_filter.1 hW
      exact ⟨⟨W, h2, union_subset hsW h3⟩, fun h5 => h4 (h5.trans hsW)⟩
    · rintro ⟨h2, h3⟩
      obtain ⟨i, hi, his⟩ := not_subset.1 h3
      have hi' : i ∉ s ∪ {a, b} := by
        simp only [mem_insert, mem_singleton] at hi
        simp only [mem_union, mem_insert, mem_singleton, not_or]
        rcases hi with rfl | rfl
        · exact ⟨his, hac.symm, hbc.symm⟩
        · exact ⟨his, had.symm, hbd.symm⟩
      obtain ⟨W, hW, hsW, hiW⟩ := hN.exists_notMem h2 hi'
      exact ⟨W, mem_filter.2 ⟨hW, subset_union_right.trans hsW, fun h4 => hiW (h4 hi)⟩,
        subset_union_left.trans hsW⟩
  rw [hcoe]
  ext t
  rcases eq_map_or_eq_insertNone t with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · rw [map_mem_edgeSew, ← hB, ← hmap]
    simp [sewComplex]
  · have h2 : (insertNone s).erase none = s.map Function.Embedding.some := by
      ext z
      cases z <;> simp
    rw [insertNone_mem_edgeSew, ← hD, ← and_assoc, ← hB, sewComplex, Set.mem_ofPred_eq, h2, hmap,
      hmap]
    simp [and_comm]

/-! ### The numbers of missing faces -/

/-- There is a simplicial `5`-polytope with `n` vertices whose faces satisfy the condition
`HasEdgePair` with the numbers `m, T, k` for some vertices. -/
def HasPair (n m T k : ℕ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (q : κ → (Fin 5 → ℝ))
    (𝓖 : Finset (Finset κ)) (a b c d p q' e f r s : κ), Fintype.card κ = n ∧
      IsSimplicialFacetSystem q 𝓖 ∧
      HasEdgePair (facesOf (𝓖 : Set (Finset κ))) a b c d p q' e f r s m T k

/-- The step with the first edge. -/
theorem HasPair.sew_fst {n m T k : ℕ} (h : HasPair n m T k) :
    HasPair (n + 1) (m + (T + 1)) (T + 1) k := by
  obtain ⟨κ, _, _, q, 𝓖, a, b, c, d, p, q', e, f, r, s, hc, hs, hE⟩ := h
  obtain ⟨q₁, 𝓖₁, h1, h2⟩ := exists_facetSystem_edgeSew (by simp) hs hE.universal hE.fst
  exact ⟨Option κ, inferInstance, inferInstance, q₁, 𝓖₁, _, _, _, _, _, _, _, _, _, _,
    by rw [Fintype.card_option, hc], h1, h2 ▸ hE.sew_fst⟩

/-- The step with the second edge. -/
theorem HasPair.sew_snd {n m T k : ℕ} (h : HasPair n m T k) :
    HasPair (n + 1) (m + (T - k)) (T - k) 0 := by
  obtain ⟨κ, _, _, q, 𝓖, a, b, c, d, p, q', e, f, r, s, hc, hs, hE⟩ := h
  obtain ⟨q₁, 𝓖₁, h1, h2⟩ := exists_facetSystem_edgeSew (by simp) hs hE.universal hE.snd
  exact ⟨Option κ, inferInstance, inferInstance, q₁, 𝓖₁, _, _, _, _, _, _, _, _, _, _,
    by rw [Fintype.card_option, hc], h1, h2 ▸ hE.sew_snd⟩

/-- `N` steps with the first edge. -/
theorem HasPair.sew_fst_iterate {n m T k : ℕ} (h : HasPair n m T k) (N : ℕ) :
    HasPair (n + N) (m + N * T + (N + 1).choose 2) (T + N) k := by
  induction N with
  | zero => simpa using h
  | succ N ih =>
    have h1 := ih.sew_fst
    have h2 : (N + 1 + 1).choose 2 = (N + 1) + (N + 1).choose 2 := by
      rw [Nat.choose_succ_succ' (N + 1) 1, Nat.choose_one_right]
    convert h1 using 1
    rw [h2]
    ring

/-- **The numbers of missing faces that arise in `N` steps** if no open triangle contains the second
edge: all numbers from `m + N T` to `m + N T + N (N + 1) / 2`. -/
theorem HasPair.add (N : ℕ) : ∀ {n m T : ℕ}, HasPair n m T 0 → ∀ j ≤ (N + 1).choose 2,
    ∃ T', HasPair (n + N) (m + N * T + j) T' 0 := by
  induction N with
  | zero =>
    intro n m T h j hj
    obtain rfl : j = 0 := by simpa using hj
    exact ⟨T, by simpa using h⟩
  | succ N ih =>
    intro n m T h j hj
    have h2 : (N + 1 + 1).choose 2 = (N + 1) + (N + 1).choose 2 := by
      rw [Nat.choose_succ_succ' (N + 1) 1, Nat.choose_one_right]
    have h3 : N ≤ (N + 1).choose 2 := by
      rw [Nat.choose_succ_succ' N 1, Nat.choose_one_right]
      omega
    by_cases hj' : j ≤ (N + 1).choose 2
    · obtain ⟨T', h4⟩ := ih h.sew_snd j hj'
      refine ⟨T', ?_⟩
      convert h4 using 1 <;> [ring; (rw [Nat.sub_zero]; ring)]
    · obtain ⟨j', rfl⟩ : ∃ j', j = N + 1 + j' := ⟨j - (N + 1), by omega⟩
      obtain ⟨T', h4⟩ := ih h.sew_fst j' (by omega)
      refine ⟨T', ?_⟩
      convert h4 using 1 <;> ring

end TopComb.NearlyNeighborly
