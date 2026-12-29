module

public import TopComb.NearlyNeighborly.FourPolytopes
public import TopComb.NearlyNeighborly.NeighborlyFamilies

/-!
# Neighborly 5-polytopes and the number of missing faces with four vertices

Let `n ≥ 9`. **For `0 ≤ m ≤ (n - 5)(n - 6)/2` with `m ≠ (n - 5)(n - 6)/2 - 1` there is a
`2`-neighborly simplicial `5`-polytope with `n` vertices whose boundary complex has exactly `m`
missing faces with four vertices.** Its boundary complex is a combinatorial `4`-sphere. For `m = 0`
the polytopes are those of `TopComb.NearlyNeighborly.exists_facetSystem_missing`. For `m ≥ 1` they
arise from four polytopes with eight or nine vertices by the sewing in
`TopComb.NearlyNeighborly.HasPair.add`.

* `TopComb.NearlyNeighborly.missingFaceCount_three_boundaryComplex`: the missing faces of the
  boundary complex and those of the set of faces.
* `TopComb.NearlyNeighborly.exists_neighborly_polytope_missing_four_eq`: **the polytopes.**
* `TopComb.NearlyNeighborly.exists_neighborly_sphere_missingFaceCount_three_eq`: **the spheres.**

## References

* I. Novik, H. Zheng, *Missing faces of neighborly and nearly neighborly polytopes and spheres*,
  arXiv:2505.20699, Theorem 6.3.
-/

@[expose] public section

open Finset Convex TopComb.Leray TopComb.Polytope TopComb.Polytopes PreAbstractSimplicialComplex

namespace TopComb.NearlyNeighborly

/-! ### All numbers of missing faces -/

/-- For `n ≥ 9` and `1 ≤ m ≤ (n - 5)(n - 6)/2` with `m ≠ (n - 5)(n - 6)/2 - 1` there is a polytope
as in `HasPair` with `n` vertices and `m` missing faces with four vertices. -/
theorem exists_hasPair {n m : ℕ} (hn : 9 ≤ n) (hm : 1 ≤ m) (hm' : m ≤ (n - 5).choose 2)
    (hne : m ≠ (n - 5).choose 2 - 1) : ∃ T k, HasPair n m T k := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 9 := ⟨n - 9, by omega⟩
  have hsub : N + 9 - 5 = N + 4 := by omega
  rw [hsub] at hm' hne
  have hch : ∀ j, (j + 1).choose 2 = j + j.choose 2 := fun j => by
    rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right]
  have c1 := hch N
  have c2 := hch (N + 1)
  have c3 := hch (N + 2)
  have c4 := hch (N + 3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at c1 c2 c3 c4
  -- small numbers
  by_cases h1 : m ≤ 1 + (N + 1).choose 2
  · obtain ⟨T, h⟩ := hasPair_fourthPoints.add N (m - 1) (by omega)
    refine ⟨T, 0, ?_⟩
    convert h using 1 <;> omega
  have hN : N ≤ (N + 1).choose 2 := by omega
  by_cases h2 : m ≤ N + 2 + (N + 2).choose 2
  · obtain ⟨T, h⟩ := hasPair_thirdPoints.add (N + 1) (m - (N + 2)) (by
      simp only [Nat.add_assoc, Nat.reduceAdd]
      omega)
    refine ⟨T, 0, ?_⟩
    convert h using 1 <;> omega
  -- the number `δ` by which `m` is smaller than the maximum
  obtain ⟨δ, hδ⟩ : ∃ δ, m + δ = (N + 4).choose 2 := ⟨_, Nat.add_sub_of_le hm'⟩
  have hδN : δ ≤ N + 2 := by omega
  by_cases h3 : δ = 0
  · refine ⟨2 + (N + 1), 1, ?_⟩
    convert hasPair_firstPoints.sew_fst_iterate (N + 1) using 1
    · omega
    · simp only [Nat.add_assoc, Nat.reduceAdd]
      omega
  by_cases h4 : δ = 3
  · obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have c5 := hch N
    simp only [Nat.add_assoc, Nat.reduceAdd] at c1 c2 c3 c4 c5 hδ
    refine ⟨3 + N - 2, 0, ?_⟩
    convert (hasPair_secondPoints.sew_fst_iterate N).sew_snd using 1 <;> omega
  -- one step with the second edge, followed by `r` steps
  obtain ⟨r, i, hi, hr, hrN⟩ : ∃ r i, i ≤ (r + 1).choose 2 ∧ δ = 2 * (r + 1) + i ∧ r ≤ N := by
    have h5 : 2 ≤ δ := by omega
    clear h1 h2 hδ hm hm' hne c1 c2 c3 c4 hN
    rcases Nat.even_or_odd' δ with ⟨j, rfl | rfl⟩
    · exact ⟨j - 1, 0, Nat.zero_le _, by omega, by omega⟩
    · refine ⟨j - 1, 1, ?_, by omega, by omega⟩
      have := hch (j - 1)
      omega
  obtain ⟨i₀, rfl⟩ : ∃ i₀, N = i₀ + r := ⟨N - r, by omega⟩
  obtain ⟨T, h⟩ := (hasPair_firstPoints.sew_fst_iterate i₀).sew_snd.add r
    ((r + 1).choose 2 - i) (Nat.sub_le _ _)
  refine ⟨T, 0, ?_⟩
  have htwo : ∀ j, 2 * (j + 1).choose 2 = (j + 1) * j := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [hch, Nat.mul_add, ih]
      ring
  have e1 := htwo (i₀ + r + 3)
  have e2 := htwo i₀
  have e3 := htwo r
  convert h using 1
  · omega
  · rw [show 2 + i₀ - 1 = i₀ + 1 by omega]
    simp only [Nat.add_assoc, Nat.reduceAdd] at e1 hδ ⊢
    have e4 : (i₀ + (r + 4)) * (i₀ + (r + 3)) = (i₀ + 1) * i₀ + (r + 1) * r + 2 * (r * (i₀ + 1)) +
        6 * i₀ + 4 * r + 12 := by ring
    simp only [Nat.add_assoc] at e4
    omega

/-- **Facet systems with a given number of missing faces with four vertices.** -/
theorem exists_facetSystem_missing_four {n m : ℕ} (hn : 9 ≤ n) (hm : m ≤ (n - 5).choose 2)
    (hne : m ≠ (n - 5).choose 2 - 1) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (q : κ → (Fin 5 → ℝ))
      (𝓖 : Finset (Finset κ)), Fintype.card κ = n ∧ IsSimplicialFacetSystem q 𝓖 ∧
      IsNeighborlyOn 2 (facesOf (𝓖 : Set (Finset κ))) univ ∧
      {u | IsMissingFour (facesOf (𝓖 : Set (Finset κ))) u}.ncard = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · obtain ⟨κ, _, _, q, 𝓖, Q, hcard, hsys, hlen, hS, hM⟩ :=
      exists_facetSystem_missing (k := 2) (n := n) (Or.inr ⟨rfl, hn⟩)
    refine ⟨κ, inferInstance, inferInstance, q, 𝓖, hcard, hsys, hlen ▸ hS.isNeighborlyOn, ?_⟩
    rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    rintro u ⟨h1, h2, h3⟩
    obtain ⟨s, hs, hc, hsF⟩ := hM u (subset_univ u) h2
    obtain ⟨x, hx, hxs⟩ := exists_mem_notMem_of_card_lt_card (show #s < #u by omega)
    exact hsF (isLowerSet_facesOf _ (fun y hy => mem_erase.2 ⟨ne_of_mem_of_not_mem hy hxs, hs hy⟩)
      (h3 x hx))
  · obtain ⟨T, k, κ, _, _, q, 𝓖, a, b, c, d, p, q', e, f, r, s, hcard, hsys, hE⟩ :=
      exists_hasPair hn hm0 hm hne
    refine ⟨κ, inferInstance, inferInstance, q, 𝓖, hcard, hsys, fun t _ ht => ?_, hE.missing⟩
    obtain ⟨x, y, hxy⟩ : ∃ x y, t ⊆ {x, y} := by
      rcases Nat.lt_or_ge (#t) 2 with h2 | h2
      · rcases Nat.lt_or_ge (#t) 1 with h1 | h1
        · exact ⟨a, a, by rw [card_eq_zero.1 (Nat.lt_one_iff.1 h1)]; exact empty_subset _⟩
        · obtain ⟨x, rfl⟩ := card_eq_one.1 (le_antisymm (Nat.lt_succ_iff.1 h2) h1)
          exact ⟨x, x, by simp⟩
      · obtain ⟨x, y, -, rfl⟩ := card_eq_two.1 (le_antisymm ht h2)
        exact ⟨x, y, subset_rfl⟩
    exact hE.universal.mem_of_subset (hE.universal.pair x y) hxy

/-- **The missing faces with four vertices** of the boundary complex of a polytope with a given
system of facets. -/
theorem missingFaceCount_three_boundaryComplex {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {p : ι → E}
    {𝓕 : Finset (Finset ι)} (h : IsSimplicialFacetSystem p 𝓕) (hd : 1 ≤ Module.finrank ℝ E) :
    missingFaceCount (boundaryComplex (convexHull ℝ (Set.range p))) 3 =
      {u | IsMissingFour (facesOf (𝓕 : Set (Finset ι))) u}.ncard := by
  classical
  have hinj : Function.Injective fun s : Finset ι => s.image p := image_injective h.injective
  rw [missingFaceCount, ← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext σ
  constructor
  · rintro ⟨hσ, hc⟩
    obtain ⟨-, hnf, hsub⟩ := isMinimalNonFace_iff.1 hσ
    have hV : ∀ x ∈ σ, ∃ i, p i = x := fun x hx => by
      have h1 : {x} ⊂ σ := by
        refine ssubset_of_subset_of_ne (singleton_subset_iff.2 hx) fun h => ?_
        rw [← h, card_singleton] at hc
        omega
      have h2 := (hsub (singleton_nonempty x) h1).2.1 (mem_coe.2 (mem_singleton_self x))
      rwa [h.extremePoints_eq] at h2
    obtain ⟨s, rfl⟩ : ∃ s : Finset ι, s.image p = σ := by
      refine ⟨univ.filter fun i => p i ∈ σ, ?_⟩
      ext x
      rw [mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact (mem_filter.1 hi).2
      · intro hx
        obtain ⟨i, rfl⟩ := hV x hx
        exact ⟨i, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩
    rw [card_image_of_injective _ h.injective] at hc
    refine ⟨s, ⟨hc, fun h1 => hnf ((h.image_mem_boundaryComplex_iff hd).2
      ⟨card_pos.1 (by omega), h1⟩), fun x hx => ?_⟩, rfl⟩
    refine ((h.image_mem_boundaryComplex_iff hd).1 (hsub (Nonempty.image ?_ p) ?_)).2
    · exact card_pos.1 (by rw [card_erase_of_mem hx]; omega)
    · exact image_ssubset_image h.injective |>.2 (erase_ssubset hx)
  · rintro ⟨s, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨isMinimalNonFace_iff.2 ⟨Nonempty.image (card_pos.1 (by omega)) p, fun h4 =>
      h2 ((h.image_mem_boundaryComplex_iff hd).1 h4).2, fun τ hτ hτs => ?_⟩, ?_⟩
    · obtain ⟨r, hr, rfl⟩ := subset_image_iff.1 hτs.1
      have hrs : r ⊂ s := ssubset_of_subset_of_ne hr fun h4 => hτs.2 (h4 ▸ subset_rfl)
      obtain ⟨x, hx, hxr⟩ := exists_of_ssubset hrs
      exact (h.image_mem_boundaryComplex_iff hd).2 ⟨image_nonempty.1 hτ, isLowerSet_facesOf _
        (fun y hy => mem_erase.2 ⟨ne_of_mem_of_not_mem hy hxr, hr hy⟩) (h3 x hx)⟩
    · rw [card_image_of_injective _ h.injective, h1]

/-- **Neighborly `5`-polytopes with a given number of missing faces with four vertices.** For
`n ≥ 9` and `0 ≤ m ≤ (n - 5)(n - 6)/2` with `m ≠ (n - 5)(n - 6)/2 - 1` there is a `2`-neighborly
simplicial `5`-polytope with `n` vertices whose boundary complex has exactly `m` missing faces of
dimension `3`. -/
theorem exists_neighborly_polytope_missing_four_eq {n m : ℕ} (hn : 9 ≤ n)
    (hm : m ≤ (n - 5).choose 2) (hne : m ≠ (n - 5).choose 2 - 1) :
    ∃ P : Set (Fin 5 → ℝ), IsPolytope P ∧ affineDim P = 5 ∧ IsSimplicial P ∧
      (P.extremePoints ℝ).ncard = n ∧ PolytopeTverberg.IsNeighborly P 2 ∧
      missingFaceCount (boundaryComplex P) 3 = m := by
  obtain ⟨κ, _, _, q, 𝓖, hcard, hsys, hN, hM⟩ := exists_facetSystem_missing_four hn hm hne
  have hd : 1 ≤ Module.finrank ℝ (Fin 5 → ℝ) := by simp
  refine ⟨convexHull ℝ (Set.range q), isPolytope_convexHull_range q, ?_, hsys.isSimplicial hd, ?_,
    isNeighborly_of_isNeighborlyOn hsys hd hN, ?_⟩
  · rw [hsys.affineDim_eq hd, Module.finrank_fin_fun]
  · rw [hsys.ncard_extremePoints, Nat.card_eq_fintype_card, hcard]
  · rw [missingFaceCount_three_boundaryComplex hsys hd, hM]

/-- **Neighborly `4`-spheres with a given number of missing faces of dimension `3`.** For `n ≥ 9`
and `0 ≤ m ≤ (n - 5)(n - 6)/2` with `m ≠ (n - 5)(n - 6)/2 - 1` there is a combinatorial `4`-sphere
with `n` vertices any two of which form an edge and with exactly `m` missing faces of dimension `3`.
It is the boundary complex of a simplicial polytope. -/
theorem exists_neighborly_sphere_missingFaceCount_three_eq {n m : ℕ} (hn : 9 ≤ n)
    (hm : m ≤ (n - 5).choose 2) (hne : m ≠ (n - 5).choose 2 - 1) :
    ∃ K : PreAbstractSimplicialComplex (Fin 5 → ℝ), K.IsCombinatorialSphere 4 ∧
      K.faceCount 0 = n ∧ IsNeighborlyComplex K 2 ∧ missingFaceCount K 3 = m := by
  obtain ⟨κ, _, _, q, 𝓖, hcard, hsys, hN, hM⟩ := exists_facetSystem_missing_four hn hm hne
  have hd : 1 ≤ Module.finrank ℝ (Fin 5 → ℝ) := by simp
  have hP := isPolytope_convexHull_range q
  have hdim : affineDim (convexHull ℝ (Set.range q)) = 5 := by
    rw [hsys.affineDim_eq hd, Module.finrank_fin_fun]
  have hcount : ∀ j, j + 1 ≤ 2 →
      (boundaryComplex (convexHull ℝ (Set.range q))).augFaceCount (j + 1) = n.choose (j + 1) := by
    intro j hj
    rw [hsys.augFaceCount_succ_eq hd, ← hcard, ← card_univ, ← card_powersetCard,
      ← Set.ncard_coe_finset]
    congr 1
    ext s
    rw [mem_coe, mem_powersetCard]
    exact ⟨fun h => ⟨subset_univ s, h.1⟩, fun h => ⟨h.2, hN s h.1 (h.2.trans_le hj)⟩⟩
  have h0 : (boundaryComplex (convexHull ℝ (Set.range q))).faceCount 0 = n := by
    rw [← augFaceCount_succ, hcount 0 (by omega), Nat.choose_one_right]
  refine ⟨boundaryComplex (convexHull ℝ (Set.range q)),
    isCombinatorialSphere_boundaryComplex hP (hsys.isSimplicial hd) (by omega) hdim, h0, ?_, ?_⟩
  · rw [IsNeighborlyComplex, h0, hcount 1 le_rfl]
  · rw [missingFaceCount_three_boundaryComplex hsys hd, hM]

end TopComb.NearlyNeighborly
