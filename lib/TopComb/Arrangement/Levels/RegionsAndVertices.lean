module

public import TopComb.Arrangement.Levels.CellVertices

/-!
# Regions and vertices of a given level

Let `n` nonvertical hyperplanes in dimension `d ≥ 1` be in general position. Choose a generic linear
height that increases in the upward direction. The region that has the vertex `v` as its highest
point lies above some of the `d` hyperplanes through `v`, but not above all of them. So if the
region has level `k`, then `v` has a level between `k - d + 1` and `k`. Every vertex is the highest
point of exactly one region, and all regions except `∑_{i < d} C(n, i)` have a highest point. This
compares the numbers of the regions of level `k` with the numbers of the vertices of level
`k - d + 1, …, k`.

## Main results

* `TopComb.AffineArrangement.exists_isGenericHeight_pos`: a generic height that increases in the
  direction `u`.
* `TopComb.AffineArrangement.faceLevel_lt_of_highest`: the level of a region and of its highest
  point.
* `TopComb.AffineArrangement.IsGeneralPosition.ncard_regions_level_le`: **the regions of level `k`**
  are at most `∑_{i < d} C(n, i)` more than the vertices of level `k - d + 1, …, k`.
* `TopComb.AffineArrangement.IsGeneralPosition.ncard_vertices_level_le_ncard_regions`: **the
  vertices of level `k`** are at most as many as the regions of level `k, …, k + d - 1`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.1 and Exercise 11.1.2.
-/

@[expose] public section

open Module

namespace TopComb.AffineArrangement

variable {ι K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [Fintype ι] {f : ι → V →ᵃ[K] K} {l : V →ₗ[K] K} {u v : V} {σ : ι → SignType}
  {k : ℕ}

/-- Every arrangement has a generic height that increases in a given direction `u ≠ 0`. -/
theorem exists_isGenericHeight_pos [FiniteDimensional K V] (f : ι → V →ᵃ[K] K) (hu : u ≠ 0) :
    ∃ l : V →ₗ[K] K, IsGenericHeight f l ∧ 0 < l u := by
  classical
  have h1 : ∀ t : {t : Finset ι // t.card < finrank K V}, ∃ v, (∀ i ∈ t.1, (f i).linear v = 0) ∧
      v ≠ 0 := by
    obtain ⟨l, hl⟩ := exists_isGenericHeight f
    intro t
    obtain ⟨v, hv, h⟩ := hl t.1 t.2
    exact ⟨v, hv, fun h0 => h (by rw [h0, map_zero])⟩
  choose w hw h0 using h1
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := K)
    (fun o : Option {t : Finset ι // t.card < finrank K V} => o.elim u w) (by
      rintro (_ | t)
      exacts [hu, h0 t])
  have h2 : IsGenericHeight f l := fun t ht => ⟨w ⟨t, ht⟩, hw ⟨t, ht⟩, hl (some ⟨t, ht⟩)⟩
  rcases lt_or_gt_of_ne (hl none) with h | h
  · exact ⟨-l, h2.neg, by simpa using h⟩
  · exact ⟨l, h2, h⟩

/-- **The level of a face and of its highest point** `v`: the face does not lie above all
hyperplanes through `v`. -/
theorem faceLevel_lt_of_highest (hl : 0 < l u) (hv : v ∈ closedFace f σ)
    (h : ∀ y ∈ closedFace f σ, l y ≤ l v) (h0 : (zeroIndices f v).Nonempty) :
    faceLevel f u σ < level f u v + (zeroIndices f v).card := by
  classical
  obtain ⟨i, hi, h1⟩ : ∃ i ∈ zeroIndices f v,
      ¬(σ i ≠ 0 ∧ σ i = SignType.sign ((f i).linear u)) := by
    by_contra! h1
    -- otherwise a point above `v` lies in the closed face
    obtain ⟨ε, hε, h2⟩ := exists_pos_signsOn (f := f) (s := (zeroIndices f v)ᶜ) (x := v)
      (fun i hi => by simpa using hi) u
    have h2 := signsOn_eq_iff.1 (h2 ε (abs_of_pos hε).le)
    have h3 := h (v + ε • u) (mem_closedFace_iff.2 fun i hi => ?_)
    · rw [map_add, map_smul, smul_eq_mul] at h3
      linarith [mul_pos hε hl]
    · by_cases h4 : i ∈ zeroIndices f v
      · rw [map_add_smul, mem_zeroIndices.1 h4, zero_add, sign_mul, sign_pos hε, one_mul]
        exact (h1 i h4).2.symm
      · rw [h2 i (by simpa using h4)]
        exact mem_closedFace_iff.1 hv i (by simpa using h4)
  have h2 : (Finset.univ.filter fun i => σ i ≠ 0 ∧ σ i = SignType.sign ((f i).linear u)) ⊆
      below f u v ∪ (zeroIndices f v).erase i := by
    intro j hj
    rw [Finset.mem_filter_univ] at hj
    rw [Finset.mem_union, Finset.mem_erase, mem_zeroIndices]
    by_cases h3 : f j v = 0
    · exact .inr ⟨fun h4 => h1 (h4 ▸ hj), h3⟩
    · refine .inl ?_
      rw [below_eq_filter_signVector, Finset.mem_filter_univ, signVector,
        mem_closedFace_iff.1 hv j h3]
      exact hj
  have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  rw [Finset.card_erase_of_mem hi] at h3
  have := Finset.card_pos.2 h0
  rw [faceLevel, level]
  omega

namespace IsGeneralPosition

variable [FiniteDimensional K V]

/-- **The regions of level `k`** of a simple arrangement in dimension `d` are at most
`∑_{i < d} C(n, i)` more than the vertices of level `k - d + 1, …, k`. -/
theorem ncard_regions_level_le (hf : IsGeneralPosition f) (hu : u ≠ 0) (k : ℕ) :
    {σ ∈ regions f | faceLevel f u σ = k}.ncard ≤
      ∑ i ∈ Finset.range (finrank K V), (Fintype.card ι).choose i +
        {v | (zeroIndices f v).card = finrank K V ∧ level f u v ≤ k ∧
          k < level f u v + finrank K V}.ncard := by
  classical
  have hd : 0 < finrank K V := finrank_pos_iff_exists_ne_zero.2 ⟨u, hu⟩
  obtain ⟨l, hl, hlu⟩ := exists_isGenericHeight_pos f hu
  set B : Set (ι → SignType) := {σ | ∃ c, ∀ y ∈ faceSet f σ, c ≤ (-l) y} with hB
  have h1 : (regions f \ B).ncard =
      ∑ i ∈ Finset.range (finrank K V), (Fintype.card ι).choose i := by
    have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (regions f) B (Set.toFinite _)
    have h3 : (regions f ∩ B).ncard = (Fintype.card ι).choose (finrank K V) :=
      hl.neg.ncard_regions_bddBelow hf
    rw [h3, hf.ncard_regions, Finset.sum_range_succ] at h2
    omega
  have h2 : {σ ∈ regions f | faceLevel f u σ = k} ⊆
      (regions f \ B) ∪ {σ ∈ regions f ∩ B | faceLevel f u σ = k} := fun σ hσ => by
    by_cases h : σ ∈ B
    exacts [.inr ⟨⟨hσ.1, h⟩, hσ.2⟩, .inl ⟨hσ.1, h⟩]
  refine ((Set.ncard_le_ncard h2 (Set.toFinite _)).trans (Set.ncard_union_le _ _)).trans ?_
  rw [h1]
  refine Nat.add_le_add_left ?_ _
  have key : ∀ σ ∈ {σ ∈ regions f ∩ B | faceLevel f u σ = k}, ∃ v ∈ closedFace f σ,
      (zeroIndices f v).card = finrank K V ∧ ∀ y ∈ closedFace f σ, l y ≤ l v := by
    rintro σ ⟨⟨hσ, c, hc⟩, -⟩
    obtain ⟨v, hv, h3, h4⟩ := hl.neg.existsUnique_lowest hf (regions_subset_faces hσ) hc
    refine ⟨v, hv, h3, fun y hy => ?_⟩
    by_cases h5 : y = v
    · rw [h5]
    · have := h4 y hy h5
      simp only [LinearMap.neg_apply] at this
      linarith
  choose! p hp1 hp2 hp3 using key
  refine Set.ncard_le_ncard_of_injOn p (fun σ hσ => ⟨hp2 σ hσ, ?_, ?_⟩) (fun σ hσ τ hτ h => ?_)
    (hf.finite_vertices.subset fun v hv => hv.1)
  · exact hσ.2 ▸ level_le_faceLevel (hp1 σ hσ)
  · have h3 := faceLevel_lt_of_highest hlu (hp1 σ hσ) (hp3 σ hσ)
      (Finset.card_pos.1 (by rw [hp2 σ hσ]; exact hd))
    rwa [hp2 σ hσ, hσ.2] at h3
  · have h4 : ∀ σ ∈ {σ ∈ regions f ∩ B | faceLevel f u σ = k}, σ ∈ regions f ∧
        p σ ∈ closedFace f σ ∧ ∀ y ∈ closedFace f σ, (-l) (p σ) ≤ (-l) y := fun σ hσ =>
      ⟨hσ.1.1, hp1 σ hσ, fun y hy => by simpa using hp3 σ hσ y hy⟩
    exact (hl.neg.existsUnique_region hf (hp2 σ hσ)).unique (h4 σ hσ) (h ▸ h4 τ hτ)

/-- **The vertices of level `k`** of a simple arrangement in dimension `d ≥ 1` are at most as many
as the regions of level `k, …, k + d - 1`. -/
theorem ncard_vertices_level_le_ncard_regions (hf : IsGeneralPosition f) (hu : u ≠ 0) (k : ℕ) :
    {v | (zeroIndices f v).card = finrank K V ∧ level f u v = k}.ncard ≤
      {σ ∈ regions f | k ≤ faceLevel f u σ ∧ faceLevel f u σ < k + finrank K V}.ncard := by
  classical
  have hd : 0 < finrank K V := finrank_pos_iff_exists_ne_zero.2 ⟨u, hu⟩
  obtain ⟨l, hl, hlu⟩ := exists_isGenericHeight_pos f hu
  have key : ∀ v ∈ {v | (zeroIndices f v).card = finrank K V ∧ level f u v = k}, ∃ σ ∈ regions f,
      v ∈ closedFace f σ ∧ ∀ y ∈ closedFace f σ, l y ≤ l v := by
    rintro v ⟨hv, -⟩
    obtain ⟨σ, ⟨h1, h2, h3⟩, -⟩ := hl.neg.existsUnique_region hf hv
    exact ⟨σ, h1, h2, fun y hy => by simpa using h3 y hy⟩
  choose! s h1 h2 h3 using key
  refine Set.ncard_le_ncard_of_injOn s (fun v hv => ⟨h1 v hv, ?_, ?_⟩) (fun v hv w hw h => ?_)
    (Set.toFinite _)
  · exact hv.2 ▸ level_le_faceLevel (h2 v hv)
  · have h4 := faceLevel_lt_of_highest hlu (h2 v hv) (h3 v hv)
      (Finset.card_pos.1 (by rw [hv.1]; exact hd))
    rwa [hv.1, hv.2] at h4
  · obtain ⟨x, hx, -, h4⟩ := hl.neg.existsUnique_lowest hf (regions_subset_faces (h1 v hv))
      (c := (-l) v) fun y hy => by simpa using h3 v hv y (faceSet_subset_closedFace hy)
    have h5 : ∀ z ∈ closedFace f (s v), (∀ y ∈ closedFace f (s v), l y ≤ l z) →
        z = x := fun z hz h6 => by
      by_contra h7
      have := h4 z hz h7
      simp only [LinearMap.neg_apply] at this
      linarith [h6 x hx]
    rw [h5 v (h2 v hv) (h3 v hv), h5 w (h ▸ h2 w hw) fun y hy => h3 w hw y (h ▸ hy)]

end IsGeneralPosition

end TopComb.AffineArrangement
