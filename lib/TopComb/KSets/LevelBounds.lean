module

public import TopComb.Arrangement.Levels.RegionsAndVertices
public import TopComb.Arrangement.Levels.VertexCounts
public import TopComb.KSets.Duality
public import TopComb.KSets.Maxima
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Bounds for the numbers of k-sets and k-facets

After a linear change of coordinates no vertical hyperplane contains `d` of finitely many points in
general position in `ℝ^d`. So the `k`-facets are the vertices of two levels of a simple arrangement,
and the bounds for levels give bounds for `k`-facets.

## Main results

* `TopComb.KSets.exists_linearEquiv_inGeneralPosition`: good coordinates.
* `TopComb.KSets.ncard_kSets_le_sum_ncard_kFacets`: **the number of `k`-sets** is at most
  `2 ∑_{i < d} C(n, i)` plus the numbers of `j`-facets for `k - d < j ≤ k`.
* `TopComb.KSets.ncard_kFacets_le_sum_ncard_kSets`: **the number of `k`-facets** is at most twice
  the sum of the numbers of `j`-sets for `k ≤ j < k + d`.
* `TopComb.KSets.ncard_kFacets_le_choose_mul_pow`, `TopComb.KSets.maxKFacets_le_pow`: **there are
  at most `12 n ^ ⌊d/2⌋ (k + 1) ^ ⌈d/2⌉` `k`-facets**, from Clarkson's theorem on levels.
* `TopComb.KSets.mul_sum_ncard_kFacets`: the average of the numbers of `k`-facets.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Sections 6.3 and 11.1, Exercise 11.1.2.
-/

@[expose] public section

open Module Finset EuclideanSpace TopComb.AffineArrangement TopComb.Vertical

namespace TopComb.KSets

variable {ι : Type*} {d k : ℕ}

/-! ### Good coordinates -/

private theorem up_ne_zero : up d ≠ 0 := fun h => by
  have := linear_verticalForm_up (0 : EuclideanSpace ℝ (Fin (d + 1)))
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- **Good coordinates**: finitely many points in general position in `ℝ^(d+1)` can be moved by a
linear automorphism such that the projections to the first `d` coordinates are also in general
position. Then no vertical hyperplane contains more than `d` of the points. -/
theorem exists_linearEquiv_inGeneralPosition [Finite ι]
    {p : ι → EuclideanSpace ℝ (Fin (d + 1))} (hp : InGeneralPosition p) :
    ∃ A : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      InGeneralPosition (fun i => A (p i)) ∧
        InGeneralPosition fun i => (splitLast d (A (p i))).1 := by
  classical
  have := Fintype.ofFinite ι
  have h1 : ∀ t : {t : Finset ι // #t ≤ d + 1},
      vectorSpan ℝ (Set.range fun i : t.1 => p i) ≠ ⊤ := by
    intro t h
    have h2 := finrank_top ℝ (EuclideanSpace ℝ (Fin (d + 1)))
    rw [← h, finrank_euclideanSpace_fin] at h2
    rcases t.1.eq_empty_or_nonempty with h3 | h3
    · have : IsEmpty t.1 := by rw [h3]; infer_instance
      rw [Set.range_eq_empty, vectorSpan_empty, finrank_bot] at h2
      omega
    · have : Nonempty t.1 := h3.to_subtype
      have h4 := finrank_vectorSpan_range_add_one_le ℝ fun i : t.1 => p i
      have := t.2
      rw [Fintype.card_coe] at h4
      omega
  obtain ⟨u, hu⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ h1
  have hu0 : u ≠ 0 := fun h => hu ⟨∅, by simp⟩ (h ▸ Submodule.zero_mem _)
  obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) hu0
    (up_ne_zero (d := d))
  refine ⟨A.toLinearEquiv, fun t ht => (hp t ht).map' A.toLinearEquiv.toLinearMap.toAffineMap
    A.injective, fun t ht => affineIndependent_iff.2 fun s w hw h => ?_⟩
  have h2 := (affineIndependent_iff.1 (hp t (by omega))) s w hw
  refine h2 ?_
  have h3 : (splitLast d (A (∑ e ∈ s, w e • p e))).1 = 0 := by
    rw [← h, map_sum, map_sum, Prod.fst_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul]
    rfl
  -- the sum is a multiple of `u`
  set x := ∑ e ∈ s, w e • p e with hx
  have h4 : A x = (A x) (Fin.last d) • up d := by
    refine (splitLast d).injective (Prod.ext ?_ ?_)
    · rw [h3]
      ext i
      simp [splitLast_apply, Fin.castSucc_ne_last]
    · simp [splitLast_apply]
  have h5 : x = (A x) (Fin.last d) • u := A.injective (by rw [map_smul, hA]; exact h4)
  have h6 : x ∈ vectorSpan ℝ (Set.range fun i : t => p i) := by
    have := weightedVSub_mem_vectorSpan hw fun i : t => p i
    rwa [weightedVSub_eq_linear_combination _ hw] at this
  by_contra h7
  have h8 : (A x) (Fin.last d) ≠ 0 := fun h8 => h7 (by rw [h5, h8, zero_smul])
  refine hu ⟨t, ht⟩ ?_
  rw [h5] at h6
  exact (Submodule.smul_mem_iff _ h8).1 h6

private theorem exists_good [Finite ι] {p : ι → EuclideanSpace ℝ (Fin (d + 1))}
    (hp : InGeneralPosition p) : ∃ q : ι → EuclideanSpace ℝ (Fin (d + 1)), InGeneralPosition q ∧
      InGeneralPosition (fun i => (splitLast d (q i)).1) ∧ (∀ k, kSets q k = kSets p k) ∧
        ∀ k, (kFacets q k).ncard = (kFacets p k).ncard := by
  obtain ⟨A, h1, h2⟩ := exists_linearEquiv_inGeneralPosition hp
  exact ⟨fun i => A (p i), h1, h2, kSets_affineEquiv A.toAffineEquiv p,
    ncard_kFacets_affineEquiv A.toAffineEquiv p⟩

/-! ### k-sets and k-facets -/

/-- **The number of `k`-sets is controlled by the numbers of `j`-facets**: for `n` points in general
position in `ℝ^d`, `d ≥ 1`, the number of `k`-sets is at most `2 ∑_{i < d} C(n, i)` plus the sum of
the numbers of `j`-facets for `k - d < j ≤ k`. -/
theorem ncard_kSets_le_sum_ncard_kFacets [Finite ι] (hd : 0 < d)
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p) (k : ℕ) :
    (kSets p k).ncard ≤ 2 * ∑ i ∈ range d, (Nat.card ι).choose i +
      ∑ j ∈ range (min d (k + 1)), (kFacets p (k - j)).ncard := by
  classical
  have := Fintype.ofFinite ι
  obtain _ | d := d
  · exact absurd hd (lt_irrefl 0)
  obtain ⟨q, h1, h2, hS, hF⟩ := exists_good hp
  simp only [← hS, ← hF]
  have hf := isGeneralPosition_verticalForm h1 h2
  have hfin : {v | (zeroIndices (dualForms q) v).card = d + 1}.Finite := by
    have := hf.finite_vertices
    rwa [finrank_euclideanSpace_fin] at this
  simp_rw [ncard_kFacets_eq_ncard_vertices h1 h2, sum_add_distrib]
  have key : ∀ u : EuclideanSpace ℝ (Fin (d + 1)), u ≠ 0 →
      {σ ∈ regions (dualForms q) | faceLevel (dualForms q) u σ = k}.ncard ≤
        ∑ i ∈ range (d + 1), (Nat.card ι).choose i + ∑ j ∈ range (min (d + 1) (k + 1)),
          {v | (zeroIndices (dualForms q) v).card = d + 1 ∧
            level (dualForms q) u v = k - j}.ncard := by
    intro u hu
    have h3 := hf.ncard_regions_level_le hu k
    rw [finrank_euclideanSpace_fin, ← Nat.card_eq_fintype_card] at h3
    refine h3.trans (Nat.add_le_add_left ?_ _)
    refine le_trans (Set.ncard_le_ncard ?_ ?_) (Finset.set_ncard_biUnion_le _ _)
    · rintro v ⟨h4, h5, h6⟩
      refine Set.mem_iUnion₂.2 ⟨k - level (dualForms q) u v, ?_, h4, ?_⟩
      · rw [mem_range]
        omega
      · omega
    · exact Set.Finite.biUnion (Finset.finite_toSet _) fun j _ =>
        hfin.subset fun v (hv : _ ∧ _) => hv.1
  have h3 := ncard_kSets_le_ncard_regions q k
  have h4 := key (up d) up_ne_zero
  have h5 := key (-up d) (neg_ne_zero.2 up_ne_zero)
  omega

/-- **The number of `k`-facets is controlled by the numbers of `j`-sets**: for points in general
position in `ℝ^d`, `d ≥ 1`, the number of `k`-facets is at most twice the sum of the numbers of
`j`-sets for `k ≤ j < k + d`. -/
theorem ncard_kFacets_le_sum_ncard_kSets [Finite ι] (hd : 0 < d)
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p) (k : ℕ) :
    (kFacets p k).ncard ≤ 2 * ∑ j ∈ range d, (kSets p (k + j)).ncard := by
  classical
  have := Fintype.ofFinite ι
  obtain _ | d := d
  · exact absurd hd (lt_irrefl 0)
  obtain ⟨q, h1, h2, hS, hF⟩ := exists_good hp
  simp only [← hS, ← hF]
  have hf := isGeneralPosition_verticalForm h1 h2
  have key : ∀ u : EuclideanSpace ℝ (Fin (d + 1)), u ≠ 0 →
      {v | (zeroIndices (dualForms q) v).card = d + 1 ∧ level (dualForms q) u v = k}.ncard ≤
        ∑ j ∈ range (d + 1),
          {σ ∈ regions (dualForms q) | faceLevel (dualForms q) u σ = k + j}.ncard := by
    intro u hu
    have h3 := hf.ncard_vertices_level_le_ncard_regions hu k
    rw [finrank_euclideanSpace_fin] at h3
    refine h3.trans (le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
      (Finset.set_ncard_biUnion_le _ _))
    rintro σ ⟨h4, h5, h6⟩
    refine Set.mem_iUnion₂.2 ⟨faceLevel (dualForms q) u σ - k, ?_, h4, ?_⟩
    · rw [mem_range]
      omega
    · omega
  have h3 := (key (up d) up_ne_zero).trans
    (sum_le_sum fun j _ => (ncard_regions_le_ncard_kSets q (k + j)).1)
  have h4 := (key (-up d) (neg_ne_zero.2 up_ne_zero)).trans
    (sum_le_sum fun j _ => (ncard_regions_le_ncard_kSets q (k + j)).2)
  rw [ncard_kFacets_eq_ncard_vertices h1 h2]
  omega

/-! ### The bound for k-facets -/

/-- **The bound for `k`-facets from Clarkson's theorem on levels**: `n` points in general position
in `ℝ^d` have at most `12 C(n, ⌊d/2⌋) (k + 1) ^ ⌈d/2⌉` `k`-facets. -/
theorem ncard_kFacets_le_choose_mul_pow [Finite ι] {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : InGeneralPosition p) (k : ℕ) :
    (kFacets p k).ncard ≤ 12 * (Nat.card ι).choose (d / 2) * (k + 1) ^ (d - d / 2) := by
  have := Fintype.ofFinite ι
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Set.eq_empty_iff_forall_notMem.2 fun F hF => (pos_of_mem_kFacets hF).ne' rfl]
    simp
  obtain _ | d := d
  · exact absurd hd (lt_irrefl 0)
  obtain ⟨q, h1, h2, -, hF⟩ := exists_good hp
  rw [← hF]
  have hf := isGeneralPosition_verticalForm h1 h2
  have hfin := hf.finite_vertices
  have key : ∀ u : EuclideanSpace ℝ (Fin (d + 1)), AffineArrangement.IsNonvertical (dualForms q) u →
      {v | (zeroIndices (dualForms q) v).card = d + 1 ∧ level (dualForms q) u v = k}.ncard ≤
        6 * (Nat.card ι).choose ((d + 1) / 2) * (k + 1) ^ (d + 1 - (d + 1) / 2) := by
    intro u hu
    have h3 := hu.ncard_vertex_points_level_le k
    simp only [hf.faceDim_signVector_eq_zero_iff, finrank_euclideanSpace_fin] at h3 hfin
    rw [← Nat.card_eq_fintype_card] at h3
    refine (Set.ncard_le_ncard ?_ ?_).trans h3
    · exact fun v hv => ⟨hv.1, hv.2.le⟩
    · exact hfin.subset fun v hv => hv.1
  have h3 := key _ (isNonvertical_verticalForm q)
  have h4 := key _ (isNonvertical_verticalForm q).neg
  rw [ncard_kFacets_eq_ncard_vertices h1 h2]
  linarith

/-- **`O(n ^ ⌊d/2⌋ (k + 1) ^ ⌈d/2⌉)` `k`-facets**: the largest number of `k`-facets of `n` points in
general position in `ℝ^d`. -/
theorem maxKFacets_le_pow (d n k : ℕ) :
    maxKFacets d n k ≤ 12 * n ^ (d / 2) * (k + 1) ^ (d - d / 2) :=
  maxKFacets_le fun p hp => (ncard_kFacets_le_choose_mul_pow hp k).trans (by
    rw [Nat.card_fin]
    gcongr
    exact Nat.choose_le_pow n _)

/-! ### The average number of k-facets -/

/-- **The average number of `k`-facets**: for `n ≥ d` points in general position in `ℝ^d`, `d ≥ 1`,
the numbers of `k`-facets for `k = 0, …, n - d` have the average `2 C(n, d - 1) / d`. -/
theorem mul_sum_ncard_kFacets [Finite ι] (hd : 0 < d) {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : InGeneralPosition p) (hn : d ≤ Nat.card ι) :
    d * ∑ k ∈ range (Nat.card ι - d + 1), (kFacets p k).ncard =
      2 * (Nat.card ι - d + 1) * (Nat.card ι).choose (d - 1) := by
  rw [sum_ncard_kFacets hd hp (by omega)]
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have h1 := Nat.choose_succ_right_eq (Nat.card ι) e
  rw [show Nat.card ι - e = Nat.card ι - (e + 1) + 1 by omega] at h1
  rw [Nat.add_sub_cancel]
  linear_combination 2 * h1

end TopComb.KSets
