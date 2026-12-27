module

public import TopComb.Convex.TverbergCenter
public import TopComb.LinAlg.AffineCodimensionBound
public import TopComb.LinAlg.PerlesSigron

@[expose] public section

/-!
# The size of Tverberg centers

More than `(r - 1)(d + 1)` points of `ℝ^d` have a partition into `r` parts with a Tverberg center of
size `(r - 1)(d + 1)` (`TopComb.exists_isTverbergCenter`). This file proves that smaller centers
need not exist, whatever the number of points.

* `StrongGenPos.not_nonempty_iInter_convexHull`: at most `(r - 1)(d + 1)` points in strong general
  position have no Tverberg partition into `r` parts.
* `StrongGenPos.le_card_of_isTverbergCenter`: every Tverberg center of a partition into `r` parts of
  points in strong general position has at least `(r - 1)(d + 1)` elements.
* `exists_finset_forall_tverbergCenter`: for all `d ≥ 1` and `N` there is a set of `N` points of
  `ℝ^d` with this property for all `r`.

If `J` is a center and `i` is an index outside `J`, the points with indices in `J ∪ {i}` have a
Tverberg partition. The affine hulls of its `r` parts have codimensions with sum at least
`r (d + 1) - |J| - 1`, and in strong general position this sum is at most `d`.

## References

* M. Kim, A. Lew, *Extensions of the colorful Helly theorem for d-collapsible and d-Leray
  complexes*, arXiv:2305.12360.
* M. A. Perles, M. Sigron, *Strong general position*, arXiv:1409.2899.
-/

noncomputable section

open Finset

namespace TopComb

variable {N d r : ℕ} {p : Fin N → Fin d → ℝ}

/-- At most `(r - 1)(d + 1)` points in strong general position in `ℝ^d` have no Tverberg partition
into `r` parts. -/
theorem StrongGenPos.not_nonempty_iInter_convexHull (hp : StrongGenPos p) (hr : 1 ≤ r)
    (S : Fin r → Finset (Fin N)) (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hcard : ∑ j, #(S j) ≤ (r - 1) * (d + 1)) :
    ¬ (⋂ j, convexHull ℝ (p '' (S j : Set (Fin N)))).Nonempty := by
  rintro ⟨y, hy⟩
  have h1 := hp.sum_acodim_le_of_mem S (fun i j hij => hS i j hij) y fun j =>
    convexHull_subset_affineSpan _ (Set.mem_iInter.1 hy j)
  have h2 : r * (d + 1) ≤
      ∑ j, #(S j) + ∑ j, acodim d (affineSpan ℝ (p '' (S j : Set (Fin N)))) := by
    rw [← sum_add_distrib]
    calc r * (d + 1) = ∑ _j : Fin r, (d + 1) := by simp
      _ ≤ _ := sum_le_sum fun j _ => dim_add_one_le_card_add_acodim p (S j)
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hcard
  rw [Nat.succ_mul] at h2
  omega

/-- Points in strong general position in `ℝ^d`, `d ≥ 1`, are pairwise distinct. -/
theorem StrongGenPos.injective (hp : StrongGenPos p) (hd : 1 ≤ d) : Function.Injective p := by
  intro a b hab
  by_contra hne
  refine hp.not_nonempty_iInter_convexHull (r := 2) (by norm_num)
    (fun j => {if j = 0 then a else b}) (fun i j hij => ?_) (by simpa using by omega)
    ⟨p a, Set.mem_iInter.2 fun j => ?_⟩
  · rw [disjoint_singleton]
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · refine subset_convexHull ℝ _ ⟨_, mem_coe.2 (mem_singleton_self _), ?_⟩
    split_ifs
    exacts [rfl, hab.symm]

/-- **Tverberg centers have at least `(r - 1)(d + 1)` elements for points in strong general
position** (sharpness of Theorem 1.9 of arXiv:2305.12360). -/
theorem StrongGenPos.le_card_of_isTverbergCenter (hp : StrongGenPos p) {c : Fin N → Fin r}
    {J : Finset (Fin N)} (h : IsTverbergCenter p c J) : (r - 1) * (d + 1) ≤ #J := by
  obtain ⟨⟨i, hi⟩, h⟩ := h
  by_contra! hlt
  refine hp.not_nonempty_iInter_convexHull (Fin.pos (c i)) (fun j => {l ∈ insert i J | c l = j})
    (fun j k hjk => disjoint_filter.2 fun l _ h1 h2 => hjk (h1.symm.trans h2)) ?_ ?_
  · rw [← card_eq_sum_card_fiberwise fun l _ => mem_coe.2 (mem_univ (c l)),
      card_insert_of_notMem hi]
    exact hlt
  · refine (h i hi).mono (Set.iInter_mono fun j => convexHull_mono (Set.image_mono fun l hl => ?_))
    simpa using hl

/-- **The size of a Tverberg center is optimal** (sharpness of Theorem 1.9 of arXiv:2305.12360). For
all `d ≥ 1` and `N` there is a set `A` of `N` points of `ℝ^d` with the following property: if `P 0,
…, P (r - 1)` is a partition of `A` and `B` is a proper subset of `A` such that for every point `p`
of `A ∖ B` the convex hulls of the sets `(B ∪ {p}) ∩ P j` have a common point, then `B` has at least
`(r - 1)(d + 1)` points. -/
theorem exists_finset_forall_tverbergCenter (hd : 1 ≤ d) (N : ℕ) :
    ∃ A : Finset (Fin d → ℝ), #A = N ∧ ∀ (r : ℕ) (P : Fin r → Finset (Fin d → ℝ)),
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) → univ.biUnion P = A → ∀ B ⊂ A,
        (∀ p ∈ A \ B, (⋂ j, convexHull ℝ
          ((insert p B ∩ P j : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))).Nonempty) →
        (r - 1) * (d + 1) ≤ #B := by
  classical
  obtain ⟨p, hp⟩ := exists_strongGenPos d N
  have hinj := hp.injective hd
  refine ⟨univ.map ⟨p, hinj⟩, by simp, fun r P hP hPA B hB h => ?_⟩
  have hc : ∀ l, ∃ j, p l ∈ P j := fun l => by
    have h1 : p l ∈ univ.biUnion P := by rw [hPA]; exact mem_map.2 ⟨l, mem_univ l, rfl⟩
    simpa using h1
  choose c hc using hc
  have hcP : ∀ l j, p l ∈ P j → c l = j := fun l j hj => by
    by_contra hne
    exact Finset.disjoint_left.1 (hP _ _ hne) (hc l) hj
  obtain ⟨q, hqA, hqB⟩ := exists_of_ssubset hB
  obtain ⟨i, -, rfl⟩ := mem_map.1 hqA
  have hJ : IsTverbergCenter p c (univ.filter fun l => p l ∈ B) := by
    refine ⟨⟨i, by simpa using hqB⟩, fun l hl => ?_⟩
    have hlB : p l ∉ B := by simpa using hl
    refine (h (p l) (mem_sdiff.2 ⟨mem_map.2 ⟨l, mem_univ l, rfl⟩, hlB⟩)).mono
      (Set.iInter_mono fun j => convexHull_mono fun q hq => ?_)
    obtain ⟨hq1, hq2⟩ := mem_inter.1 (mem_coe.1 hq)
    have hqA : q ∈ univ.map ⟨p, hinj⟩ := by
      rw [← hPA]
      exact mem_biUnion.2 ⟨j, mem_univ j, hq2⟩
    obtain ⟨k, -, rfl⟩ := mem_map.1 hqA
    refine ⟨k, ⟨?_, hcP k j hq2⟩, rfl⟩
    rcases mem_insert.1 hq1 with hk | hk
    · exact Or.inl (hinj hk)
    · exact Or.inr (by simpa using hk)
  refine (hp.le_card_of_isTverbergCenter hJ).trans ?_
  exact card_le_card_of_injOn p (fun l hl => by simpa using hl) hinj.injOn

end TopComb
