module

public import TopComb.StrictImplications.RudinBall

/-!
# Balls from which no facet can be removed

Let `K` be a triangulated ball of dimension `d` and `s` a facet. Let `r` be a nonempty set of
vertices of `s` that is contained in no other facet. If `s \ r` is empty or a face of the boundary
of `K` with less than `d` vertices, then the link of `s \ r` in the complex without the faces that
contain `r` has the Euler characteristic of neither a ball nor a sphere. So this complex is not a
ball. A shellable ball has a facet whose removal leaves a ball, unless it is a simplex; a ball from
which no facet can be removed is therefore not shellable, and has a stronger property.

* `TopComb.StrictImplications.not_isCombinatorialBall_deletion`: the criterion.
* `TopComb.StrictImplications.not_isCombinatorialBall_rudinBallRemoval`: **if any one of the 41
  tetrahedra of Rudin's ball is removed, then the other 40 do not form a ball.**

## References

* M. E. Rudin, *An unshellable triangulation of a tetrahedron*, Bull. Amer. Math. Soc. 64 (1958),
  90–91.
* G. M. Ziegler, *Lectures on Polytopes*, Section 8.1.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex PaperLib.PreAbstractSimplicialComplex TauCeti
  TauCeti.PreAbstractSimplicialComplex

namespace TopComb.StrictImplications

section Criterion

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **Removal of a facet from a ball.** Let `s` be a facet of a combinatorial ball `K` of dimension
`d`, and let `r ⊆ s` be a nonempty set such that every face that contains `r` is contained in `s`.
If `s \ r` is empty or a face of the boundary with less than `d` vertices, then the complex of the
faces that do not contain `r` is not a combinatorial ball. -/
theorem not_isCombinatorialBall_deletion (hK : IsCombinatorialBall K d) {s r : Finset ι}
    (hs : s ∈ K) (hsd : s.card = d + 1) (hrs : r ⊆ s) (hr : r.Nonempty)
    (hall : ∀ ρ ∈ K, r ⊆ ρ → ρ ⊆ s)
    (hT : s \ r = ∅ ∨ (s \ r ∈ K.pseudomanifoldBoundary d ∧ (s \ r).card < d)) :
    ¬ IsCombinatorialBall (deletion K r) d := by
  intro hball
  have h1 : (link K (s \ r)).eulerChar = 1 := by
    rcases hT with he | ⟨hτ, hc⟩
    · rw [he, link_empty]
      exact IsCombinatorialBall.eulerChar_eq_one hK
    · exact eulerChar_link_of_mem_boundary hK hτ hc
  rw [eulerChar_link_sdiff hK.finite_faces hs hrs hr hall] at h1
  have hsign : (-1 : ℤ) ^ (r.card + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hone : (link (deletion K r) (s \ r)).eulerChar ≠ 1 := by omega
  rcases hT with he | ⟨hτ, hc⟩
  · rw [he, link_empty] at hone
    exact hone (IsCombinatorialBall.eulerChar_eq_one hball)
  · have hne : (s \ r).Nonempty := (mem_pseudomanifoldBoundary_iff.1 hτ).1
    have hmem : s \ r ∈ deletion K r := by
      refine mem_deletion.2 ⟨(K.isRelLowerSet_faces hs).2 sdiff_subset hne, fun hsub => ?_⟩
      obtain ⟨x, hx⟩ := hr
      exact (mem_sdiff.1 (hsub hx)).2 hx
    rcases IsCombinatorialBall.link_isCombinatorialSphere_or_isCombinatorialBall hball hmem hc.le
      with h2 | h2
    · have h3 := IsCombinatorialSphere.eulerChar_eq h2
      have h4 := card_sdiff_add_card_eq_card hrs
      obtain ⟨k, hk⟩ : ∃ k, d - (s \ r).card = k := ⟨_, rfl⟩
      rw [h3, hk, show r.card + 1 = k + 2 by omega, pow_add] at h1
      have h5 : (-1 : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      omega
    · exact hone (IsCombinatorialBall.eulerChar_eq_one h2)

end Criterion

/-! ### Rudin's ball -/

/-- For each tetrahedron of Rudin's ball the vertices that are opposite to a side in another
tetrahedron. -/
def rudinRemovalFaces : Fin 41 → Finset (Fin 15) :=
  ![{1, 3, 7}, {1, 3, 9}, {1, 5, 7}, {1, 5, 9}, {1, 7, 11, 13}, {1, 9, 11, 13}, {2, 4, 8},
    {2, 4, 10}, {2, 6, 8}, {2, 6, 10}, {2, 8, 12, 14}, {2, 10, 12, 14}, {3, 4, 11}, {3, 4, 12},
    {3, 6, 11}, {3, 6, 14}, {3, 7, 12, 13}, {3, 7, 14}, {3, 9, 12}, {3, 10, 11, 14}, {4, 5, 12},
    {4, 5, 13}, {4, 7, 11, 12}, {4, 8, 11}, {4, 8, 13, 14}, {4, 10, 13}, {5, 6, 13}, {5, 6, 14},
    {5, 7, 14}, {5, 8, 12, 13}, {5, 9, 12}, {5, 9, 11, 14}, {6, 8, 11}, {6, 9, 13, 14},
    {6, 10, 11, 12}, {6, 10, 13}, {7, 11, 12, 13}, {8, 12, 13, 14}, {9, 11, 13, 14},
    {10, 11, 12, 14}, {11, 12, 13, 14}]

private theorem removal_spec (i : Fin 41) :
    (rudinTetrahedra i).card = 4 ∧ rudinRemovalFaces i ⊆ rudinTetrahedra i ∧
      (rudinRemovalFaces i).Nonempty ∧ (∀ j, rudinRemovalFaces i ⊆ rudinTetrahedra j → j = i) ∧
      (∀ x ∈ rudinRemovalFaces i, ∃ j ≠ i, (rudinTetrahedra i).erase x ⊆ rudinTetrahedra j) ∧
      (rudinTetrahedra i \ rudinRemovalFaces i).card < 3 ∧
      (rudinTetrahedra i \ rudinRemovalFaces i = ∅ ∨ ∃ j, ∃ y ∈ rudinTetrahedra j,
        rudinTetrahedra i \ rudinRemovalFaces i ⊆ (rudinTetrahedra j).erase y ∧
          ∀ k, (rudinTetrahedra j).erase y ⊆ rudinTetrahedra k → k = j) := by
  revert i
  decide +kernel

/-- The complex of the tetrahedra of Rudin's ball except the one with the index `i`. -/
def rudinBallRemoval (i : Fin 41) : PreAbstractSimplicialComplex (Fin 15) :=
  ofFacets fun j : Fin 40 => rudinTetrahedra (i.succAbove j)

/-- The faces of the other tetrahedra are the faces that do not contain the vertices opposite to
common sides. -/
theorem rudinBallRemoval_eq_deletion (i : Fin 41) :
    rudinBallRemoval i = deletion rudinBall (rudinRemovalFaces i) := by
  obtain ⟨-, -, -, h1, h2, -⟩ := removal_spec i
  refine SetLike.ext fun σ => ?_
  rw [rudinBallRemoval, mem_ofFacets_iff, mem_deletion, mem_rudinBall]
  constructor
  · rintro ⟨hne, j, hσ⟩
    exact ⟨⟨hne, _, hσ⟩, fun hsub => Fin.succAbove_ne i j (h1 _ (hsub.trans hσ))⟩
  · rintro ⟨⟨hne, j, hσ⟩, hsub⟩
    refine ⟨hne, ?_⟩
    by_cases hj : j = i
    · subst hj
      obtain ⟨x, hx, hxσ⟩ := Finset.not_subset.1 hsub
      obtain ⟨k, hk, hk'⟩ := h2 x hx
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hk
      exact ⟨k, (subset_erase.2 ⟨hσ, hxσ⟩).trans hk'⟩
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
      exact ⟨j, hσ⟩

/-- **No tetrahedron can be removed from Rudin's ball**: the complex of any 40 of the 41 tetrahedra
is not a combinatorial ball. -/
theorem not_isCombinatorialBall_rudinBallRemoval (i : Fin 41) :
    ¬ IsCombinatorialBall (rudinBallRemoval i) 3 := by
  obtain ⟨hc, hsub, hne, h1, -, hlt, hT⟩ := removal_spec i
  have hmem : ∀ j, rudinTetrahedra j ∈ rudinBall := fun j =>
    mem_rudinBall.2 ⟨card_pos.1 (by rw [(removal_spec j).1]; omega), j, Subset.rfl⟩
  rw [rudinBallRemoval_eq_deletion]
  refine not_isCombinatorialBall_deletion isCombinatorialBall_rudinBall (hmem i) hc hsub hne
    (fun ρ hρ hsub' => ?_) ?_
  · obtain ⟨-, j, hj⟩ := mem_rudinBall.1 hρ
    exact h1 j (hsub'.trans hj) ▸ hj
  · by_cases he : rudinTetrahedra i \ rudinRemovalFaces i = ∅
    · exact .inl he
    obtain ⟨j, y, hy, hsub', hfree⟩ := hT.resolve_left he
    refine .inr ⟨?_, hlt⟩
    have hcard := card_erase_of_mem hy
    rw [(removal_spec j).1] at hcard
    refine mem_pseudomanifoldBoundary_iff.2 ⟨nonempty_iff_ne_empty.2 he, _,
      isBoundaryRidge_iff.2 ⟨isRidge_iff.2 ⟨(rudinBall.isRelLowerSet_faces (hmem j)).2
        (erase_subset _ _) (card_pos.1 (by omega)), hcard⟩,
        Set.encard_eq_one.2 ⟨rudinTetrahedra j, ?_⟩⟩, hsub'⟩
    ext t
    rw [mem_incidentFacets_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ht, hyt, htc⟩
      obtain ⟨-, k, hk⟩ := mem_rudinBall.1 ht
      obtain rfl := hfree k (hyt.trans hk)
      exact eq_of_subset_of_card_le hk (by rw [(removal_spec k).1, htc])
    · rintro rfl
      exact ⟨hmem j, erase_subset _ _, (removal_spec j).1⟩

end TopComb.StrictImplications
