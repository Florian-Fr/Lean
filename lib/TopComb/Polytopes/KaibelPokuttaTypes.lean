module

public import TopComb.Polytopes.KaibelPokuttaPolytopes

/-!
# The combinatorial types of the polytopes of Kaibel and Pokutta

The five simplicial 0/1-polytopes of dimension 7 with 14 vertices that V. Kaibel and S. Pokutta list
have two combinatorial types, with 144 and with 136 facets.

* `TopComb.Polytopes.KaibelPokutta.nonempty_orderIso_tablePolytope_iff`: **the two combinatorial
  types**.
* `TopComb.Polytopes.KaibelPokutta.fVector_tablePolytope`,
  `TopComb.Polytopes.KaibelPokutta.hVector_tablePolytope`: the f-vectors and the h-vectors.

## References

* V. Kaibel, S. Pokutta, *A Counterexample to Ziegler's Cross-Polytope Conjecture for Simplicial
  0/1-Polytopes*, arXiv:2606.31640, Section 4.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes.KaibelPokutta

/-- The bijections between the vertices of `counterexample` and those of the last four polytopes. -/
private def typeEquiv : Fin 4 → Equiv.Perm (Fin 14)
  | 0 => ⟨![4, 1, 5, 2, 9, 11, 6, 3, 13, 0, 7, 12, 10, 8],
      ![9, 1, 3, 7, 0, 2, 6, 10, 13, 4, 12, 5, 11, 8],
      by decide, by decide⟩
  | 1 => ⟨![4, 0, 3, 2, 11, 9, 5, 6, 13, 1, 8, 12, 7, 10],
      ![1, 9, 3, 2, 0, 6, 7, 12, 10, 5, 13, 4, 11, 8],
      by decide, by decide⟩
  | 2 => ⟨![9, 4, 1, 6, 11, 0, 2, 10, 8, 5, 12, 7, 3, 13],
      ![5, 2, 6, 12, 1, 9, 3, 11, 8, 0, 7, 4, 10, 13],
      by decide, by decide⟩
  | 3 => ⟨![3, 0, 1, 4, 11, 10, 6, 5, 13, 2, 7, 9, 8, 12],
      ![1, 2, 9, 0, 3, 7, 6, 10, 12, 11, 5, 4, 13, 8],
      by decide, by decide⟩

/-- The last four polytopes of the table are combinatorially equivalent to `counterexample`. -/
theorem nonempty_orderIso_counterexample_tablePolytope (k : Fin 5) (hk : k ≠ 0) :
    Nonempty (FaceLattice counterexample ≃o FaceLattice (tablePolytope k)) := by
  obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hk
  refine nonempty_orderIso_of_check (by norm_num) checkFacetList_vertices
    (checkFacetList_tableVertices _) (typeEquiv l) ?_
  revert l
  decide +kernel

/-- **The two combinatorial types**: the polytopes with the indices `k` and `l` have isomorphic face
lattices if and only if both or none of them are the first one. Section 4 and Table 2 of
arXiv:2606.31640. -/
theorem nonempty_orderIso_tablePolytope_iff (k l : Fin 5) :
    Nonempty (FaceLattice (tablePolytope k) ≃o FaceLattice (tablePolytope l)) ↔
      (k = 0 ↔ l = 0) := by
  constructor
  · rintro ⟨e⟩
    have h := faceCount_eq_of_orderIso (isZeroOnePolytope_tablePolytope k).isPolytope
      (isZeroOnePolytope_tablePolytope l).isPolytope e 6
    rw [faceCount_eq_ncard_isFacet (affineDim_tablePolytope k),
      faceCount_eq_ncard_isFacet (affineDim_tablePolytope l), ncard_facets_tablePolytope,
      ncard_facets_tablePolytope] at h
    by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> simp [hk, hl] at h ⊢
  · intro h
    by_cases hk : k = 0
    · rw [hk, h.1 hk]
      exact ⟨OrderIso.refl _⟩
    · obtain ⟨e⟩ := nonempty_orderIso_counterexample_tablePolytope k hk
      obtain ⟨e'⟩ := nonempty_orderIso_counterexample_tablePolytope l fun hl => hk (h.2 hl)
      exact ⟨e.symm.trans e'⟩

/-- The first polytope has 86 edges. -/
theorem augFaceCount_tablePolytope_zero :
    (boundaryComplex (tablePolytope 0)).augFaceCount 2 = 86 := by
  rw [tablePolytope, augFaceCount_eq_card (by norm_num) (checkFacetList_tableVertices 0) 1]
  decide +kernel

private theorem augFaceCount_tablePolytope (k : Fin 5) :
    (boundaryComplex (tablePolytope k)).augFaceCount 2 = 86 := by
  by_cases hk : k = 0
  · rw [hk, augFaceCount_tablePolytope_zero]
  · obtain ⟨e⟩ := nonempty_orderIso_counterexample_tablePolytope k hk
    have h1 := isZeroOnePolytope_counterexample.isPolytope
    have h2 := (isZeroOnePolytope_tablePolytope k).isPolytope
    rw [← fVector_eq_augFaceCount h2 (isSimplicial_tablePolytope k)
      (by rw [affineDim_tablePolytope]; norm_num), ← fVector_eq_of_orderIso h1 h2 e,
      fVector_eq_augFaceCount h1 isSimplicial_counterexample
      (by rw [affineDim_counterexample]; norm_num), augFaceCount_counterexample]

/-- **The f-vectors** `(f_0, …, f_6)` of the five polytopes. Table 2 of arXiv:2606.31640. -/
theorem fVector_tablePolytope (k : Fin 5) :
    (fun j : Fin 7 => fVector (tablePolytope k) (j + 1)) =
      if k = 0 then ![14, 86, 296, 610, 748, 504, 144] else ![14, 86, 292, 590, 712, 476, 136] := by
  have h := fun t => fVector_of_affineDim_eq_seven (t := t)
    (isZeroOnePolytope_tablePolytope k).isPolytope (isSimplicial_tablePolytope k)
    (affineDim_tablePolytope k) (ncard_extremePoints_tablePolytope k)
    (augFaceCount_tablePolytope k)
  by_cases hk : k = 0
  · rw [ite_eq_left hk]
    exact h 41 (by rw [ncard_facets_tablePolytope, ite_eq_left hk])
  · rw [ite_eq_right hk]
    exact h 37 (by rw [ncard_facets_tablePolytope, ite_eq_right hk])

/-- **The h-vectors** `(h_0, …, h_7)` of the five polytopes. Table 2 of arXiv:2606.31640. -/
theorem hVector_tablePolytope (k : Fin 5) :
    (fun j : Fin 8 => (boundaryComplex (tablePolytope k)).hNumber 7 j) =
      if k = 0 then ![1, 7, 23, 41, 41, 23, 7, 1] else ![1, 7, 23, 37, 37, 23, 7, 1] := by
  have h := fun t => hVector_of_affineDim_eq_seven (t := t)
    (isZeroOnePolytope_tablePolytope k).isPolytope (isSimplicial_tablePolytope k)
    (affineDim_tablePolytope k) (ncard_extremePoints_tablePolytope k)
    (augFaceCount_tablePolytope k)
  by_cases hk : k = 0
  · rw [ite_eq_left hk]
    exact h 41 (by rw [ncard_facets_tablePolytope, ite_eq_left hk])
  · rw [ite_eq_right hk]
    exact h 37 (by rw [ncard_facets_tablePolytope, ite_eq_right hk])

end TopComb.Polytopes.KaibelPokutta
