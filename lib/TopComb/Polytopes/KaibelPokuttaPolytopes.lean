module

public import TopComb.Polytopes.KaibelPokuttaCounterexample

/-!
# Five simplicial 0/1-polytopes of dimension seven with 14 vertices

V. Kaibel and S. Pokutta list five simplicial 0/1-polytopes of dimension 7 with 14 vertices that are
not centrally symmetric. They are pairwise inequivalent under the symmetries of the cube.

* `TopComb.Polytopes.KaibelPokutta.tablePolytope k`, `k : Fin 5`: the five polytopes.
* `TopComb.Polytopes.KaibelPokutta.tablePolytope_spec`: **each of them is a simplicial 0/1-polytope
  of dimension 7 with 14 vertices that is not a crosspolytope**.
* `TopComb.Polytopes.KaibelPokutta.zeroOneEquivalent_tablePolytope_iff`: **they are pairwise
  inequivalent under the symmetries of the cube**.
* `TopComb.Polytopes.KaibelPokutta.zeroOneEquivalent_counterexample`: the polytope `counterexample`
  is equivalent to the fourth of them.

## References

* V. Kaibel, S. Pokutta, *A Counterexample to Ziegler's Cross-Polytope Conjecture for Simplicial
  0/1-Polytopes*, arXiv:2606.31640, Section 4 and Appendix A.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes.KaibelPokutta

/-- **The five polytopes** in Table 3 of arXiv:2606.31640: `tablePolytope k` is the convex hull of
the points in the column `V_{k + 1}`. -/
def tablePolytope (k : Fin 5) : Set (Fin 7 → ℝ) :=
  convexHull ℝ (range (integralPoint (tableVertices k)))

theorem tableVertices_zeroOne (k : Fin 5) :
    ∀ i j, tableVertices k i j = 0 ∨ tableVertices k i j = 1 := by
  revert k
  decide +kernel

theorem tableVertices_injective (k : Fin 5) : Function.Injective (tableVertices k) := by
  revert k
  decide +kernel

/-- The lists `tableFacetList k` pass the test. -/
theorem checkFacetList_tableVertices :
    ∀ k, checkFacetList (tableVertices k) (tableFacetList k) = true
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | 3 => by decide +kernel
  | 4 => by decide +kernel

/-- **The facets of the five polytopes** are given by the lists `tableFacetList k`. -/
theorem isSimplicialFacetSystem_tableVertices (k : Fin 5) :
    IsSimplicialFacetSystem (integralPoint (tableVertices k)) (maskFamily 14 (tableFacetList k)) :=
  isSimplicialFacetSystem_of_check (checkFacetList_tableVertices k)

private theorem finrank_pos : 1 ≤ Module.finrank ℝ (Fin 7 → ℝ) := by
  rw [Module.finrank_fin_fun]
  norm_num

theorem isZeroOnePolytope_tablePolytope (k : Fin 5) : IsZeroOnePolytope (tablePolytope k) :=
  isZeroOnePolytope_integral (tableVertices_zeroOne k)

theorem isSimplicial_tablePolytope (k : Fin 5) : IsSimplicial (tablePolytope k) :=
  (isSimplicialFacetSystem_tableVertices k).isSimplicial finrank_pos

theorem affineDim_tablePolytope (k : Fin 5) : affineDim (tablePolytope k) = 7 :=
  ((isSimplicialFacetSystem_tableVertices k).affineDim_eq finrank_pos).trans
    (Module.finrank_fin_fun ℝ)

/-- The vertices are the 14 points. -/
theorem extremePoints_tablePolytope (k : Fin 5) :
    (tablePolytope k).extremePoints ℝ = range (integralPoint (tableVertices k)) :=
  extremePoints_integral (tableVertices_zeroOne k)

theorem ncard_extremePoints_tablePolytope (k : Fin 5) :
    ((tablePolytope k).extremePoints ℝ).ncard = 14 :=
  ncard_extremePoints_integral (tableVertices_zeroOne k) (tableVertices_injective k)

/-- **The numbers of facets**: 144 for the first polytope and 136 for the others. Table 2 of
arXiv:2606.31640. -/
theorem ncard_facets_tablePolytope (k : Fin 5) :
    {F | IsFacet (tablePolytope k) F}.ncard = if k = 0 then 144 else 136 := by
  have h1 : ∀ k, ((tableFacetList k).map Prod.fst).Pairwise (· < ·) := by decide +kernel
  have h2 : ∀ k, ∀ r ∈ tableFacetList k, r.1 < 2 ^ 14 := by decide +kernel
  rw [tablePolytope, (isSimplicialFacetSystem_tableVertices k).ncard_facets finrank_pos,
    card_maskFamily (h1 k) (h2 k)]
  revert k
  decide +kernel

/-- The polytopes are not combinatorially equivalent to the crosspolytope. -/
theorem isEmpty_orderIso_crosspolytope_tablePolytope (k : Fin 5) :
    IsEmpty (FaceLattice (crosspolytope 7) ≃o FaceLattice (tablePolytope k)) := by
  refine ⟨fun e => ?_⟩
  have h := faceCount_eq_of_orderIso (isPolytope_crosspolytope 7)
    (isZeroOnePolytope_tablePolytope k).isPolytope e 6
  rw [faceCount_eq_ncard_isFacet (affineDim_crosspolytope 7),
    faceCount_eq_ncard_isFacet (affineDim_tablePolytope k), ncard_facets_tablePolytope,
    ncard_facets_crosspolytope (by norm_num)] at h
  split_ifs at h <;> norm_num at h

/-- **The five polytopes**: each of them is a simplicial 0/1-polytope of dimension 7 with
`14 = 2 * 7` vertices, and it is neither centrally symmetric nor affinely isomorphic to the
crosspolytope. Theorem 4.3 and Table 3 of arXiv:2606.31640. -/
theorem tablePolytope_spec (k : Fin 5) :
    IsZeroOnePolytope (tablePolytope k) ∧ IsSimplicial (tablePolytope k) ∧
      affineDim (tablePolytope k) = 7 ∧ ((tablePolytope k).extremePoints ℝ).ncard = 2 * 7 ∧
      ¬IsCentrallySymmetric (tablePolytope k) ∧
      ¬AffinelyIsomorphic (crosspolytope 7) (tablePolytope k) := by
  have h1 : ¬AffinelyIsomorphic (crosspolytope 7) (tablePolytope k) := fun h =>
    (h.nonempty_orderIso (convex_crosspolytope 7)).elim
      (isEmpty_orderIso_crosspolytope_tablePolytope k).false
  have hP := isZeroOnePolytope_tablePolytope k
  have hd := affineDim_tablePolytope k
  have hn := ncard_extremePoints_tablePolytope k
  refine ⟨hP, isSimplicial_tablePolytope k, hd, hn, fun h => h1 ?_, h1⟩
  rwa [hP.affinelyIsomorphic_crosspolytope_iff_antipode (isSimplicial_tablePolytope k) hd
    (by norm_num) hn, ← hP.isCentrallySymmetric_iff_antipode (isSimplicial_tablePolytope k) hd hn]

/-- **Exactly ten vertices of each polytope have an opposite vertex**: they form five pairs, and
four vertices are unmatched. Section 4 of arXiv:2606.31640. -/
theorem ncard_antipode_tablePolytope (k : Fin 5) :
    {i | 1 - integralPoint (tableVertices k) i ∈ (tablePolytope k).extremePoints ℝ}.ncard = 10 := by
  have h : {i | 1 - integralPoint (tableVertices k) i ∈ (tablePolytope k).extremePoints ℝ} =
      ((Finset.univ.filter fun i => ∃ j, ∀ l, tableVertices k j l = 1 - tableVertices k i l :
        Finset (Fin 14)) : Set (Fin 14)) := by
    ext i
    rw [mem_ofPred_eq, extremePoints_tablePolytope, antipode_mem_range_iff]
    simp
  rw [h, ncard_coe_finset]
  clear h
  revert k
  decide +kernel

/-! ### Inequivalence under the symmetries of the cube -/

/-- The numbers of ordered pairs of vertices with Hamming distance four. -/
theorem hammingPairs_tablePolytope (k : Fin 5) :
    hammingPairs (tablePolytope k) 4 = ![64, 56, 60, 70, 68] k := by
  rw [tablePolytope, hammingPairs_integral (tableVertices_zeroOne k) (tableVertices_injective k)]
  revert k
  decide +kernel

/-- **The five polytopes are pairwise inequivalent under the symmetries of the cube.** So there are
at least five classes of simplicial 0/1-polytopes of dimension 7 with 14 vertices that are not
centrally symmetric. Theorem 4.3 of arXiv:2606.31640. -/
theorem zeroOneEquivalent_tablePolytope_iff (k l : Fin 5) :
    ZeroOneEquivalent (tablePolytope k) (tablePolytope l) ↔ k = l := by
  constructor
  · intro h
    have h1 := h.hammingPairs_eq (isZeroOnePolytope_tablePolytope k).isPolytope 4
    rw [hammingPairs_tablePolytope, hammingPairs_tablePolytope] at h1
    clear h
    revert k l
    decide
  · rintro rfl
    exact ZeroOneEquivalent.refl _

/-- **The polytope `counterexample` is equivalent to the fourth polytope of the table.** Table 3 of
arXiv:2606.31640. -/
theorem zeroOneEquivalent_counterexample :
    ZeroOneEquivalent counterexample (tablePolytope 3) := by
  let σ : Equiv.Perm (Fin 7) :=
    ⟨![6, 1, 4, 5, 2, 3, 0], ![6, 1, 4, 5, 2, 3, 0], by decide, by decide⟩
  let ε : Fin 7 → Bool := ![true, false, true, true, false, true, true]
  let τ : Fin 14 → Fin 14 := ![11, 3, 4, 2, 9, 5, 13, 7, 10, 0, 1, 12, 6, 8]
  have hτ : Function.Surjective τ := by decide
  refine ⟨σ, ε, ?_⟩
  have key : ∀ i j, tableVertices 3 (τ i) j =
      if ε j then 1 - vertices i (σ j) else vertices i (σ j) := by decide +kernel
  rw [counterexample, tablePolytope, AffineMap.image_convexHull, ← range_comp,
    ← hτ.range_comp (integralPoint (tableVertices 3))]
  congr 2
  ext i j
  rw [Function.comp_apply, Function.comp_apply, coordinateSymmetry_apply]
  simp only [integralPoint, key]
  split_ifs <;> simp

end TopComb.Polytopes.KaibelPokutta
