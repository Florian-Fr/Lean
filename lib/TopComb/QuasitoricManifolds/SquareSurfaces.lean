module

public import TopComb.QuasitoricManifolds.BettiNumbers
public import TopComb.QuasitoricManifolds.Charts
public import TopComb.QuasitoricManifolds.SquareRing
public import TopComb.TriangulatedSurfaces.Models
public import TopComb.Volovikov.FieldAcyclic
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Cohomology
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Combinatorial
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Circle

/-!
# The small covers of the square are the torus and the Klein bottle

* `TopComb.QuasitoricManifolds.nonempty_smallCover_square_zero_homeomorph`: the small cover of the
  square for `squareCharacteristic 0` is homeomorphic to the torus `S¹ × S¹`, as a product of two
  copies of the real projective line.
* `TopComb.QuasitoricManifolds.nonempty_smallCover_square_one_homeomorph`: the small cover of the
  square for `squareCharacteristic 1` is homeomorphic to **the Klein bottle**, the polygon with the
  word `a a b b`.
* `TopComb.QuasitoricManifolds.exists_surfaceType_of_finrank`: a closed surface with the mod 2 Betti
  numbers `1, b, 1` is homeomorphic to a normal form of the classification with Euler characteristic
  `2 - b`.

The small cover for `squareCharacteristic 1` is a closed surface with the mod 2 Betti numbers
`1, 2, 1`. So it is the torus or the Klein bottle by the classification of surfaces, and it is not
the torus by its mod 2 cohomology ring.

## References

* M. W. Davis, T. Januszkiewicz, *Convex polytopes, Coxeter orbifolds and torus actions*, Duke
  Math. J. 62 (1991), 417–451.
-/

@[expose] public section

open Module TauCeti TopComb.PolyhedralProducts TopComb.TriangulatedSurfaces
  PreAbstractSimplicialComplex

namespace TopComb.QuasitoricManifolds

/-- **Closed surfaces with the mod 2 Betti numbers `1, b, 1`** are homeomorphic to a normal form of
the classification of surfaces with Euler characteristic `2 - b`. -/
theorem exists_surfaceType_of_finrank {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {b : ℕ}
    (h : ∀ i, finrank (ZMod 2) (CohomologyGroup (ZMod 2) (TopCat.of M) i) =
      if i = 1 then b else if i ≤ 2 then 1 else 0) :
    ∃ t : SurfaceType, t.eulerChar = 2 - b ∧ Nonempty (M ≃ₜ WordSpace t.word) := by
  have : PathConnectedSpace M :=
    (Volovikov.pathConnectedSpace_iff_finrank_singularCohomology_zero_eq_one (ZMod 2)
      (TopCat.of M)).mpr (h 0)
  have hM := Surface.isManifoldWithBoundaryOfDim_of_planeCharts
    (exists_isOpenEmbedding_complex (X := M))
  obtain ⟨t, ⟨e⟩, -⟩ := existsUnique_surfaceType hM.1 hM.2
  have := e.toHomotopyEquiv.finiteCWType
  refine ⟨t, ?_, ⟨e⟩⟩
  rw [← SurfaceType.eulerChar_word, ← e.eulerChar_eq,
    eulerChar_eq_finsum_finrank_singularCohomology M (ZMod 2),
    finsum_eq_sum_of_support_subset (s := Finset.range 3) _ fun i hi => ?_]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h 0, h 1, h 2]
    norm_num
    ring
  · rw [Finset.coe_range, Set.mem_Iio]
    by_contra hi'
    refine hi ?_
    change (-1 : ℤ) ^ i * (finrank (ZMod 2) (CohomologyGroup (ZMod 2) (TopCat.of M) i) : ℤ) = 0
    rw [h i, ite_eq_right (by omega), ite_eq_right (by omega), Nat.cast_zero, mul_zero]

/-- **The small cover of the square for `squareCharacteristic 0` is the torus.** -/
theorem nonempty_smallCover_square_zero_homeomorph :
    Nonempty (smallCover square (squareCharacteristic (0 : ZMod 2)) ≃ₜ Circle × Circle) := by
  have hΛ : squareCharacteristic (0 : ZMod 2) = sumCharacteristic (simplexCharacteristic (ZMod 2) 1)
      (simplexCharacteristic (ZMod 2) 1) := by decide
  rw [hΛ]
  obtain ⟨h⟩ := nonempty_toricSpace_join_homeomorph (G := ℤˣ) (E := ℝ)
    (simplexCharacteristic (ZMod 2) 1) (simplexCharacteristic (ZMod 2) 1)
    (PreAbstractSimplicialComplex.simplexBoundary Finset.univ)
    (PreAbstractSimplicialComplex.simplexBoundary Finset.univ)
  obtain ⟨e⟩ := nonempty_smallCover_homeomorph_projective 1
  let e' := e.trans RealProjectiveSpace.Line.homeomorphCircle
  exact ⟨h.trans (e'.prodCongr e')⟩

/-- The polyhedron of the square is a circle. -/
theorem nonempty_poly_square_homeomorph :
    Nonempty (Nerve.Poly square ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  FaceNumbers.nonempty_homeomorph_sphere_of_isCombinatorialSphere
    ((isCombinatorialSphere_simplexBoundary (n := 0) (by simp)).join
      (isCombinatorialSphere_simplexBoundary (n := 0) (by simp)))

/-- The mod 2 Betti numbers of the small covers of the square are `1, 2, 1`. -/
theorem finrank_smallCoverCohomology_square (a : ZMod 2) (i : ℕ) :
    finrank (ZMod 2) (CohomologyGroup (ZMod 2)
      (TopCat.of (smallCover square (squareCharacteristic a))) i) =
        if i = 1 then 2 else if i ≤ 2 then 1 else 0 := by
  have key : ∀ K : PreAbstractSimplicialComplex (Fin 2 ⊕ Fin 2), ofFacets squareFacets = K →
      IsCharacteristic K (squareCharacteristic a) → (finrank (ZMod 2) (CohomologyGroup (ZMod 2)
        (TopCat.of (smallCover K (squareCharacteristic a))) i) : ℤ) = K.hNumber 2 i := by
    rintro _ rfl hΛ
    exact finrank_smallCoverCohomology (by decide) isShellingOrder_squareFacets hΛ i
  have h := key square ofFacets_squareFacets (isCharacteristic_squareCharacteristic a)
  rw [hNumber_square, Nat.cast_inj] at h
  rw [h]
  match i with
  | 0 | 1 | 2 => decide
  | i + 3 =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Finset.card_eq_zero]
    refine Finset.filter_eq_empty_iff.mpr fun j _ => ?_
    fin_cases j <;> simp

/-- **The small cover of the square for `squareCharacteristic 1` is the Klein bottle**, the polygon
with the word `a a b b`. -/
theorem nonempty_smallCover_square_one_homeomorph :
    Nonempty (smallCover square (squareCharacteristic (1 : ZMod 2)) ≃ₜ
      WordSpace (SurfaceType.nonorientable 1).word) := by
  obtain ⟨e₀⟩ := nonempty_poly_square_homeomorph
  obtain ⟨_⟩ := nonempty_chartedSpace_smallCover
    (isCharacteristic_squareCharacteristic (1 : ZMod 2)) e₀
  obtain ⟨t, ht, ⟨e⟩⟩ := exists_surfaceType_of_finrank (finrank_smallCoverCohomology_square 1)
  match t with
  | .nonorientable k =>
    obtain rfl : k = 1 := by
      simp only [SurfaceType.eulerChar] at ht
      omega
    exact ⟨e⟩
  | .orientable g =>
    obtain rfl : g = 1 := by
      simp only [SurfaceType.eulerChar] at ht
      omega
    obtain ⟨f⟩ := nonempty_smallCover_square_zero_homeomorph
    obtain ⟨f'⟩ := nonempty_torus_homeomorph
    exact (isEmpty_homeomorph_smallCover_square.false (f.trans (f'.trans e.symm))).elim

end TopComb.QuasitoricManifolds
