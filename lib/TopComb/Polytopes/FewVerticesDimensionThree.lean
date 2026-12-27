module

public import TopComb.Polytopes.FewVertices
public import TopComb.Polytopes.SquarePyramidPrism
public import TopComb.Polytopes.Bipyramids
public import TopComb.Polytopes.PascalPolar
public import TopComb.Polytopes.PolygonDiameters
public import TopComb.Polytopes.GraphDiameter

/-!
# Polytopes of dimension three with five vertices

* `TopComb.Polytopes.nonempty_orderIso_iff_isSimplicial_iff`: two polytopes of dimension three with
  five vertices are combinatorially equivalent if and only if both or neither are simplicial.
* `TopComb.Polytopes.IsBipyramidPair.five_vertices`: a bipyramid over a triangle has dimension
  three, five vertices and six facets, and is simplicial; `triangularBipyramid` is an example.
* `TopComb.Polytopes.squarePyramid`: the square pyramid has five vertices and five facets and is not
  simplicial (`not_isSimplicial_squarePyramid`).
* `TopComb.Polytopes.orderIso_triangularBipyramid_or_squarePyramid`: **a polytope of dimension three
  with five vertices is combinatorially equivalent to exactly one of these two polytopes.**
* `TopComb.Polytopes.isCombinatoriallyPolar_squarePyramid`: **the square pyramid is
  combinatorially polar to itself**, so the bipyramids over a square pyramid are combinatorially
  polar to the prism over it (`IsBipyramidPair.isCombinatoriallyPolar_squarePyramidPrism`).

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 6.5.
-/

@[expose] public section

open Set Convex TopComb.Polytope Module

namespace TopComb.Polytopes

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Set E} {Q : Set F}

/-! ### The two types -/

/-- A polytope of dimension three with five vertices has a one-dimensional Gale diagram with two
positive and two or three negative numbers, up to a change of all signs; it is simplicial if and
only if there is no zero. -/
private theorem exists_five (hP : IsPolytope P) (hd : affineDim P = 3)
    (hn : (P.extremePoints ℝ).ncard = 5) :
    ∃ (x : Fin 5 → E) (g : Fin 5 → ℝ), ConvexIndependent ℝ x ∧ convexHull ℝ (range x) = P ∧
      IsGaleDiagram x g ∧ 2 ≤ {i | 0 < g i}.ncard ∧ 2 ≤ {i | g i < 0}.ncard ∧
        {i | 0 < g i}.ncard + {i | g i < 0}.ncard ≤ 5 ∧
          (IsSimplicial P ↔ {i | 0 < g i}.ncard + {i | g i < 0}.ncard = 5) := by
  have h := exists_real_isGaleDiagram hP (by rw [hn, hd])
  rw [hd] at h
  obtain ⟨x, g, hx, hP, hg, hp, hm⟩ := h
  change Fin 5 → E at x
  change Fin 5 → ℝ at g
  have hp' : 2 ≤ {i : Fin 5 | 0 < g i}.ncard := hp
  have hm' : 2 ≤ {i : Fin 5 | g i < 0}.ncard := hm
  have h1 : Disjoint {i : Fin 5 | 0 < g i} {i | g i < 0} := disjoint_left.2 fun i hi hi' => by
    rw [mem_ofPred_eq] at hi hi'
    exact lt_asymm hi hi'
  have h2 := ncard_union_eq h1
  have h3 := ncard_add_ncard_compl ({i : Fin 5 | 0 < g i} ∪ {i | g i < 0})
  rw [Nat.card_fin] at h3
  have h0 : ∃ i, g i ≠ 0 := by
    obtain ⟨i, hi⟩ := nonempty_of_ncard_ne_zero (s := {i : Fin 5 | 0 < g i}) (by omega)
    rw [mem_ofPred_eq] at hi
    exact ⟨i, hi.ne'⟩
  refine ⟨x, g, hx, hP, hg, hp', hm', by omega, ?_⟩
  rw [← hP, hg.isSimplicial_iff_real hx h0, ← h2]
  constructor
  · intro h
    rw [show {i : Fin 5 | 0 < g i} ∪ {i | g i < 0} = univ from
      eq_univ_of_forall fun i => (h i).lt_or_gt.symm, ncard_univ, Nat.card_fin]
  · intro h i hi
    have h4 : ({i : Fin 5 | 0 < g i} ∪ {i | g i < 0})ᶜ = ∅ := (ncard_eq_zero).1 (by omega)
    have h5 : i ∈ ({i : Fin 5 | 0 < g i} ∪ {i | g i < 0})ᶜ := by simp [hi]
    rwa [h4] at h5

/-- **Polytopes of dimension three with five vertices** are combinatorially equivalent if and only
if both or neither are simplicial. -/
theorem nonempty_orderIso_iff_isSimplicial_iff (hP : IsPolytope P) (hPd : affineDim P = 3)
    (hPn : (P.extremePoints ℝ).ncard = 5) (hQ : IsPolytope Q) (hQd : affineDim Q = 3)
    (hQn : (Q.extremePoints ℝ).ncard = 5) :
    Nonempty (FaceLattice P ≃o FaceLattice Q) ↔ (IsSimplicial P ↔ IsSimplicial Q) := by
  refine ⟨fun ⟨e⟩ => isSimplicial_iff_of_orderIso hP hQ e, fun h => ?_⟩
  obtain ⟨x, g, hx, rfl, hg, h1, h2, h3, h4⟩ := exists_five hP hPd hPn
  obtain ⟨y, k, hy, rfl, hk, h1', h2', h3', h4'⟩ := exists_five hQ hQd hQn
  rw [h4, h4'] at h
  refine (nonempty_orderIso_iff_ncard_real hg hk hx hy rfl).2 ?_
  by_cases h5 : {i | 0 < g i}.ncard + {i | g i < 0}.ncard = 5
  · have := h.1 h5
    omega
  · have := mt h.2 h5
    omega

/-! ### The bipyramid over a triangle -/

/-- **A bipyramid over a triangle** has dimension three, five vertices and six facets, and it is
simplicial. -/
theorem IsBipyramidPair.five_vertices {x y : E} (h : IsBipyramidPair P x y) (hP : IsPolytope P)
    (hd : affineDim P = 2) (hn : (P.extremePoints ℝ).ncard = 3) :
    affineDim (bipyramid P x y) = 3 ∧ ((bipyramid P x y).extremePoints ℝ).ncard = 5 ∧
      {H | IsFacet (bipyramid P x y) H}.ncard = 6 ∧ IsSimplicial (bipyramid P x y) :=
  ⟨by rw [h.affineDim_bipyramid, hd],
    by rw [h.ncard_extremePoints_bipyramid hP (by omega), hn],
    by rw [h.ncard_facets_bipyramid hP (by omega), ncard_facets_eq_ncard_extremePoints hP hd, hn],
    (h.isSimplicial_iff hP).2 (isSimplicial_of_affineDim_le_two hP hd.le)⟩

/-- The vertices of a triangle and two points on both sides of its center. -/
def triangularBipyramidCoords : Fin 5 → ℤ × ℤ × ℤ :=
  ![(1, 0, 0), (0, 1, 0), (-1, -1, 0), (0, 0, 1), (0, 0, -1)]

/-- The triangle in the middle of the triangular bipyramid. -/
noncomputable def bipyramidTriangle : Set (EuclideanSpace ℝ (Fin 3)) :=
  latticeHull triangularBipyramidCoords {0, 1, 2}

/-- The bipyramid over a triangle. -/
noncomputable def triangularBipyramid : Set (EuclideanSpace ℝ (Fin 3)) :=
  bipyramid bipyramidTriangle (latticePoint triangularBipyramidCoords 3)
    (latticePoint triangularBipyramidCoords 4)

theorem isPolytope_bipyramidTriangle : IsPolytope bipyramidTriangle := isPolytope_latticeHull _

theorem affineDim_bipyramidTriangle : affineDim bipyramidTriangle = 2 :=
  (IsFacetTriple.isFacet_of_eq (V := {0, 1, 2, 3}) (W := {0, 1, 2}) (i := 0) (j := 1) (k := 2)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel)).2

theorem ncard_extremePoints_bipyramidTriangle : (bipyramidTriangle.extremePoints ℝ).ncard = 3 :=
  ncard_extremePoints_latticeHull (by decide +kernel)
    ![(-1, 0, 0, 1), (0, -1, 0, 1), (1, 1, 0, 2), (0, 0, 0, 0), (0, 0, 0, 0)]
      (by decide +kernel) (by decide +kernel)

private theorem apply_two_of_mem {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ affineSpan ℝ bipyramidTriangle) : p 2 = 0 := by
  let f := spaceAffineMap 0 0 1 0
  have h1 : bipyramidTriangle ⊆ {x | f x = 0} := by
    refine latticeHull_subset ((convex_singleton (0 : ℝ)).affine_preimage f) fun i hi => ?_
    fin_cases hi <;> simp [f, triangularBipyramidCoords]
  have h2 : affineSpan ℝ bipyramidTriangle ≤
      (AffineSubspace.mk' (0 : ℝ) ⊥).comap f := affineSpan_le.2 fun x hx => by
    have : f x = 0 := h1 hx
    simp [this]
  simpa [f] using h2 hp

theorem isBipyramidPair_triangle : IsBipyramidPair bipyramidTriangle
    (latticePoint triangularBipyramidCoords 3) (latticePoint triangularBipyramidCoords 4) where
  left_notMem h := by simpa [triangularBipyramidCoords] using apply_two_of_mem h
  right_notMem h := by simpa [triangularBipyramidCoords] using apply_two_of_mem h
  exists_mem := by
    refine ⟨0, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩, ?_⟩
    · ext i
      fin_cases i <;> simp [triangularBipyramidCoords]
    · let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i =>
        latticePoint triangularBipyramidCoords (i.castLE (by norm_num))
      have hr : bipyramidTriangle = convexHull ℝ (range v) := by
        rw [bipyramidTriangle, latticeHull]
        congr 1
        ext p
        simp [v, Fin.exists_fin_succ, eq_comm]
      have h := sum_smul_mem_intrinsicInterior isPolytope_bipyramidTriangle (x := v)
        (w := fun _ => 1 / 3) (fun i => hr ▸ subset_convexHull ℝ _ ⟨i, rfl⟩)
        (by rw [hr, affineSpan_convexHull]) (fun _ => by norm_num) (by simp)
      convert h
      ext i
      fin_cases i <;> simp [v, Fin.sum_univ_three, triangularBipyramidCoords]

theorem isPolytope_triangularBipyramid : IsPolytope triangularBipyramid :=
  isPolytope_bipyramid isPolytope_bipyramidTriangle _ _

/-- The triangular bipyramid has dimension three, five vertices and six facets, and it is
simplicial. -/
theorem triangularBipyramid_numbers : affineDim triangularBipyramid = 3 ∧
    (triangularBipyramid.extremePoints ℝ).ncard = 5 ∧
      {H | IsFacet triangularBipyramid H}.ncard = 6 ∧ IsSimplicial triangularBipyramid :=
  isBipyramidPair_triangle.five_vertices isPolytope_bipyramidTriangle affineDim_bipyramidTriangle
    ncard_extremePoints_bipyramidTriangle

/-! ### The square pyramid -/

/-- The square pyramid has five vertices. -/
theorem ncard_extremePoints_squarePyramid : (squarePyramid.extremePoints ℝ).ncard = 5 :=
  ncard_extremePoints_latticeHull (by decide +kernel) pyramidVertexSupport (by decide +kernel)
    (by decide +kernel)

/-- The square pyramid has five facets. -/
theorem ncard_facets_squarePyramid : {F | IsFacet squarePyramid F}.ncard = 5 := by
  have hinj : Function.Injective fun W : squarePyramidFacets =>
      latticeHull squarePyramidCoords W.1 := by
    intro W W' h
    refine Subtype.ext (Finset.ext fun i => ?_)
    rw [← isFacetList_squarePyramid.mem_iff W.2 (Finset.mem_univ i),
      ← isFacetList_squarePyramid.mem_iff W'.2 (Finset.mem_univ i)]
    exact iff_of_eq (congrArg (latticePoint squarePyramidCoords i ∈ ·) h)
  have h1 : {F | IsFacet squarePyramid F} =
      range fun W : squarePyramidFacets => latticeHull squarePyramidCoords W.1 := by
    ext F
    rw [mem_ofPred_eq, squarePyramid, isFacetList_squarePyramid.isFacet_iff]
    simp [eq_comm]
  rw [h1, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_coe]
  decide +kernel

/-- **A simplicial polytope of dimension three with five vertices has six facets.** -/
theorem ncard_facets_eq_six (hP : IsPolytope P) (hd : affineDim P = 3)
    (hn : (P.extremePoints ℝ).ncard = 5) (hs : IsSimplicial P) :
    {F | IsFacet P F}.ncard = 6 := by
  obtain ⟨h1, h2, h3, h4⟩ := triangularBipyramid_numbers
  obtain ⟨e⟩ := (nonempty_orderIso_iff_isSimplicial_iff hP hd hn isPolytope_triangularBipyramid h1
    h2).2 (iff_of_true hs h4)
  rw [ncard_facets_eq_of_orderIso hP isPolytope_triangularBipyramid e, h3]

/-- The square pyramid is not simplicial. -/
theorem not_isSimplicial_squarePyramid : ¬ IsSimplicial squarePyramid := fun h => by
  have h1 := ncard_facets_eq_six isPolytope_squarePyramid affineDim_squarePyramid
    ncard_extremePoints_squarePyramid h
  rw [ncard_facets_squarePyramid] at h1
  norm_num at h1

/-- **The enumeration in dimension three** (G. M. Ziegler, *Lectures on Polytopes*, Section 6.5): a
polytope of dimension three with five vertices is simplicial and combinatorially equivalent to the
bipyramid over a triangle, or it is not simplicial and combinatorially equivalent to the square
pyramid. -/
theorem orderIso_triangularBipyramid_or_squarePyramid (hP : IsPolytope P) (hd : affineDim P = 3)
    (hn : (P.extremePoints ℝ).ncard = 5) :
    (IsSimplicial P ∧ Nonempty (FaceLattice P ≃o FaceLattice triangularBipyramid)) ∨
      (¬ IsSimplicial P ∧ Nonempty (FaceLattice P ≃o FaceLattice squarePyramid)) := by
  obtain ⟨h1, h2, -, h4⟩ := triangularBipyramid_numbers
  by_cases hs : IsSimplicial P
  · exact .inl ⟨hs, (nonempty_orderIso_iff_isSimplicial_iff hP hd hn isPolytope_triangularBipyramid
      h1 h2).2 (iff_of_true hs h4)⟩
  · exact .inr ⟨hs, (nonempty_orderIso_iff_isSimplicial_iff hP hd hn isPolytope_squarePyramid
      affineDim_squarePyramid ncard_extremePoints_squarePyramid).2
        (iff_of_false hs not_isSimplicial_squarePyramid)⟩

/-- The two polytopes are not combinatorially equivalent. -/
theorem isEmpty_orderIso_triangularBipyramid_squarePyramid :
    IsEmpty (FaceLattice triangularBipyramid ≃o FaceLattice squarePyramid) :=
  ⟨fun e => not_isSimplicial_squarePyramid ((isSimplicial_iff_of_orderIso
    isPolytope_triangularBipyramid isPolytope_squarePyramid e).1 triangularBipyramid_numbers.2.2.2)⟩

/-! ### Polarity -/

/-- **The square pyramid is combinatorially polar to itself** (G. M. Ziegler, *Lectures on
Polytopes*, Section 6.5). -/
theorem isCombinatoriallyPolar_squarePyramid :
    IsCombinatoriallyPolar squarePyramid squarePyramid := by
  obtain ⟨Q, hQ, -, hd, h⟩ := exists_isCombinatoriallyPolar isPolytope_squarePyramid
    squarePyramid_nonempty
  have hd3 : affineDim Q = 3 := hd.trans affineDim_squarePyramid
  have h1 := h.ncard_facets isPolytope_squarePyramid hQ (by omega)
  have h2 := h.symm.ncard_facets hQ isPolytope_squarePyramid
    (by rw [affineDim_squarePyramid]; omega)
  rw [ncard_extremePoints_squarePyramid] at h1
  rw [ncard_facets_squarePyramid] at h2
  rcases orderIso_triangularBipyramid_or_squarePyramid hQ hd3 h2.symm with ⟨hs, -⟩ | ⟨-, ⟨e⟩⟩
  · rw [ncard_facets_eq_six hQ hd3 h2.symm hs] at h1
    norm_num at h1
  · exact h.congr_right e

/-- **The numbers of the prism over a square pyramid**: dimension four, seven facets and ten
vertices. -/
theorem squarePyramidPrism_numbers : affineDim squarePyramidPrism = 4 ∧
    {F | IsFacet squarePyramidPrism F}.ncard = 7 ∧
      (squarePyramidPrism.extremePoints ℝ).ncard = 10 := by
  have h : Icc (-1 : ℝ) 1 = segment ℝ (-1) 1 := (segment_eq_Icc (by norm_num)).symm
  refine ⟨affineDim_squarePyramidPrism, ?_, ?_⟩
  · rw [squarePyramidPrism, ncard_facets_prod isPolytope_interval isPolytope_squarePyramid
      interval_nonempty squarePyramid_nonempty, ncard_facets_squarePyramid, h,
      ncard_facets_segment (by norm_num)]
  · rw [squarePyramidPrism, ncard_extremePoints_prod, ncard_extremePoints_squarePyramid, h,
      extremePoints_segment_eq, ncard_pair (by norm_num)]

/-- **A bipyramid over a square pyramid** has dimension four and seven vertices, and it is
combinatorially polar to the prism over the square pyramid. -/
theorem IsBipyramidPair.isCombinatoriallyPolar_squarePyramidPrism {x y : E}
    (h : IsBipyramidPair P x y) (hP : IsPolytope P)
    (e : FaceLattice P ≃o FaceLattice squarePyramid) :
    affineDim (bipyramid P x y) = 4 ∧ ((bipyramid P x y).extremePoints ℝ).ncard = 7 ∧
      IsCombinatoriallyPolar (bipyramid P x y) squarePyramidPrism := by
  have hd : affineDim P = 3 :=
    (affineDim_eq_of_orderIso hP isPolytope_squarePyramid e).trans affineDim_squarePyramid
  have h1 : IsCombinatoriallyPolar P squarePyramid :=
    ((isCombinatoriallyPolar_squarePyramid.congr_right e.symm).symm)
  have h2 := h.isCombinatoriallyPolar hP h1 (a := (-1 : ℝ)) (b := 1) (by norm_num)
  have h3 : ((bipyramid P x y).extremePoints ℝ).ncard = 7 := by
    have h4 := (h1.symm.ncard_facets isPolytope_squarePyramid hP (by omega)).trans
      ncard_extremePoints_squarePyramid
    have h5 := h1.ncard_facets hP isPolytope_squarePyramid (by rw [affineDim_squarePyramid]; omega)
    rw [ncard_facets_squarePyramid] at h5
    rw [h.ncard_extremePoints_bipyramid hP (by omega), ← h5]
  refine ⟨by rw [h.affineDim_bipyramid, hd], h3, ?_⟩
  rw [segment_eq_Icc (by norm_num)] at h2
  let L := LinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
  have h4 : L.toLinearMap.toAffineMap '' (squarePyramid ×ˢ Icc (-1 : ℝ) 1) = squarePyramidPrism :=
    image_swap_prod _ _
  exact h2.congr_right ((imageFaceOrderIso L.injective.injOn).trans (FaceLattice.congr h4))

end TopComb.Polytopes
