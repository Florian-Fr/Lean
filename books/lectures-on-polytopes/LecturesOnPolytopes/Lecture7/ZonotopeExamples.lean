module

public import LecturesOnPolytopes.Lecture7.Zones
public import TopComb.Polytopes.SymmetricPolygons
public import TopComb.Polytopes.SymmetricTwoFaces
public import TopComb.Polytopes.TwentyFourCell

/-!
# Lecture 7: examples of zonotopes

G. M. Ziegler, *Lectures on Polytopes*, Section 7.3: Example 7.14 on cubes and centrally symmetric
polygons (pp. 199–200), polytopes with centrally symmetric faces (p. 200), the 24-cell (p. 201), and
the octagon of Example 7.19 (p. 207). -/

@[expose] public section

open Module Set Convex TopComb TopComb.Polytopes TopComb.AffineArrangement

namespace LecturesOnPolytopes

/-! ### Example 7.14 -/

/-- **Example 7.14** (p. 199), cubes. The cube `[-1, 1]^d` is the zonotope of the unit vectors. -/
theorem example_7_14_cube (d : ℕ) :
    Icc (-1 : Fin d → ℝ) 1 = centeredZonotope (fun i => Pi.single i 1) 0 := by
  ext x
  constructor
  · exact fun hx => ⟨x, fun i => ⟨hx.1 i, hx.2 i⟩, by rw [zero_add]; exact pi_eq_sum_univ' x⟩
  · rintro ⟨c, hc, rfl⟩
    rw [zero_add, ← pi_eq_sum_univ' c]
    exact ⟨fun i => (hc i).1, fun i => (hc i).2⟩

section Polygons

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- **Example 7.14** (p. 199), polygons. Let `x 0, …, x (2 * p - 1)` be the vertices of a polygon in
cyclic order, continued periodically, with `x (i + p) = -x i`. Then the polygon is the sum of the
segments with the end points `± (x (i + 1) - x i) / 2`, `i < p`. -/
theorem example_7_14 (hP : IsPolytope P) (hd : affineDim P = 2) {p : ℕ} {x : ℕ → E}
    (hrange : range x = P.extremePoints ℝ) (hinj : ∀ i j, x i = x j ↔ i ≡ j [MOD 2 * p])
    (hedge : ∀ i, IsFace P (segment ℝ (x i) (x (i + 1)))) (hopp : ∀ i, x (i + p) = -x i) :
    P = centeredZonotope (fun i : Fin p => (2⁻¹ : ℝ) • (x (i + 1) - x i)) 0 := by
  rw [centeredZonotope_eq_zonotopeCell]
  exact symmetric_polygon_eq_zonotope ⟨hrange, hinj, hedge, fun i => by simp [hopp i]⟩ hP hd

/-- **Example 7.14** (p. 199). Every polygon with the center `0` has a numbering of the vertices as
in `example_7_14`. So its number of vertices is even, and it is a zonotope. -/
theorem example_7_14_labelling (hP : IsPolytope P) (hd : affineDim P = 2)
    (hsymm : ∀ x ∈ P, -x ∈ P) :
    ∃ (p : ℕ) (x : ℕ → E), (range x = P.extremePoints ℝ ∧ (∀ i j, x i = x j ↔ i ≡ j [MOD 2 * p]) ∧
      (∀ i, IsFace P (segment ℝ (x i) (x (i + 1)))) ∧ ∀ i, x (i + p) = -x i) ∧
      P = centeredZonotope (fun i : Fin p => (2⁻¹ : ℝ) • (x (i + 1) - x i)) 0 := by
  obtain ⟨p, x, h⟩ := exists_symmetric_labelling (c := 0) hP hd
    (isCenter_iff.2 fun x hx => by simpa using hsymm x hx)
  have hopp : ∀ i, x (i + p) = -x i := fun i => by simpa using h.add_half i
  exact ⟨p, x, ⟨h.range_eq, h.eq_iff, h.isFace, hopp⟩,
    example_7_14 hP hd h.range_eq h.eq_iff h.isFace hopp⟩

/-- **Centrally symmetric faces** (p. 200). A nonempty polytope is a zonotope if and only if all its
faces of dimension two are centrally symmetric. -/
theorem page_200_two_faces (hP : IsPolytope P) (hne : P.Nonempty) :
    (∃ (m : ℕ) (v : Fin m → E) (z : E), P = centeredZonotope v z) ↔
      ∀ F, IsKFace P 2 F → ∃ c, ∀ x ∈ F, (2 : ℝ) • c - x ∈ F := by
  simp only [centeredZonotope_eq_zonotopeCell]
  rw [isZonotope_iff_two_faces hP hne]
  simp only [IsCentrallySymmetric, isCenter_iff, two_smul]

end Polygons

/-! ### The 24-cell -/

/-- **The 24-cell** (p. 201), the polytope of the points `x` of `ℝ⁴` with `|x i| ≤ 1` for all `i`
and `∑ i, |x i| ≤ 2`, has 24 vertices and 24 facets. Every facet is a regular octahedron, the image
of the octahedron `|y 0| + |y 1| + |y 2| ≤ 1` under an affine map that preserves Euclidean
distances, and so it is centrally symmetric. But the 24-cell is not a zonotope. -/
theorem page_201_twentyFourCell :
    IsPolytope {x : Fin 4 → ℝ | (∀ i, |x i| ≤ 1) ∧ ∑ i, |x i| ≤ 2} ∧
    ({x : Fin 4 → ℝ | (∀ i, |x i| ≤ 1) ∧ ∑ i, |x i| ≤ 2}.extremePoints ℝ).ncard = 24 ∧
    {F | IsFacet {x : Fin 4 → ℝ | (∀ i, |x i| ≤ 1) ∧ ∑ i, |x i| ≤ 2} F}.ncard = 24 ∧
    (∀ F, IsFacet {x : Fin 4 → ℝ | (∀ i, |x i| ≤ 1) ∧ ∑ i, |x i| ≤ 2} F →
      (∃ f : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ), F = f '' {y | ∑ k, |y k| ≤ 1} ∧
        ∀ y w, ∑ j, (f y j - f w j) ^ 2 = ∑ k, (y k - w k) ^ 2) ∧ IsCentrallySymmetric F) ∧
    ∀ (n : ℕ) (v : Fin n → Fin 4 → ℝ) (z : Fin 4 → ℝ),
      {x : Fin 4 → ℝ | (∀ i, |x i| ≤ 1) ∧ ∑ i, |x i| ≤ 2} ≠ centeredZonotope v z :=
  ⟨isPolytope_twentyFourCell, ncard_extremePoints_twentyFourCell, ncard_facets_twentyFourCell,
    fun _ hF => ⟨exists_octahedron_of_isFacet hF,
      isCentrallySymmetric_of_isFacet_twentyFourCell hF⟩,
    fun _ v z => by
      rw [centeredZonotope_eq_zonotopeCell]
      exact twentyFourCell_ne_zonotopeCell v z⟩

/-! ### Example 7.19 -/

/-- The columns `(1/2, 1/2)`, `(0, 1/2)`, `(-1/2, 0)`, `(1, -1)` of the matrix of Example 7.19. -/
noncomputable def octagonVectors : Fin 4 → Fin 2 → ℝ :=
  ![![1 / 2, 1 / 2], ![0, 1 / 2], ![-1 / 2, 0], ![1, -1]]

/-- The vertices of the octagon of Example 7.19 in cyclic order. -/
def octagonVertices : Fin 8 → Fin 2 → ℝ :=
  ![![0, -2], ![1, -2], ![2, -1], ![2, 0], ![0, 2], ![-1, 2], ![-2, 1], ![-2, 0]]

theorem isSimpleFamily_octagonVectors : IsSimpleFamily ℝ octagonVectors := by
  intro i
  refine ⟨fun h => ?_, fun j hj h => ?_⟩
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    fin_cases i <;> simp [octagonVectors] at h0 h1
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    fin_cases i <;> fin_cases j <;> simp [octagonVectors] at hj h0 h1 <;> linarith

private theorem signedSum_octagon (σ : Fin 4 → SignType) :
    signedSum octagonVectors 0 σ =
      ![(σ 0 : ℝ) / 2 - (σ 2 : ℝ) / 2 + σ 3, (σ 0 : ℝ) / 2 + (σ 1 : ℝ) / 2 - σ 3] := by
  funext k
  rw [signedSum, zero_add, Finset.sum_apply, Fin.sum_univ_four]
  fin_cases k <;> simp [octagonVectors] <;> ring

private theorem range_octagonVertices :
    range octagonVertices = (centeredZonotope octagonVectors 0).extremePoints ℝ := by
  rw [centeredZonotope_eq_zonotopeCell]
  have hbij := bijOn_regions_extremePoints (fun i => (isSimpleFamily_octagonVectors i).1)
    (0 : Fin 2 → ℝ)
  rw [← hbij.image_eq]
  have hφ : ∀ (φ : Dual ℝ (Fin 2 → ℝ)) (w : Fin 2 → ℝ),
      φ w = φ (Pi.single 0 1) * w 0 + φ (Pi.single 1 1) * w 1 := fun φ w => by
    have h : w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 := by
      funext k
      fin_cases k <;> simp
    conv_lhs => rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  refine Subset.antisymm ?_ ?_
  · -- each of the eight points belongs to a region
    have key : ∀ (a b : ℝ) (σ : Fin 4 → SignType), (∀ i, σ i ≠ 0) →
        SignType.sign (a * (1 / 2) + b * (1 / 2)) = σ 0 → SignType.sign (b * (1 / 2)) = σ 1 →
        SignType.sign (a * (-1 / 2)) = σ 2 → SignType.sign (a - b) = σ 3 →
        signedSum octagonVectors 0 σ ∈
          signedSum octagonVectors 0 '' regions (centralForms (evalForms octagonVectors)) := by
      intro a b σ h h0 h1 h2 h3
      refine mem_image_of_mem _ (mem_regions_evalForms_iff.2
        ⟨⟨Fintype.linearCombination ℝ ![a, b], fun i => ?_⟩, h⟩)
      rw [Fintype.linearCombination_apply, Fin.sum_univ_two]
      fin_cases i
      · simpa [octagonVectors, mul_comm] using h0
      · simpa [octagonVectors, mul_comm] using h1
      · simpa [octagonVectors, mul_comm] using h2
      · simpa [octagonVectors, mul_comm, sub_eq_add_neg] using h3
    have hpt : ∀ (k : Fin 8) (a b : ℝ) (σ : Fin 4 → SignType), (∀ i, σ i ≠ 0) →
        SignType.sign (a * (1 / 2) + b * (1 / 2)) = σ 0 → SignType.sign (b * (1 / 2)) = σ 1 →
        SignType.sign (a * (-1 / 2)) = σ 2 → SignType.sign (a - b) = σ 3 →
        octagonVertices k = signedSum octagonVectors 0 σ → octagonVertices k ∈
          signedSum octagonVectors 0 '' regions (centralForms (evalForms octagonVectors)) :=
      fun k a b σ h h0 h1 h2 h3 h4 => h4 ▸ key a b σ h h0 h1 h2 h3
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact hpt 0 (-1) (-2) ![-1, -1, 1, 1] (by decide) (sign_neg (by norm_num))
        (sign_neg (by norm_num)) (sign_pos (by norm_num)) (sign_pos (by norm_num)) (by
          rw [signedSum_octagon]
          funext k
          fin_cases k <;> norm_num [octagonVertices])
    · exact hpt 1 (1) (-2) ![-1, -1, -1, 1] (by decide) (sign_neg (by norm_num))
        (sign_neg (by norm_num)) (sign_neg (by norm_num)) (sign_pos (by norm_num)) (by
          rw [signedSum_octagon]
          funext k
          fin_cases k <;> norm_num [octagonVertices])
    · exact hpt 2 (2) (-1) ![1, -1, -1, 1] (by decide) (sign_pos (by norm_num))
        (sign_neg (by norm_num)) (sign_neg (by norm_num)) (sign_pos (by norm_num)) (by
          rw [signedSum_octagon]
          funext k
          fin_cases k <;> norm_num [octagonVertices])
    · exact hpt 3 (2) (1) ![1, 1, -1, 1] (by decide) (sign_pos (by norm_num))
        (sign_pos (by norm_num)) (sign_neg (by norm_num)) (sign_pos (by norm_num)) (by
          rw [signedSum_octagon]
          funext k
          fin_cases k <;> norm_num [octagonVertices])
    · exact hpt 4 (1) (2) ![1, 1, -1, -1] (by decide) (sign_pos (by norm_num))
        (sign_pos (by norm_num)) (sign_neg (by norm_num)) (sign_neg (by norm_num)) (by
          rw [signedSum_octagon]
          funext k
          fin_cases k <;> norm_num [octagonVertices])
    · exact hpt 5 (-1) (2) ![1, 1, 1, -1] (by decide) (sign_pos (by norm_num))
        (sign_pos (by norm_num)) (sign_pos (by norm_num)) (sign_neg (by norm_num)) (by
          rw [signedSum_octagon]
          funext k
          fin_cases k <;> norm_num [octagonVertices])
    · exact hpt 6 (-2) (1) ![-1, 1, 1, -1] (by decide) (sign_neg (by norm_num))
        (sign_pos (by norm_num)) (sign_pos (by norm_num)) (sign_neg (by norm_num)) (by
          rw [signedSum_octagon]
          funext k
          fin_cases k <;> norm_num [octagonVertices])
    · exact hpt 7 (-2) (-1) ![-1, -1, 1, -1] (by decide) (sign_neg (by norm_num))
        (sign_neg (by norm_num)) (sign_pos (by norm_num)) (sign_neg (by norm_num)) (by
          rw [signedSum_octagon]
          funext k
          fin_cases k <;> norm_num [octagonVertices])
  · rintro _ ⟨_, ⟨φ, h, rfl⟩, rfl⟩
    set a := φ (Pi.single 0 1) with ha
    set b := φ (Pi.single 1 1) with hb
    have h0 : φ (octagonVectors 0) = (a + b) / 2 := by
      rw [hφ]
      simp [octagonVectors]
      ring
    have h1 : φ (octagonVectors 1) = b / 2 := by
      rw [hφ]
      simp [octagonVectors]
      ring
    have h2 : φ (octagonVectors 2) = -a / 2 := by
      rw [hφ]
      simp [octagonVectors]
      ring
    have h3 : φ (octagonVectors 3) = a - b := by
      rw [hφ]
      simp [octagonVectors]
      ring
    have hs : ∀ i, φ (octagonVectors i) < 0 ∧
        SignType.sign (centralForms (evalForms octagonVectors) i φ) = -1 ∨
        0 < φ (octagonVectors i) ∧
        SignType.sign (centralForms (evalForms octagonVectors) i φ) = 1 := fun i =>
      (lt_or_gt_of_ne (h i)).imp (fun h => ⟨h, sign_neg h⟩) fun h => ⟨h, sign_pos h⟩
    rw [signedSum_octagon]
    rcases hs 0 with ⟨g0, e0⟩ | ⟨g0, e0⟩ <;> rcases hs 1 with ⟨g1, e1⟩ | ⟨g1, e1⟩ <;>
      rcases hs 2 with ⟨g2, e2⟩ | ⟨g2, e2⟩ <;> rcases hs 3 with ⟨g3, e3⟩ | ⟨g3, e3⟩ <;>
      rw [h0] at g0 <;> rw [h1] at g1 <;> rw [h2] at g2 <;> rw [h3] at g3 <;>
      rw [e0, e1, e2, e3] <;> try (exfalso; linarith)
    · exact ⟨1, by funext k; fin_cases k <;> norm_num [octagonVertices]⟩
    · exact ⟨7, by funext k; fin_cases k <;> norm_num [octagonVertices]⟩
    · exact ⟨0, by funext k; fin_cases k <;> norm_num [octagonVertices]⟩
    · exact ⟨6, by funext k; fin_cases k <;> norm_num [octagonVertices]⟩
    · exact ⟨2, by funext k; fin_cases k <;> norm_num [octagonVertices]⟩
    · exact ⟨4, by funext k; fin_cases k <;> norm_num [octagonVertices]⟩
    · exact ⟨3, by funext k; fin_cases k <;> norm_num [octagonVertices]⟩
    · exact ⟨5, by funext k; fin_cases k <;> norm_num [octagonVertices]⟩

/-- **Example 7.19** (p. 207). The zonotope of the columns `(1/2, 1/2)`, `(0, 1/2)`, `(-1/2, 0)`,
`(1, -1)` is a polygon with the eight vertices `(0, -2)`, `(1, -2)`, `(2, -1)`, `(2, 0)`, `(0, 2)`,
`(-1, 2)`, `(-2, 1)`, `(-2, 0)`. The arrangement of the four lines on the dual plane is simplicial
and has eight regions. -/
theorem example_7_19 :
    affineDim (centeredZonotope octagonVectors 0) = 2 ∧
    (centeredZonotope octagonVectors 0).extremePoints ℝ = range octagonVertices ∧
    centeredZonotope octagonVectors 0 = convexHull ℝ (range octagonVertices) ∧
    ((centeredZonotope octagonVectors 0).extremePoints ℝ).ncard = 8 ∧
    IsSimplicial (fun i => Dual.eval ℝ (Fin 2 → ℝ) (octagonVectors i)) ∧
    (regions (centralForms fun i => Dual.eval ℝ (Fin 2 → ℝ) (octagonVectors i))).ncard = 8 := by
  have hP : IsPolytope (centeredZonotope octagonVectors 0) := (definition_7_13 _ _).1
  have hd : affineDim (centeredZonotope octagonVectors 0) = 2 := by
    have hspan : Submodule.span ℝ (range octagonVectors) = ⊤ := by
      refine eq_top_iff.2 fun x _ => ?_
      have h1 : x = (2 * x 1) • octagonVectors 1 + (-2 * x 0) • octagonVectors 2 := by
        funext k
        fin_cases k <;> simp [octagonVectors] <;> ring
      rw [h1]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self 1)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self 2)))
    rw [centeredZonotope_eq_zonotopeCell, affineDim_zonotope, OrientedMatroid.rank_ofVectors, hspan,
      finrank_top, finrank_fin_fun]
  have hinj : Function.Injective octagonVertices := by
    intro i j h
    have h1 : octagonVertices i 0 = octagonVertices j 0 ∧
        octagonVertices i 1 = octagonVertices j 1 := ⟨congrFun h 0, congrFun h 1⟩
    clear h
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [octagonVertices] at h1)
  have hcard : ((centeredZonotope octagonVectors 0).extremePoints ℝ).ncard = 8 := by
    rw [← range_octagonVertices, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨hd, range_octagonVertices.symm, ?_, hcard, ?_, ?_⟩
  · conv_lhs => rw [hP.convexHull_extremePoints, ← range_octagonVertices]
  · exact (page_206_simple isSimpleFamily_octagonVectors 0).1.1
      (isSimple_of_affineDim_le_two hP hd.le)
  · have hbij := bijOn_regions_extremePoints (fun i => (isSimpleFamily_octagonVectors i).1)
      (0 : Fin 2 → ℝ)
    rw [← hcard, centeredZonotope_eq_zonotopeCell, ← hbij.image_eq, hbij.injOn.ncard_image]
    rfl

end LecturesOnPolytopes
