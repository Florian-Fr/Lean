module

public import LecturesOnPolytopes.Lecture7.ZonotopalTilings
public import TopComb.Polytopes.TilingVertices

/-!
# Lecture 7: tilings from lifts and their simple vertices

G. M. Ziegler, *Lectures on Polytopes*, Section 7.5, pp. 222–223.

Sign vectors with one additional entry are written as `TopComb.OrientedMatroid.withSign X s`; the
entry `s` belongs to the additional element `none` of `Option ι`.

Theorem 7.32 is treated here in the direction from oriented matroids to tilings. The additional
element must not be a loop, see `theorem_7_32_loop`. The tilings carry their sign vectors: if some
of the vectors are parallel, then different oriented matroids may give the same polyhedral complex,
see `theorem_7_32_parallel`.

In Corollary 7.34 the zones are counted by the vectors `(v i, h i)`, no two of which are parallel.
The second estimate counts the simple vertices that are not vertices of the zonotope. They may lie
on its boundary, see `corollary_7_34_strips`, and the estimate requires that the zonotope is not
itself a tile, see `corollary_7_34_hexagon`. -/

public section

open Module Set Convex TopComb TopComb.Polytopes TopComb.OrientedMatroid TopComb.AffineArrangement
open scoped TopComb.SignVector

namespace LecturesOnPolytopes

section Lifts

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ι → E}
  {L L' : OrientedMatroid (Option ι)}

/-- **Zonotopal tilings from oriented matroids** (Theorem 7.32, p. 222, the direction from oriented
matroids to tilings). Let `L` be an oriented matroid with one additional element `none` such that
the covectors `(X, 0)` of `L` are those with a covector `X` of the vectors `v i`, and such that
`none` is not a loop. Then the sign vectors `X` with `(X, +) ∈ L` form a zonotopal tiling of the
zonotope of `v`. The covectors of `L` are the sign vectors `(X, +)` and `(-X, -)` for the tiles `X`
and `(Y, 0)` for the covectors `Y` of `v`, and the rank of `L` is larger by one. -/
theorem theorem_7_32_tiling_of_lift [FiniteDimensional ℝ E]
    (h0 : ∀ X, withSign X 0 ∈ L.covectors ↔ X ∈ (ofVectors ℝ v).covectors)
    (h1 : ∃ Y ∈ L.covectors, Y none ≠ 0) (z : E) :
    IsZonotopalTiling v z {X | withSign X 1 ∈ L.covectors} ∧
    L.covectors = {W | ∃ X, withSign X 1 ∈ L.covectors ∧ W = withSign X 1} ∪
      {W | ∃ Y ∈ (ofVectors ℝ v).covectors, W = withSign Y 0} ∪
      {W | ∃ X, withSign X 1 ∈ L.covectors ∧ W = withSign (-X) (-1)} ∧
    L.rank = (ofVectors ℝ v).rank + 1 := by
  have hL : IsLift (ofVectors ℝ v) L := ⟨h0, h1⟩
  refine ⟨isZonotopalTiling_affineCovectors hL z, hL.covectors_eq.trans ?_, hL.rank_eq⟩
  congr 1
  · congr 1
    · exact ext fun W => exists_congr fun X => and_congr_right fun _ => eq_comm
    · exact ext fun W => exists_congr fun X => and_congr_right fun _ => eq_comm
  · exact ext fun W => exists_congr fun X => and_congr_right fun _ => eq_comm

/-- **Different oriented matroids give different tilings** (Theorem 7.32, p. 222): the oriented
matroid is determined by the sign vectors of the tiles. -/
theorem theorem_7_32_unique (hL : IsLift (ofVectors ℝ v) L) (hL' : IsLift (ofVectors ℝ v) L')
    (h : {X | withSign X 1 ∈ L.covectors} = {X | withSign X 1 ∈ L'.covectors}) : L = L' :=
  hL.eq_of_affineCovectors_eq hL' h

/-- For every configuration there is an oriented matroid whose covectors `(X, 0)` are those of the
configuration, but in which the additional element is a loop. It has no covector `(X, +)`. So the
condition that the additional element is not a loop cannot be omitted in Theorem 7.32. -/
theorem theorem_7_32_loop (v : ι → E) : ∃ L : OrientedMatroid (Option ι),
    (∀ X, withSign X 0 ∈ L.covectors ↔ X ∈ (ofVectors ℝ v).covectors) ∧
      ∀ X, withSign X 1 ∉ L.covectors := by
  refine ⟨ofVectors ℝ fun o => o.elim 0 v, fun X => ⟨?_, ?_⟩, ?_⟩
  · exact fun ⟨φ, hφ⟩ => ⟨φ, fun i => hφ (some i)⟩
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, fun o => ?_⟩
    cases o with
    | none => simp
    | some i => exact hφ i
  · rintro X ⟨φ, hφ⟩
    have h := hφ none
    simp at h

/-- **Parallel vectors** (compare Theorem 7.32, p. 222). For two equal vectors in dimension one
there are two different oriented matroids as in Theorem 7.32 such that the tilings have the same
cells: the segments of the two vectors are exchanged. So the oriented matroid is determined by the
sign vectors of the tiles, but not by the polyhedral complex. -/
theorem theorem_7_32_parallel : ∃ (L L' : OrientedMatroid (Option (Fin 2)))
    (hL : IsLift (ofVectors ℝ fun _ : Fin 2 => (1 : ℝ)) L)
    (hL' : IsLift (ofVectors ℝ fun _ : Fin 2 => (1 : ℝ)) L'), L ≠ L' ∧
      (isZonotopalTiling_affineCovectors hL 0).toComplex =
        (isZonotopalTiling_affineCovectors hL' 0).toComplex := by
  let v : Fin 2 → ℝ := fun _ => 1
  let h : Fin 2 → ℝ := ![0, 1]
  let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hcell : ∀ X : Fin 2 → SignType, zonotopeCell v 0 (X ∘ e) ⊆ zonotopeCell v 0 X := by
    rintro X _ ⟨c, hc, hcX, rfl⟩
    refine ⟨c ∘ e.symm, fun i => hc _, fun i hi => ?_, ?_⟩
    · have := hcX (e.symm i) (by simpa using hi)
      simpa using this
    · rw [← e.symm.sum_comp]
      rfl
  have hinv : ∀ X : Fin 2 → SignType, (X ∘ e) ∘ e = X := fun X => funext fun i =>
    congrArg X (Equiv.swap_apply_self 0 1 i)
  have hcell' : ∀ X : Fin 2 → SignType, zonotopeCell v 0 (X ∘ e) = zonotopeCell v 0 X := fun X =>
    (hcell X).antisymm (by simpa only [hinv] using hcell (X ∘ e))
  have hmem : ∀ (h : Fin 2 → ℝ) (X : Fin 2 → SignType),
      X ∈ (ofVectors ℝ (liftVectors v h)).affineCovectors →
        X ∘ e ∈ (ofVectors ℝ (liftVectors v (h ∘ e))).affineCovectors := fun h X hX => by
    obtain ⟨φ, hφ⟩ := mem_affineCovectors_liftVectors.1 hX
    exact mem_affineCovectors_liftVectors.2 ⟨φ, fun i => hφ (e i)⟩
  refine ⟨_, _, isLift_liftVectors v h, isLift_liftVectors v (h ∘ e), fun hLL => ?_,
    GeometricPolyhedralComplex.ext_cells fun Q => ⟨?_, ?_⟩⟩
  · have h1 : (![1, 0] : Fin 2 → SignType) ∈ (ofVectors ℝ (liftVectors v h)).affineCovectors :=
      mem_affineCovectors_liftVectors.2 ⟨LinearMap.id, fun i => by fin_cases i <;> simp [v, h]⟩
    rw [hLL] at h1
    obtain ⟨φ, hφ⟩ := mem_affineCovectors_liftVectors.1 h1
    have h2 : 0 < φ 1 - 1 := sign_eq_one_iff.1 (hφ 0)
    have h3 : φ 1 - 0 = 0 := sign_eq_zero_iff.1 (hφ 1)
    linarith
  · rintro ⟨X, hX, rfl⟩
    exact ⟨X ∘ e, hmem h X hX, hcell' X⟩
  · rintro ⟨X, hX, rfl⟩
    have h1 := hmem (h ∘ e) X hX
    have h2 : (h ∘ e) ∘ e = h := funext fun i => congrArg h (Equiv.swap_apply_self 0 1 i)
    rw [h2] at h1
    exact ⟨X ∘ e, h1, hcell' X⟩

end Lifts

section SimpleVertices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Simple vertices of a tiling** (Definition 7.33, p. 223). Let `Γ` be a zonotopal tiling of rank
`d` with the underlying set `Z`. A vertex of `Γ` is simple if and only if it is a vertex of `Z` and
lies on `d - 1` edges, or it is not a vertex of `Z` and lies on `d` edges. -/
theorem definition_7_33 {Γ : GeometricPolyhedralComplex E} {d : ℕ}
    (h : IsZonotopalTilingOfRank Γ d) (x : E) :
    IsSimpleTilingVertex Γ x ↔ {x} ∈ Γ.cells ∧
      (x ∈ (⋃₀ Γ.cells).extremePoints ℝ ∧
          {F ∈ Γ.cells | affineDim F = 1 ∧ x ∈ F}.ncard = d - 1 ∨
        x ∉ (⋃₀ Γ.cells).extremePoints ℝ ∧
          {F ∈ Γ.cells | affineDim F = 1 ∧ x ∈ F}.ncard = d) := by
  have h1 := h.affineDim_add_one
  rw [IsSimpleTilingVertex, h1, show affineDim (⋃₀ Γ.cells) = d - 1 by omega]
  rfl

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private theorem isSimpleFamily_liftVectors {v : ι → E} {h : ι → ℝ} (hv : ∀ i, v i ≠ 0)
    (hp : ∀ i j, i ≠ j → ∀ a : ℝ, ¬(a • v i = v j ∧ a * h i = h j)) :
    IsSimpleFamily ℝ (liftVectors v h) := by
  refine fun o => ⟨fun h0 => ?_, fun o' ho hmem => ?_⟩
  · cases o with
    | none => simpa using congrArg Prod.snd h0
    | some i => exact hv i (congrArg Prod.fst h0)
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
    cases o with
    | none =>
      cases o' with
      | none => exact ho rfl
      | some j => exact hv j (by simpa using (congrArg Prod.fst ha).symm)
    | some i =>
      cases o' with
      | none =>
        have h1 : a • v i = 0 := congrArg Prod.fst ha
        rcases smul_eq_zero.1 h1 with rfl | h1
        · simpa using congrArg Prod.snd ha
        · exact hv i h1
      | some j =>
        exact hp i j (fun h' => ho (congrArg some h'.symm)) a
          ⟨congrArg Prod.fst ha, congrArg Prod.snd ha⟩

variable [FiniteDimensional ℝ E]

/-- **Simple vertices of regular tilings** (Corollary 7.34, p. 223). Let `Γ` be the regular tiling
of the zonotope `Z` of the vectors `v i` with the heights `h i`. No vector `v i` is zero, and no two
of the vectors `(v i, h i)` are parallel. The rank of the tiling is `d = dim Z + 1`, and there are
`n - 1` zones, one for each vector. At least `d` simple vertices are vertices of `Z`. If `Z` is not
itself a tile, then at least `n - d` simple vertices are not vertices of `Z`. -/
theorem corollary_7_34 {v : ι → E} {h : ι → ℝ} (hv : ∀ i, v i ≠ 0)
    (hp : ∀ i j, i ≠ j → ∀ a : ℝ, ¬(a • v i = v j ∧ a * h i = h j)) (z : E) {n d : ℕ}
    (hn : Fintype.card ι = n - 1) (hd : affineDim (centeredZonotope v z) = d - 1) (hn0 : 1 ≤ n)
    (hd0 : 1 ≤ d) {Γ : GeometricPolyhedralComplex E} (hΓ : Γ.cells = zonotopeCell v z ''
      {X | ∃ φ : E →ₗ[ℝ] ℝ, ∀ i, SignType.sign (φ (v i) - h i) = X i}) :
    d ≤ {x | IsSimpleTilingVertex Γ x ∧ x ∈ (centeredZonotope v z).extremePoints ℝ}.ncard ∧
    (centeredZonotope v z ∉ Γ.cells → n - d ≤
      {x | IsSimpleTilingVertex Γ x ∧ x ∉ (centeredZonotope v z).extremePoints ℝ}.ncard) := by
  classical
  have hu := isSimpleFamily_liftVectors hv hp
  have hO : {X | ∃ φ : E →ₗ[ℝ] ℝ, ∀ i, SignType.sign (φ (v i) - h i) = X i} =
      (ofVectors ℝ (liftVectors v h)).affineCovectors :=
    ext fun X => mem_affineCovectors_liftVectors.symm
  rw [hO] at hΓ
  obtain rfl : Γ = (isZonotopalTiling_affineCovectors (isLift_liftVectors v h) z).toComplex :=
    GeometricPolyhedralComplex.ext_cells fun Q => by rw [hΓ, IsZonotopalTiling.cells_toComplex]
  rw [centeredZonotope_eq_zonotopeCell] at hd ⊢
  refine ⟨?_, fun hZ => ?_⟩
  · have := rank_add_one_le_ncard_simple hu z
    omega
  · have := card_sub_rank_le_ncard_simple hu z fun h0 => hZ ⟨0, h0, rfl⟩
    omega

end SimpleVertices

/-! ### Two examples -/

section Examples

/-- A rectangle, given as the zonotope of three vectors, two of which are equal. -/
private def stripVectors : Fin 3 → ℝ × ℝ := ![(1, 0), (0, 1), (0, 1)]

/-- The vectors of a hexagon. -/
private def hexagonVectors : Fin 3 → ℝ × ℝ := ![(1, 0), (0, 1), (1, 1)]

private theorem affineDim_eq_two {v : Fin 3 → ℝ × ℝ} (h0 : v 0 = (1, 0)) (h1 : v 1 = (0, 1)) :
    affineDim (centeredZonotope v 0) = 2 := by
  rw [centeredZonotope_eq_zonotopeCell, affineDim_zonotope, rank_ofVectors]
  have h : Submodule.span ℝ (range v) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have h2 : x = x.1 • v 0 + x.2 • v 1 := by
      rw [h0, h1]
      ext <;> simp
    rw [h2]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self 0)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self 1)))
  rw [h, finrank_top, finrank_prod, finrank_self]

/-- **A tiling without interior vertices** (compare Corollary 7.34, p. 223). A rectangle is cut into
two strips. This is a regular tiling of rank `d = 3` with `n - 1 = 3` zones that satisfies all
conditions of `corollary_7_34`. So `n - d = 1`, but no vertex of the tiling is an interior point of
the rectangle. -/
theorem corollary_7_34_strips : ∃ (v : Fin 3 → ℝ × ℝ) (h : Fin 3 → ℝ)
    (Γ : GeometricPolyhedralComplex (ℝ × ℝ)), (∀ i, v i ≠ 0) ∧
    (∀ i j, i ≠ j → ∀ a : ℝ, ¬(a • v i = v j ∧ a * h i = h j)) ∧
    affineDim (centeredZonotope v 0) = 2 ∧
    Γ.cells = zonotopeCell v 0 ''
      {X | ∃ φ : ℝ × ℝ →ₗ[ℝ] ℝ, ∀ i, SignType.sign (φ (v i) - h i) = X i} ∧
    centeredZonotope v 0 ∉ Γ.cells ∧
    ∀ x, {x} ∈ Γ.cells → x ∉ interior (centeredZonotope v 0) := by
  have hv : ∀ i, stripVectors i ≠ 0 := by
    intro i
    fin_cases i <;> simp [stripVectors]
  let h : Fin 3 → ℝ := ![0, 0, 1]
  have hL := isLift_liftVectors stripVectors h
  have hO : {X | ∃ φ : ℝ × ℝ →ₗ[ℝ] ℝ, ∀ i, SignType.sign (φ (stripVectors i) - h i) = X i} =
      (ofVectors ℝ (liftVectors stripVectors h)).affineCovectors :=
    ext fun X => mem_affineCovectors_liftVectors.symm
  refine ⟨stripVectors, h, (isZonotopalTiling_affineCovectors hL 0).toComplex, hv, ?_,
    affineDim_eq_two rfl rfl, by rw [hO, IsZonotopalTiling.cells_toComplex], ?_,
    fun x hx hint => ?_⟩
  · intro i j hij a
    fin_cases i <;> fin_cases j <;> simp [stripVectors, h] at hij ⊢
    rintro rfl
    exact one_ne_zero
  · rw [centeredZonotope_eq_zonotopeCell]
    rintro ⟨X, hX, hXZ⟩
    obtain rfl := (zonotopeCell_eq_zonotope_iff hv).1 hXZ
    obtain ⟨φ, hφ⟩ := mem_affineCovectors_liftVectors.1 hX
    have h1 := sign_eq_zero_iff.1 (hφ 1)
    have h2 := sign_eq_zero_iff.1 (hφ 2)
    simp [stripVectors, h] at h1 h2
    linarith
  · obtain ⟨σ, -, h0, rfl⟩ := (singleton_mem_cells_iff hL hv).1 hx
    have h1 : centeredZonotope stripVectors 0 ⊆ Icc (-1) 1 ×ˢ univ := by
      rintro _ ⟨c, hc, rfl⟩
      simpa [Fin.sum_univ_three, stripVectors] using hc 0
    have h2 := interior_mono h1 hint
    rw [interior_prod_eq, interior_Icc] at h2
    have h3 : (σ 0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by
      simpa [signedSum, Fin.sum_univ_three, stripVectors] using h2.1
    rcases SignType.trichotomy (σ 0) with h4 | h4 | h4
    · simp [h4] at h3
    · exact h0 0 h4
    · simp [h4] at h3

/-- **The tiling of a hexagon with one tile** (compare Corollary 7.34, p. 223). The vectors of a
hexagon with the heights zero satisfy the conditions of the first part of `corollary_7_34`, with
`d = 3` and `n - 1 = 3`. The hexagon itself is a tile, and all vertices of the tiling are vertices
of the hexagon, although `n - d = 1`. -/
theorem corollary_7_34_hexagon : ∃ (v : Fin 3 → ℝ × ℝ) (h : Fin 3 → ℝ)
    (Γ : GeometricPolyhedralComplex (ℝ × ℝ)), (∀ i, v i ≠ 0) ∧
    (∀ i j, i ≠ j → ∀ a : ℝ, ¬(a • v i = v j ∧ a * h i = h j)) ∧
    affineDim (centeredZonotope v 0) = 2 ∧
    Γ.cells = zonotopeCell v 0 ''
      {X | ∃ φ : ℝ × ℝ →ₗ[ℝ] ℝ, ∀ i, SignType.sign (φ (v i) - h i) = X i} ∧
    centeredZonotope v 0 ∈ Γ.cells ∧
    ∀ x, {x} ∈ Γ.cells → x ∈ (centeredZonotope v 0).extremePoints ℝ := by
  have hv : ∀ i, hexagonVectors i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hexagonVectors]
  have hL := isLift_liftVectors hexagonVectors 0
  have hO : {X | ∃ φ : ℝ × ℝ →ₗ[ℝ] ℝ,
      ∀ i, SignType.sign (φ (hexagonVectors i) - (0 : Fin 3 → ℝ) i) = X i} =
      (ofVectors ℝ (liftVectors hexagonVectors 0)).affineCovectors :=
    ext fun X => mem_affineCovectors_liftVectors.symm
  refine ⟨hexagonVectors, 0, (isZonotopalTiling_affineCovectors hL 0).toComplex, hv, ?_,
    affineDim_eq_two rfl rfl, by rw [hO, IsZonotopalTiling.cells_toComplex], ?_, fun x hx => ?_⟩
  · intro i j hij a
    fin_cases i <;> fin_cases j <;> simp [hexagonVectors] at hij ⊢ <;> intro h1 h2 <;> linarith
  · exact ⟨0, mem_affineCovectors_liftVectors.2 ⟨0, fun i => by simp⟩,
      (centeredZonotope_eq_zonotopeCell _ _).symm⟩
  · obtain ⟨σ, hσ, h0, rfl⟩ := (singleton_mem_cells_iff hL hv).1 hx
    rw [centeredZonotope_eq_zonotopeCell, mem_extremePoints_iff_mem_covectors hv h0]
    obtain ⟨φ, hφ⟩ := mem_affineCovectors_liftVectors.1 hσ
    exact ⟨φ, fun i => by simpa using hφ i⟩

end Examples

end LecturesOnPolytopes
