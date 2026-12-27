module

public import TopComb.Polytopes.LiftedPileFacets

/-!
# Lecture 5: lifted piles of cubes

G. M. Ziegler, *Lectures on Polytopes*, Section 5.2, p. 137 (with Example 5.4, pp. 131–132).

For `z : Fin d → ℕ` with `zᵢ ≥ 1` and functions `fᵢ` that are strictly convex at the integers, the
lifted pile of cubes `P̃_{d + 1}(z)` is the convex hull of the points `(m, ∑ fᵢ(mᵢ))` for the
integer points `m` of the box `∏ [0, zᵢ]`. It is `TopComb.Polytopes.liftedPile z f`, a polytope in
`ℝᵈ × ℝ`.

* The number `z₁ z₂ z₃ + 7` of facets needs `zᵢ ≥ 2` for at least two indices `i`. If two of the
  `zᵢ` are equal to `1`, then `P̃₄(z)` has fewer facets (`page_137_two_ones`), and the lifted pile
  for `z = (1, …, 1)` is a cube of dimension `d` (`page_137_ones`).
* The vertical facets of `P̃₄(z₁, z₂, z₃)` are the lifted piles of dimension three
  `P̃₃(zᵢ, zⱼ)`; the index of `P̃` is the dimension, as in Example 5.4.
-/

public section

open Set Convex TopComb TopComb.Polytopes GeometricPolyhedralComplex DiagramLattice

namespace LecturesOnPolytopes

variable {d : ℕ} {z : Fin d → ℕ} {f : Fin d → ℝ → ℝ}

/-- **The lifted pile of cubes** (Example 5.4, pp. 131–132, and p. 137) is the convex hull of the
lifted vertices of the pile. Its vertices are the lifted integer points of the box, and it has
dimension `d + 1` if at least one `zᵢ` is not `1`. -/
theorem page_137_liftedPile (hz : ∀ i, 1 ≤ z i)
    (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2)) :
    liftedPile z f = convexHull ℝ
        ((fun v : Fin d → ℝ => (v, ∑ i, f i (v i))) '' (pileOfCubes z).vertices) ∧
      IsPolytope (liftedPile z f) ∧
      (liftedPile z f).extremePoints ℝ =
        (fun m : Fin d → ℕ => ((fun i => (m i : ℝ)), ∑ i, f i (m i))) '' {m | ∀ i, m i ≤ z i} ∧
      ((∃ i, 2 ≤ z i) → affineDim (liftedPile z f) = d + 1) := by
  refine ⟨liftedPile_eq_liftedPolytope hz f, isPolytope_liftedPile z f,
    extremePoints_liftedPile hz hf, fun h => ?_⟩
  rw [affineDim_liftedPile hz hf h, Fintype.card_fin]

/-- **The combinatorial type of the lifted pile** (p. 137) does not depend on the convex functions
`fᵢ`. -/
theorem page_137_type (hz : ∀ i, 1 ≤ z i)
    (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2)) {f' : Fin d → ℝ → ℝ}
    (hf' : ∀ i, ∀ k : ℕ, 2 * f' i (k + 1) < f' i k + f' i (k + 2)) :
    Nonempty (FaceLattice (liftedPile z f) ≃o FaceLattice (liftedPile z f')) :=
  let ⟨e, _⟩ := nonempty_orderIso_liftedPile hz hf hf'
  ⟨e⟩

/-- **The facets of the lifted pile** (p. 137), for every `d`. Let `zᵢ ≥ 2` for at least two
indices. The facets are: for each cube `C(k)` of the pile one facet that projects bijectively onto
`C(k)`; one facet that projects bijectively onto the box; and for each `i` two facets that are
affinely isomorphic to the lifted pile for the numbers `z_j` with `j ≠ i`. -/
theorem page_137_facets (hz : ∀ i, 1 ≤ z i)
    (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2)) (hw : ∀ i, ∃ j ≠ i, 2 ≤ z j)
    (hw' : ∃ i, 2 ≤ z i) :
    (∀ F, IsFacet (liftedPile z f) F ↔ (∃ k : Fin d → ℕ, (∀ i, k i < z i) ∧ F = pileCubeFace f k) ∨
      F = pileTopFace z f ∨ ∃ i, F = pileSideFace z f i 0 ∨ F = pileSideFace z f i (z i)) ∧
    (∀ k : Fin d → ℕ, (∀ i, k i < z i) →
      BijOn Prod.fst (pileCubeFace f k) {x | ∀ i, k i ≤ x i ∧ x i ≤ k i + 1}) ∧
    BijOn Prod.fst (pileTopFace z f) {x | ∀ i, 0 ≤ x i ∧ x i ≤ z i} ∧
    (∀ i a, AffinelyIsomorphic (liftedPile (fun j : {j // j ≠ i} => z j) fun j => f j)
      (pileSideFace z f i a)) ∧
    {F | IsFacet (liftedPile z f) F}.ncard = ∏ i, z i + 2 * d + 1 := by
  refine ⟨fun F => isFacet_liftedPile_iff hz hf hw hw', fun k hk => bijOn_pileCubeFace hz hf hk,
    bijOn_pileTopFace hz hf, fun i a => affinelyIsomorphic_pileSideFace i a, ?_⟩
  rw [ncard_facets_liftedPile hz hf hw hw', Fintype.card_fin]

/-- **The number of the facets of `P̃₄(z₁, z₂, z₃)`** (p. 137) is `z₁ z₂ z₃ + 7`, if at least two of
the numbers `z₁, z₂, z₃` are not equal to `1`. -/
theorem page_137_four {z : Fin 3 → ℕ} {f : Fin 3 → ℝ → ℝ} (hz : ∀ i, 1 ≤ z i)
    (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2))
    (hw : ∃ i j, i ≠ j ∧ 2 ≤ z i ∧ 2 ≤ z j) :
    affineDim (liftedPile z f) = 4 ∧
      {F | IsFacet (liftedPile z f) F}.ncard = z 0 * z 1 * z 2 + 7 := by
  obtain ⟨i, j, hij, hi, hj⟩ := hw
  have hw' : ∀ l, ∃ m ≠ l, 2 ≤ z m := fun l => by
    by_cases h : i = l
    · exact ⟨j, h ▸ hij.symm, hj⟩
    · exact ⟨i, h, hi⟩
  refine ⟨by rw [affineDim_liftedPile hz hf ⟨i, hi⟩, Fintype.card_fin], ?_⟩
  rw [ncard_facets_liftedPile hz hf hw' ⟨i, hi⟩, Fin.prod_univ_three, Fintype.card_fin]

/-- **Two of the numbers are equal to `1`** (p. 137): the lifted pile `P̃₄(k, 1, 1)` with `k ≥ 2`
has `k + 5` facets, two fewer than `z₁ z₂ z₃ + 7`. -/
theorem page_137_two_ones {k : ℕ} (hk : 2 ≤ k) {f : Fin 3 → ℝ → ℝ}
    (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2)) :
    affineDim (liftedPile ![k, 1, 1] f) = 4 ∧
      {F | IsFacet (liftedPile ![k, 1, 1] f) F}.ncard = k + 5 := by
  have hz : ∀ i, 1 ≤ (![k, 1, 1] : Fin 3 → ℕ) i := by
    intro i
    fin_cases i
    exacts [(by norm_num : 1 ≤ 2).trans hk, le_rfl, le_rfl]
  have hw : ∃ i, 2 ≤ (![k, 1, 1] : Fin 3 → ℕ) i := ⟨0, hk⟩
  refine ⟨by rw [affineDim_liftedPile hz hf hw, Fintype.card_fin], ?_⟩
  have h := ncard_facets_liftedPile_add hz hf hw
  have h1 : (Finset.univ.filter fun i => (![k, 1, 1] : Fin 3 → ℕ) i = 1) = {1, 2} := by
    ext i
    fin_cases i
    · simp
      omega
    · simp
    · simp
  have h2 : ∏ i, (![k, 1, 1] : Fin 3 → ℕ) i = k := by simp [Fin.prod_univ_three]
  rw [h1, h2, Fintype.card_fin, Finset.card_pair (by decide),
    show Nat.choose 2 (3 - 1) = 1 from rfl] at h
  exact Nat.add_right_cancel (m := 2) h

/-- **All numbers are equal to `1`** (p. 137): the lifted pile is affinely isomorphic to the cube
`[0, 1]ᵈ`, so that it does not have dimension `d + 1`. -/
theorem page_137_ones (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2)) :
    AffinelyIsomorphic (liftedPile (fun _ : Fin d => 1) f)
      {x : Fin d → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := by
  have h := bijOn_pileTopFace (z := fun _ : Fin d => 1) (fun _ => le_rfl) hf
  have h1 : pileTopFace (fun _ : Fin d => 1) f = liftedPile (fun _ : Fin d => 1) f := by
    rw [pileTopFace, liftedPile]
    congr 2
    ext m
    simp only [labelBox, mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
    exact forall_congr' fun i => by omega
  rw [h1] at h
  simp only [Nat.cast_one] at h
  exact ⟨(LinearMap.fst ℝ (Fin d → ℝ) ℝ).toAffineMap, h⟩

/-- **The numbers of faces of `P̃₄(z₁, z₂, z₃)`** (p. 137 and Exercise 5.5, p. 146) for
`zᵢ ≥ 2`: they are the numbers of vertices, edges, squares and cubes of the pile, increased by `0`,
`12`, `18` and `7`. -/
theorem page_137_faces {z : Fin 3 → ℕ} {f : Fin 3 → ℝ → ℝ} (hz : ∀ i, 2 ≤ z i)
    (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2)) :
    faceCount (liftedPile z f) 0 = (z 0 + 1) * (z 1 + 1) * (z 2 + 1) ∧
    faceCount (liftedPile z f) 1 = z 0 * (z 1 + 1) * (z 2 + 1) + (z 0 + 1) * z 1 * (z 2 + 1) +
      (z 0 + 1) * (z 1 + 1) * z 2 + 12 ∧
    faceCount (liftedPile z f) 2 = z 0 * z 1 * (z 2 + 1) + z 0 * (z 1 + 1) * z 2 +
      (z 0 + 1) * z 1 * z 2 + 18 ∧
    faceCount (liftedPile z f) 3 = z 0 * z 1 * z 2 + 7 := by
  have hz' : ∀ i, 1 ≤ z i := fun i => by
    have := hz i
    omega
  have h0 : (Finset.univ.filter fun i => z i = 1) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun i _ => ?_
    have := hz i
    omega
  have hc : ∀ k, (wideSets z k).card + (Nat.choose 0 k) = Nat.choose 3 k := fun k => by
    have := card_wideSets_add hz' k
    rwa [h0, Finset.card_empty, Fintype.card_fin] at this
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  have c3 := hc 3
  norm_num [Nat.choose] at c0 c1 c2 c3
  have p1 : Finset.powersetCard 1 (Finset.univ : Finset (Fin 3)) = {{0}, {1}, {2}} := by decide
  have p2 : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) = {{0, 1}, {0, 2}, {1, 2}} := by
    decide
  have p3 : Finset.powersetCard 3 (Finset.univ : Finset (Fin 3)) = {{0, 1, 2}} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [faceCount_liftedPile hz' hf]
  · simp [c0, Fin.prod_univ_three]
  · rw [p1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [c0, c1, Fin.prod_univ_three]
    ring
  · rw [p2, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [c1, c2, Fin.prod_univ_three]
    ring
  · rw [p3, Finset.sum_singleton]
    simp [c2, c3, Fin.prod_univ_three]

/-- **The Schlegel diagram of the lifted pile** (p. 137), for every `d`: if `zᵢ ≥ 2` for at least
two indices, then the lifted pile has a Schlegel diagram in `ℝᵈ` based on the facet that projects
onto the box. It has `z₁ ⋯ z_d + 2 d` cells of dimension `d`, and it contains a subcomplex that is
isomorphic to the pile of cubes: there is an order embedding `ψ` of the cells of the pile whose
image is closed under faces, and the cell `ψ C` corresponds to the lower face that projects onto
`C`. -/
theorem page_137_schlegel (hz : ∀ i, 1 ≤ z i)
    (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2)) (hw : ∀ i, ∃ j ≠ i, 2 ≤ z j)
    (hw' : ∃ i, 2 ≤ z i) :
    ∃ D : GeometricPolyhedralComplex (Fin d → ℝ), D.IsSchlegel ∧ D.IsDiagram d ∧
      {C ∈ D.cells | affineDim C = d}.ncard = ∏ i, z i + 2 * d ∧
      ∃ φ : DiagramLattice D ≃o FaceLattice (liftedPile z f), (φ base).1 = pileTopFace z f ∧
        ∃ ψ : (pileOfCubes z).cells ↪o D.cells, IsLowerSet (range ψ) ∧
          ∀ C, IsLowerFace (liftedPile z f) (φ (cellElement (ψ C).2)).1 ∧
            Prod.fst '' (φ (cellElement (ψ C).2)).1 = C.1 := by
  have h := exists_isSchlegel_liftedPile hz hf hw hw'
  rwa [Fintype.card_fin] at h

end LecturesOnPolytopes
