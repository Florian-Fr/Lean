module

public import TopComb.Polytopes.SchlegelDiagrams
public import TopComb.Polytopes.CubeFaceLattice
public import TopComb.Polytopes.Crosspolytopes

/-!
# The Schlegel diagrams of the three-dimensional cube

* `TopComb.Polytopes.not_affinelyIsomorphic_schlegelDiagram_cube`: **the complex of the proper faces
  `G ≠ F` of the cube `[-1, 1]³` is not affinely isomorphic to a Schlegel diagram of the cube**,
  for the facet `F = {x | x₂ = 1}` and every point `y` beyond `F`. The cells of the first complex
  are centrally symmetric, and so are their images under cellwise affine maps. The projections of
  the side facets are trapezoids that are not centrally symmetric.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 5.2 and Exercise 5.8.
-/

@[expose] public section

open Set Convex TopComb.Polytope AffineMap

namespace TopComb.Polytopes

/-- The faces of a cube are centrally symmetric: with `c` the center of the face `C`, the reflection
`x ↦ 2 c - x` maps `C` to itself. -/
theorem exists_reflection_mem_face_cube {n : ℕ} {C : Set (Fin n → ℝ)} (hC : IsFace (cube n) C)
    (hne : C.Nonempty) : ∃ c, ∀ x ∈ C, lineMap x c (2 : ℝ) ∈ C := by
  obtain ⟨F, hF⟩ := (cubeFaceOrderIso n).surjective ⟨C, hC⟩
  have hF0 : F ≠ ⊥ := by
    rintro rfl
    rw [map_bot] at hF
    exact hne.ne_empty (congrArg Subtype.val hF).symm
  obtain ⟨F, rfl⟩ := WithBot.ne_bot_iff_exists.1 hF0
  have h1 : C = F.toSet := (congrArg Subtype.val hF).symm
  rw [h1]
  refine ⟨F.center, fun x hx => ?_⟩
  rw [CubeFace.mem_toSet] at hx ⊢
  have key : ∀ j, lineMap x F.center (2 : ℝ) j = 2 * (F j : ℝ) - x j := fun j => by
    rw [lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    change 2 * ((F j : ℝ) - x j) + x j = _
    ring
  have h2 : ∀ j, F j ≠ 0 → lineMap x F.center (2 : ℝ) j = F j := fun j hj => by
    rw [key, hx.2 j hj]
    ring
  refine ⟨mem_cube.2 fun j => ?_, h2⟩
  by_cases hj : F j = 0
  · rw [key, hj]
    simpa using mem_cube.1 hx.1 j
  · rw [h2 j hj, ← hx.2 j hj]
    exact mem_cube.1 hx.1 j

/-- The coordinate function `x ↦ s x j`. -/
noncomputable def signedCoord (n : ℕ) (s : ℝ) (j : Fin n) : StrongDual ℝ (Fin n → ℝ) :=
  s • ContinuousLinearMap.proj j

@[simp] theorem signedCoord_apply {n : ℕ} (s : ℝ) (j : Fin n) (x : Fin n → ℝ) :
    signedCoord n s j x = s * x j := rfl

theorem signedCoord_le {n : ℕ} {s : ℝ} (hs : s = 1 ∨ s = -1) (j : Fin n) :
    ∀ x ∈ cube n, signedCoord n s j x ≤ 1 := fun x hx => by
  have h := abs_le.1 (mem_cube.1 hx j)
  rcases hs with rfl | rfl <;> rw [signedCoord_apply] <;> linarith

/-- The facets `{x | x j = 1}` and `{x | x j = -1}` of the cube. -/
theorem isFacet_cube {n : ℕ} {s : ℝ} (hs : s = 1 ∨ s = -1) (j : Fin n) :
    IsFacet (cube n) {x ∈ cube n | signedCoord n s j x = 1} := by
  classical
  obtain ⟨σ, hσ0, hσ⟩ : ∃ σ : SignType, σ ≠ 0 ∧ (σ : ℝ) = s := by
    rcases hs with rfl | rfl
    · exact ⟨1, by decide, by simp⟩
    · exact ⟨-1, by decide, by simp⟩
  let F : CubeFace n := fun k => if k = j then σ else 0
  have h1 : {x ∈ cube n | signedCoord n s j x = 1} = F.toSet := by
    ext x
    rw [CubeFace.mem_toSet, mem_ofPred_eq, signedCoord_apply]
    refine and_congr_right fun _ => ⟨fun h k hk => ?_, fun h => ?_⟩
    · have hkj : k = j := by
        by_contra h'
        exact hk (ite_eq_right h')
      subst hkj
      have h2 : F k = σ := ite_eq_left rfl
      rw [h2, hσ]
      rcases hs with rfl | rfl <;> linarith
    · have h2 : F j = σ := ite_eq_left rfl
      have h3 := h j (h2.symm ▸ hσ0)
      rw [h3, h2, hσ]
      rcases hs with rfl | rfl <;> norm_num
  have h2 : F.dim + 1 = n := by
    have h3 : F.free = Finset.univ.erase j := by
      ext k
      rw [CubeFace.mem_free, Finset.mem_erase]
      by_cases hk : k = j
      · simp [F, hk, hσ0]
      · simp [F, hk]
    rw [CubeFace.dim, h3, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    have := j.pos
    omega
  rw [h1]
  have h3 : affineDim F.toSet + 1 = affineDim (cube n) := by
    rw [CubeFace.affineDim_toSet, affineDim_cube, h2]
  exact ⟨F.isFace_toSet, F.toSet_nonempty, fun h => by rw [h] at h3; omega, h3⟩

/-- **The Schlegel diagrams of the cube are not affinely isomorphic to the complex of the faces**
(G. M. Ziegler, *Lectures on Polytopes*, Exercise 5.8), for the facet `F = {x | x₂ = 1}` of the cube
`[-1, 1]³` and every point `y` beyond `F`. -/
theorem not_affinelyIsomorphic_schlegelDiagram_cube {y : Fin 3 → ℝ}
    (hy : IsBeyond (cube 3) {x ∈ cube 3 | signedCoord 3 1 2 x = 1} y) :
    ¬ (deletedFaceComplex (isPolytope_cube 3) (isFacet_cube (.inl rfl) 2)).AffinelyIsomorphic
      (schlegelDiagram (isPolytope_cube 3) (isFacet_cube (.inl rfl) 2) hy) := by
  rintro ⟨f, hf, hb⟩
  have hle := signedCoord_le (n := 3) (.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) 2
  have hF := isFacet_cube (n := 3) (.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) 2
  -- the position of `y`
  have hy2 : 1 < y 2 := by simpa using lt_apply_of_isBeyond hle hF rfl hy
  have hy0 : -1 < y 0 := by
    have h1 := hy.apply_lt (signedCoord_le (.inr rfl) 0) (isFacet_cube (.inr rfl) 0) fun h => by
      have h2 := h ![0, 0, 1] ⟨mem_cube.2 fun j => by fin_cases j <;> simp, by simp⟩
      norm_num at h2
    rw [signedCoord_apply] at h1
    linarith
  -- the facet `x₀ = -1` and its projection
  set G := {x ∈ cube 3 | signedCoord 3 (-1) 0 x = 1} with hG
  have hGmem : ∀ t r : ℝ, |t| ≤ 1 → |r| ≤ 1 → ![-1, t, r] ∈ G := fun t r ht hr =>
    ⟨mem_cube.2 fun j => by fin_cases j <;> simp [ht, hr], by simp⟩
  have hGF := isFacet_cube (n := 3) (.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) 0
  set p := centralProjection (signedCoord 3 1 2) 1 y with hp
  have hD : p '' G ∈
      (schlegelDiagram (isPolytope_cube 3) (isFacet_cube (.inl rfl) 2) hy).cells := by
    refine (mem_cells_schlegelDiagram_iff _ _ hy hle rfl).2
      ⟨G, ⟨hGF.1, hGF.2.1, hGF.2.2.1, ?_⟩, rfl⟩
    intro h
    have h1 := h.subset (hGmem 0 0 (by simp) (by simp))
    have h2 := h1.2
    simp at h2
  -- it is centrally symmetric, as the image of a face of the cube
  obtain ⟨w, hw⟩ : ∃ w, ∀ z ∈ p '' G, lineMap z w (2 : ℝ) ∈ p '' G := by
    obtain ⟨C, hC, hCD⟩ := hb.surjOn hD
    obtain ⟨c, hc⟩ := exists_reflection_mem_face_cube hC.1 hC.2.1
    obtain ⟨A, hA⟩ := hf C hC
    have h1 : p '' G = A '' C := hCD.symm.trans (image_congr hA)
    rw [h1]
    refine ⟨A c, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hc x hx, A.apply_lineMap x c 2⟩
  -- coordinates of the projection
  have hpx : ∀ x ∈ G, ∀ j, p x j = y j + (y 2 - 1) / (y 2 - x 2) * (x j - y j) := by
    intro x hx j
    have h1 : projectionRatio (signedCoord 3 1 2) 1 y x = (y 2 - 1) / (y 2 - x 2) := by
      rw [projectionRatio, signedCoord_apply, signedCoord_apply, one_mul, one_mul,
        ← neg_div_neg_eq, neg_sub, neg_sub]
    rw [hp, centralProjection, h1]
    simp
  have hwj : ∀ (z : Fin 3 → ℝ) j, lineMap z w (2 : ℝ) j = 2 * w j - z j := fun z j => by
    rw [lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hx0 : ∀ x ∈ G, x 0 = -1 := fun x hx => by
    have := hx.2
    rw [signedCoord_apply] at this
    linarith
  have hy1 : y 2 - 1 ≠ 0 := by linarith
  -- the two vertices of the diagram on the edge of `F` and their images
  obtain ⟨g, hg, hg'⟩ := hw _ ⟨_, hGmem (-1) 1 (by simp) (by simp), rfl⟩
  obtain ⟨h, hh, hh'⟩ := hw _ ⟨_, hGmem 1 1 (by simp) (by simp), rfl⟩
  obtain ⟨q, hq, hq'⟩ := hw _ ⟨_, hGmem 0 (-1) (by simp) (by simp), rfl⟩
  have eg0 := (hpx g hg 0).symm.trans ((congrFun hg' 0).trans (hwj _ 0))
  have eg1 := (hpx g hg 1).symm.trans ((congrFun hg' 1).trans (hwj _ 1))
  have eh0 := (hpx h hh 0).symm.trans ((congrFun hh' 0).trans (hwj _ 0))
  have eh1 := (hpx h hh 1).symm.trans ((congrFun hh' 1).trans (hwj _ 1))
  have eq0 := (hpx q hq 0).symm.trans ((congrFun hq' 0).trans (hwj _ 0))
  rw [hpx _ (hGmem _ _ (by simp) (by simp))] at eg0 eg1 eh0 eh1 eq0
  rw [hx0 g hg] at eg0
  rw [hx0 h hh] at eh0
  rw [hx0 q hq] at eq0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, div_self hy1,
    one_mul] at eg0 eg1 eh0 eh1 eq0
  have hq2 := abs_le.1 (mem_cube.1 hq.1 2)
  have hg1 := abs_le.1 (mem_cube.1 hg.1 1)
  have hh1 := abs_le.1 (mem_cube.1 hh.1 1)
  set μ := (y 2 - 1) / (y 2 - g 2)
  set ν := (y 2 - 1) / (y 2 - h 2)
  set ρ := (y 2 - 1) / (y 2 - q 2)
  set τ := (y 2 - 1) / (y 2 - -1)
  have hρ : ρ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hτ : τ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hμν : μ = ν := by
    have h1 : (μ - ν) * (-1 - y 0) = 0 := by linarith
    have h2 := (mul_eq_zero.1 h1).resolve_right (by linarith)
    linarith
  have hμτ : μ ≤ τ := by
    have h1 : 0 ≤ (τ - μ) * (1 + y 0) := by nlinarith
    have h2 := nonneg_of_mul_nonneg_left h1 (by linarith)
    linarith
  have h1 : μ * (h 1 - g 1) = -2 := by
    rw [← hμν] at eh1
    linarith
  have hg2 := abs_le.1 (mem_cube.1 hg.1 2)
  have hμ0 : 0 < μ := div_pos (by linarith) (by linarith)
  nlinarith

end TopComb.Polytopes
