module

public import TopComb.OrthogonalFrames.Overview

/-!
# Section 13: orthogonal diameters, orthogonal radii and circumscribed cubes

A. Björner, *Topological methods*, the text after Theorem 13.6, pp. 1864–1865: the theorem of Yang,
the theorem of Kakutani, Yamabe and Yujobô, and its consequence for convex bodies.

The sphere `Sᵈ` is the unit sphere `Sphere d` in `ℝᵈ⁺¹`. A diameter is given by one of its endpoints
`x`; the other one is `-x`. Two diameters or radii are orthogonal if the inner product of their
endpoints is zero.
-/

public section

open Set TopComb TopComb.Examples TopComb.OrthogonalFrames
open scoped RealInnerProductSpace

namespace TopologicalMethods

/-- **Yang's theorem** (pp. 1864–1865): for every map `f : S^{dn} → ℝᵈ`, `d ≥ 1`, there are `n`
mutually orthogonal diameters whose `2n` endpoints are mapped to the same point. -/
theorem section_13_yang {d n : ℕ} (hd : 1 ≤ d)
    {f : Sphere (d * n) → EuclideanSpace ℝ (Fin d)} (hf : Continuous f) :
    ∃ x : Fin n → Sphere (d * n), (∀ i j, i ≠ j → ⟪(x i).1, (x j).1⟫ = 0) ∧
      ∃ c, ∀ i, f (x i) = c ∧ f (-x i) = c :=
  let ⟨x, hx, h⟩ := exists_orthogonal_diameters hd hf
  ⟨x, fun _ _ hij => hx.2 hij, h⟩

/-- **The theorem of Kakutani, Yamabe and Yujobô** (p. 1865): for every map `f : Sⁿ → ℝ` there
are `n + 1` mutually orthogonal radii whose endpoints are mapped to the same point. -/
theorem section_13_kakutani_yamabe_yujobo {n : ℕ} {f : Sphere n → ℝ} (hf : Continuous f) :
    ∃ x : Fin (n + 1) → Sphere n, (∀ i j, i ≠ j → ⟪(x i).1, (x j).1⟫ = 0) ∧
      ∃ c, ∀ i, f (x i) = c :=
  let ⟨x, hx, h⟩ := exists_orthonormal_eq hf
  ⟨x, fun _ _ hij => hx.2 hij, f (x 0), fun i => h i 0⟩

/-- **Circumscribed cubes** (p. 1865): every compact convex body `K ⊆ ℝⁿ⁺¹` is contained in an
`(n + 1)`-cube such that every maximal face of the cube touches `K`. The cube is the set of points
whose coordinates in an orthonormal basis `b` lie in intervals `[lᵢ, lᵢ + w]` of one length `w > 0`,
and the maximal faces are the maximal proper nonempty exposed faces. Convexity is not needed. -/
theorem section_13_circumscribed_cube {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hK : IsCompact K) (hi : (interior K).Nonempty) :
    ∃ (b : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))))
      (l : Fin (n + 1) → ℝ) (w : ℝ), 0 < w ∧
        K ⊆ {x | ∀ i, l i ≤ ⟪b i, x⟫ ∧ ⟪b i, x⟫ ≤ l i + w} ∧
        ∀ F, Maximal (fun F => IsExposed ℝ {x | ∀ i, l i ≤ ⟪b i, x⟫ ∧ ⟪b i, x⟫ ≤ l i + w} F ∧
          F.Nonempty ∧ F ≠ {x | ∀ i, l i ≤ ⟪b i, x⟫ ∧ ⟪b i, x⟫ ≤ l i + w}) F →
          (F ∩ K).Nonempty := by
  have hn : K.Nontrivial := by
    by_contra h
    rcases (not_nontrivial_iff.1 h).eq_empty_or_singleton with rfl | ⟨x, rfl⟩
    · simp at hi
    · rw [interior_singleton] at hi
      exact not_nonempty_empty hi
  obtain ⟨b, l, w, -, hw, hsub, h⟩ := exists_circumscribed_cube hK hn.nonempty
  have e : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
  generalize Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = m at b l h hsub e
  subst e
  exact ⟨b, l, w, hw hn, hsub, fun F hF => inter_nonempty_of_maximal_face (hw hn) hsub h hF⟩

/-- **Circumscribed cubes, facets given by coordinates** (p. 1865): `K` has a point with `i`-th
coordinate `lᵢ` and a point with `i`-th coordinate `lᵢ + w`, for each `i`. The set `K` is compact
and not empty; if it is a single point, then `w = 0`. -/
theorem section_13_circumscribed_cube_coordinates {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ (b : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))))
      (l : Fin (n + 1) → ℝ) (w : ℝ), 0 ≤ w ∧ (∀ x ∈ K, ∀ i, ⟪b i, x⟫ ∈ Icc (l i) (l i + w)) ∧
        ∀ i, (∃ x ∈ K, ⟪b i, x⟫ = l i) ∧ ∃ x ∈ K, ⟪b i, x⟫ = l i + w := by
  obtain ⟨b, l, w, hw, -, hsub, h⟩ := exists_circumscribed_cube hK hne
  have e : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
  generalize Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = m at b l h hsub e
  subst e
  exact ⟨b, l, w, hw, hsub, h⟩

end TopologicalMethods
