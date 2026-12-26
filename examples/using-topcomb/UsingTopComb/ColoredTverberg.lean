import TopComb.ColoredTverberg.Main

/-!
# The optimal colored Tverberg theorem

Let `r` be a prime and color the vertices of the simplex `Δ_N`, `N ≥ (r - 1)(d + 1)`, with at most
`r - 1` vertices of each color. Then every continuous map `Δ_N → ℝᵈ` has `r` pairwise disjoint
faces, each with vertices of different colors, whose images have a common point (Blagojević,
Matschke, Ziegler). `TopComb.optimal_colored_tverberg` asks for the map only on the complex of these
rainbow faces, and `TopComb.optimal_colored_tverberg_simplex` is the form for the whole simplex.

For the affine map that sends the vertices to given points, this is a statement on finite point
sets.
-/

open TopComb

/-- Seven points in the plane, two red, two blue, two green and one yellow, can be divided into
three sets without two points of the same color whose convex hulls have a common point. -/
example (p : Fin 7 → Fin 2 → ℝ) (color : Fin 7 → Fin 4) (h : color = ![0, 0, 1, 1, 2, 2, 3]) :
    ∃ σ : Fin 3 → Finset (Fin 7), (∀ i, Set.InjOn color (σ i)) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧
      (⋂ i, convexHull ℝ (p '' (σ i : Set (Fin 7)))).Nonempty := by
  -- the affine map `Δ₆ → ℝ²` with the vertices `p 0, …, p 6`
  let f : (Fin 7 → ℝ) → Fin 2 → ℝ := fun x => ∑ v, x v • p v
  obtain ⟨σ, hσ, hdisj, y, hy⟩ := optimal_colored_tverberg_simplex (r := 3) (d := 2) (N := 6)
    Nat.prime_three (by norm_num) color (by subst h; decide) f (by fun_prop)
  refine ⟨σ, fun i => (hσ i).2, hdisj, y, Set.mem_iInter.2 fun i => ?_⟩
  -- a point of the face `σ i` is a convex combination of its vertices
  obtain ⟨x, ⟨hx, hsupp⟩, rfl⟩ := hy i
  have hzero : ∀ v ∉ σ i, x v = 0 := fun v hv => by
    by_contra hne
    exact hv (hsupp (by simpa [supp] using hne))
  have hsum : ∑ v ∈ σ i, x v = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hzero v hv]
    exact hx.2
  have hf : f x = ∑ v ∈ σ i, x v • p v :=
    (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by rw [hzero v hv, zero_smul]).symm
  rw [hf]
  exact (convex_convexHull ℝ _).sum_mem (fun v _ => hx.1 v) hsum
    fun v hv => subset_convexHull ℝ _ (Set.mem_image_of_mem p hv)
