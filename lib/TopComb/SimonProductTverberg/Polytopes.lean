module

public import TopComb.SimonProductTverberg.Dimensions
public import TopComb.PolytopeTverberg.SimplexMap

@[expose] public section

/-!
# Transfer of rectangular Tverberg families to arbitrary polytopes

Simon, arXiv:2608.02979v2, Section 1.2. The transfer uses the stronger point-grid
conclusion, not just intersections of images of products of faces. The chosen point in
each factor and each part is the same for all grid tuples using that part.
-/

noncomputable section

open Set

namespace TopComb.SimonProductTverberg

variable {k d : ℕ} {n : Fin k → ℕ} {A : Fin k → Type}
  {E : Fin k → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)] {P : ∀ i, Set (E i)}

/-- Any point-grid coincidence theorem on products of simplices gives a rectangular
Tverberg theorem on products of arbitrary nonempty polytopes of at least those dimensions. -/
theorem exists_polytope_family
    (h : ∀ f : Ambient n → Fin d → ℝ, ContinuousOn f (simplexProduct n) →
      HasPoints (A := A) f)
    (hP : ∀ i, Convex.IsPolytope (P i)) (hne : ∀ i, (P i).Nonempty)
    (hn : ∀ i, n i ≤ Convex.affineDim (P i))
    {f : (∀ i, E i) → Fin d → ℝ} (hf : ContinuousOn f {x | ∀ i, x i ∈ P i}) :
    ∃ F : ∀ i, A i → Set (E i),
      (∀ i a, Convex.IsFace (P i) (F i a)) ∧
      (∀ i a b, a ≠ b → Disjoint (F i a) (F i b)) ∧
      ∃ y, ∀ a : (∀ i, A i), y ∈ f '' {x | ∀ i, x i ∈ F i (a i)} := by
  choose g hgc hgP hgd using fun i =>
    PolytopeTverberg.exists_simplexMap (hP i) (hne i) (hn i)
  let G (x : Ambient n) : ∀ i, E i := fun i => g i (x i)
  have hG : ContinuousOn G (simplexProduct n) := continuousOn_pi.2 fun i =>
    (hgc i).comp (continuous_apply i).continuousOn (fun _ hx => hx i)
  have hmap : MapsTo G (simplexProduct n) {x | ∀ i, x i ∈ P i} :=
    fun _ hx i => hgP i (hx i)
  obtain ⟨x, hx, hd, y, hy⟩ := h (f ∘ G) (hf.comp hG hmap)
  exact ⟨fun i a => Convex.minimalFace (P i) (g i (x i a)),
    fun i a => Convex.isFace_minimalFace (hP i) (hgP i (hx i a)),
    fun i a b hab => hgd i _ (hx i a) _ (hx i b) (hd i a b hab),
    y, fun a => ⟨G (fun i => x i (a i)), fun i => Convex.mem_minimalFace _ _, hy a⟩⟩

/-- The binary coefficient criterion gives rectangular families of individual faces of the
polytope factors (not unions of their faces). -/
theorem BinaryCriterion.polytope_family {m : Fin k → ℕ}
    (h : BinaryCriterion m d)
    (hP : ∀ i, Convex.IsPolytope (P i)) (hne : ∀ i, (P i).Nonempty)
    (hn : ∀ i, m i + 1 ≤ Convex.affineDim (P i))
    {f : (∀ i, E i) → Fin d → ℝ} (hf : ContinuousOn f {x | ∀ i, x i ∈ P i}) :
    ∃ F : ∀ i, ZMod 2 → Set (E i),
      (∀ i a, Convex.IsFace (P i) (F i a)) ∧
      (∀ i a b, a ≠ b → Disjoint (F i a) (F i b)) ∧
      ∃ y, ∀ a : Fin k → ZMod 2, y ∈ f '' {x | ∀ i, x i ∈ F i (a i)} :=
  exists_polytope_family (exists_points_binary_of_not_mem h) hP hne hn hf

end TopComb.SimonProductTverberg
