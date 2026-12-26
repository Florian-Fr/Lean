import TopComb.Tverberg.Tverberg

/-!
# The topological Tverberg theorem

`TopComb.Simplex N` is the standard simplex `Δ_N` in `Fin (N + 1) → ℝ`. A face of it is given by
its set of vertices, a `Finset (Fin (N + 1))`, and `TopComb.ImagesMeet f σ` says that the images
under `f` of the faces `σ 0, …, σ (r - 1)` have a common point.
-/

open TopComb

/-- Radon's theorem for continuous maps: a continuous map `Δ₃ → ℝ²` identifies points of two
disjoint faces. -/
example (f : (Fin 4 → ℝ) → Fin 2 → ℝ) (hf : ContinuousOn f (Simplex 3)) :
    ∃ σ : Fin 2 → Finset (Fin 4), (∀ i, (σ i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ :=
  topological_tverberg' Nat.prime_two.isPrimePow (by norm_num) f hf

/-- Four is a prime power: a continuous map `Δ₉ → ℝ²` has four pairwise disjoint faces whose images
have a common point. -/
example (f : (Fin 10 → ℝ) → Fin 2 → ℝ) (hf : ContinuousOn f (Simplex 9)) :
    ∃ σ : Fin 4 → Finset (Fin 10), (∀ i, (σ i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ :=
  topological_tverberg' (by simpa using Nat.prime_two.isPrimePow.pow two_ne_zero)
    (by norm_num) f hf

/-- The complete graph `K₅` is not planar. -/
example : ¬ ∃ f : (Fin 5 → ℝ) → Fin 2 → ℝ,
    ContinuousOn f (Cx.skel (Cx.full 4) 1).space ∧ Set.InjOn f (Cx.skel (Cx.full 4) 1).space :=
  k5_not_planar
