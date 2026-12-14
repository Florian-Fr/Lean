module

public import TopComb.Index.Products.Hopf

@[expose] public section

/-!
# Removing a zero-dimensional sphere factor

The map correspondence in Remark 2.6 of arXiv:1902.00935. Restriction to the positive point
of `S⁰` forgets the last generator; multiplying the appropriate coordinates by the coordinate
of `S⁰` extends the map equivariantly to both components.
-/

noncomputable section

open TopComb TopComb.Examples

namespace StiefelBU

private def positiveZeroSphere : Sphere 0 := ⟨EuclideanSpace.single 0 1, by simp⟩

private theorem zeroSphere_coordinate_ne_zero (s : Sphere 0) :
    (s : EuclideanSpace ℝ (Fin 1)) 0 ≠ 0 := by
  intro h
  have hs : (s : EuclideanSpace ℝ (Fin 1)) = 0 := by
    ext i
    obtain rfl : i = 0 := Fin.ext (by have := i.isLt; omega)
    exact h
  have hm := s.property
  simp [hs] at hm

/-- Remark 2.6 of arXiv:1902.00935: removing `S⁰` preserves existence of equivariant maps
without zeros, after forgetting the last generator of the action on the target. -/
theorem remark_2_6_maps {k : ℕ} {ι : Type*} [Fintype ι] (n : Fin k → ℕ)
    (χ : ι → Finset (Fin (k + 1))) :
    (∃ F : (∀ i, Sphere (n i)) × Sphere 0 → ι → ℝ,
      Continuous F ∧ (∀ z, F z ≠ 0) ∧
      (∀ x s i j, F (Function.update x i (-x i), s) j =
        (if i.castSucc ∈ χ j then -1 else 1) * F (x, s) j) ∧
      (∀ x s j, F (x, -s) j =
        (if Fin.last k ∈ χ j then -1 else 1) * F (x, s) j)) ↔
    (∃ f : (∀ i, Sphere (n i)) → ι → ℝ,
      Continuous f ∧ (∀ x, f x ≠ 0) ∧
      ∀ x i j, f (Function.update x i (-x i)) j =
        (if i.castSucc ∈ χ j then -1 else 1) * f x j) := by
  classical
  constructor
  · rintro ⟨F, hF, hne, heq, _⟩
    exact ⟨fun x => F (x, positiveZeroSphere),
      hF.comp (continuous_id.prodMk continuous_const), fun x => hne _,
      fun x i j => heq x positiveZeroSphere i j⟩
  · rintro ⟨f, hf, hne, heq⟩
    let F (z : (∀ i, Sphere (n i)) × Sphere 0) (j : ι) : ℝ :=
      if Fin.last k ∈ χ j then (z.2 : EuclideanSpace ℝ (Fin 1)) 0 * f z.1 j else f z.1 j
    refine ⟨F, ?_, ?_, ?_, ?_⟩
    · refine continuous_pi fun j => ?_
      dsimp only [F]
      split_ifs <;> fun_prop
    · intro z hz
      apply hne z.1
      funext j
      have hj := congrFun hz j
      by_cases h : Fin.last k ∈ χ j
      · simp only [F, h, ↓reduceIte, Pi.zero_apply] at hj
        exact (mul_eq_zero.mp hj).resolve_left (zeroSphere_coordinate_ne_zero z.2)
      · simpa only [F, h, ↓reduceIte, Pi.zero_apply] using hj
    · intro x s i j
      simp only [F, heq]
      split_ifs <;> ring
    · intro x s j
      by_cases h : Fin.last k ∈ χ j
      · simp [F, h, coe_neg_sphere]
      · simp [F, h]

end StiefelBU
