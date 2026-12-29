module

public import TopComb.TopologicalPach.CriterionAssembly
public import TopComb.TopologicalPach.ManifoldSphereCertificate

/-! # The sharp Pach lower bound for S² × S²

Every continuous map from the join of five n-point sets to the product of two
two-spheres has a Pach family of size at least c (log n)^(1/3) in each color.
The constant is chosen before n and the map. The proof constructs the supported
singular intersection data and discharges the coboundary criterion; no geometric
certificate or unproved manifold theorem is assumed.
-/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open Finset Real

/-- The sharp logarithmic lower bound for S² × S², with equal-sized color classes
and an actual point common to the images of all original transversal simplices. -/
theorem sphereProduct_sharp_pach_equal :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n]
      (f : C((complex 4 n).Realization, SphereProduct)),
      ∃ (p : SphereProduct) (s : ℕ), c * (log n) ^ (3 : ℝ)⁻¹ ≤ s ∧
        ∃ P : Fin 5 → Finset (Fin n), (∀ i, #(P i) = s) ∧
          ∀ a : Fin 5 → Fin n, (∀ i, a i ∈ P i) →
            ∃ x, x.val.support ⊆ transversal a ∧ f x = p := by
  obtain ⟨μ, hμ, hcertificate⟩ := sphereProduct_dense_coboundary_of_small_lower
  exact sharp_pach_of_low_face_coboundary (d := 4) (by norm_num) hμ hμ hcertificate

/-- Every continuous map from the colorful four-dimensional join to S² × S²
has a topological Pach family with the nonspherical logarithmic exponent 1/3. -/
theorem sphereProduct_sharp_pach :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n]
      (f : C((complex 4 n).Realization, SphereProduct)),
      ∃ (p : SphereProduct) (P : Fin 5 → Finset (Fin n)),
        (∀ i, c * (log n) ^ (3 : ℝ)⁻¹ ≤ #(P i)) ∧
          ∀ a : Fin 5 → Fin n, (∀ i, a i ∈ P i) →
            ∃ x, x.val.support ⊆ transversal a ∧ f x = p := by
  obtain ⟨c, hc, h⟩ := sphereProduct_sharp_pach_equal
  refine ⟨c, hc, fun n _ f => ?_⟩
  obtain ⟨p, s, hs, P, hP, hhit⟩ := h n f
  exact ⟨p, P, fun i => by simpa [hP i] using hs, hhit⟩

end TopComb.TopologicalPach
