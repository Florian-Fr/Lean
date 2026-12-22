module

public import TopComb.EquivariantHomotopy.TorusWeights
import TauCeti.RepresentationTheory.Compact.Invariants

/-!
# Counting weights by fixed spaces

For tom Dieck II(5.16). Averaging the complex character over a closed subgroup
counts precisely the weights whose kernels contain that subgroup. The count is the
real dimension of the fixed space, with the two conjugate weights of a rotation
plane contributing two.
-/

@[expose] public section

noncomputable section

namespace TopComb.TorusWeights

open MeasureTheory TauCeti
open scoped Classical

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The real dimension of the subspace fixed by a subgroup. -/
def fixedDim {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (π : ContRepresentation ℝ G V) (H : Subgroup G) : ℕ :=
  Module.finrank ℝ (π.restrict H.subtype).invariants

private theorem integral_weight (χ : G →ₜ* Circle) (H : Subgroup G)
    [CompactSpace H] [MeasurableSpace H] [BorelSpace H] :
    (∫ g : H, (χ g : ℂ) ∂haarProb H) =
      if H ≤ χ.toMonoidHom.ker then (1 : ℂ) else 0 := by
  split_ifs with h
  · have h1 (g : H) : χ g = 1 := h g.property
    simp [h1]
  · obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp (show ¬ (H : Set G) ⊆ χ.toMonoidHom.ker from h)
    let t : H := ⟨x, hx⟩
    have hne : (χ t : ℂ) ≠ 1 := fun he => hx' (Circle.coe_injective he)
    have hh := integral_mul_left_eq_self (μ := haarProb H) (fun g : H => (χ g : ℂ)) t
    simp only [Subgroup.coe_mul, map_mul, Circle.coe_mul, integral_const_mul] at hh
    by_contra hzero
    exact hne ((mul_eq_right₀ hzero).mp hh)

variable [CompactSpace G] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]

/-- The weights trivial on a closed subgroup count the real dimension of its
fixed space. The statement only needs a character expansion. -/
theorem fixedDim_eq_card (π : ContRepresentation ℝ G V) (hπ : Continuous π)
    (χ : ι → G →ₜ* Circle)
    (hχ : ∀ g, (π.toRepresentation.character g : ℂ) = ∑ i, (χ i g : ℂ))
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    fixedDim π H = (Finset.univ.filter fun i => H ≤ (χ i).toMonoidHom.ker).card := by
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  let ρ := π.restrict H.subtype
  have hρ : Continuous ρ := hπ.comp continuous_subtype_val
  have hf (g : H) : ((ρ.character hρ g : ℝ) : ℂ) = ∑ i, (χ i g : ℂ) := by
    rw [ContRepresentation.coe_character]
    exact hχ g
  apply Nat.cast_injective (R := ℂ)
  calc
    (fixedDim π H : ℂ) = ↑(∫ g : H, ρ.character hρ g ∂haarProb H) := by
      rw [ContRepresentation.integral_character_eq_finrank_invariants, Complex.ofReal_natCast]
      rfl
    _ = ∑ i, ∫ g : H, (χ i g : ℂ) ∂haarProb H := by
      rw [← integral_complex_ofReal, ← integral_finsetSum]
      · exact integral_congr_ae (Filter.Eventually.of_forall hf)
      · intro i _
        exact (continuous_subtype_val.comp ((χ i).continuous.comp continuous_subtype_val)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    _ = _ := by
      simp only [integral_weight, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

end TopComb.TorusWeights
