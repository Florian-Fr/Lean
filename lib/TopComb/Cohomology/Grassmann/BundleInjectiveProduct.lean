module

public import TopComb.Cohomology.Grassmann.BundleInjectiveBasic
public import TopComb.Cohomology.Projective.Detection

public section

/-!
# The cohomology of a real projective space, by powers of the antipodal class

The basis over which a real projective bundle satisfies the hypotheses of the Leray–Hirsch
theorem.
-/

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti
open TopComb.Height TopComb.Examples
open TopComb.Postnikov (pull)

namespace TopComb.Geometry.Bundle

/-- The powers `1, a, …, aᵈ` of the antipodal class form a basis of the mod-2 cohomology of the
real projective space of dimension `d`, degree by degree. -/
theorem powers_basis (d p : ℕ) :
    LinearIndependent F (fun _ : Index d p => mono (antipodalClass d) p) ∧
      ⊤ ≤ Submodule.span F (Set.range fun _ : Index d p => mono (antipodalClass d) p) := by
  have hne (hp : p ≤ d) : mono (antipodalClass d) p ≠ 0 := by
    cases p with
    | zero => exact Height.one_ne_zero
    | succ j => exact (antipodal_power_iff d j).2 hp
  refine ⟨(linearIndependent_subsingleton_index_iff _).2 fun i => hne i.property, ?_⟩
  intro x _
  rcases le_or_gt p d with hp | hp
  · have hd : Module.finrank F (H (RP d) p) = 1 := by
      simpa only [ite_eq_left hp] using RealProjectiveSpace.finrank_singularCohomology_of_two_eq_zero
        (N := d) (k := F) (by decide) p
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' (K := F) _ (hne hp)).1 hd x
    rw [← ha]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(), hp⟩, rfl⟩)
  · have := RealProjectiveSpace.subsingleton_singularCohomology_of_lt (N := d) (k := F)
      (.inl (by decide)) R hp
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _

/-- The cohomology of a real projective space is finite-dimensional in every degree. -/
theorem finite_cohomology (d p : ℕ) : Module.Finite F (H (RP d) p) :=
  Module.finite_def.2 (Submodule.fg_def.2
    ⟨_, Set.finite_range _, top_unique (powers_basis d p).2⟩)

end TopComb.Geometry.Bundle
