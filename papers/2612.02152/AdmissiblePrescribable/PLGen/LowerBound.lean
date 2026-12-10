module

public import AdmissiblePrescribable.PLTop.GenericCone

@[expose] public section

/-!
# A lower bound for `DimLE`

`finrank_le_of_dimLE`: if an injective affine map sends a nonempty open subset of a
finite-dimensional space `Q` into a set of dimension `≤ k`, then `dim Q ≤ k`. (A generic point of
the open set avoids the finitely many affine subspaces pulled back from the cover.)
-/

noncomputable section

open Set Module

namespace AdmissiblePrescribable.PLGen

variable {Q V : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Pulling back a `DimLE` set along an injective affine map. -/
theorem _root_.AdmissiblePrescribable.DimLE.preimage_affine {S : Set V} {k : ℤ} (hS : DimLE S k) (f : Q →ᵃ[ℝ] V)
    (hf : Function.Injective f) : DimLE (f ⁻¹' S) k := by
  obtain ⟨n, P, hSP, hP⟩ := hS
  refine ⟨n, fun i => (P i).comap f, fun x hx => ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hSP hx)
    exact mem_iUnion.2 ⟨i, by rw [SetLike.mem_coe, AffineSubspace.mem_comap]; exact hi⟩
  · show (finrank ℝ ((P i).comap f).direction : ℤ) ≤ k
    have h1 := Submodule.finrank_mono (AffineSubspace.direction_comap_le f (P i))
    have hinj : Function.Injective f.linear := (AffineMap.linear_injective_iff f).2 hf
    have h2 : finrank ℝ ↥((P i).direction.comap f.linear) ≤ finrank ℝ (P i).direction := by
      have e := (Submodule.equivMapOfInjective _ hinj ((P i).direction.comap f.linear)).finrank_eq
      rw [e]
      exact Submodule.finrank_mono (Submodule.map_comap_le _ _)
    have := hP i
    omega

/-- **Lower bound.** -/
theorem finrank_le_of_dimLE (f : Q →ᵃ[ℝ] V) (hf : Function.Injective f) {O : Set Q}
    (hO : IsOpen O) (hne : O.Nonempty) {S : Set V} (hOS : f '' O ⊆ S) {k : ℤ}
    (hS : DimLE S k) : (finrank ℝ Q : ℤ) ≤ k := by
  by_contra hlt
  push Not at hlt
  have hpre := hS.preimage_affine f hf
  obtain ⟨a, haO, haS⟩ := genericFilter.exists_mem hO hne
    (hpre.eventually_genericFilter_not_mem hlt)
  exact haS (hOS ⟨a, haO, rfl⟩)

end AdmissiblePrescribable.PLGen
