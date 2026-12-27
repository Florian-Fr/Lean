module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Lecture 0: affine subspaces

G. M. Ziegler, *Lectures on Polytopes*, p. 3: the descriptions of the affine subspaces of `ℝᵈ` by
affine equations, as affine images of coordinate spaces, and as affine hulls of finite sets.
-/

public section

open Set

namespace LecturesOnPolytopes

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- **Affine subspaces** (p. 3). For a nonempty subset `A` of a finite-dimensional real vector space
the following are equivalent: `A` is an affine subspace; `A` is the solution set of finitely many
affine equations; `A` is the image of a space `ℝᵏ` under an affine map; `A` is the affine hull of a
finite set. -/
theorem page_3_affineSubspace {A : Set E} (hne : A.Nonempty) :
    [∃ B : AffineSubspace ℝ E, (B : Set E) = A,
      ∃ (m : ℕ) (a : Fin m → E →ₗ[ℝ] ℝ) (b : Fin m → ℝ), {x | ∀ i, a i x = b i} = A,
      ∃ (k : ℕ) (f : (Fin k → ℝ) →ᵃ[ℝ] E), range f = A,
      ∃ S : Finset E, (affineSpan ℝ (S : Set E) : Set E) = A].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨B, rfl⟩
    obtain ⟨p, hp⟩ := hne
    let e := (Module.finBasis ℝ (E ⧸ B.direction)).equivFun
    refine ⟨_, fun i => LinearMap.proj i ∘ₗ e.toLinearMap ∘ₗ B.direction.mkQ,
      fun i => e (B.direction.mkQ p) i, ?_⟩
    ext x
    have h1 : (∀ i, (LinearMap.proj i ∘ₗ e.toLinearMap ∘ₗ B.direction.mkQ) x =
        e (B.direction.mkQ p) i) ↔ e (B.direction.mkQ x) = e (B.direction.mkQ p) :=
      ⟨fun h => funext h, fun h i => congrFun h i⟩
    rw [mem_ofPred_eq, h1, e.injective.eq_iff, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq]
    exact B.vsub_right_mem_direction_iff_mem hp x
  tfae_have 2 → 1 := by
    rintro ⟨m, a, b, rfl⟩
    obtain ⟨p, hp⟩ := hne
    refine ⟨AffineSubspace.mk' p (⨅ i, LinearMap.ker (a i)), ?_⟩
    ext x
    have hp : ∀ i, a i p = b i := hp
    simp [AffineSubspace.mem_mk', sub_eq_zero, hp]
  tfae_have 1 → 3 := by
    rintro ⟨B, rfl⟩
    obtain ⟨p, hp⟩ := hne
    let e := (Module.finBasis ℝ B.direction).equivFun.symm
    refine ⟨_, (B.direction.subtype ∘ₗ e.toLinearMap).toAffineMap + AffineMap.const ℝ _ p, ?_⟩
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact AffineSubspace.vadd_mem_of_mem_direction (e y).2 hp
    · intro hx
      refine ⟨e.symm ⟨x -ᵥ p, B.vsub_mem_direction hx hp⟩, ?_⟩
      simp
  tfae_have 3 → 1 := by
    rintro ⟨k, f, rfl⟩
    exact ⟨(⊤ : AffineSubspace ℝ (Fin k → ℝ)).map f, by simp⟩
  tfae_have 1 → 4 := by
    rintro ⟨B, rfl⟩
    obtain ⟨t, -, ht, hti⟩ := exists_affineIndependent ℝ E (B : Set E)
    have hfin : t.Finite := (finiteDimensional_iff_setFinite ℝ hti).1 inferInstance
    exact ⟨hfin.toFinset, by rw [hfin.coe_toFinset, ht, AffineSubspace.affineSpan_coe]⟩
  tfae_have 4 → 1 := fun ⟨S, hS⟩ => ⟨_, hS⟩
  tfae_finish

end LecturesOnPolytopes
