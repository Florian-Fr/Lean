module

public import TopComb.EquivariantDiagonal.GradedComplex
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Chain homotopies over a field

A chain map between nonnegatively graded chain complexes of vector spaces over the field with two
elements that maps every cycle to a boundary is chain homotopic to zero. The theorem
`TopComb.EquivariantDiagonal.GradedComplex.exists_nullHomotopy` contains the version for a skeleton:
there is a map `h` of degree one such that `∂h + h∂ = φ` holds in every degree in which the images
of all cycles are boundaries.
-/

@[expose] public section

noncomputable section

namespace TopComb.EquivariantDiagonal

set_option backward.isDefEq.respectTransparency false

universe u v

variable {A : Type u} {B : Type v} [AddCommGroup A] [Module 𝔽₂ A] [AddCommGroup B] [Module 𝔽₂ B]

namespace GradedComplex

variable (C : GradedComplex A) (E : GradedComplex B)

variable {C} in
/-- Linear maps out of the complex agree if they agree on homogeneous chains. -/
theorem hom_ext {f g : A →ₗ[𝔽₂] B} (h : ∀ q, ∀ x ∈ C.gr q, f x = g x) (x : A) : f x = g x := by
  have h1 : ⨆ q, C.gr q ≤ LinearMap.eqLocus f g := iSup_le fun q x hx ↦ h q x hx
  rw [C.iSup_gr] at h1
  exact h1 Submodule.mem_top

/-- The linear map with given values on the parts of the grading. -/
def glue (F : ℕ → A →ₗ[𝔽₂] B) : A →ₗ[𝔽₂] B :=
  DirectSum.toModule 𝔽₂ ℕ B (fun q ↦ F q ∘ₗ (C.gr q).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap C.gr) C.internal).symm.toLinearMap

theorem glue_of_mem (F : ℕ → A →ₗ[𝔽₂] B) {q : ℕ} {x : A} (hx : x ∈ C.gr q) :
    C.glue F x = F q x := by
  change DirectSum.toModule 𝔽₂ ℕ B (fun q ↦ F q ∘ₗ (C.gr q).subtype)
    ((LinearEquiv.ofBijective (DirectSum.coeLinearMap C.gr) C.internal).symm
      (⟨x, hx⟩ : C.gr q)) = F q x
  rw [gradedPrj_symm, DirectSum.toModule_lof]
  rfl

theorem gradedPrj_d (q : ℕ) (x : A) :
    gradedPrj C.internal q (C.d x) = C.d (gradedPrj C.internal (q + 1) x) := by
  refine hom_ext (C := C) (f := gradedPrj C.internal q ∘ₗ C.d)
    (g := C.d ∘ₗ gradedPrj C.internal (q + 1)) (fun p y hy ↦ ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  cases p with
  | zero =>
    rw [C.d_zero y hy, map_zero, gradedPrj_of_mem_ne _ (Nat.succ_ne_zero q).symm hy, map_zero]
  | succ p =>
    rcases eq_or_ne p q with rfl | hp
    · rw [gradedPrj_of_mem _ hy, gradedPrj_of_mem _ (C.d_mem p y hy)]
    · rw [gradedPrj_of_mem_ne _ (by omega) hy, gradedPrj_of_mem_ne _ hp (C.d_mem p y hy), map_zero]

/-- There is a linear map `τ` of degree one with `∂τ∂ = ∂`. -/
theorem exists_pseudoInverse : ∃ τ : A →ₗ[𝔽₂] A,
    (∀ q, ∀ x ∈ C.gr q, τ x ∈ C.gr (q + 1)) ∧ ∀ x, C.d (τ (C.d x)) = C.d x := by
  obtain ⟨σ, hσ⟩ := C.d.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 C.d.surjective_rangeRestrict)
  obtain ⟨τ, hτ⟩ := σ.exists_extend
  have h1 : ∀ x, C.d (τ (C.d x)) = C.d x := fun x ↦ by
    have h2 : τ (C.d x) = σ (C.d.rangeRestrict x) :=
      LinearMap.congr_fun hτ (C.d.rangeRestrict x)
    rw [h2]
    exact congrArg Subtype.val (LinearMap.congr_fun hσ (C.d.rangeRestrict x))
  refine ⟨C.glue fun q ↦ gradedPrj C.internal (q + 1) ∘ₗ τ, fun q x hx ↦ ?_, ?_⟩
  · rw [glue_of_mem C _ hx]
    exact gradedPrj_mem _ _ _
  · refine hom_ext (C := C) (f := C.d ∘ₗ C.glue (fun q ↦ gradedPrj C.internal (q + 1) ∘ₗ τ) ∘ₗ C.d)
      (g := C.d) fun q x hx ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    cases q with
    | zero => rw [C.d_zero x hx, map_zero, map_zero]
    | succ q =>
      rw [glue_of_mem C _ (C.d_mem q x hx), LinearMap.comp_apply, ← gradedPrj_d, h1,
        gradedPrj_of_mem _ (C.d_mem q x hx)]

variable {C E}

/-- **Chain homotopies over a field.** Let `φ` be a chain map. There is a map `h` of degree one such
that `∂h + h∂ = φ` holds in every degree `q` in which `φ` maps all cycles to boundaries. -/
theorem exists_nullHomotopy {φ : A →ₗ[𝔽₂] B} (hm : ∀ q, ∀ x ∈ C.gr q, φ x ∈ E.gr q)
    (hc : ∀ x, φ (C.d x) = E.d (φ x)) :
    ∃ h : A →ₗ[𝔽₂] B, (∀ q, ∀ x ∈ C.gr q, h x ∈ E.gr (q + 1)) ∧
      ∀ q, (∀ x ∈ C.gr q, C.d x = 0 → ∃ y, E.d y = φ x) →
        ∀ x ∈ C.gr q, E.d (h x) + h (C.d x) = φ x := by
  obtain ⟨σ, hσ1, hσ⟩ := C.exists_pseudoInverse
  obtain ⟨τ, hτ1, hτ⟩ := E.exists_pseudoInverse
  have hds : ∀ q, ∀ x ∈ C.gr q, C.d (σ x) ∈ C.gr q := fun q x hx ↦ C.d_mem q _ (hσ1 q x hx)
  have hsd : ∀ q, ∀ x ∈ C.gr q, σ (C.d x) ∈ C.gr q := fun q x hx ↦ by
    cases q with
    | zero => rw [C.d_zero x hx, map_zero]; exact Submodule.zero_mem _
    | succ q => exact hσ1 q _ (C.d_mem q x hx)
  let P : A →ₗ[𝔽₂] A := LinearMap.id + σ ∘ₗ C.d
  let R : A →ₗ[𝔽₂] A := C.d ∘ₗ σ
  have hP : ∀ x, P x = x + σ (C.d x) := fun _ ↦ rfl
  have hR : ∀ x, R x = C.d (σ x) := fun _ ↦ rfl
  have hdP : ∀ x, C.d (P x) = 0 := fun x ↦ by rw [hP, map_add, hσ, add_self_zero]
  let H : A →ₗ[𝔽₂] B := (φ ∘ₗ σ ∘ₗ R + τ ∘ₗ φ ∘ₗ (LinearMap.id + R)) ∘ₗ P
  have hH : ∀ x, H x = φ (σ (R (P x))) + τ (φ (P x + R (P x))) := fun _ ↦ rfl
  have hPm : ∀ q, ∀ x ∈ C.gr q, P x ∈ C.gr q := fun q x hx ↦
    Submodule.add_mem _ hx (hsd q x hx)
  refine ⟨H, fun q x hx ↦ ?_, fun q h x hx ↦ ?_⟩
  · have h1 := hPm q x hx
    rw [hH]
    exact Submodule.add_mem _ (hm _ _ (hσ1 q _ (hds q _ h1)))
      (hτ1 q _ (hm q _ (Submodule.add_mem _ h1 (hds q _ h1))))
  · have h1 := hPm q x hx
    obtain ⟨y, hy⟩ : ∃ y, E.d y = φ (P x + R (P x)) :=
      h _ (Submodule.add_mem _ h1 (hds q _ h1)) (by rw [map_add, hdP, hR, C.d_d, add_zero])
    have h2 : E.d (H x) = φ (P x) := by
      rw [hH, map_add, ← hc, hR, hσ, ← hR, ← hy, hτ, hy, map_add, add_left_comm, add_self_zero,
        add_zero]
    have h3 : P (C.d x) = C.d x := by rw [hP, C.d_d, map_zero, add_zero]
    have h4 : R (C.d x) = C.d x := by rw [hR, hσ]
    rw [h2, hH, h3, h4, add_self_zero, map_zero, map_zero, add_zero, ← map_add, hP, add_assoc,
      add_self_zero, add_zero]

end GradedComplex

end TopComb.EquivariantDiagonal
