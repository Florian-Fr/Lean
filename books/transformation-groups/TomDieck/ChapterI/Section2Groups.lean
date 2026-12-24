module

public import TopComb.LieGroups.AbelianSplitting.Basic
public import TopComb.LieGroups.AbelianSplitting.LowDimensional
public import TopComb.LieGroups.AbelianSplitting.IrreducibleRepresentations

/-!
# Chapter I, Section 2: low-dimensional classical groups, compact abelian Lie groups

The isomorphisms of (2.4) and the real representations of (2.7) in T. tom Dieck, *Transformation
Groups*, Chapter I, Section 2 (pp. 11–13). The symplectic group `Sp(n)` is the group
`TopComb.compactSymplecticGroup n` of the unitary `2n × 2n` matrices `A` with `Aᵗ J A = J`.
-/

@[expose] public section

open Matrix TopComb

open scoped ContDiff Manifold Quaternion

namespace TomDieck

/-- **Display I.(2.4)**, `Sp(1) = SU(2) ≅ S³` (p. 11). A matrix `A ∈ U(2)` satisfies `Aᵗ J A = J`
exactly if `det A = 1`; hence `Sp(1)` and `SU(2)` are isomorphic topological groups (the rows and
columns are indexed by `1 + 1` and by `2`). Both are isomorphic to the group of quaternions of norm
one, whose elements are the points of the unit sphere `S³` of `ℍ`. -/
theorem display_I_2_4_symplectic :
    (∀ A : unitaryGroup (Fin 1 ⊕ Fin 1) ℂ, A.1ᵀ * J (Fin 1) ℂ * A.1 = J (Fin 1) ℂ ↔ A.1.det = 1) ∧
      Nonempty (compactSymplecticGroup 1 ≃ₜ* specialUnitaryGroup (Fin 2) ℂ) ∧
      Nonempty (specialUnitaryGroup (Fin 2) ℂ ≃ₜ* unitary ℍ[ℝ]) ∧
      (∀ q : ℍ[ℝ], q ∈ unitary ℍ[ℝ] ↔ ‖q‖ = 1) :=
  ⟨fun _ => mem_compactSymplecticGroup_one_iff, ⟨compactSymplecticOneEquiv⟩,
    ⟨Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm⟩, fun q => by
      rw [Quaternion.mem_unitary_iff_mem_sphere_zero_one, mem_sphere_zero_iff_norm]⟩

/-- **Display I.(2.4)**, `U(1) ≅ SO(2) ≅ S¹` (p. 11). The groups `U(1)` and `SO(2)` are isomorphic,
as topological groups, to the circle group of complex numbers of absolute value one. The first
isomorphism is the determinant, the inverse of the second sends `z = a + b i` to the rotation
`(a, -b; b, a)`. -/
theorem display_I_2_4_circle :
    (∃ e : unitaryGroup (Fin 1) ℂ ≃ₜ* Circle, ∀ A, (e A : ℂ) = A.1.det) ∧
      ∃ e : Circle ≃ₜ* specialOrthogonalGroup (Fin 2) ℝ, ∀ z,
        (e z : Matrix (Fin 2) (Fin 2) ℝ) = !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re] :=
  ⟨⟨UnitaryGroup.detCircleEquivOfUnique (Fin 1), fun _ => by simp⟩,
    circleSpecialOrthogonalEquiv, coe_circleSpecialOrthogonalEquiv⟩

/-- **Display I.(2.4)**, compact abelian Lie groups (p. 12). A compact abelian Lie group is
isomorphic, as a topological group, to the direct product of a torus `(S¹)ᵏ` and a finite (discrete)
abelian group. -/
theorem display_I_2_4_abelian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {A : Type*} [CommGroup A] [TopologicalSpace A] [ChartedSpace H A] [LieGroup I ∞ A]
    [CompactSpace A] :
    ∃ (k : ℕ) (F : Subgroup A), Finite F ∧ DiscreteTopology F ∧
      Nonempty (A ≃ₜ* (Fin k → Circle) × F) := by
  have : IsTopologicalGroup A := topologicalGroup_of_lieGroup I ∞
  obtain ⟨k, F, h1, h2, Φ, -⟩ :=
    exists_continuousMulEquiv_pi_circle_prod_finite (isFiniteDimRealLieGroup_of_lieGroup I (G := A))
  exact ⟨k, F, h1, h2, ⟨Φ⟩⟩

/-- **Display I.(2.7)**, real representations of compact abelian Lie groups (p. 13). Let `V` be a
finite-dimensional real representation of a compact abelian group `G`. Then `V` is the direct sum
of finitely many irreducible subrepresentations `W i`, and each `W i` is one of the following:

* `dim W i = 1`, and `g ∈ G` acts on `W i ≅ ℝ` as the multiplication by `ε(g)`, for a continuous
  homomorphism `ε : G → {1, -1}`;
* `dim W i = 2`, and `g ∈ G` acts on `W i ≅ ℂ` as the multiplication by the complex number `χ(g)`,
  for a continuous homomorphism `χ` from `G` to the circle group `U(1) ≅ SO(2)`. In particular
  `W i` is the restriction of a complex representation. -/
theorem display_I_2_7_real {G V : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (π : ContRepresentation ℝ G V) (hπ : Continuous π) :
    ∃ (n : ℕ) (W : Fin n → Subrepresentation π.toRepresentation),
      (∀ i, (W i).toRepresentation.IsIrreducible) ∧
        (DirectSum.IsInternal fun i => (W i).toSubmodule) ∧
        ∀ i, (Module.finrank ℝ (W i).toSubmodule = 1 ∧
            ∃ (e : (W i).toSubmodule ≃L[ℝ] ℝ) (ε : G →ₜ* ℤˣ),
              ∀ g w, e ((W i).toRepresentation g w) = ((ε g : ℤ) : ℝ) * e w) ∨
          (Module.finrank ℝ (W i).toSubmodule = 2 ∧
            ∃ (e : (W i).toSubmodule ≃L[ℝ] ℂ) (χ : G →ₜ* Circle),
              ∀ g w, e ((W i).toRepresentation g w) = (χ g : ℂ) * e w) := by
  obtain ⟨n, W, hirr, hint⟩ := exists_isInternal_isIrreducible π hπ
  refine ⟨n, W, hirr, hint, fun i => ?_⟩
  let σ := π.subrepresentation (W i).toSubmodule fun g _ hv => (W i).apply_mem_toSubmodule g hv
  have hσ : ∀ g w, σ g w = (W i).toRepresentation g w := fun g w =>
    Subtype.ext (ContRepresentation.coe_subrepresentation_apply g w)
  have h := exists_real_sign_or_circle_character σ
    (ContRepresentation.continuous_subrepresentation hπ) (by
      rw [Subrepresentation.toRepresentation_subrepresentation_toSubmodule]
      exact hirr i)
  simpa only [hσ] using h

/-- **Display I.(2.7)**, irreducible real representations (p. 13): an irreducible real
representation of a compact abelian group is one- or two-dimensional. -/
theorem display_I_2_7_irreducible {G V : Type*} [CommGroup G] [TopologicalSpace G]
    [CompactSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (π : ContRepresentation ℝ G V) (hπ : Continuous π) (hirr : π.toRepresentation.IsIrreducible) :
    Module.finrank ℝ V = 1 ∨ Module.finrank ℝ V = 2 :=
  (exists_real_sign_or_circle_character π hπ hirr).imp And.left And.left

end TomDieck
