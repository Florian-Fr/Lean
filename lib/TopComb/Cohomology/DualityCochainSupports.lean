module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic

@[expose] public section

/-!
# Splitting cochains along two support conditions

A cochain that vanishes on the intersection of two simplicial subcomplexes
is the sum of two cochains vanishing on the respective subcomplexes. The
construction splits the cochain on the coproduct of simplex generators.
For the small singular complex of two open complements, this gives the
cochains used in the compact-support Mayer–Vietoris boundary calculation.
-/

noncomputable section

open CategoryTheory Limits Simplicial

universe w v u

namespace TopComb

/-- A cochain vanishing on `A ⊓ B` splits into cochains vanishing on `A` and `B`. -/
theorem exists_cochain_decomposition_of_inf {C : Type u} [Category.{v} C] [Preadditive C]
    [HasCoproducts.{w} C] {X : SSet.{w}} {A B : X.Subcomplex} {R M : C}
    {n : ℕ} (φ : (X.chainComplex R).X n ⟶ M)
    (hφ : (SSet.chainComplexMap (A ⊓ B).ι R).f n ≫ φ = 0) :
    ∃ α β : (X.chainComplex R).X n ⟶ M,
      α + β = φ ∧
      (SSet.chainComplexMap A.ι R).f n ≫ α = 0 ∧
      (SSet.chainComplexMap B.ι R).f n ≫ β = 0 := by
  classical
  let α : (X.chainComplex R).X n ⟶ M :=
    Cofan.IsColimit.desc (X.isColimitChainComplexXCofan R n)
      fun σ => if σ ∈ A.obj (Opposite.op (SimplexCategory.mk n)) then 0 else X.ιChainComplex σ ≫ φ
  have hα (σ : X _⦋n⦌) : X.ιChainComplex σ ≫ α =
      if σ ∈ A.obj (Opposite.op (SimplexCategory.mk n)) then 0 else X.ιChainComplex σ ≫ φ :=
    Cofan.IsColimit.fac (X.isColimitChainComplexXCofan R n) _ σ
  refine ⟨α, φ - α, by abel, ?_, ?_⟩
  · apply SSet.chainComplex_hom_ext
    intro σ
    rw [SSet.ι_chainComplexMap_f_assoc, comp_zero, hα]
    exact ite_eq_left σ.property
  · apply SSet.chainComplex_hom_ext
    intro σ
    rw [SSet.ι_chainComplexMap_f_assoc, comp_zero, Preadditive.comp_sub, hα]
    by_cases hσ : (B.ι.app (Opposite.op (SimplexCategory.mk n))) σ ∈ A.obj (Opposite.op (SimplexCategory.mk n))
    · let τ : (A ⊓ B).toSSet _⦋n⦌ := ⟨σ.val, hσ, σ.property⟩
      have hφσ : X.ιChainComplex ((B.ι.app (Opposite.op (SimplexCategory.mk n))) σ) ≫ φ = 0 := by
        change X.ιChainComplex (((A ⊓ B).ι.app (Opposite.op (SimplexCategory.mk n))) τ) ≫ φ = 0
        rw [← SSet.ι_chainComplexMap_f_assoc, hφ, comp_zero]
      rw [ite_eq_left hσ, hφσ, sub_zero]
    · rw [ite_eq_right hσ, sub_self]

/-- When the decomposed cochain is a cocycle, the coboundary of its first
summand vanishes on the union. This is the cocycle used to compute the
Mayer–Vietoris boundary for the two supports. -/
theorem exists_cocycle_decomposition_of_inf {C : Type u} [Category.{v} C] [Preadditive C]
    [HasCoproducts.{w} C] {X : SSet.{w}} {A B : X.Subcomplex} {R M : C}
    {n : ℕ} (φ : (X.chainComplex R).X n ⟶ M)
    (hφ : (SSet.chainComplexMap (A ⊓ B).ι R).f n ≫ φ = 0)
    (hclosed : (X.chainComplex R).d (n + 1) n ≫ φ = 0) :
    ∃ α β : (X.chainComplex R).X n ⟶ M,
      α + β = φ ∧
      (SSet.chainComplexMap A.ι R).f n ≫ α = 0 ∧
      (SSet.chainComplexMap B.ι R).f n ≫ β = 0 ∧
      (SSet.chainComplexMap (A ⊔ B).ι R).f (n + 1) ≫ (X.chainComplex R).d (n + 1) n ≫ α = 0 := by
  obtain ⟨α, β, hab, ha, hb⟩ := exists_cochain_decomposition_of_inf φ hφ
  refine ⟨α, β, hab, ha, hb, ?_⟩
  have hdA : (SSet.chainComplexMap A.ι R).f (n + 1) ≫ (X.chainComplex R).d (n + 1) n ≫ α = 0 := by
    rw [HomologicalComplex.Hom.comm_assoc, ha, comp_zero]
  have hdB : (SSet.chainComplexMap B.ι R).f (n + 1) ≫ (X.chainComplex R).d (n + 1) n ≫ α = 0 := by
    have hβ : (SSet.chainComplexMap B.ι R).f (n + 1) ≫ (X.chainComplex R).d (n + 1) n ≫ β = 0 := by
      rw [HomologicalComplex.Hom.comm_assoc, hb, comp_zero]
    have hφ' := congrArg ((SSet.chainComplexMap B.ι R).f (n + 1) ≫ (X.chainComplex R).d (n + 1) n ≫ ·)
      hab
    rw [Preadditive.comp_add, Preadditive.comp_add, hβ, add_zero, hclosed, comp_zero] at hφ'
    exact hφ'
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [SSet.ι_chainComplexMap_f_assoc, comp_zero]
  rcases (show σ.val ∈ A.obj (Opposite.op (SimplexCategory.mk (n + 1))) ∪
      B.obj (Opposite.op (SimplexCategory.mk (n + 1))) from σ.property) with hσ | hσ
  · let τ : A.toSSet _⦋n + 1⦌ := ⟨σ.val, hσ⟩
    change X.ιChainComplex (A.ι.app _ τ) ≫ (X.chainComplex R).d (n + 1) n ≫ α = 0
    rw [← SSet.ι_chainComplexMap_f_assoc, hdA, comp_zero]
  · let τ : B.toSSet _⦋n + 1⦌ := ⟨σ.val, hσ⟩
    change X.ιChainComplex (B.ι.app _ τ) ≫ (X.chainComplex R).d (n + 1) n ≫ α = 0
    rw [← SSet.ι_chainComplexMap_f_assoc, hdB, comp_zero]

end TopComb
