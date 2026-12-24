module

public import TopComb.GCW.PrescribedFixedDegree.Degree

/-!
# Section III.4: Exercise (4.45).4

T. tom Dieck, *Transformation Groups*, p. 209, Exercise 4 of (4.45): for a finite group `G`, `n > 1`
and an integer `k` prime to `|G|` there is a finite-dimensional `G`-complex `X ≃ S^n ≃ X^G` with
free action on `X ∖ X^G` for which `X^G ⊂ X` has degree `k`.

**Setting.** `G` is a nontrivial finite group: for `|G| = 1` one has `X^G = X`, and the degree is
`±1`. The dimension `n > 1` is written `n = m + 2`. The free `ℤG`-modules `F₁`, `F₂` are the modules
of finitely supported functions on sets `J₁`, `J₂` with values in `ℤG`; these sets are countable
and in general not finite. The complex `X` has dimension at most `n + 1`, and `X^G` is homeomorphic
to `S^n`. The degree of `X^G ⊂ X` is the degree of the self-map `f⁻¹ ∘ h` of `S^n`, for a homotopy
equivalence `f : S^n → X` and a homeomorphism `h : S^n → X^G`.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open TopComb Set Metric
open scoped ContinuousMap

variable {G : Type} [Group G]

/-- **Exercise III(4.45).4, the algebraic step** (p. 209). For a finite group `G` and an integer
`k ≠ 0` prime to `|G|` there are free `ℤG`-modules `F₁`, `F₂` and an isomorphism
`φ : ℤ ⊕ F₂ → ℤ ⊕ F₁` such that the composition `ℤ ⊂ ℤ ⊕ F₁ → ℤ ⊕ F₂ → ℤ` of the inclusion, of
`φ⁻¹` and of the projection is multiplication by `k`. -/
theorem exercise_III_4_45_4_modules [Fintype G] {k : ℤ}
    (hk : IsCoprime k (Fintype.card G : ℤ)) (hk0 : k ≠ 0) :
    ∃ (J₁ J₂ : Type) (φ : (TrivialInt G × (J₂ →₀ MonoidAlgebra ℤ G)) ≃ₗ[MonoidAlgebra ℤ G]
      (TrivialInt G × (J₁ →₀ MonoidAlgebra ℤ G))), ∀ z, (φ.symm (z, 0)).1 = k • z :=
  exists_trivialInt_prod_free_equiv hk hk0

variable [TopologicalSpace G] [DiscreteTopology G] [Nontrivial G]

/-- **Exercise III(4.45).4, the geometric step** (p. 209). Each isomorphism
`φ : ℤ ⊕ F₂ → ℤ ⊕ F₁` as in the algebraic step, with arbitrary free `ℤG`-modules `F₁`, `F₂`, is
realized by a `G`-complex `X` of dimension at most `n + 1`, `n = m + 2`, with the properties of the
exercise. The group `G` need not be finite here. -/
theorem exercise_III_4_45_4_realization {J₁ J₂ : Type} {k : ℤ}
    (φ : (TrivialInt G × (J₂ →₀ MonoidAlgebra ℤ G)) ≃ₗ[MonoidAlgebra ℤ G]
      (TrivialInt G × (J₁ →₀ MonoidAlgebra ℤ G))) (hφ : ∀ z, (φ.symm (z, 0)).1 = k • z) (m : ℕ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : MulAction G X)
      (_ : ContinuousSMul G X) (K : GCWComplex G (univ : Set X))
      (f : sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1 ≃ₕ X)
      (h : sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1 ≃ₜ MulAction.fixedPoints G X),
      K.skeletonLT (m + 4 : ℕ) = univ ∧
      (∀ x ∉ MulAction.fixedPoints G X, MulAction.stabilizer G x = ⊥) ∧
      (f.invFun.comp ((ContinuousMap.mk Subtype.val continuous_subtype_val).comp
        (h : C(_, MulAction.fixedPoints G X)))).sphereDegree = k :=
  exists_gcwComplex_of_free_equiv φ hφ m

/-- **Exercise III(4.45).4** (p. 209). Let `G` be a nontrivial finite group, `n = m + 2 > 1` and `k`
an integer prime to `|G|`. There is a `G`-complex `X` of dimension at most `n + 1` with a homotopy
equivalence `f : S^n → X` and a homeomorphism `h : S^n → X^G` such that `G` acts freely on
`X ∖ X^G` and the inclusion `X^G ⊂ X` has degree `k`, that is, `f⁻¹ ∘ h` has degree `k`. -/
theorem exercise_III_4_45_4 [Finite G] {k : ℤ} (hk : IsCoprime k (Nat.card G : ℤ)) (m : ℕ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : MulAction G X)
      (_ : ContinuousSMul G X) (K : GCWComplex G (univ : Set X))
      (f : sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1 ≃ₕ X)
      (h : sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1 ≃ₜ MulAction.fixedPoints G X),
      K.skeletonLT (m + 4 : ℕ) = univ ∧
      (∀ x ∉ MulAction.fixedPoints G X, MulAction.stabilizer G x = ⊥) ∧
      (f.invFun.comp ((ContinuousMap.mk Subtype.val continuous_subtype_val).comp
        (h : C(_, MulAction.fixedPoints G X)))).sphereDegree = k :=
  exists_gcwComplex_fixedPoints_degree hk m

end TomDieck
