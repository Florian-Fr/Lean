module

public import TopComb.TransformationGroups.BasicExamples.SymmetricProductCircle
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Circle

/-!
# Chapter I, Section 2: exercises on symmetric products

Exercises 10 and 11 of (2.19) in Chapter I of T. tom Dieck, *Transformation Groups* (pp. 20–21).

The `n`-fold symmetric product `SPⁿ(X)`, the orbit space of the action of the symmetric group on
`Xⁿ`, is `TopComb.SymmetricProduct (Fin n) X`, and `[x₁, …, xₙ]` is `TopComb.SymmetricProduct.mk x`.
The torus `T(n)` of the diagonal matrices in `U(n)` is `(S¹)ⁿ` by `TauCeti.unitaryTorusHom`.
-/

@[expose] public section

open Set Topology MulAction
open scoped LinearAlgebra.Projectivization

namespace TomDieck

/-- **Exercise I.(2.19).10** (p. 20). The inclusion of the torus `T(n)` of the diagonal matrices
induces a homeomorphism `T(n)/Sₙ ≅ Conj(U(n))`. -/
theorem exercise_I_2_19_10 (n : ℕ) :
    ∃ e : TopComb.SymmetricProduct (Fin n) Circle ≃ₜ
        orbitRel.Quotient (ConjAct (Matrix.unitaryGroup (Fin n) ℂ)) (Matrix.unitaryGroup (Fin n) ℂ),
      ∀ z : Fin n → Circle, e (.mk z) =
        Quotient.mk (orbitRel (ConjAct (Matrix.unitaryGroup (Fin n) ℂ)) _)
          (TauCeti.unitaryTorusHom (Fin n) z) :=
  ⟨TopComb.symmetricProductCircleHomeomorph (Fin n), fun _ => rfl⟩

/-- **Exercise I.(2.19).11 (i)** (p. 20), the fibre bundle. The multiplication
`(z₁, …, zₙ) ↦ z₁ ⋯ zₙ` induces a map `d : SPⁿ(S¹) → S¹` which is a fibre bundle with fibre
`F = d⁻¹(1)`. -/
theorem exercise_I_2_19_11_i_bundle {n : ℕ} (hn : 1 ≤ n) :
    (∀ z : Fin n → Circle, TopComb.symmetricProductDet n (.mk z) = ∏ i, z i) ∧
      Continuous (TopComb.symmetricProductDet n) ∧
      ∀ w : Circle, ∃ e : Bundle.Trivialization (TopComb.SymmetricProductDetFiber n)
        (TopComb.symmetricProductDet n), w ∈ e.baseSet :=
  ⟨fun _ => rfl, TopComb.continuous_symmetricProductDet,
    TopComb.exists_trivialization_symmetricProductDet (by omega)⟩

/-- **Exercise I.(2.19).11 (i)** (p. 20), the fibre. Let `N = {x ∈ ℝⁿ | ∑ xᵢ = 0}` and let `Γ` be
the group of the transformations `x ↦ (x_{σ i} + mᵢ)ᵢ` of `N`, for permutations `σ` and integers
`mᵢ` with `∑ mᵢ = 0`. The map `(x₁, …, xₙ) ↦ [exp 2πi x₁, …, exp 2πi xₙ]` induces a homeomorphism
`N/Γ ≅ F = d⁻¹(1)`. The simplex `D = {x ∈ N | x₁ ≥ x₂ ≥ … ≥ xₙ ≥ x₁ - 1}` is a fundamental domain
for the action of `Γ`, it is compact, and the map restricts to a homeomorphism `D ≅ F`. -/
theorem exercise_I_2_19_11_i_fibre (n : ℕ) :
    (∀ f : Equiv.Perm (TopComb.ZeroSumHyperplane n), f ∈ TopComb.affinePermutationGroup n ↔
        ∃ (σ : Equiv.Perm (Fin n)) (m : Fin n → ℤ), ∑ i, m i = 0 ∧
          ∀ x i, (f x).1 i = x.1 (σ i) + m i) ∧
      (∃ e : orbitRel.Quotient (TopComb.affinePermutationGroup n) (TopComb.ZeroSumHyperplane n) ≃ₜ
          TopComb.SymmetricProductDetFiber n,
        ∀ x, (e (Quotient.mk _ x)).1 = .mk fun i => Circle.exp (2 * Real.pi * x.1 i)) ∧
      TopComb.IsOrbitFundamentalDomain (TopComb.affinePermutationGroup n)
        {x : TopComb.ZeroSumHyperplane n | Antitone x.1 ∧ ∀ i j, x.1 i ≤ x.1 j + 1} ∧
      IsCompact {x : TopComb.ZeroSumHyperplane n | Antitone x.1 ∧ ∀ i j, x.1 i ≤ x.1 j + 1} ∧
      ∃ e : {x : TopComb.ZeroSumHyperplane n | Antitone x.1 ∧ ∀ i j, x.1 i ≤ x.1 j + 1} ≃ₜ
          TopComb.SymmetricProductDetFiber n,
        ∀ x, (e x).1 = .mk fun i => Circle.exp (2 * Real.pi * x.1.1 i) :=
  ⟨fun _ => Iff.rfl, ⟨TopComb.affinePermutationQuotientHomeomorph n, fun _ => rfl⟩,
    TopComb.isOrbitFundamentalDomain_circleAlcove n, TopComb.isCompact_circleAlcove n,
    TopComb.circleAlcoveHomeomorph n, fun _ => rfl⟩

/-- The coefficients of a real polynomial function are unique. -/
theorem coeff_unique {n : ℕ} {c d : Fin (n + 1) → ℝ}
    (h : ∀ y : ℝ, ∑ j, c j * y ^ (j : ℕ) = ∑ j, d j * y ^ (j : ℕ)) : c = d := by
  have key : ∀ (b : Fin (n + 1) → ℝ) (j : Fin (n + 1)),
      (∑ i, Polynomial.C (b i) * Polynomial.X ^ (i : ℕ)).coeff j = b j := fun b j => by
    simp [Polynomial.coeff_X_pow, Fin.val_inj]
  have hP : ∑ i, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ) =
      ∑ i, Polynomial.C (d i) * Polynomial.X ^ (i : ℕ) :=
    Polynomial.funext fun y => by simpa [Polynomial.eval_finsetSum] using h y
  funext j
  rw [← key c j, hP, key d j]

/-- **Exercise I.(2.19).11 (i)** (pp. 20–21), real projective forms. The symmetric product
`SPⁿ(S¹)`, with `S¹ ≅ RP¹`, is homeomorphic to the subspace of `RPⁿ` of the points `[c₀, …, cₙ]` for
which `c₀ xⁿ + c₁ xⁿ⁻¹ y + … + cₙ yⁿ` is a product `∏ (aᵢ x + bᵢ y)` of real linear forms with
`(aᵢ, bᵢ) ≠ 0`; the homeomorphism is induced by `([a₁, b₁], …, [aₙ, bₙ]) ↦ [c₀, …, cₙ]`. -/
theorem exercise_I_2_19_11_i_forms (n : ℕ) :
    ∃ (h : Circle ≃ₜ ℙ ℝ (Fin 2 → ℝ))
      (e : TopComb.SymmetricProduct (Fin n) Circle ≃ₜ
        {p : ℙ ℝ (Fin (n + 1) → ℝ) | ∃ (v : Fin n → Fin 2 → ℝ) (c : Fin (n + 1) → ℝ) (hc : c ≠ 0),
          (∀ i, v i ≠ 0) ∧ p = .mk ℝ c hc ∧
            ∀ x y : ℝ, ∏ i, (v i 0 * x + v i 1 * y) =
              ∑ j, c j * (x ^ (n - j : ℕ) * y ^ (j : ℕ))}),
      ∀ (z : Fin n → Circle) (v : Fin n → Fin 2 → ℝ) (hv : ∀ i, v i ≠ 0),
        (∀ i, h (z i) = .mk ℝ (v i) (hv i)) →
          ∃ (c : Fin (n + 1) → ℝ) (hc : c ≠ 0), (e (.mk z) : ℙ ℝ (Fin (n + 1) → ℝ)) = .mk ℝ c hc ∧
            ∀ x y : ℝ, ∏ i, (v i 0 * x + v i 1 * y) =
              ∑ j, c j * (x ^ (n - j : ℕ) * y ^ (j : ℕ)) := by
  have hrange : range (TopComb.binaryFormMap : (Fin n → ℙ ℝ (Fin 2 → ℝ)) → _) =
      {p : ℙ ℝ (Fin (n + 1) → ℝ) | ∃ (v : Fin n → Fin 2 → ℝ) (c : Fin (n + 1) → ℝ) (hc : c ≠ 0),
          (∀ i, v i ≠ 0) ∧ p = .mk ℝ c hc ∧
            ∀ x y : ℝ, ∏ i, (v i 0 * x + v i 1 * y) =
              ∑ j, c j * (x ^ (n - j : ℕ) * y ^ (j : ℕ))} := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨fun i => (q i).rep, _, _, fun i => (q i).rep_ne_zero, rfl,
        TopComb.prod_eq_sum_formCoeff _⟩
    · rintro ⟨v, c, hc, hv, rfl, h⟩
      refine ⟨fun i => .mk ℝ (v i) (hv i), ?_⟩
      rw [TopComb.binaryFormMap_mk]
      have hc' : TopComb.formCoeff v = c := by
        refine coeff_unique fun y => ?_
        have h1 := (TopComb.prod_eq_sum_formCoeff v 1 y).symm.trans (h 1 y)
        simpa using h1
      congr 1
  refine ⟨Projectivization.lineHomeomorphCircle.symm,
    ((TopComb.SymmetricProduct.congr Projectivization.lineHomeomorphCircle.symm).trans
      (TopComb.binaryFormHomeomorph ℝ n)).trans (Homeomorph.setCongr hrange), fun z v hv hz => ?_⟩
  refine ⟨TopComb.formCoeff v, TopComb.formCoeff_ne_zero hv, ?_, TopComb.prod_eq_sum_formCoeff v⟩
  rw [← TopComb.binaryFormMap_mk v hv]
  exact congrArg TopComb.binaryFormMap (funext hz)

/-- **Exercise I.(2.19).11 (ii)** (p. 21). `SPⁿ(S²) ≅ CPⁿ`: with `S² ≅ CP¹`, the homeomorphism sends
`([a₁, b₁], …, [aₙ, bₙ])` to `[c₀, …, cₙ]`, where
`∏ (aᵢ x + bᵢ y) = c₀ xⁿ + c₁ xⁿ⁻¹ y + … + cₙ yⁿ`. -/
theorem exercise_I_2_19_11_ii (n : ℕ) :
    ∃ (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ ℙ ℂ (Fin 2 → ℂ))
      (e : TopComb.SymmetricProduct (Fin n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₜ
        ℙ ℂ (Fin (n + 1) → ℂ)),
      ∀ (z : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : Fin n → Fin 2 → ℂ)
        (hv : ∀ i, v i ≠ 0), (∀ i, h (z i) = .mk ℂ (v i) (hv i)) →
          ∃ (c : Fin (n + 1) → ℂ) (hc : c ≠ 0), e (.mk z) = .mk ℂ c hc ∧
            ∀ x y : ℂ, ∏ i, (v i 0 * x + v i 1 * y) =
              ∑ j, c j * (x ^ (n - j : ℕ) * y ^ (j : ℕ)) := by
  refine ⟨TopComb.sphereTwoHomeomorphComplexLine,
    (TopComb.SymmetricProduct.congr TopComb.sphereTwoHomeomorphComplexLine).trans
      (TopComb.symmetricProductComplexLine n), fun z v hv hz => ?_⟩
  refine ⟨TopComb.formCoeff v, TopComb.formCoeff_ne_zero hv, ?_, TopComb.prod_eq_sum_formCoeff v⟩
  rw [← TopComb.binaryFormMap_mk v hv]
  exact congrArg TopComb.binaryFormMap (funext hz)

end TomDieck
