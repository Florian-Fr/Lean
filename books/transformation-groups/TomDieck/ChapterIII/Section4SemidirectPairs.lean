module

public import TomDieck.ChapterIII.Section4ExercisesExtensions
public import TopComb.Cohomology.CirclePairRestriction.SemidirectPairGrading

/-!
# Chapter III, Section 4. Exercise 3 of (4.45) for pairs

T. tom Dieck, *Transformation Groups*, III, pp. 208–209. Let `p` be an odd prime and
`G = ℤ/p ⋊ ℤ/q` for an injective homomorphism `φ : ℤ/q → Aut(ℤ/p)`. The cohomology ring
`H^*(BG; 𝔽_p)`, its generator `u` of degree `2q` and the homomorphism `η : H^*(BG; 𝔽_p) → 𝔽_p` with
`η(u) = 1` are treated in `TomDieck.ChapterIII.Section4ExercisesExtensions`, where the analogue of
(4.34) is proved for single spaces. Since (4.34) is stated for pairs, this file contains the
analogue for a `G`-space `X` with an invariant subset `A`:

`H_G^*(X, A; 𝔽_p) ⊗_{H^*(BG; 𝔽_p)} (𝔽_p)_η ≅ H^*(X^{ℤ/p}, A^{ℤ/p}; 𝔽_p)`.

It is supposed that `X` is a Hausdorff space, that `X^{ℤ/p}` and `A^{ℤ/p}` are taut in `X` and `A`,
and that the complement of `X^{ℤ/p}` is of finite type. The isomorphism is induced by
`TopComb.PeriodicExtensions.semidirectPairSpecialization`: restriction to `ℤ/p` and to the fixed
point sets, followed by evaluation at `t = 1`, `s = 0`.

* `TomDieck.exercise_III_4_45_3_pair`: the isomorphism, by its values on the classes of `BG`, its
  surjectivity and its kernel;
* `TomDieck.exercise_III_4_45_3_pair_products`: the products with classes of `X`;
* `TomDieck.exercise_III_4_45_3_pair_graded`: the grading by `ℤ/2q`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb TopComb.PeriodicExtensions TauCeti AlgebraicTopology SemidirectProduct
open TopComb.Volovikov.Periodicity (Cg Fp)
open TopComb.CyclicCohomologyRing (Coh)

namespace TomDieck

variable {p q : ℕ} [Fact p.Prime] [NeZero q] {φ : Cg q →* MulAut (Cg p)}
  {t : Coh p 2} {s : Coh p 1} (ht : t ≠ 0) (hs : s ≠ 0)
  {X : Type} [TopologicalSpace X] [MulAction (Cg p ⋊[φ] Cg q) X]
  [ContinuousConstSMul (Cg p ⋊[φ] Cg q) X] (A : SubMulAction (Cg p ⋊[φ] Cg q) X)

omit [NeZero q] in
/-- **Exercise III(4.45).3** for pairs, products: `Θ(a x) = Θ(a) Θ(x)` for `a ∈ H_G^*(X; 𝔽_p)` and
`x ∈ H_G^*(X, A; 𝔽_p)`. -/
theorem exercise_III_4_45_3_pair_products
    (a : CohomologyRing (ZMod p) (TopCat.of (borelSpace (Cg p ⋊[φ] Cg q) X)))
    (x : PairCohomology.Total (ZMod p) (borelPair A)) :
    semidirectPairSpecialization φ A ht hs
        ((show CohomologyRing (ZMod p) (borelPair A).fst from a) • x) =
      CyclicPairs.ordinaryProduct p (CyclicPairs.fixedPart p (normalPart φ A))
        (semidirectSpecialization φ ht hs X a) (semidirectPairSpecialization φ A ht hs x) :=
  semidirectPairSpecialization_product φ A ht hs a x

variable (hφ : Function.Injective φ) (hp : p ≠ 2) [T2Space X]
  (htaut : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) (Restrict φ X)))
  (htaut' : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) (normalPart φ A)))
  (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
    (subMulActionCompl (fixedSetSubMulAction (Cg p) (Restrict φ X))))

include hφ hp htaut htaut' hfin

/-- **Exercise III(4.45).3** for pairs, the grading by `ℤ/2q`. Let `h ∈ ℤ/q` act on `ℤ/p` as
multiplication by `χ(h) ∈ 𝔽_p`. The classes of `H_G^*(X, A; 𝔽_p)` with components in the degrees
`i ≡ m` modulo `2q` are mapped by `Θ` onto the classes `y ∈ H^*(X^{ℤ/p}, A^{ℤ/p}; 𝔽_p)` such that
`y_j = 0` for `j ≢ m` modulo `2` and `χ(h)ᵏ h^* y_j = y_j` for all `h` and all `k` with
`j + 2k ≡ m` modulo `2q`. -/
theorem exercise_III_4_45_3_pair_graded (m : ℕ) (y : NormalFixedTotal φ A) :
    (∃ x : PairCohomology.Total (ZMod p) (borelPair A), (∀ i, ¬ i ≡ m [MOD 2 * q] → x i = 0) ∧
        semidirectPairSpecialization φ A ht hs x = y) ↔
      ∀ j, (j % 2 ≠ m % 2 → y j = 0) ∧ ∀ h k, j + 2 * k ≡ m [MOD 2 * q] →
        scalar φ h ^ k • pairTranslate φ A h j (y j) = y j := by
  let := invertibleOfNonzero (card_ne_zero_of_injective φ hφ)
  have h := (isPairGraded_iff_exists φ ht hs A hφ hp htaut htaut' hfin m y).symm
  rw [IsPairGraded, card_cyclic] at h
  exact h

variable {u : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace (Cg p ⋊[φ] Cg q))) (2 * q)}
  {v : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace (Cg p ⋊[φ] Cg q))) (2 * q - 1)}
  (hu : SemidirectGenerators φ t s u v) (η : SemidirectRing φ →ₐ[ZMod p] ZMod p)
  (hη : η (cohomologyOf _ u) = 1)

include hu hη

/-- **Exercise III(4.45).3** for pairs, the analogue of (4.34) for `G = ℤ/p ⋊ ℤ/q`:
`H_G^*(X, A; 𝔽_p) ⊗_{H^*(BG; 𝔽_p)} (𝔽_p)_η ≅ H^*(X^{ℤ/p}, A^{ℤ/p}; 𝔽_p)`. The isomorphism is induced
by the homomorphism `Θ`: it is surjective, `Θ(b x) = η(b) Θ(x)` for the classes `b` of `BG`, and its
kernel is spanned by the elements `b x - η(b) x`. -/
theorem exercise_III_4_45_3_pair :
    Function.Surjective (semidirectPairSpecialization φ A ht hs) ∧
      (∀ b x, semidirectPairSpecialization φ A ht hs (semidirectAction φ A b x) =
        η b • semidirectPairSpecialization φ A ht hs x) ∧
      ∀ x, semidirectPairSpecialization φ A ht hs x = 0 ↔
        x ∈ Submodule.span (ZMod p) {z | ∃ b y, z = semidirectAction φ A b y - η b • y} := by
  let := invertibleOfNonzero (card_ne_zero_of_injective φ hφ)
  have h₁ : semidirectEta φ hφ ht hs hp (cohomologyOf _ u) = 1 := by
    rw [(hu.eq).1]
    exact IsExteriorPolynomial.evalOne_U _
  have h₂ : semidirectEta φ hφ ht hs hp = η :=
    (hu.eta_eq hφ ht hs hp _ h₁).trans (hu.eta_eq hφ ht hs hp η hη).symm
  refine ⟨surjective_semidirectPairSpecialization φ A ht hs hφ hp htaut htaut' hfin,
    fun b x ↦ ?_, fun x ↦ ?_⟩
  · rw [semidirectPairSpecialization_action φ A ht hs hφ hp, h₂]
  · rw [semidirectPairSpecialization_eq_zero_iff φ A ht hs hφ hp htaut htaut' hfin,
      semidirectPairRelations, h₂]

end TomDieck
