module

public import TopComb.CechBorel.FixedPointModules.QuaternionCentre

/-!
# The evaluation for a trivial action of the group of order two, degree by degree

Let `C` be the group of order two, `H*(BC; 𝔽₂) = 𝔽₂[s]`, and let `(F, B)` be a pair of spaces with
trivial action of `C`. The evaluation `H*_C(F, B; 𝔽₂) = 𝔽₂[s] ⊗ H*(F, B; 𝔽₂) → H*(F, B; 𝔽₂)` at
`s = 1` restricts to an isomorphism of `Hⁿ_C(F, B; 𝔽₂)` onto the sum of the groups `Hⁱ(F, B; 𝔽₂)`
with `i ≤ n`, for every `n` (`TopComb.FixedPointModules.pairEvaluation_injective_degree`,
`TopComb.FixedPointModules.exists_pairEvaluation_eq`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Set
open scoped DirectSum

namespace TopComb.FixedPointModules

open Volovikov.Periodicity (Cg Fp BG)
open CyclicCohomologyRing (Coh one)
open BorelCyclicDegrees (Base eta)
open CyclicSpecialization (baseMap fiberMap toFiber evaluation evaluation_mul_of)
open CyclicPairs RelativeDouble

variable {t : Coh 2 2} (ht : t ≠ 0) {s : Coh 2 1} (hs : s ≠ 0)

/-- There is a class of degree `a` of the classifying space of the group of order two with value
one. -/
theorem exists_eta_two_eq_one (a : ℕ) : ∃ u : Coh 2 a, eta 2 ht hs a u = 1 := by
  obtain ⟨u, hu⟩ := exists_coh_ne_zero a
  have h₁ : eta 2 ht hs a u ≠ 0 := fun h ↦
    hu (eta_two_injective ht hs a (h.trans (map_zero _).symm))
  exact ⟨u, (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ h₁⟩

/-- The class of degree `a` with value one. -/
def unitClass (a : ℕ) : Coh 2 a := (exists_eta_two_eq_one ht hs a).choose

/-- The value of the class `unitClass a` is one. -/
theorem eta_unitClass (a : ℕ) : eta 2 ht hs a (unitClass ht hs a) = 1 :=
  (exists_eta_two_eq_one ht hs a).choose_spec

/-- Every class is the multiple of `unitClass a` by its value. -/
theorem eq_smul_unitClass {a : ℕ} (u : Coh 2 a) : u = eta 2 ht hs a u • unitClass ht hs a :=
  eta_two_injective ht hs a (by rw [map_smul, eta_unitClass, smul_eq_mul, mul_one])

variable {F : Type} [TopologicalSpace F] [MulAction (Cg 2) F]
  (hF : ∀ (g : Cg 2) (x : F), g • x = x)

/-- The map `H*(F) → Hⁿ_C(F)`, `∑ y_b ↦ ∑_{b ≤ n} s^{n - b} y_b`. -/
def homogenize (n : ℕ) :
    CohomologyRing (ZMod 2) (TopCat.of F) →ₗ[ZMod 2] CohomologyRing (ZMod 2) (Base 2 F) :=
  DirectSum.toModule (ZMod 2) ℕ _ fun b ↦ if b ≤ n then
    (LinearMap.mulLeft (ZMod 2) (baseMap 2 F (cohomologyOf (n - b) (unitClass ht hs (n - b))))) ∘ₗ
      (fiberMap 2 hF).toLinearMap ∘ₗ cohomologyOf b else 0

/-- **A class of degree `n` is recovered from its value under the evaluation.** -/
theorem homogenize_evaluation {n : ℕ} (x : CohomologyGroup (ZMod 2) (Base 2 F) n) :
    homogenize ht hs hF n (evaluation 2 ht hs hF (cohomologyOf n x)) = cohomologyOf n x := by
  refine trivial_ext_ring hF (f := homogenize ht hs hF n ∘ₗ evaluation 2 ht hs hF)
    (g := LinearMap.id) (fun a b hab u y ↦ ?_) x
  obtain rfl : a = n - b := by omega
  rw [LinearMap.comp_apply, evaluation_mul_of, map_smul, LinearMap.id_apply]
  have h₁ : homogenize ht hs hF n (cohomologyOf b y) =
      baseMap 2 F (cohomologyOf (n - b) (unitClass ht hs (n - b))) *
        fiberMap 2 hF (cohomologyOf b y) := by
    refine (DirectSum.toModule_lof (ZMod 2) b y).trans ?_
    rw [ite_eq_left (by omega)]
    rfl
  rw [h₁]
  conv_rhs => rw [eq_smul_unitClass ht hs u, map_smul, map_smul, smul_mul_assoc]

/-- The evaluation is injective on the classes of degree `n`. -/
theorem evaluation_injective_degree {n : ℕ} (x : CohomologyGroup (ZMod 2) (Base 2 F) n)
    (h : evaluation 2 ht hs hF (cohomologyOf n x) = 0) : x = 0 := by
  refine DirectSum.of_injective (β := CohomologyGroup (ZMod 2) (Base 2 F)) n ?_
  refine (homogenize_evaluation ht hs hF x).symm.trans ?_
  rw [h, map_zero, map_zero]

variable [ContinuousConstSMul (Cg 2) F] (B : SubMulAction (Cg 2) F)

/-- The evaluation for a pair is injective on the relative classes of degree `n`. -/
theorem pairEvaluation_injective_degree {n : ℕ}
    (x : PairCohomology.Group (ZMod 2) (borelPair B) n)
    (h : pairEvaluation 2 ht hs hF B (PairCohomology.of n x) = 0) : x = 0 := by
  refine injective_toDegree (K := ZMod 2) (borelDoubleHomeomorph B) n ?_
  rw [map_zero]
  refine evaluation_injective_degree ht hs (smul_double 2 hF B) _ ?_
  rw [← toTotal_of]
  refine (ordinaryDoubleMap_pairEvaluation 2 ht hs hF B _).symm.trans ?_
  rw [h, map_zero]

/-- Every relative class of `(F, B)` of degree `i ≤ n` is a value of the evaluation on the relative
classes of degree `n`. -/
theorem exists_pairEvaluation_eq {i n : ℕ} (hi : i ≤ n)
    (y : PairCohomology.Group (ZMod 2) (pair (B : Set F)) i) :
    ∃ x : PairCohomology.Group (ZMod 2) (borelPair B) n,
      pairEvaluation 2 ht hs hF B (PairCohomology.of n x) = PairCohomology.of i y := by
  let y' := PairLocalization.rel (ModuleCat.of (ZMod 2) (ZMod 2)) (pairToFiber 2 hF B) i y
  have h₁ := pairAction_of_eq (ZMod 2) B (show n - i + i = n by omega)
    (unitClass ht hs (n - i)) y'
  refine ⟨_, (congrArg (pairEvaluation 2 ht hs hF B) h₁.symm).trans ?_⟩
  refine (pairEvaluation_classAction 2 ht hs hF B (unitClass ht hs (n - i))
    (PairCohomology.of i y')).trans ?_
  rw [eta_unitClass, one_smul]
  exact (congrArg (pairEvaluation 2 ht hs hF B)
    (PairCohomology.map_of (pairToFiber 2 hF B) i y).symm).trans
      (pairEvaluation_pairToFiber 2 ht hs hF B _)

end TopComb.FixedPointModules
