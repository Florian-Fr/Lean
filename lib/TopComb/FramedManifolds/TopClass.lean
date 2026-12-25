module

public import TopComb.FramedManifolds.EndDuality
public import TopComb.EulerCharacteristic.SingularComparison
public import TopComb.Cech.ManifoldSingularIso
public import TopComb.Cech.LocalFiniteness
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass

@[expose] public section

/-!
# The top cohomology of closed manifolds

* `TopComb.FramedManifolds.finiteDimensional_absH`: the cohomology `Hⁿ(M; k)` of a closed manifold
  with coefficients in a field `k` is finite-dimensional.
* `TopComb.FramedManifolds.topEval`: the functional `a ↦ ⟨a, [M]⟩` on `Hⁿ(M; k)` of a closed
  oriented `n`-manifold.
* `TopComb.FramedManifolds.bijective_topEval`: it is bijective if `M` is connected and `k` is a
  field of characteristic `0`.
-/

noncomputable section

open CategoryTheory Limits Module MonoidalCategory Set TauCeti Topology TopologicalSpace
  HomologicalComplex

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TopComb.FramedManifolds

variable {k : Type} [Field k] {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}

variable (k M E) in
include E in
/-- **The cohomology of a closed manifold** with coefficients in a field is finite-dimensional. -/
theorem finiteDimensional_absH (q : ℕ) : FiniteDimensional k (AbsH k M q) := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  have hM : Cech.IsLocallyEuclidean (finrank ℝ E) M :=
    Cech.isLocallyEuclidean_iff.2 fun x => isLocallyEuclideanAt_of_chartedSpace (E := E) x
  have h₁ := Cech.module_finite_cohomology_of_isLocallyEuclidean hM (ModuleCat.of k k) q
  have h₂ := Cech.isIso_cechToSingular_of_chartedSpace k (ModuleCat.of k k) E (X := M) q
  exact Module.Finite.equiv (asIso (Cech.cechToSingular (TopCat.of M) k (ModuleCat.of k k)
    q)).toLinearEquiv

variable (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)

/-- The fundamental class `[M]` as a class of the singular chains with coefficients in `ℤ`. -/
theorem exists_liftChain_eq : ∃ z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ)
    n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of M),
      homologyMap (liftChain (TopCat.of M)).hom n z =
        o.mapFundamentalClass hn (ContinuousMap.id M) :=
  ((ConcreteCategory.isIso_iff_bijective _).1
    ((homologyMapIso (liftChain (TopCat.of M)) n).isIso_hom)).2 _

/-- **The evaluation on the fundamental class**: the functional `a ↦ ⟨a, [M]⟩` on `Hⁿ(M; k)` of a
closed oriented `n`-manifold `M`. -/
def topEval : AbsH k M n →ₗ[k] k := evalInt (exists_liftChain_eq o hn).choose

/-- The functional `TopComb.FramedManifolds.topEval` is the Kronecker product with `[M]`. -/
theorem topEval_apply (a : AbsH k M n)
    (b : (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (intCoeff k) n)
    (h : unlift (TopCat.of M) n b = toInt n a) :
    topEval o hn a = o.evalFundamentalClass hn (intCoeff k) (ContinuousMap.id M) b := by
  rw [topEval, evalInt_apply, ← h]
  refine (kronecker_unlift b _).trans ?_
  refine Eq.trans ?_ (o.evalFundamentalClass_apply hn (intCoeff k) (ContinuousMap.id M) b).symm
  exact congrArg _ (exists_liftChain_eq o hn).choose_spec

/-- **The top cohomology of a closed connected oriented manifold**: `a ↦ ⟨a, [M]⟩` is a bijection of
`Hⁿ(M; k)` with `k`, for fields `k` of characteristic `0`. -/
theorem bijective_topEval [ConnectedSpace M] [CharZero k] :
    Function.Bijective (topEval (k := k) o hn) := by
  have : CategoryTheory.Injective (intCoeff k) := by
    have : DivisibleBy k ℤ := divisibleByIntOfCharZero
    have := (Module.Baer.of_divisible k).injective
    exact Module.injective_object_of_injective_module ℤ k
  let e := Equiv.ofBijective _ (bijective_unlift (k := k) (X := TopCat.of M) (n := n))
  have h : ⇑(topEval (k := k) o hn) =
      o.evalFundamentalClass hn (intCoeff k) (ContinuousMap.id M) ∘ e.symm ∘ toInt n :=
    funext fun a => topEval_apply o hn a _ (e.apply_symm_apply _)
  rw [h]
  exact (o.evalFundamentalClass_id_bijective hn (intCoeff k)).comp
    (e.symm.bijective.comp bijective_toInt)

include o hn in
/-- Every functional on the top cohomology of a closed connected orientable manifold is a multiple
of every nonzero functional. -/
theorem exists_eq_smul [ConnectedSpace M] [CharZero k] {φ : AbsH k M n →ₗ[k] k} (hφ : φ ≠ 0)
    (μ : AbsH k M n →ₗ[k] k) : ∃ c : k, μ = c • φ := by
  let e := LinearEquiv.ofBijective _ (bijective_topEval (k := k) o hn)
  have h (ψ : AbsH k M n →ₗ[k] k) (a : AbsH k M n) : ψ a = topEval o hn a * ψ (e.symm 1) := by
    conv_lhs => rw [← e.symm_apply_apply a, ← mul_one (e a), ← smul_eq_mul, map_smul, map_smul]
    rfl
  have h₀ : φ (e.symm 1) ≠ 0 := fun h₀ => hφ (LinearMap.ext fun a => by
    rw [h φ, h₀, mul_zero, LinearMap.zero_apply])
  refine ⟨μ (e.symm 1) / φ (e.symm 1), LinearMap.ext fun a => ?_⟩
  rw [LinearMap.smul_apply, h φ a, h μ a, smul_eq_mul]
  rw [mul_comm (topEval o hn a) (φ _), ← mul_assoc, div_mul_cancel₀ _ h₀, mul_comm]

end TopComb.FramedManifolds
