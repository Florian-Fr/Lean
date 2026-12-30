module

public import TopComb.Cech.GradedFinite
public import TopComb.ZigzagDistance.Extended
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType

/-!
# Pointwise finiteness of extended homology

A sweep of pairs with finite CW types for both spaces has pointwise
finite-dimensional homology in every degree, by the long exact sequence.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TauCeti TopComb.PersistenceModules TopComb.ZigzagDistance

universe u

namespace TopComb.GraphDiagrams

variable (k : Type u) [Field k] {X : Type u} [TopologicalSpace X]

/-- Relative homology of a pair of spaces of finite CW type. -/
theorem pair_finite {S T : Set X} (h : S ⊆ T) [FiniteCWType S] [FiniteCWType T]
    (i : ℕ) : Module.Finite k
      ((TopPair.ofInclusion (X := TopCat.of X) h).singularHomology
        (C := ModuleCat.{u} k) (ModuleCat.of k k) i) := by
  let P := TopPair.ofInclusion (X := TopCat.of X) h
  let A := ModuleCat.of k k
  have h₁ : Module.Finite k
      ((TopPair.toSSetPair.obj P).right.homology (C := ModuleCat.{u} k) A i) :=
    finite_singularHomology_of_finiteCWType T (ModuleCat.of k k) i
  cases i with
  | zero =>
    exact Module.Finite.of_surjective (P.singularHomologyπ A 0).hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  | succ i =>
    have h₂ : Module.Finite k
        ((TopPair.toSSetPair.obj P).left.homology (C := ModuleCat.{u} k) A i) :=
      finite_singularHomology_of_finiteCWType S (ModuleCat.of k k) i
    have he := P.singularHomology_exact_relative A (i+1) i
    exact Cech.module_finite_of_exact (f := (P.singularHomologyπ A (i+1)).hom)
      (g := (P.singularHomologyδ A (i+1) i).hom)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp he)

/-- Finiteness at each parameter in the extended filtration. -/
theorem extended_finite {R : ℝ} (f : Height X R) (i : ℕ)
    (hl : ∀ t : ℝ, FiniteCWType {x | f.val x ≤ t})
    (hu : ∀ t : ℝ, FiniteCWType {x | 2 * R - f.val x ≤ t}) :
    IsPointwiseFinite (f.extended k i) := by
  intro t
  have := hl t
  have := hu t
  have : Module.Finite k ((f.stage t).singularHomology (C := ModuleCat.{u} k)
      (ModuleCat.of k k) i) := pair_finite (X := X) k (f.subset t) i
  let e := eqToIso (TopPair.singularHomologyFunctor_obj (f.stage t) (ModuleCat.of k k) i)
  exact Module.Finite.equiv e.symm.toLinearEquiv

end TopComb.GraphDiagrams
