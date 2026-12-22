module

public import TauCeti.Topology.VectorBundle.Smul
public import TopComb.Cohomology.BorelVectorBundle

/-!
# Parity bounds for circle bundles

In the exact sequence of the Thom pair of a complex line, the relative term
contributes in degree two less. Thus the dimensions of the cohomology of the
base are bounded by the partial sums of the Betti numbers of the punctured
bundle in the same parity. This proves the estimate without a spectral sequence.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti Bundle Module

namespace TopComb.CircleBorel

attribute [local instance 1500] ModuleCat.instLinear

variable (k : Type) [Field k]

/-- Ordinary singular cohomology with field coefficients. -/
abbrev H (X : Type) [TopologicalSpace X] (n : ℕ) :=
  (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n

/-- Partial sum of the Betti numbers with the same parity as the top degree. -/
def paritySum (X : Type) [TopologicalSpace X] (n : ℕ) :=
  ∑ i ∈ Finset.range (n + 1) with i % 2 = n % 2, finrank k (H k X i)

variable {k} {X : Type} [TopologicalSpace X]

private theorem exact_bound (S : ShortComplex (ModuleCat.{0} k)) (hS : S.Exact)
    (h₁ : FiniteDimensional k S.X₁) (h₃ : FiniteDimensional k S.X₃) :
    FiniteDimensional k S.X₂ ∧ finrank k S.X₂ ≤ finrank k S.X₁ + finrank k S.X₃ := by
  have he : Function.Exact S.f.hom S.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS
  have hk : Module.Finite k (LinearMap.ker S.g.hom) := by
    rw [he.linearMap_ker_eq]
    infer_instance
  have : Module.Finite k (S.X₂ ⧸ LinearMap.ker S.g.hom) :=
    Module.Finite.equiv S.g.hom.quotKerEquivRange.symm
  have : Module.Finite k S.X₂ := Module.Finite.of_submodule_quotient (LinearMap.ker S.g.hom)
  refine ⟨this, ?_⟩
  rw [← S.g.hom.finrank_range_add_finrank_ker, he.linearMap_ker_eq, add_comm]
  exact Nat.add_le_add S.f.hom.finrank_range_le S.g.hom.range.finrank_le

section Line

variable {B : Type} [TopologicalSpace B] (E : B → Type) [TopologicalSpace (TotalSpace ℂ E)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, IsScalarTower ℝ ℂ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]

local instance : VectorBundle ℝ ℂ E := VectorBundle.restrictScalars ℝ ℂ ℂ E

private def zeroEquiv : ContinuousMap.HomotopyEquiv B (TotalSpace ℂ E) where
  toFun := ⟨zeroSection ℂ E, Trivialization.continuous_zeroSection ℝ⟩
  invFun := ⟨π ℂ E, FiberBundle.continuous_proj ℂ E⟩
  left_inv := ContinuousMap.Homotopic.refl _
  right_inv := ⟨{
    toFun := fun z => TotalSpace.mk' ℂ z.2.proj ((z.1 : ℝ) • z.2.2)
    continuous_toFun := (continuous_subtype_val.comp continuous_fst).smul_totalSpace continuous_snd
    map_zero_left := fun z => congrArg (TotalSpace.mk' ℂ z.proj) (zero_smul ℝ z.2)
    map_one_left := fun z => congrArg (TotalSpace.mk' ℂ z.proj) (one_smul ℝ z.2) }⟩

private abbrev Rel (k : Type) [Field k] (n : ℕ) :=
  (thomPair ℂ E).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n

private theorem step (a : ContinuousMap.HomotopyEquiv (zeroSectionCompl ℂ E) X)
    (i : ℕ) (hX : FiniteDimensional k (H k X i)) (hR : FiniteDimensional k (Rel E k i)) :
    FiniteDimensional k (H k B i) ∧
      finrank k (H k B i) ≤ finrank k (Rel E k i) + finrank k (H k X i) := by
  let M := ModuleCat.of k k
  let eb : H k (TotalSpace ℂ E) i ≃ₗ[k] H k B i :=
    ((zeroEquiv E).singularCohomologyIso M k M i).toLinearEquiv
  let ea : H k X i ≃ₗ[k] H k (zeroSectionCompl ℂ E) i :=
    (a.singularCohomologyIso M k M i).toLinearEquiv
  have hh : FiniteDimensional k (H k (TotalSpace ℂ E) i) ∧
      finrank k (H k (TotalSpace ℂ E) i) ≤ finrank k (Rel E k i) +
      finrank k (H k (zeroSectionCompl ℂ E) i) :=
    exact_bound _ ((thomPair ℂ E).singularCohomology_exact_space M k M i)
      hR (Module.Finite.equiv ea)
  have := hh.1
  rw [← eb.finrank_eq, ea.finrank_eq]
  exact ⟨Module.Finite.equiv eb, hh.2⟩

private theorem start (a : ContinuousMap.HomotopyEquiv (zeroSectionCompl ℂ E) X)
    (i : ℕ) (hi : i < 2) (hX : FiniteDimensional k (H k X i)) :
    FiniteDimensional k (H k B i) ∧ finrank k (H k B i) ≤ paritySum k X i := by
  have : Subsingleton (Rel E k i) := ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_thomPair (F := ℂ) (E := E) (ModuleCat.of k k)
      (ModuleCat.of k k) (by rwa [Complex.finrank_real_complex]))
  have hh := step E a i hX (by infer_instance)
  rw [finrank_zero_of_subsingleton (M := Rel E k i), zero_add] at hh
  interval_cases i <;> simpa [paritySum, Finset.sum_filter, Finset.sum_range_succ] using hh

/-- The Gysin dimension bound of a complex line bundle. The space X can
be any space homotopy equivalent to the total space with zero section removed. -/
theorem dimension_line (a : ContinuousMap.HomotopyEquiv (zeroSectionCompl ℂ E) X)
    (hX : ∀ i, FiniteDimensional k (H k X i)) (n : ℕ) :
    FiniteDimensional k (H k B n) ∧ finrank k (H k B n) ≤ paritySum k X n := by
  obtain ⟨u, hu⟩ := (VectorBundleOrientation.complex ℂ E).exists_isThomClass
    (by rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex]) k
  induction n using Nat.twoStepInduction with
  | zero => exact start E a 0 (by decide) (hX 0)
  | one => exact start E a 1 (by decide) (hX 1)
  | more i ih _ =>
    let e : H k B i ≃ₗ[k] Rel E k (i + 2) := LinearEquiv.ofBijective _
      (TopComb.IsThomClass.bijective_thomMap_of_field (ModuleCat.of k k)
        (by rw [Complex.finrank_real_complex]) hu
        (show i + finrank ℝ ℂ = i + 2 by rw [Complex.finrank_real_complex]))
    have := ih.1
    have hh := step E a (i+2) (hX _) (Module.Finite.equiv e)
    refine ⟨hh.1, hh.2.trans ?_⟩
    rw [← e.finrank_eq]
    refine (Nat.add_le_add_right ih.2 _).trans_eq ?_
    unfold paritySum
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ (n := i+2),
      Finset.sum_range_succ (n := i+1), ite_eq_left rfl, ite_eq_right (show (i+1)%2 ≠ (i+2)%2 by omega),
      add_zero, show (i+2)%2 = i%2 by omega]

end Line

end TopComb.CircleBorel
