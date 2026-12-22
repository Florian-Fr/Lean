module

public import TopComb.Cohomology.DeRham.Theorem
public import TauCeti.Algebra.Homology.Kronecker
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Periods of closed forms on real smooth singular cycles

Integration followed by the Kronecker pairing identifies de Rham cohomology with
the full algebraic dual of real smooth singular homology. This is the smooth singular
version of the period problem in Chapter III of de Rham's 1931 thesis. It requires
neither an orientation of the manifold nor a choice of triangulation.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped ContDiff Manifold

namespace TopComb.Geometry.DeRham

/-- A linear functional extends across any injective real linear map by composing
with a left inverse. -/
theorem real_injective : CategoryTheory.Injective (ModuleCat.of ℝ ℝ) := by
  constructor
  intro X Y g f hf
  obtain ⟨p, hp⟩ := f.hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp hf))
  refine ⟨ModuleCat.ofHom (g.hom.comp p), ?_⟩
  apply ModuleCat.hom_ext
  change (g.hom.comp p).comp f.hom = g.hom
  rw [LinearMap.comp_assoc, hp, LinearMap.comp_id]

section Kronecker

variable (C : ChainComplex (ModuleCat ℝ) ℕ) (k : ℕ)

/-- Over the reals the Kronecker pairing identifies the cohomology of the dual
complex with the algebraic dual of homology, also in degree zero. -/
def cohomology_equiv_dual_homology :
    (C.linearYonedaObj ℝ (ModuleCat.of ℝ ℝ)).homology k ≃ₗ[ℝ] Module.Dual ℝ (C.homology k) :=
  have := real_injective
  (TauCeti.ChainComplex.kroneckerEquiv ℝ C (ModuleCat.of ℝ ℝ) k).trans
    ModuleCat.homLinearEquiv

/-- The functional of a cocycle evaluates on a homology class by evaluating its
underlying cochain on any representative cycle. -/
theorem evaluation_on_cycles (φ : (C.linearYonedaObj ℝ (ModuleCat.of ℝ ℝ)).cycles k)
    (z : C.cycles k) :
    cohomology_equiv_dual_homology C k
        ((C.linearYonedaObj ℝ (ModuleCat.of ℝ ℝ)).homologyπ k φ) (C.homologyπ k z) =
      ((C.linearYonedaObj ℝ (ModuleCat.of ℝ ℝ)).iCycles k φ).hom (C.iCycles k z) := by
  have := real_injective
  rw [cohomology_equiv_dual_homology, LinearEquiv.trans_apply,
    TauCeti.ChainComplex.kroneckerEquiv_apply]
  exact TauCeti.ChainComplex.kronecker_homologyπ_homologyπ k φ z

end Kronecker

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]

/-- The chain complex of smooth singular simplices with real coefficients. -/
abbrev realSmoothChains : ChainComplex (ModuleCat ℝ) ℕ :=
  (smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [LocallyCompactSpace M]
  [SecondCountableTopology M] (k : ℕ)

/-- The **period isomorphism**. A de Rham class gives a real linear functional on
real smooth singular homology in every degree. -/
def periods_equiv :
    deRhamCohomology I M k ≃ₗ[ℝ] Module.Dual ℝ ((realSmoothChains I M).homology k) :=
  (LinearEquiv.ofBijective _ (integration_bijective I (M := M) k)).trans
    (cohomology_equiv_dual_homology (realSmoothChains I M) k)

/-- On a closed form and a cycle, the period is the integral over that cycle. -/
theorem periods_equiv_mk (φ : closedForms I M k) (z : (realSmoothChains I M).cycles k) :
    periods_equiv I M k (deRhamCohomology.mk I k φ) ((realSmoothChains I M).homologyπ k z) =
      (integrationCochain φ.1.1).hom ((realSmoothChains I M).iCycles k z) := by
  change cohomology_equiv_dual_homology (realSmoothChains I M) k
    (deRhamCohomology.integration I M k (deRhamCohomology.mk I k φ)) _ = _
  rw [deRhamCohomology.integration_mk, evaluation_on_cycles, iCycles_integrationCocycle]

/-- On an explicit finite sum of smooth simplices the period is the weighted sum
of their integrals. Only the sum is required to be a cycle. -/
theorem periods_equiv_sum (φ : closedForms I M k) (z : (realSmoothChains I M).cycles k)
    {ι : Type*} (s : Finset ι) (σ : ι → SmoothSimplex I M k) (a : ι → ℝ)
    (hz : (realSmoothChains I M).iCycles k z =
      ∑ j ∈ s, ((smoothSingularSubcomplex I M : SSet).ιChainComplex
        (R := ModuleCat.of ℝ ℝ) (σ j)).hom (a j)) :
    periods_equiv I M k (deRhamCohomology.mk I k φ) ((realSmoothChains I M).homologyπ k z) =
      ∑ j ∈ s, a j • (σ j).integral φ.1.1 := by
  rw [periods_equiv_mk, hz, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ integrationCochain_ιChainComplex _ _ _

/-- Every exact form has zero periods, and zero periods imply exactness. This includes
degree zero, in which the only exact form is zero. -/
theorem exact_iff_periods_zero (φ : closedForms I M k) :
    φ.1 ∈ exactForms I M k ↔ ∀ z : (realSmoothChains I M).cycles k,
      (integrationCochain φ.1.1).hom ((realSmoothChains I M).iCycles k z) = 0 := by
  rw [← deRhamCohomology.mk_eq_zero_iff, ← (periods_equiv I M k).map_eq_zero_iff]
  constructor
  · intro h z
    rw [← periods_equiv_mk, h]
    rfl
  · intro h
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := (realSmoothChains I M).moduleCat_homologyπ_surjective k x
    rw [periods_equiv_mk]
    exact h z

/-- Prescribe arbitrary real values on cycle representatives of a homology basis.
The basis may be infinite. -/
theorem exists_prescribed_periods {ι : Type*}
    (b : Module.Basis ι ℝ ((realSmoothChains I M).homology k))
    (z : ι → (realSmoothChains I M).cycles k)
    (hz : ∀ i, (realSmoothChains I M).homologyπ k (z i) = b i) (a : ι → ℝ) :
    ∃ φ : closedForms I M k, ∀ i,
      (integrationCochain φ.1.1).hom ((realSmoothChains I M).iCycles k (z i)) = a i := by
  obtain ⟨c, hc⟩ := (periods_equiv I M k).surjective (b.constr ℝ a)
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I k c
  refine ⟨φ, fun i ↦ ?_⟩
  rw [← periods_equiv_mk, hc, hz, Module.Basis.constr_basis]

/-- In positive degree, vanishing periods give a smooth primitive. -/
theorem exists_primitive_iff_periods_zero (φ : closedForms I M (k + 1)) :
    (∃ ψ : SmoothForm I M ℝ k, mextDerivₗ I k ψ = φ.1) ↔
      ∀ z : (realSmoothChains I M).cycles (k + 1),
        (integrationCochain φ.1.1).hom ((realSmoothChains I M).iCycles (k + 1) z) = 0 := by
  rw [← exact_iff_periods_zero, exactForms_succ, LinearMap.mem_range]

/-- The periods determine the de Rham class uniquely on a homology basis. -/
theorem existsUnique_class_prescribed_periods {ι : Type*}
    (b : Module.Basis ι ℝ ((realSmoothChains I M).homology k)) (a : ι → ℝ) :
    ∃! c : deRhamCohomology I M k, ∀ i, periods_equiv I M k c (b i) = a i := by
  obtain ⟨c, hc⟩ := (periods_equiv I M k).surjective (b.constr ℝ a)
  refine ⟨c, fun i ↦ by rw [hc, Module.Basis.constr_basis], fun d hd ↦ ?_⟩
  apply (periods_equiv I M k).injective
  rw [hc]
  exact b.ext fun i ↦ (hd i).trans (b.constr_basis ℝ a i).symm

/-- A nonzero real smooth homology class admits a closed form of period one. -/
theorem exists_unit_period (z : (realSmoothChains I M).cycles k)
    (hz : (realSmoothChains I M).homologyπ k z ≠ 0) :
    ∃ φ : closedForms I M k,
      (integrationCochain φ.1.1).hom ((realSmoothChains I M).iCycles k z) = 1 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℝ hz
  obtain ⟨c, hc⟩ := (periods_equiv I M k).surjective f
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I k c
  refine ⟨φ, ?_⟩
  rw [← periods_equiv_mk, hc]
  exact hf

/-- The integral of a closed form on the boundary of any smooth chain is zero. -/
theorem integral_boundary_zero (φ : closedForms I M k)
    (x : (realSmoothChains I M).X (k + 1)) :
    (integrationCochain φ.1.1).hom ((realSmoothChains I M).d (k + 1) k x) = 0 := by
  let C := realSmoothChains I M
  have h₁ : C.iCycles k (C.toCycles (k + 1) k x) = C.d (k + 1) k x :=
    ConcreteCategory.congr_hom (C.toCycles_i (k + 1) k) x
  have h₂ : C.homologyπ k (C.toCycles (k + 1) k x) = 0 :=
    ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ (k + 1) k) x
  rw [← h₁, ← periods_equiv_mk, h₂, map_zero]

end TopComb.Geometry.DeRham
