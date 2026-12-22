module

public import TopComb.MassPartition.FreeVanishing
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Complement
public import TauCeti.AlgebraicTopology.Singular.Coefficients.Bockstein
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ZModCoefficientSequence
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.Algebra.Category.ModuleCat.AB
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section

/-!
# The cohomological dimension bound for the free configuration space

The complement of the signed diagonal subcomplex has finite CW type. Thus its integral singular
homology groups are finitely generated. If the homology in degree `m + 1` vanishes with all
coefficients, the coefficient sequence for multiplication by each positive integer makes
integral homology in degree `m` torsion-free, hence free. The universal coefficient theorem gives
vanishing of cohomology in degree `m + 1` with arbitrary coefficients.

Applied to `Z_{d,k}`, this gives the upper bound of the claim in Section 6 of arXiv:1502.02975.
-/

noncomputable section

open CategoryTheory Limits AlgebraicTopology

attribute [local instance 1500] ModuleCat.instLinear

namespace TopComb

set_option quotPrecheck false in
local notation "ℤ₀" => ModuleCat.of ℤ (ULift.{0} ℤ)

/-- **Vanishing with all homology coefficients implies vanishing of cohomology** in positive
degree on a space of finite CW type, by the coefficient sequence and universal coefficients. -/
theorem subsingleton_cohomology_of_homology_all (X : Type) [TopologicalSpace X]
    [TauCeti.FiniteCWType X] (n : ℕ)
    (h : ∀ F : ModuleCat.{0} ℤ, Subsingleton
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj F).obj (TopCat.of X)))
    (M : ModuleCat.{0} ℤ) :
    Subsingleton ((TopCat.of X).singularCohomology ℤ₀ ℤ M (n + 1)) := by
  let H := ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj ℤ₀).obj (TopCat.of X)
  have hzero : ∀ F : ModuleCat.{0} ℤ, IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj F).obj (TopCat.of X)) :=
    fun F => ModuleCat.isZero_iff_subsingleton.2 (h F)
  have hinj : ∀ m : ℕ, m ≠ 0 → Function.Injective (LinearMap.lsmul ℤ H (m : ℤ)) := by
    intro m hm
    have : NeZero m := ⟨hm⟩
    have hS := TauCeti.zmodCoefficientSequence_shortExact.{0} m
    have hmono : Mono (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
        (TauCeti.zmodCoefficientSequence.{0} m).f).app (TopCat.of X)) :=
      ((TopCat.of X).singularHomology_exact_coefficient₁ hS (n + 1) n).mono_g
        ((hzero _).eq_of_src _ _)
    rw [← (TopCat.of X).singularHomologyFunctor_map_zmodCoefficientSequence_f_app m n]
    exact (ModuleCat.mono_iff_injective _).mp hmono
  have : Module.Finite ℤ H := TauCeti.finite_singularHomology_of_finiteCWType X ℤ₀ n
  have : Module.IsTorsionFree ℤ H := .of_smul_eq_zero fun c z hz => by
    rcases eq_or_ne c 0 with hc | hc
    · exact Or.inl hc
    refine Or.inr (hinj c.natAbs (Int.natAbs_ne_zero.mpr hc) ?_)
    rw [map_zero, LinearMap.lsmul_apply]
    rcases Int.natAbs_eq c with h | h
    · rwa [← h]
    · rw [show (c.natAbs : ℤ) = -c by omega, neg_smul, hz, neg_zero]
  have : Module.Free ℤ H := Module.free_of_finite_type_torsion_free'
  have : Projective H := ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ H)
  exact ModuleCat.subsingleton_of_isZero
    ((TopCat.of X).isZero_singularCohomology_succ_of_projective_homology ℤ₀ M n (hzero _))

namespace MassPartition

variable {d k : ℕ}

/-- The free configuration space is homeomorphic to the complement of a subcomplex of a finite
complex, hence has finite CW type (arXiv:1502.02975, Section 6). -/
theorem finiteCWType_freeOpens (d k : ℕ) [NeZero k] : TauCeti.FiniteCWType (freeOpens d k) := by
  classical
  let T := triPre d k
  let B := PreCx.toCx T
  let L := Nerve.comap (Function.Embedding.subtype (fun c => ({c} : Finset (Cell d k)) ∈ T))
    (lcxPre d k)
  let e₁ := PreCx.polyHomeomorph (⊤ : AbstractSimplicialComplex (Cell d k))
    (PreAbstractSimplicialComplex.le_top T)
  let e : B.Realization ≃ₜ (Fin k → Examples.Sphere d) :=
    (e₁.trans (polyHomeomorphRealization T)).trans (triHomeo d k)
  have h : ∀ y : B.Realization, y.1.support ∉ L ↔ e y ∈ freeConfig d k := fun y => by
    refine Iff.trans ?_ (mem_freeConfig_triHomeo_iff (d := d) (k := k)
      (polyHomeomorphRealization T (e₁ y))).symm
    change y.1.support ∉ L ↔ supp (polyHomeomorphRealization T (e₁ y)).1 ∉ lcx d k
    rw [supp_polyHomeomorphRealization,
      Nerve.support_polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top T)]
    rfl
  let e' : {y : B.Realization // y.1.support ∉ L} ≃ₜ freeOpens d k := e.subtype h
  have : TauCeti.FiniteCWType {y : B.Realization // y.1.support ∉ L} :=
    AbstractSimplicialComplex.instFiniteCWTypeComplement B L
  exact e'.symm.finiteCWType

/-- **The cohomological dimension bound for the free configuration space**
(arXiv:1502.02975, Section 6). For every abelian group `M`, the cohomology of `Z_{d,k}`
vanishes above degree `(d − 1)k + 1`. -/
theorem subsingleton_cohomology_freeOpens_of_lt (hd : 2 ≤ d) (hk : 2 ≤ k) (hkd : k ≤ d + 1)
    (M : ModuleCat.{0} ℤ) {m : ℕ} (hm : (d - 1) * k + 1 < m) :
    Subsingleton ((TopCat.of (freeOpens d k)).singularCohomology ℤ₀ ℤ M m) := by
  have : NeZero k := ⟨by omega⟩
  have := finiteCWType_freeOpens d k
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  exact subsingleton_cohomology_of_homology_all (freeOpens d k) n
    (fun F => subsingleton_homology_freeOpens_of_lt hd hk hkd F hm) M

end MassPartition

end TopComb
