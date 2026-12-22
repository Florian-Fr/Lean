module

public import TopComb.GroupTheory.RealDimensions
public import TauCeti.RepresentationTheory.Simple.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.Irreducible

/-!
# Dimensions of simple cyclic representations

A finite-dimensional simple module for a commutative real algebra is its
quotient by a maximal ideal. That quotient embeds in the complex numbers, so
the real dimension is at most two. For a faithful representation of a nontrivial
group of odd prime power order, the parity of the moving part forces equality.
-/

@[expose] public section

namespace TopComb.NormalPlane

open CategoryTheory Module
open scoped MonoidAlgebra IsMulCommutative

/-- A finite-dimensional simple module for a commutative real algebra has
dimension at most two. -/
theorem finrank_simple_real_le_two (A V : Type*) [CommRing A] [Algebra ℝ A]
    [AddCommGroup V] [Module ℝ V] [Module A V] [IsScalarTower ℝ A V]
    [IsSimpleModule A V] [Module.Finite ℝ V] : finrank ℝ V ≤ 2 := by
  obtain ⟨I, hI, ⟨e⟩⟩ := (isSimpleModule_iff_quot_maximal (R := A) (M := V)).mp inferInstance
  let := Ideal.Quotient.field I
  let f := e.restrictScalars ℝ
  have := Module.Finite.equiv f
  let φ : (A ⧸ I) →ₐ[ℝ] ℂ := IsAlgClosed.lift
  rw [f.finrank_eq, ← Complex.finrank_real_complex]
  exact LinearMap.finrank_le_finrank_of_injective (f := φ.toLinearMap) φ.injective

variable {G : Type*} [Group G]

/-- The real upper bound for every simple representation of a cyclic group. -/
theorem finrank_real_le_two_of_simple_cyclic [IsCyclic G] (V : FDRep ℝ G) [Simple V] :
    finrank ℝ V ≤ 2 := by
  let e := Representation.asModuleEquiv V.ρ
  have := Module.Finite.equiv e.symm
  rw [← e.finrank_eq]
  exact finrank_simple_real_le_two ℝ[G] (Representation.asModule V.ρ)

/-- All simple complex representations of a cyclic group are one-dimensional. -/
theorem finrank_complex_of_simple_cyclic [IsCyclic G] (V : FDRep ℂ G) [Simple V] :
    finrank ℂ V = 1 := by
  let e := Representation.asModuleEquiv V.ρ
  have := Module.Finite.equiv e.symm
  rw [← e.finrank_eq]
  exact IsSimpleModule.finrank_eq_one_of_isMulCommutative ℂ[G] (Representation.asModule V.ρ) ℂ

/-- A faithful simple real representation of a nontrivial cyclic group of
odd prime power order has real dimension two. -/
theorem finrank_real_of_simple_cyclic {p : ℕ} [hp : Fact p.Prime] [Finite G]
    [Nontrivial G] [IsCyclic G] (hG : IsPGroup p G) (hodd : p ≠ 2)
    (V : FDRep ℝ G) [Simple V] (hV : Function.Injective V.ρ) : finrank ℝ V = 2 := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨m, hm⟩ := hG.exists_orderOf_eq_pow g
  have hpow : (V.ρ g) ^ (p ^ m) = 1 := by
    rw [← map_pow, ← hm, pow_orderOf_eq_one, map_one]
  obtain ⟨n, hn⟩ := BorelSmith.even_range_of_odd_order (V.ρ g) ((hp.out.odd_of_ne_two hodd).pow) hpow
  have hne : finrank ℝ (LinearMap.range (V.ρ g - 1)) ≠ 0 := by
    rw [Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot, sub_eq_zero]
    exact fun h => hg (hV (h.trans (map_one V.ρ).symm))
  have hle := LinearMap.finrank_range_le (V.ρ g - 1)
  have hbound := finrank_real_le_two_of_simple_cyclic V
  omega

end TopComb.NormalPlane
