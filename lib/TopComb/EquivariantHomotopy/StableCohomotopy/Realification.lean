module

public import TopComb.EquivariantHomotopy.StableTheory.HomologyTheories
public import TauCeti.RepresentationTheory.RepresentationRing.Injective
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.RepresentationTheory.RestrictScalars
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Basic

/-!
# The homomorphisms from `R(G)` to `RO(G)` and to `ℤ`

For a finite group `G` the restriction of scalars from `ℂ` to `ℝ` defines a homomorphism
`R(G) → RO(G)` (`TopComb.realification`), and the dimension defines homomorphisms `RO(G) → ℤ`
(`TopComb.realDimension`) and `V ↦ dim_ℝ V` from `R(G)` to `ℤ`
(`TopComb.realification_dimension`). These are the maps which T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, p. 145, names for the grading of stable equivariant theories.

Here `RO(G)` is the ring `repRing ℝ G`.
-/

@[expose] public section

noncomputable section

open TauCeti Module CategoryTheory

universe v

namespace TopComb

/-- The trace over `ℝ` of a complex linear map is the trace in `ℂ/ℝ` of its complex trace. -/
theorem trace_restrictScalars_real {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] V) :
    LinearMap.trace ℝ V (f.restrictScalars ℝ) = Algebra.trace ℝ ℂ (LinearMap.trace ℂ V f) := by
  classical
  let b := finBasis ℂ V
  rw [LinearMap.trace_eq_matrix_trace ℝ (Complex.basisOneI.smulTower' b),
    LinearMap.restrictScalars_toMatrix, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace,
    Matrix.trace, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.trace_eq_matrix_trace Complex.basisOneI]
  rfl

variable {G : Type v} [Group G]

section Realify

variable (V : FDRep ℂ G)

/-- The real representation which underlies a complex representation. -/
def realifyRep : FDRep ℝ G :=
  FDRep.of (Representation.restrictScalars ℝ V.ρ : Representation ℝ G V)

theorem character_realifyRep (g : G) :
    (realifyRep V).character g = Algebra.trace ℝ ℂ (V.character g) := by
  refine Eq.trans (congrArg (LinearMap.trace ℝ V) (LinearMap.ext fun v ↦ ?_))
    (trace_restrictScalars_real (V.ρ g))
  exact Representation.restrictScalars_apply ℝ V.ρ g v

end Realify

variable (G) in
/-- **The homomorphism `R(G) → RO(G)`** which forgets the complex structure of a representation. -/
def realification [Finite G] : repRing ℂ G →+ repRing ℝ G :=
  SplitK0.lift
    { obj := fun V ↦ SplitK0.of (realifyRep V)
      map_iso := fun V W i ↦ repRingCharacter_injective (funext fun g ↦ by
        rw [repRingCharacter_of, repRingCharacter_of, character_realifyRep, character_realifyRep,
          FDRep.char_iso i])
      map_biprod := fun V W ↦ repRingCharacter_injective (funext fun g ↦ by
        rw [map_add, Pi.add_apply, repRingCharacter_of, repRingCharacter_of, repRingCharacter_of,
          character_realifyRep, character_realifyRep, character_realifyRep, FDRep.char_biprod,
          Pi.add_apply, map_add]) }

theorem realification_of [Finite G] (V : FDRep ℂ G) :
    realification G (SplitK0.of V) = SplitK0.of (realifyRep V) := SplitK0.lift_of _ _

/-- The class in `RO(G)` of a real representation. -/
def realClass (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction G V] [SMulCommClass G ℝ V] : repRing ℝ G :=
  SplitK0.of (FDRep.of (Representation.ofDistribMulAction ℝ G V))

/-- The class of a complex representation `V` maps to the class of the underlying real
representation. -/
theorem realification_repClass [Finite G] (V : ComplexRep G) [SMulCommClass G ℝ V] :
    realification G V.repClass = realClass (G := G) V := by
  rw [ComplexRep.repClass, realification_of, realClass]
  refine repRingCharacter_injective (funext fun g ↦ ?_)
  rw [repRingCharacter_of, repRingCharacter_of, character_realifyRep]
  exact (trace_restrictScalars_real _).symm

variable (G) in
/-- **The homomorphism `RO(G) → ℤ`**, `V ↦ dim_ℝ V`. -/
def realDimension : repRing ℝ G →+ ℤ :=
  SplitK0.lift
    { obj := fun V ↦ (finrank ℝ V : ℤ)
      map_iso := fun V W i ↦ congrArg _ (FDRep.isoToLinearEquiv i).finrank_eq
      map_biprod := fun V W ↦ by
        have h := congrFun (FDRep.char_biprod V W) 1
        rw [Pi.add_apply, FDRep.char_one, FDRep.char_one, FDRep.char_one] at h
        exact_mod_cast h }

theorem realDimension_realClass (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction G V] [SMulCommClass G ℝ V] :
    realDimension G (realClass V) = finrank ℝ V := SplitK0.lift_of _ _

/-- **The augmentation** `R(G) → ℤ`, `V ↦ dim_ℝ V`, is twice the complex dimension. -/
theorem realification_dimension [Finite G] (V : ComplexRep G) :
    realDimension G (realification G V.repClass) = 2 * finrank ℂ V := by
  rw [ComplexRep.repClass, realification_of]
  refine (SplitK0.lift_of _ _).trans ?_
  change (finrank ℝ (realifyRep (FDRep.of (Representation.ofDistribMulAction ℂ G V))) : ℤ) = _
  have h : finrank ℝ (realifyRep (FDRep.of (Representation.ofDistribMulAction ℂ G V))) =
      2 * finrank ℂ V := finrank_real_of_complex V
  exact_mod_cast h

end TopComb
