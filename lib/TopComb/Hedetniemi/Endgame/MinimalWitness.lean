module

public import TopComb.Hedetniemi.Gysin.QuaternionSquareConeTransfer
public import TopComb.Hedetniemi.Endgame.NullCompact

/-!
# Height 12 for the iterated squaring family

The iterated squaring nullhomotopy family `MinimalP = Pj circlePt circleSquare 4 3` has height at
least 12
(`minimalP_height12`), so it has a compact invariant subset and a finite free simplicial complex
of height 12; with a suitable second factor this gives finite complexes with indices 12, 12 and 11
(`finite_minimal_counterexample_of_cylinder`).
-/

@[expose] public section

noncomputable section
open Set Topology
open TopComb TopComb.Hedetniemi.Height AbstractSimplicialComplex
attribute [local instance] TopComb.Hedetniemi.Endgame.nullUnitsAction
  TopComb.Hedetniemi.Endgame.nullUnitsContinuous
  AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.continuousConstSMul_realization
namespace TopComb.Hedetniemi.Endgame

/-- The nullhomotopy family of the third iterate of the squaring map in sign dimension 4. -/
abbrev MinimalP := Pj circlePt circleSquare 4 3

/-- The actual degree-eight based nullhomotopy family has height at
least twelve for its free involution. -/
theorem minimalP_height12 : Z2.HeightGE MinimalP 12 := by
  obtain ⟨s,_,hs⟩ := TopComb.Hedetniemi.Height.Minimal.square_height12_exists
  exact null_height_of_baseClass circlePt (iterateCircle circleSquare 3) 4 12
    (by decide) (Pj_square_flip_free 4 3) _ hs

theorem minimalP_compact_height12 :
    ∃ A : SubMulAction ℤˣ MinimalP, IsCompact (A : Set MinimalP) ∧ Z2.HeightGE A 12 := by
  obtain ⟨s,_,hs⟩ := TopComb.Hedetniemi.Height.Minimal.square_height12_exists
  exact compact_null_of_baseClass circlePt (iterateCircle circleSquare 3) 4 12
    (by decide) (Pj_square_flip_free 4 3) _ hs

/-- An actual finite free simplicial detector of the height-12 family,
admitting a continuous equivariant map into the nullhomotopy family. -/
theorem minimalP_finite_height12 :
    ∃ (T : Type) (_ : Fintype T) (_ : MulAction ℤˣ T)
      (K : AbstractSimplicialComplex T) (_ : K.IsSimplicialAction ℤˣ),
      IsCancelSMul ℤˣ K.Realization ∧ Z2.HeightGE K.Realization 12 ∧
      Nonempty (EquivariantMap ℤˣ K.Realization MinimalP) :=
  finite_null_detector circlePt (iterateCircle circleSquare 3) 4 12
    (by decide) (Pj_square_flip_free 4 3) minimalP_height12

/-- Finite complexes with indices 12, 12 and 11 from a compact free factor `Y` with index above
11, coindex at least 11 and a product map from `MinimalP × Y` to `S¹¹`. -/
theorem finite_minimal_counterexample_of_cylinder
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MulAction ℤˣ Y] [ContinuousConstSMul ℤˣ Y] [IsCancelSMul ℤˣ Y]
    (hy : ¬Z2.IndexLE Y 11) (hysphere : Z2.CoindexGE Y 11)
    (hprod : Z2.IndexLE (MinimalP × Y) 11) :
    ∃ (T : Type) (_ : Fintype T) (_ : MulAction ℤˣ T)
      (L : AbstractSimplicialComplex T) (_ : L.IsSimplicialAction ℤˣ)
      (U : Type) (_ : Fintype U) (_ : MulAction ℤˣ U)
      (K : AbstractSimplicialComplex U) (_ : K.IsSimplicialAction ℤˣ),
      IsCancelSMul ℤˣ L.Realization ∧ IsCancelSMul ℤˣ K.Realization ∧
      Z2.ind L.Realization = 12 ∧ Z2.ind K.Realization = 12 ∧
      Z2.ind (L.Realization × K.Realization) = 11 := by
  obtain ⟨s,_,hs⟩ := TopComb.Hedetniemi.Height.Minimal.square_height12_exists
  exact finite_counterexample_of_baseClass_and_cylinder circlePt
    (iterateCircle circleSquare 3) 4 12 12 11 (by decide) (by decide)
    (Pj_square_flip_free 4 3) _ hs hy hysphere hprod

end TopComb.Hedetniemi.Endgame
