module

public import TopComb.Hedetniemi.Height.OctHeight
public import TopComb.Hedetniemi.Endgame.NullCompact

/-!
# The height-399 nullhomotopy family

The iterated fourth-power nullhomotopy family `LargeP` in sign dimension 128 has height at least
399 (`largeP_height399`), and so has a compact invariant subset and a finite free simplicial
complex detecting it.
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

/-- The nullhomotopy family of the 34-th iterate of the fourth power in sign dimension 128. -/
abbrev LargeP := Pj circlePt circleFourth 128 34

theorem Pj_fourth_flip_free (k r : ℕ) (H : Pj circlePt circleFourth k r) :
    flip H ≠ H := by
  let g : C2 := Multiplicative.ofAdd (1:ZMod 2)
  have hg : g ≠ 1 := by decide
  have h := Pj_fourth_free k r g hg H
  rw [nullSpace_smul,ite_eq_right hg] at h
  exact h

/-- The iterated fourth-power nullhomotopy family has height at least 399. -/
theorem largeP_height399 : Z2.HeightGE LargeP 399 := by
  obtain ⟨s,_,hs⟩ := Oct.fourth_height399_exists
  exact null_height_of_baseClass circlePt (iterateCircle circleFourth 34) 128 399
    (by decide) (Pj_fourth_flip_free 128 34) _ hs

/-- A compact invariant subset of the nullhomotopy family has ordinary height at least 399. -/
theorem largeP_compact_height399 :
    ∃ A : SubMulAction ℤˣ LargeP, IsCompact (A : Set LargeP) ∧ Z2.HeightGE A 399 := by
  obtain ⟨s,_,hs⟩ := Oct.fourth_height399_exists
  exact compact_null_of_baseClass circlePt (iterateCircle circleFourth 34) 128 399
    (by decide) (Pj_fourth_flip_free 128 34) _ hs

/-- A finite free simplicial complex of height at least 399 with an equivariant map to the
nullhomotopy family. -/
theorem largeP_finite_height399 :
    ∃ (T : Type) (_ : Fintype T) (_ : MulAction ℤˣ T)
      (K : AbstractSimplicialComplex T) (_ : K.IsSimplicialAction ℤˣ),
      IsCancelSMul ℤˣ K.Realization ∧ Z2.HeightGE K.Realization 399 ∧
      Nonempty (EquivariantMap ℤˣ K.Realization LargeP) :=
  finite_null_detector circlePt (iterateCircle circleFourth 34) 128 399
    (by decide) (Pj_fourth_flip_free 128 34) largeP_height399

/-- Arithmetic of the selected complex-K-theory alternative. -/
theorem large_parameters_exact :
    let k := 128
    let b := 8
    let R := 34
    let r := 2*R
    let K := 130
    let a := 138
    let J := 268
    let L := 268
    let n := 395
    let M := 398
    let N := 397
    k-1+R*b=399 ∧ (4:ℕ)^R=2^r ∧ n+1-k=J ∧ M-J=K ∧
      K+a≤L ∧ L≤J ∧ L%2=0 ∧ N=M-1 ∧ n<M ∧ M≤399 := by decide

/-- The remaining endgame implication for the exact pair (398,395).
All height, compactness of the first factor, truncation, and finite
simplicial approximation are already discharged. -/
theorem finite_large_counterexample_of_cylinder
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MulAction ℤˣ Y] [ContinuousConstSMul ℤˣ Y] [IsCancelSMul ℤˣ Y]
    (hy : ¬Z2.IndexLE Y 397) (hysphere : Z2.CoindexGE Y 395)
    (hprod : Z2.IndexLE (LargeP × Y) 395) :
    ∃ (T : Type) (_ : Fintype T) (_ : MulAction ℤˣ T)
      (L : AbstractSimplicialComplex T) (_ : L.IsSimplicialAction ℤˣ)
      (U : Type) (_ : Fintype U) (_ : MulAction ℤˣ U)
      (K : AbstractSimplicialComplex U) (_ : K.IsSimplicialAction ℤˣ),
      IsCancelSMul ℤˣ L.Realization ∧ IsCancelSMul ℤˣ K.Realization ∧
      Z2.ind L.Realization = 398 ∧ Z2.ind K.Realization = 398 ∧
      Z2.ind (L.Realization × K.Realization) = 395 := by
  obtain ⟨s,_,hs⟩ := Oct.fourth_height399_exists
  exact finite_counterexample_of_baseClass_and_cylinder circlePt
    (iterateCircle circleFourth 34) 128 399 398 395 (by decide) (by decide)
    (Pj_fourth_flip_free 128 34) _ hs hy hysphere hprod

end TopComb.Hedetniemi.Endgame
