module

public import TopComb.Hedetniemi.Endgame.BorelHeight
public import TopComb.Hedetniemi.Endgame.NullFamilyDetector
public import TopComb.Hedetniemi.Endgame.CompactIndex
public import TopComb.Hedetniemi.Endgame.FinitePair

/-!
# From a nonzero Borel base class to finite counterexamples

A nonzero Borel base class gives a compact invariant subset of the nullhomotopy family with the
corresponding height. With a second compact free factor having a map from a sphere, no map to a
smaller sphere, and an equivariant map from the product to the sphere, this produces finite free
simplicial complexes with the corresponding indices.
-/

@[expose] public section

noncomputable section
open Set Topology Metric
open scoped unitInterval
open TopComb TopComb.Hedetniemi.Height Examples AbstractSimplicialComplex
attribute [local instance] TopComb.Hedetniemi.Endgame.nullUnitsAction
  TopComb.Hedetniemi.Endgame.nullUnitsContinuous
  AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.continuousConstSMul_realization

namespace TopComb.Hedetniemi.Endgame

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The original C₂ action and the ordinary units involution on actual
nullhomotopies are precisely the same action under the isomorphism. -/
theorem nullUnits_compatible (p : FixedCircle) (b : C(FixedCircle,FixedCircle)) (k : ℕ)
    (g : C2) (H : NullSpace p b k) :
    g • H = FadellHusseini.toUnits g • H := by
  by_cases hg : g=1
  · subst g
    rw [map_one,one_smul,one_smul]
  · have hold : ∀ g : C2, g≠1 → FadellHusseini.toUnits g = -1 := by decide
    rw [nullSpace_smul,ite_eq_right hg,hold g hg,nullUnits_neg]

/-- A nonzero base class yields the actual ordinary height of the based
nullhomotopy space; the sole freeness input is nonexistence of a nullhomotopy
in the fixed circle. -/
theorem null_height_of_baseClass (p : FixedCircle) (b : C(FixedCircle,FixedCircle))
    (k d : ℕ) (hd : 0<d) (hfree : ∀ H : NullSpace p b k, flip H ≠ H)
    (u : CyclicCohomologyRing.Coh 2 d)
    (hu : BorelEuler.baseClass 2 (NullSpace p b k) d u ≠ 0) :
    Z2.HeightGE (NullSpace p b k) d := by
  have : IsCancelSMul ℤˣ (NullSpace p b k) := Z2.isCancelSMul_of_ne
    (fun H => by rw [nullUnits_neg]; exact hfree H)
  exact heightGE_of_baseClass_nonzero (nullUnits_compatible p b k) hd u hu

/-- The compact detector in the actual based-nullhomotopy family. -/
theorem compact_null_of_baseClass (p : FixedCircle) (b : C(FixedCircle,FixedCircle))
    (k d : ℕ) (hd : 0<d) (hfree : ∀ H : NullSpace p b k, flip H ≠ H)
    (u : CyclicCohomologyRing.Coh 2 d)
    (hu : BorelEuler.baseClass 2 (NullSpace p b k) d u ≠ 0) :
    ∃ A : SubMulAction ℤˣ (NullSpace p b k),
      IsCompact (A : Set (NullSpace p b k)) ∧ Z2.HeightGE A d := by
  have : IsCancelSMul ℤˣ (NullSpace p b k) := Z2.isCancelSMul_of_ne
    (fun H => by rw [nullUnits_neg]; exact hfree H)
  exact height_compact_detector hd (null_height_of_baseClass p b k d hd hfree u hu)

/-- The iterated squaring families are free for the units action. -/
theorem Pj_square_flip_free (k r : ℕ) (H : Pj circlePt circleSquare k r) :
    flip H ≠ H := by
  let g : C2 := Multiplicative.ofAdd (1:ZMod 2)
  have hg : g ≠ 1 := by decide
  have h := Pj_square_free k r g hg H
  rw [nullSpace_smul,ite_eq_right hg] at h
  exact h

set_option maxHeartbeats 2000000 in
/-- The exact finite simplicial counterexample from an actual nonzero
Borel base class and the actual three cylinder conditions.
No assumption of the conclusion or of finite indices of the raw spaces. -/
theorem finite_counterexample_of_baseClass_and_cylinder
    (p : FixedCircle) (b : C(FixedCircle,FixedCircle)) (k d M n : ℕ)
    (hn : n<M) (hd : M≤d)
    (hfree : ∀ H : NullSpace p b k, flip H ≠ H)
    (u : CyclicCohomologyRing.Coh 2 d)
    (hu : BorelEuler.baseClass 2 (NullSpace p b k) d u ≠ 0)
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MulAction ℤˣ Y] [ContinuousConstSMul ℤˣ Y] [IsCancelSMul ℤˣ Y]
    (hy : ¬Z2.IndexLE Y (M-1))
    (hysphere : Z2.CoindexGE Y n)
    (hprod : Z2.IndexLE ((NullSpace p b k) × Y) n) :
    ∃ (T : Type) (_ : Fintype T) (_ : MulAction ℤˣ T)
      (L : AbstractSimplicialComplex T) (_ : L.IsSimplicialAction ℤˣ)
      (U : Type) (_ : Fintype U) (_ : MulAction ℤˣ U)
      (K : AbstractSimplicialComplex U) (_ : K.IsSimplicialAction ℤˣ),
      IsCancelSMul ℤˣ L.Realization ∧ IsCancelSMul ℤˣ K.Realization ∧
      Z2.ind L.Realization = M ∧ Z2.ind K.Realization = M ∧
      Z2.ind (L.Realization × K.Realization) = n := by
  obtain ⟨A,hAc,hAh⟩ := compact_null_of_baseClass p b k d (by omega) hfree u hu
  have hAcompact : CompactSpace A := isCompact_iff_compactSpace.mp hAc
  have hAne := hAh.nonempty
  have hAfree : IsCancelSMul ℤˣ A := Z2.isCancelSMul_of_ne
    (fun x hx => hfree x.val (by
      have he := congrArg Subtype.val hx
      change (-1:ℤˣ) • x.val = x.val at he
      rwa [nullUnits_neg] at he))
  have hYne := hysphere.nonempty
  obtain ⟨mx,hmx⟩ := exists_ind_eq_of_compact (X:=A)
  obtain ⟨my,hmy⟩ := exists_ind_eq_of_compact (X:=Y)
  have hAlb : (M:WithBot ℕ∞) ≤ Z2.ind A := by
    apply Z2.natCast_le_ind_iff.mpr
    refine ⟨hAne,fun j hj h => ?_⟩
    have he := hAh.le_of_indexLE h
    omega
  have hYlb : (M:WithBot ℕ∞) ≤ Z2.ind Y := by
    apply Z2.natCast_le_ind_iff.mpr
    exact ⟨hYne,fun j hj h => hy (h.mono (by omega))⟩
  have hp := hprod.pullback (prodMap (Z2.subtypeMap A) (EquivariantMap.id ℤˣ Y))
  obtain ⟨hX,hY,hXY⟩ := exact_index_products (by omega : n≤M) hmx hmy hAlb hYlb hysphere hp
  exact finite_pair_exact_indices hX hY hXY

end TopComb.Hedetniemi.Endgame
