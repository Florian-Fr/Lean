module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientThirdCore
public import TopComb.MetricThickening.CriticalSphere.RotationQuotientSpinFiveIntegral

import TauCeti.AlgebraicTopology.Singular.Transfer.Basic

@[expose] public section

/-!
# Third integral homology of the simplex rotation quotient

The degree of the Spin cover annihilates the torsion in degree three.
In sphere dimension four it also annihilates the entire fourth homology.

The quotient `SO(n+1)/A_{n+2}` is the one in Theorem 5.4 and Remark 5.6 of M. Adamaszek, H. Adams,
F. Frick, *Metric reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits Module Set TauCeti TopComb
  TopComb.Discontinuity TopologicalSpace
open scoped ContinuousMap

namespace TopComb.CriticalSphere

open RegularFrame

/-- The integral third homology of compact `Spin(n)` is infinite cyclic for `n ≥ 5`. -/
theorem nonempty_spinThirdIntegralHomologyIso (n : ℕ) (hn : 5 ≤ n) :
    Nonempty (((singularChains ℤ).obj (TopCat.of (realCliffordSpinGroupZero n))).homology 3 ≅
      ModuleCat.of ℤ ℤ) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨spinFiveThirdIntegralHomologyIso⟩
  | succ n hn ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨f⟩ := nonempty_spinHomology_succIso ℤ (n - 1) 3 (by omega)
    have hf₁ : n - 1 + 1 = n := by omega
    have hf₂ : n - 1 + 2 = n + 1 := by omega
    rw [hf₁, hf₂] at f
    exact ⟨f.symm ≪≫ e⟩

/-- Transfer to the Spin cover followed by pushforward is multiplication by the
order of the binary simplex group. -/
theorem exists_spinTransfer_factorial (n j : ℕ) :
    ∃ (t : (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology j) ⟶
        ((singularChains ℤ).obj (TopCat.of (realCliffordSpinGroupZero (n + 1)))).homology j)
      (f : _ ⟶ _), t ≫ f = (n + 2).factorial • 𝟙 _ := by
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  let E := TopCat.of (realCliffordSpinGroupZero (n + 1))
  let X := TopCat.of (SimplexRotationQuotient n)
  let R := ModuleCat.of ℤ ℤ
  let q : E ⟶ X := TopCat.ofHom
    ⟨(QuotientGroup.mk : Rotation n → SimplexRotationQuotient n) ∘ spinProjection n,
      continuous_quotient_mk'.comp (spinProjection n).continuous⟩
  let hq : IsQuotientCoveringMap q (SpinSimplexGroup n).op := spinSimplexQuotientCovering n
  let : Finite (SpinSimplexGroup n) := (finite_spinSimplexGroup n).to_subtype
  let : Finite (SpinSimplexGroup n).op := Finite.of_equiv _ (SpinSimplexGroup n).equivOp
  have hcard (y : X) : Nat.card (q ⁻¹' {y}) = (n + 2).factorial := by
    obtain ⟨e, rfl⟩ := hq.surjective y
    exact (Nat.card_congr (hq.fiberEquivGroup ⟨e, rfl⟩)).trans (card_binarySimplexGroup n)
  let t := HomologicalComplex.homologyMap (hq.isCoveringMap.singularTransfer hq.finite_fiber R) j
  let f := SSet.homologyMap (TopCat.toSSet.map q) R j
  have htf : t ≫ f = (n + 2).factorial • 𝟙 _ :=
    hq.isCoveringMap.homologyMap_singularTransfer_comp_homologyMap hq.finite_fiber R hcard j
  exact ⟨t, f, htf⟩

/-- The order of the binary simplex group annihilates the torsion in third integral
homology for every sphere dimension at least four. -/
theorem factorial_nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientThirdHomology
    (n : ℕ) (hn : 4 ≤ n) (x : rotationQuotientThirdHomology n) (hx : IsOfFinAddOrder x) :
    (n + 2).factorial • x = 0 := by
  obtain ⟨t, f, htf⟩ := exists_spinTransfer_factorial n 3
  obtain ⟨e⟩ := nonempty_spinThirdIntegralHomologyIso (n + 1) (by omega)
  obtain ⟨m, hm, hz⟩ := hx.exists_nsmul_eq_zero
  have ht0 : t x = 0 := by
    apply e.toLinearEquiv.injective
    rw [map_zero]
    have ht : m • e.toLinearEquiv (t x) = 0 := by
      rw [← map_nsmul, ← map_nsmul]
      change e.toLinearEquiv (t.hom (m • x)) = 0
      rw [hz, map_zero, map_zero]
    have ht' : (m : ℤ) * e.toLinearEquiv (t x) = 0 := by
      simpa only [nsmul_eq_mul] using ht
    exact (mul_eq_zero.mp ht').resolve_left (by exact_mod_cast hm.ne')
  have h := ConcreteCategory.congr_hom htf x
  change f (t x) = (n + 2).factorial • x at h
  rw [ht0, map_zero] at h
  exact h.symm

/-- For the four-sphere rotation quotient, the order of every integral torsion element in
degree three divides `720`. -/
theorem addOrderOf_rotationQuotientFourThirdHomology_dvd (x : rotationQuotientThirdHomology 4)
    (hx : IsOfFinAddOrder x) : addOrderOf x ∣ 720 :=
  addOrderOf_dvd_of_nsmul_eq_zero
    (factorial_nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientThirdHomology 4 le_rfl x hx)

/-- The fourth integral homology of the four-sphere rotation quotient is killed by
the degree of the Spin cover. -/
theorem nsmul720_id_rotationQuotientFourFourthHomology_eq_zero :
    (720 : ℕ) • 𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 4))).homology 4) =
      0 := by
  obtain ⟨t, f, h⟩ := exists_spinTransfer_factorial 4 4
  rw [isZero_spinFiveFourthIntegralHomology.eq_of_tgt t 0, zero_comp] at h
  exact h.symm

end TopComb.CriticalSphere
