module

public import MetricReconstruction.RotationQuotientRationalSeven

import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType

@[expose] public section

/-!
# Finite generation of integral Spin homology

The orbit fibration over the sphere identifies relative homology with shifted
fiber homology. The long exact sequence then propagates finite generation from
the finite discrete group `Spin(1)` to all positive ranks.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits TauCeti

namespace MetricReconstruction

private abbrev IntCoeff := ModuleCat.of ℤ ℤ
private abbrev Spin (n : ℕ) := TopCat.of (realCliffordSpinGroupZero n)
private abbrev H (X : TopCat.{0}) (j : ℕ) := ((singularChains ℤ).obj X).homology j

/-- The integral singular homology of every positive-rank compact Spin group
is finitely generated in every degree. -/
theorem finite_spinIntegralHomology (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    Module.Finite ℤ (((singularChains ℤ).obj (TopCat.of (realCliffordSpinGroupZero n))).homology j) := by
  revert j
  induction n, hn using Nat.le_induction with
  | base =>
    intro j
    let : FiniteCWType (realCliffordSpinGroupZero 1) := FiniteCWType.of_discreteTopology _
    exact finite_singularHomology_of_finiteCWType (realCliffordSpinGroupZero 1) IntCoeff j
  | succ n hn ih =>
    intro j
    obtain ⟨P, hP, hfib, hlo, hhi⟩ := exists_spinOrbitPair ℤ n hn
    let : Module.Finite ℤ (H P.snd j) := by
      obtain ⟨e⟩ := hfib j
      let : Module.Finite ℤ (H (Spin n) j) := ih j
      exact Module.Finite.equiv e.symm.toLinearEquiv
    let D : ModuleCat ℤ := P.singularHomology IntCoeff j
    let : Module.Finite ℤ D := by
      by_cases hj : j < n
      · let : Subsingleton D := ModuleCat.subsingleton_of_isZero (hlo j hj)
        infer_instance
      · obtain ⟨e⟩ := hhi (j - n)
        rw [Nat.sub_add_cancel (le_of_not_gt hj)] at e
        let : Module.Finite ℤ (H (Spin n) (j - n)) := ih (j - n)
        exact Module.Finite.equiv e.symm.toLinearEquiv
    let f : H P.snd j ⟶ H P.fst j := SSet.homologyMap (TopCat.toSSet.map P.map) IntCoeff j
    let g : H P.fst j ⟶ D := P.singularHomologyπ IntCoeff j
    have hExact : Function.Exact f.hom g.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (P.singularHomology_exact_space IntCoeff j)
    let : IsNoetherian ℤ (H P.fst j) :=
      isNoetherian_of_range_eq_ker f.hom g.hom hExact.linearMap_ker_eq.symm
    have hfinite : Module.Finite ℤ (H P.fst j) := inferInstance
    exact hP ▸ hfinite

end MetricReconstruction
