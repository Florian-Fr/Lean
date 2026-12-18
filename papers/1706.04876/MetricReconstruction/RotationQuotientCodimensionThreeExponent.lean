module

public import MetricReconstruction.RotationQuotientIntegralTateShift
public import MetricReconstruction.RotationQuotientIntegralCover
public import MetricReconstruction.RotationQuotientDeckCohomology
import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SimplyConnected
import TauCeti.Topology.SeparatedMap

public section

/-!
# Exponent of integral codimension-three torsion
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits TauCeti TopComb TopComb.Discontinuity

namespace MetricReconstruction

open RegularFrame

/-- Integral homology of the compact Spin group vanishes in codimension one. -/
theorem isZero_spinCodimensionOneHomology (n : ℕ) (hn : 3 ≤ n) :
    IsZero (((singularChains ℤ).obj (TopCat.of (realCliffordSpinGroupZero (n + 1)))).homology
      ((n + 1).choose 2 - 1)) := by
  let Spin := realCliffordSpinGroupZero (n + 1)
  let X := SimplexRotationQuotient n
  let d := (n + 1).choose 2
  let j := d - 1
  let M := EuclideanSpace ℝ (Fin (j + 1))
  have hd : 6 ≤ d := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  have he : d = j + 1 := by omega
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  let : T2Space X := (simplexModuliHomeomorph n).symm.t2Space
  let : ChartedSpace M X := by
    change ChartedSpace (EuclideanSpace ℝ (Fin (j + 1))) (SimplexRotationQuotient n)
    rw [← he]
    exact rotationQuotientChartedSpace n
  let hq := spinSimplexQuotientCovering n
  let : ChartedSpace M Spin := pullbackChartedSpace hq.isLocalHomeomorph
  let : SimplyConnectedSpace Spin := simplyConnectedSpace_realCliffordSpinGroupZero _ (by omega)
  let e := singularHomologyIsoOfSimplyConnectedSpace (M := Spin) (E := M) (ModuleCat.of ℤ ℤ)
    (n := j) (by simp [M]) (1 : Spin)
  apply isZero_singularHomology_int_of_rational_and_nsmul_injective (TopCat.of Spin) j
  · exact isZero_spinFieldHomology_high ℚ n hn j (by omega) (by omega)
  · intro m hm
    induction m using Nat.recOnMul with
    | zero => exact (hm rfl).elim
    | one =>
      intro x y hxy
      simpa only [one_nsmul] using hxy
    | prime p hp =>
      let : Fact p.Prime := ⟨hp⟩
      exact codimensionOne_mul_prime_injective (1 : Spin) e.toLinearEquiv p
    | mul a b ha hb =>
      have ha' : a ≠ 0 := fun h => hm (h ▸ zero_mul b)
      have hb' : b ≠ 0 := fun h => hm (h ▸ mul_zero a)
      intro u v h
      exact ha ha' (hb hb' (by simpa only [mul_nsmul] using h))

private theorem injective_nsmul_singularChains_int (X : TopCat.{0}) (i r : ℕ) (hr : r ≠ 0) :
    Function.Injective fun x : ((singularChains ℤ).obj X).X i => r • x := by
  let e : ((singularChains ℤ).obj X).X i ≃ₗ[ℤ] _ :=
    (TopCat.toSSet.obj X).chainsLinearEquivFinsupp ℤ i
  intro a b hab
  apply e.injective
  have h : r • e a = r • e b := by simpa only [map_nsmul] using congrArg e hab
  ext s
  exact nsmul_right_injective hr (congrArg (fun u => u s) h)

private theorem nsmul_eq_zero_of_isOfFinAddOrder_quotientCovering_of_tateNegOne
    {G : Type} [Group G] [Fintype G] {E X : TopCat.{0}} [MulAction G E] {q : E ⟶ X}
    (hq : IsQuotientCoveringMap q G) (j m : ℕ)
    (hregular : letI := hq.toContinuousConstSMul
      ∀ r : ℕ, r ≠ 0 →
        Function.Injective fun x : ((singularChainsRep ℤ E G).opcycles j).V => r • x)
    (hm : letI := hq.toContinuousConstSMul
      ∀ x : tateCohomology ((singularChainsRep ℤ E G).opcycles j) (-1), m • x = 0)
    (x : ((singularChains ℤ).obj X).homology j) (hx : IsOfFinAddOrder x) : m • x = 0 := by
  let := hq.toContinuousConstSMul
  let C := singularChainsRep ℤ E G
  let F := Rep.coinvariantsFunctor.{0, 0, 0} ℤ G
  let e : ((F.mapHomologicalComplex _).obj C).homology j ≃ₗ[ℤ] ((singularChains ℤ).obj X).homology j :=
    ((HomologicalComplex.homologyFunctor _ _ j).mapIso (coinvariantChainsIsoBase (k := ℤ) hq)).toLinearEquiv
  obtain ⟨r, hr, hxr⟩ := hx.exists_nsmul_eq_zero
  have hx' : IsOfFinAddOrder (e.symm x) := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨r, hr, (map_nsmul e.symm r x).symm.trans ((congrArg e.symm hxr).trans (map_zero _))⟩
  have h := nsmul_eq_zero_of_isOfFinAddOrder_coinvariantHomology_of_tateNegOne C j m hregular hm
    (e.symm x) hx'
  exact e.symm.injective ((map_nsmul e.symm m x).trans (h.trans (map_zero _).symm))

set_option maxHeartbeats 800000 in
/-- Every annihilator of the third integral cohomology of the binary simplex group
annihilates the torsion in codimension-three integral homology of its rotation quotient. -/
theorem nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree_of_deckCohomology
    (n : ℕ) (hn : 3 ≤ n) [NeZero (n + 1)] (m : ℕ)
    (hm : ∀ α : groupCohomology (Rep.trivial ℤ (SpinSimplexGroup n).op ℤ) 3, m • α = 0)
    (x : ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology
      ((n + 1).choose 2 - 3)) (hx : IsOfFinAddOrder x) : m • x = 0 := by
  classical
  let Spin := realCliffordSpinGroupZero (n + 1)
  let G := (SpinSimplexGroup n).op
  let X := TopCat.of (SimplexRotationQuotient n)
  let E := TopCat.of Spin
  let M := EuclideanSpace ℝ (Fin ((n + 1).choose 2))
  let d := (n + 1).choose 2
  let j := d - 3
  have hd : 6 ≤ d := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  have hd' : d = j + 3 := by omega
  let : ChartedSpace M X := rotationQuotientChartedSpace n
  let : T2Space X := (simplexModuliHomeomorph n).symm.t2Space
  let : SimplyConnectedSpace Spin := simplyConnectedSpace_realCliffordSpinGroupZero _ (by omega)
  let : Finite (SpinSimplexGroup n) := (finite_spinSimplexGroup n).to_subtype
  let : Finite G := Finite.of_equiv _ (SpinSimplexGroup n).equivOp
  let : Fintype G := Fintype.ofFinite G
  let q : E ⟶ X := TopCat.ofHom
    ⟨(QuotientGroup.mk : Rotation n → SimplexRotationQuotient n) ∘ spinProjection n,
      continuous_quotient_mk'.comp (spinProjection n).continuous⟩
  let hq : IsQuotientCoveringMap q G := spinSimplexQuotientCovering n
  let := hq.toContinuousConstSMul
  let := hq.isCancelSMul
  let : T2Space E := hq.isCoveringMap.t2Space
  let : ChartedSpace M E := pullbackChartedSpace hq.isLocalHomeomorph
  let C := singularChainsRep ℤ E G
  let F := forget₂ (Rep.{0} ℤ G) (ModuleCat.{0} ℤ)
  have hM : Module.finrank ℝ M = d := by simp [M, d]
  have hproj (i : ℕ) : Module.Projective (MonoidAlgebra ℤ G) (C.X i).ρ.asModule := by
    have h : Projective (C.X i) := inferInstanceAs (Projective ((singularChainsRep ℤ E G).X i))
    rwa [← Rep.equivalenceModuleMonoidAlgebra.map_projective_iff, ← IsProjective.iff_projective] at h
  have hupper : C.ExactAt (j + 4) := exactAt_singularChainsRep_of_isZero E (j + 4)
    (isZero_singularHomology_of_lt (M := E) (E := M) (ModuleCat.of ℤ ℤ) rfl (by omega))
  have hmiddle : C.ExactAt (j + 2) := exactAt_singularChainsRep_of_isZero E (j + 2)
    ((show d - 1 = j + 2 by omega) ▸ isZero_spinCodimensionOneHomology n hn)
  have hlower : C.ExactAt (j + 1) := exactAt_singularChainsRep_of_isZero E (j + 1)
    ((show d - 2 = j + 1 by omega) ▸ isZero_spinCodimensionTwoHomology n hn)
  let : Module.Projective (MonoidAlgebra ℤ G) (C.opcycles (j + 4)).ρ.asModule :=
    moduleProjective_topOpcycles_quotientCovering (M := M) hq (j + 3) (hM.trans hd')
  let top := C.homology (j + 3)
  let : top.IsTrivial := isTrivial_homology_of_translations_homotopic E
    (fun g => ⟨spinDeckTranslationHomotopy n (by omega) g⟩) (j + 3)
  let eSpin := singularHomologyIsoOfSimplyConnectedSpace (M := Spin) (E := M) (ModuleCat.of ℤ ℤ)
    (n := j + 2) (by omega) (1 : Spin)
  let eModule : F.obj top ≅ ModuleCat.of ℤ ℤ := ((C.sc (j + 3)).mapHomologyIso F).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ (j + 3)).mapIso
      (singularChainsRepForget₂Iso ℤ E G) ≪≫ eSpin
  let eRep : top ≅ Rep.trivial ℤ G ℤ := Rep.mkIso
    (Representation.Equiv.mk eModule.toLinearEquiv (fun g => by
      ext u
      change eModule.toLinearEquiv (top.ρ g u) = eModule.toLinearEquiv u
      exact congrArg eModule.toLinearEquiv (Representation.isTrivial_apply top.ρ g u)))
  let eT := (tateNegOneOpcyclesIsoTateThreeTopHomology C j hproj hupper hmiddle hlower ≪≫
    (tateCohomologyFunctor 3).mapIso eRep ≪≫ (_root_.TateCohomology.isoGroupCohomology 3).app _).toLinearEquiv
  have hT (α : tateCohomology (C.opcycles j) (-1)) : m • α = 0 :=
    eT.injective ((map_nsmul eT m α).trans ((hm _).trans (map_zero _).symm))
  let D := (singularChains ℤ).obj E
  let eOp : F.obj (C.opcycles j) ≅ D.opcycles j := ((C.sc j).mapOpcyclesIso F).symm ≪≫
    HomologicalComplex.opcyclesMapIso (singularChainsRepForget₂Iso ℤ E G) j
  have hregular (r : ℕ) (hr : r ≠ 0) : Function.Injective fun u : (C.opcycles j).V => r • u := by
    have hH := injective_nsmul_singularHomology_of_isZero_modPrime E j (fun p hp => by
      let : Fact p.Prime := ⟨hp⟩
      exact isZero_spinFieldHomology_high (ZMod p) n hn (j + 1) (by omega) (by omega)) r hr
    have hX := injective_nsmul_singularChains_int E ((ComplexShape.down ℕ).next j) r hr
    have hOp := injective_nsmul_opcycles_of_injective_nsmul_homology D j r hH hX
    intro u v huv
    apply eOp.toLinearEquiv.injective
    apply hOp
    simpa only [map_nsmul] using congrArg eOp.toLinearEquiv huv
  exact nsmul_eq_zero_of_isOfFinAddOrder_quotientCovering_of_tateNegOne hq j m hregular hT x hx

/-- All codimension-three integral torsion of the four- and five-sphere rotation quotients
is annihilated by three. -/
theorem nsmul3_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree
    (n : ℕ) (hn : n = 4 ∨ n = 5)
    (x : ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology
      ((n + 1).choose 2 - 3)) (hx : IsOfFinAddOrder x) : (3 : ℕ) • x = 0 := by
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  exact nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree_of_deckCohomology n
    (by omega) 3 (nsmul3_binarySimplexGroupThirdCohomology_eq_zero n hn) x hx

end MetricReconstruction
