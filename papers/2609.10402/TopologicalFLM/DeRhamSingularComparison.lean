module

public import TopologicalFLM.SmoothSingularComparison
public import TopologicalFLM.SymplecticVolume
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham
import TopologicalFLM.DeRhamTheorem
import TopologicalFLM.WedgeIntegration
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.IntegralComparison
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! Integration on smooth simplices defines a map to ordinary real singular
cohomology. We transport it to the integral-chain convention used for cup
products in the vertex estimates. The transported map takes wedge products to
cup products (`deRhamToSingular_wedge`). Hence the top wedge power of a
symplectic form gives a nonzero cup power, and closed symplectic manifolds
satisfy the vertex estimate (`symplectic_vertices`). -/

public section
noncomputable section
namespace TopologicalFLM.Geometry
open CategoryTheory Limits HomologicalComplex TauCeti
open scoped Manifold ContDiff Simplicial
attribute [local instance 1500] ModuleCat.instLinear

private abbrev reals := ModuleCat.of ℝ ℝ
private abbrev forgetReal := ModuleCat.restrictScalars.{0} (Int.castRingHom ℝ)
private abbrev realCochains (K : SSet) := (K.chainComplex reals).linearYonedaObj ℝ reals

private def forgetRealCochainsAt (K : SSet.{0}) (i : ℕ) :
    ((forgetReal.mapHomologicalComplex _).obj (realCochains K)).X i ≅
      ((K.chainComplex reals).linearYonedaObj ℤ reals).X i := by
  apply LinearEquiv.toModuleIso
  exact (AddEquiv.refl _).toIntLinearEquiv

private def forgetRealCochains (K : SSet.{0}) :
    (forgetReal.mapHomologicalComplex _).obj (realCochains K) ≅
      (K.chainComplex reals).linearYonedaObj ℤ reals :=
  HomologicalComplex.Hom.isoOfComponents (forgetRealCochainsAt K) (by
    intro i j _
    ext z
    rfl)

private def realCohomologyIso (K : SSet.{0}) (n : ℕ) :
    forgetReal.obj ((realCochains K).homology n) ≅
      ((K.chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ (co ℝ)).homology n :=
  (((realCochains K).sc n).mapHomologyIso forgetReal).symm ≪≫
    homologyMapIso (forgetRealCochains K ≪≫ simplicialCochainComplexIntegralIso ℝ reals K) n

/-- On classes, the inverse of `realCohomologyIso` keeps the values of a cocycle. -/
private theorem realCohomologyIso_inv_homologyπ (K : SSet.{0}) (n : ℕ)
    (z : ((K.chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ (co ℝ)).cycles n) :
    ∃ z₀ : (realCochains K).cycles n,
      (realCohomologyIso K n).inv
          (((K.chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ (co ℝ)).homologyπ n z) =
        (realCochains K).homologyπ n z₀ ∧
      cochainValuesEquiv ℝ reals K n ((realCochains K).iCycles n z₀) =
        cochainValuesEquiv ℤ (co ℝ) K n
          (((K.chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ (co ℝ)).iCycles n z) := by
  let F := forgetReal
  let G := forgetRealCochains K ≪≫ simplicialCochainComplexIntegralIso ℝ reals K
  let S := (realCochains K).sc n
  let c := cyclesMap G.inv n z
  refine ⟨(S.mapCyclesIso F).hom c, ?_, ?_⟩
  · have e1 : (realCohomologyIso K n).inv
        (((K.chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ (co ℝ)).homologyπ n z) =
        (S.mapHomologyIso F).hom (homologyMap G.inv n
          (((K.chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ (co ℝ)).homologyπ n z)) := rfl
    refine e1.trans ((congrArg (fun t ↦ (S.mapHomologyIso F).hom t)
      (moduleCat_homologyMap_homologyπ G.inv n z)).trans ?_)
    exact ConcreteCategory.congr_hom (S.homologyπ_comp_mapHomologyIso_hom F) c
  · have h1 := ConcreteCategory.congr_hom (S.mapCyclesIso_hom_iCycles F) c
    have h2 := moduleCat_iCycles_cyclesMap_apply _ n G.inv z
    have h3 := congrArg (fun t ↦ cochainValuesEquiv ℝ reals K n t) (h1.trans h2)
    refine h3.trans ?_
    funext σ
    exact cochainValuesEquiv_simplicialCochainComplexIntegralIso_inv ℝ reals K n _ σ

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]

private abbrev restriction :=
  SSet.cochainComplexMap (R := reals) (k := ℝ) (M := reals) (smoothSingularSubcomplex I M).ι

private def smoothRestrictionIso (n : ℕ) :
    (realCochains (_root_.TopCat.toSSet.obj (_root_.TopCat.of M))).homology n ≅
      (realCochains (smoothSingularSubcomplex I M : SSet)).homology n := by
  have h := smooth_singular_cochain_comparison (M := M) I reals ℝ reals
  have := (quasiIsoAt_iff_isIso_homologyMap (restriction I M) n).1 (h.quasiIsoAt n)
  exact asIso (homologyMap (restriction I M) n)

/-- Restriction identifies the real-valued singular classes used by the
vertex theorem with cohomology of the real smooth singular cochains. -/
def realSmoothRestriction (n : ℕ) : (Class M ℝ n) ≃+
    (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).linearYonedaObj
      ℝ (ModuleCat.of ℝ ℝ)).homology n :=
  (realCohomologyIso (_root_.TopCat.toSSet.obj (_root_.TopCat.of M)) n).symm.toLinearEquiv.toAddEquiv.trans
    (smoothRestrictionIso I M n).toLinearEquiv.toAddEquiv

/-- Integration over smooth simplices, followed by inverse restriction, gives
an additive map to the singular cohomology used by the vertex bounds. -/
def deRhamToSingular (n : ℕ) : deRhamCohomology I M n →+ Class M ℝ n :=
  (realSmoothRestriction I M n).symm.toAddMonoidHom.comp (deRhamCohomology.integration I M n).toAddMonoidHom

/-- Restriction of the ordinary class recovers integration over smooth simplices. -/
theorem deRhamToSingular_restrict (n : ℕ) (a : deRhamCohomology I M n) :
    realSmoothRestriction I M n (deRhamToSingular I M n a) = deRhamCohomology.integration I M n a :=
  (realSmoothRestriction I M n).apply_symm_apply _

/-- The ordinary class vanishes precisely when its integration cocycle on
smooth singular simplices is a coboundary. -/
theorem deRhamToSingular_eq_zero_iff (n : ℕ) (a : deRhamCohomology I M n) :
    deRhamToSingular I M n a = 0 ↔ deRhamCohomology.integration I M n a = 0 := by
  rw [← deRhamToSingular_restrict,← (realSmoothRestriction I M n).map_zero]
  exact (realSmoothRestriction I M n).injective.eq_iff.symm

/-- Restriction to smooth simplices sends the class of an integral singular cocycle with real
values to the class of the restricted values. -/
private theorem realSmoothRestriction_homologyπ (n : ℕ)
    (z : (((_root_.TopCat.toSSet.obj (_root_.TopCat.of M)).chainComplex
      (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ (co ℝ)).cycles n) :
    ∃ w : (realCochains (smoothSingularSubcomplex I M : SSet)).cycles n,
      realSmoothRestriction I M n ((((_root_.TopCat.toSSet.obj (_root_.TopCat.of M)).chainComplex
        (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ (co ℝ)).homologyπ n z) =
        (realCochains (smoothSingularSubcomplex I M : SSet)).homologyπ n w ∧
      ∀ σ, cochainValuesEquiv ℝ reals _ n
          ((realCochains (smoothSingularSubcomplex I M : SSet)).iCycles n w) σ =
        cochainValuesEquiv ℤ (co ℝ) _ n
          ((((_root_.TopCat.toSSet.obj (_root_.TopCat.of M)).chainComplex
            (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ (co ℝ)).iCycles n z)
          ((smoothSingularSubcomplex I M).ι.app _ σ) := by
  obtain ⟨z₀, e, hv⟩ := realCohomologyIso_inv_homologyπ _ n z
  refine ⟨cyclesMap (restriction I M) n z₀, ?_, fun σ ↦ ?_⟩
  · change (homologyMap (restriction I M) n) ((realCohomologyIso _ n).inv _) = _
    rw [e]
    exact moduleCat_homologyMap_homologyπ _ n z₀
  · rw [moduleCat_iCycles_cyclesMap_apply, ← hv]
    exact cochainValuesEquiv_chainComplexMap ℝ reals _ (smoothSingularSubcomplex I M).ι n _ σ


section Values
open CochainValues

/-- Values of real cochains on simplices. -/
private def val (L : SSet.{0}) (n : ℕ) : (realCochains L).X n ≃ₗ[ℤ] (L _⦋n⦌ → ℝ) :=
  cochainValuesEquiv ℝ reals L n

private theorem val_d (L : SSet.{0}) (n : ℕ) (φ : (realCochains L).X n) :
    val L (n + 1) ((realCochains L).d n (n + 1) φ) = δV L (val L n φ) := by
  funext σ
  exact (cochainValuesEquiv_linearYonedaObj_d ℝ reals L n φ σ).trans (by simp [δV, zsmul_eq_mul]; rfl)

private theorem δV_iCycles (L : SSet.{0}) (n : ℕ) (w : (realCochains L).cycles n) :
    δV L (val L n ((realCochains L).iCycles n w)) = 0 := by
  rw [← val_d, moduleCat_d_iCycles_apply, map_zero]

private theorem homologyπ_eq_iff_Bd (L : SSet.{0}) (n : ℕ) (z w : (realCochains L).cycles n) :
    (realCochains L).homologyπ n z = (realCochains L).homologyπ n w ↔
      Bd L n (val L n ((realCochains L).iCycles n z) - val L n ((realCochains L).iCycles n w)) := by
  rw [← map_sub, ← map_sub]
  cases n with
  | zero =>
    rw [moduleCat_homologyπ_eq_iff _ CochainComplex.prev_nat_zero]
    change _ ↔ _ = 0
    rw [LinearEquiv.map_eq_zero_iff, map_sub]
    constructor
    · rintro ⟨y, hy⟩
      rw [← hy, (realCochains L).shape 0 0 (by simp)]
      rfl
    · intro h
      exact ⟨0, by rw [h, map_zero]⟩
  | succ m =>
    rw [moduleCat_homologyπ_eq_iff _ (CochainComplex.prev_nat_succ m), map_sub]
    change _ ↔ ∃ u, _ = δV L u
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨val L m y, by rw [← hy, val_d]⟩
    · rintro ⟨u, hu⟩
      refine ⟨(val L m).symm u, (val L (m + 1)).injective ?_⟩
      rw [val_d, hu, LinearEquiv.apply_symm_apply]

end Values

open MonoidalCategory in
private theorem values_cupCochain (X : TopCat.{0}) (p q n : ℕ) (h : p + q = n)
    (φ : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).X p ⟶ co ℝ)
    (ψ : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).X q ⟶ co ℝ)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainValuesEquiv ℤ (co ℝ) _ n
        (TauCeti.ChainComplex.cupCochain ℤ (X.alexanderWhitneyDiagonal (λ_ Postnikov.integers).inv)
          (Postnikov.multiplication ℝ) p q n h φ ψ) σ =
      cochainValuesEquiv ℤ (co ℝ) _ p φ
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op σ) *
        cochainValuesEquiv ℤ (co ℝ) _ q ψ
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval p q (by omega)).op σ) := by
  simp only [TauCeti.cochainValuesEquiv_apply]
  rw [← ModuleCat.comp_apply, TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal,
    ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul]
  simp only [Postnikov.multiplication, ModuleCat.hom_ofHom]
  rw [TensorProduct.lift.tmul]
  rfl

open CochainValues SimplexForms MonoidalCategory in
/-- **Integration takes wedge to cup.** The ordinary class of the wedge of two de Rham classes
is the cup product of their ordinary classes. -/
theorem deRhamToSingular_wedge (p q : ℕ) (a : deRhamCohomology I M p)
    (b : deRhamCohomology I M q) :
    deRhamToSingular I M (p + q) (deRhamCohomology.wedge I M p q a b) =
      Postnikov.cup (Postnikov.multiplication ℝ) rfl (deRhamToSingular I M p a)
        (deRhamToSingular I M q b) := by
  obtain ⟨α, rfl⟩ := deRhamCohomology.mk_surjective I p a
  obtain ⟨β, rfl⟩ := deRhamCohomology.mk_surjective I q b
  let K := (smoothSingularSubcomplex I M : SSet)
  let Cz := ((TopCat.toSSet.obj (TopCat.of M)).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj
    ℤ (co ℝ)
  obtain ⟨zx, hzx⟩ := Cz.moduleCat_homologyπ_surjective p (deRhamToSingular I M p (.mk I p α))
  obtain ⟨zy, hzy⟩ := Cz.moduleCat_homologyπ_surjective q (deRhamToSingular I M q (.mk I q β))
  obtain ⟨wx, ex, vx⟩ := realSmoothRestriction_homologyπ I M p zx
  obtain ⟨wy, ey, vy⟩ := realSmoothRestriction_homologyπ I M q zy
  have hI {k : ℕ} (φ : closedForms I M k) :
      val K k ((realCochains K).iCycles k (integrationCocycle I M k φ)) = intV φ.1 := by
    funext σ
    change cochainValuesEquiv ℝ reals K k
      ((realCochains K).iCycles k (integrationCocycle I M k φ)) σ = _
    rw [iCycles_integrationCocycle, cochainValuesEquiv_apply]
    exact (integrationCochain_ιChainComplex φ.1.1 σ 1).trans (one_smul _ _)
  have hR {k : ℕ} (φ : closedForms I M k) (z : Cz.cycles k) (w : (realCochains K).cycles k)
      (hz : Cz.homologyπ k z = deRhamToSingular I M k (.mk I k φ))
      (e : realSmoothRestriction I M k (Cz.homologyπ k z) = (realCochains K).homologyπ k w) :
      Bd K k (val K k ((realCochains K).iCycles k w) - intV φ.1) := by
    rw [← hI φ, ← homologyπ_eq_iff_Bd, ← e, hz, ← deRhamCohomology.integration_mk]
    exact (realSmoothRestriction I M k).apply_symm_apply _
  have key := cupV_sub_wedge rfl α.2 β.2 _ _ (hR α zx wx hzx ex) (hR β zy wy hzy ey)
    (δV_iCycles K q wy) (by rw [← hI α]; exact δV_iCycles K p _)
  have hcup : Postnikov.cup (Postnikov.multiplication ℝ) rfl (deRhamToSingular I M p (.mk I p α))
      (deRhamToSingular I M q (.mk I q β)) =
      Cz.homologyπ (p + q) (TauCeti.ChainComplex.cupCycles ℤ
        ((TopCat.of M).alexanderWhitneyDiagonal (λ_ Postnikov.integers).inv)
        (Postnikov.multiplication ℝ) p q (p + q) rfl zx zy) := by
    rw [← hzx, ← hzy]
    exact TopCat.singularCup_homologyπ _ ℤ _ _ p q (p + q) rfl zx zy
  obtain ⟨w, e, v⟩ := realSmoothRestriction_homologyπ I M (p + q) (TauCeti.ChainComplex.cupCycles ℤ
    ((TopCat.of M).alexanderWhitneyDiagonal (λ_ Postnikov.integers).inv)
    (Postnikov.multiplication ℝ) p q (p + q) rfl zx zy)
  have hw : val K (p + q) ((realCochains K).iCycles (p + q) w) =
      cupV K rfl (val K p ((realCochains K).iCycles p wx))
        (val K q ((realCochains K).iCycles q wy)) := by
    funext σ
    change cochainValuesEquiv ℝ reals K _ ((realCochains K).iCycles (p + q) w) σ = _
    rw [v σ, TauCeti.ChainComplex.iCycles_cupCycles]
    refine (values_cupCochain (TopCat.of M) p q (p + q) rfl _ _ _).trans ?_
    simp only [cupV]
    change _ = cochainValuesEquiv ℝ reals K p _ _ * cochainValuesEquiv ℝ reals K q _ _
    rw [vx, vy]
    rfl
  apply (realSmoothRestriction I M (p + q)).injective
  rw [hcup, e, deRhamCohomology.wedge_mk]
  change realSmoothRestriction I M (p + q) ((realSmoothRestriction I M (p + q)).symm _) = _
  rw [AddEquiv.apply_symm_apply]
  change deRhamCohomology.integration I M (p + q) _ = _
  rw [deRhamCohomology.integration_mk]
  symm
  rw [homologyπ_eq_iff_Bd, hw, hI]
  convert key using 2
  funext σ
  exact (W_pbσ σ α.1 β.1).symm


omit [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] in
/-- The first wedge power of a smooth `2`-form is the form itself. -/
private theorem wedgePow_one_two (α : SmoothForm I M ℝ 2) : SmoothForm.wedgePow α 1 = α := by
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  rw [SmoothForm.wedgePow_succ, SmoothForm.wedge_comm, SmoothForm.wedge_apply_zero_right,
    SmoothForm.wedgePow_apply]
  simp

attribute [local irreducible] deRhamToSingular

omit [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] in
/-- Wedge powers of a closed `2`-form are closed. -/
theorem wedgePow_mem_closedForms (α : closedForms I M 2) (l : ℕ) :
    SmoothForm.wedgePow α.1 (l + 1) ∈ closedForms I M (2 * (l + 1)) := by
  induction l with
  | zero => rw [wedgePow_one_two]; exact α.2
  | succ l ih => rw [SmoothForm.wedgePow_succ]; exact SmoothForm.wedge_mem_closedForms ih α.2

/-- The ordinary class of the `(l + 1)`-st wedge power of a closed `2`-form is the `(l + 1)`-st
cup power of the ordinary class of the form. -/
theorem posPower_deRhamToSingular (α : closedForms I M 2) (l : ℕ)
    (h : SmoothForm.wedgePow α.1 (l + 1) ∈ closedForms I M (2 * (l + 1))) :
    posPower (deRhamToSingular I M 2 (deRhamCohomology.mk I 2 α)) l =
      deRhamToSingular I M (2 * (l + 1)) (deRhamCohomology.mk I (2 * (l + 1)) ⟨_, h⟩) := by
  induction l with
  | zero =>
    rw [posPower]
    simp only [eq_mpr_eq_cast, cast_eq]
    have e : (⟨SmoothForm.wedgePow α.1 1, h⟩ : closedForms I M 2) = α :=
      Subtype.ext (wedgePow_one_two I M α.1)
    exact congrArg (fun c ↦ deRhamToSingular I M 2 (deRhamCohomology.mk I 2 c)) e.symm
  | succ l ih =>
    have e : (⟨SmoothForm.wedgePow α.1 (l + 1 + 1), h⟩ : closedForms I M (2 * (l + 1) + 2)) =
        ⟨SmoothForm.wedge (SmoothForm.wedgePow α.1 (l + 1)) α.1,
          SmoothForm.wedge_mem_closedForms (wedgePow_mem_closedForms I M α l) α.2⟩ :=
      Subtype.ext (SmoothForm.wedgePow_succ _ _)
    rw [posPower, ih (wedgePow_mem_closedForms I M α l)]
    refine (deRhamToSingular_wedge I M (2 * (l + 1)) 2 _ _).symm.trans ?_
    rw [deRhamCohomology.wedge_mk]
    exact congrArg (fun c ↦ deRhamToSingular I M _ (deRhamCohomology.mk I (2 * (l + 1) + 2) c)) e.symm

section Symplectic

variable {j : ℕ} {X V : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
  [ChartedSpace (Eu (j+1)) X] [IsManifold 𝓘(ℝ,Eu (j+1)) ∞ X] [Fintype V]

/-- **Closed symplectic manifolds.** A finite simplicial complex homotopy equivalent to a closed
symplectic manifold of dimension `2(j + 1)` satisfies the vertex estimate with `p = 2` and
`n = 2(j + 1)`: the `(j + 1)`-st cup power of the class of the symplectic form is nonzero. -/
theorem symplectic_vertices (K : AbstractSimplicialComplex V)
    (σ : SmoothTwoForm 𝓘(ℝ,Eu (j+1)) X) (h : σ.IsSymplectic)
    (e : ContinuousMap.HomotopyEquiv K.Realization X) :
    Postnikov.Estimates 2 (2*(j+1)) (Fintype.card V) := by
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (Eu (j+1)) X
  let J := 𝓘(ℝ,Eu (j+1))
  let α : closedForms J X 2 := ⟨σ,(mem_closedForms _ _).2 ((SmoothForm.isClosed_def _).1 h.isClosed)⟩
  have power := posPower_deRhamToSingular J X α j (wedgePow_mem_closedForms J X α j)
  apply cohomologically_symplectic K (j+1) e
  intro l hl
  obtain rfl : j=l := by omega
  refine ⟨deRhamToSingular J X 2 (deRhamCohomology.mk J 2 α), fun hz => ?_⟩
  rw [power,deRhamToSingular_eq_zero_iff] at hz
  exact symplectic_top_deRham_ne_zero (Nat.succ_pos _) h.isNondegenerate
    ((DeRham.integration_bijective J _).1 (hz.trans (map_zero _).symm))

end Symplectic
end TopologicalFLM.Geometry
