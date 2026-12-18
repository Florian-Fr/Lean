module

public import MetricReconstruction.RotationQuotientEquivariantHomology
public import MetricReconstruction.RotationQuotientFiniteCoefficients
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Resolution
import TauCeti.AlgebraicTopology.Singular.ModuleChains.GroupHomology
import TauCeti.Topology.Covering.Quotient
import TauCeti.Topology.SeparatedMap

public section

/-!
# Integral codimension-two homology of the rotation quotients

Equivariant singular chains compute the homology of each finite deck quotient.
The dimension bound on the Sylow intermediate quotients supplies exactness
for the Tate-cohomology argument, and the perfect deck group acts trivially
on top homology. The prime-field result then gives integral vanishing by
the Bockstein criterion.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits MonoidalCategory Rep TauCeti TopComb
  TopComb.Discontinuity
open scoped ContinuousMap

namespace MetricReconstruction

section Cover

variable {k G : Type} [CommRing k] [Group G]

private def coinvariantChainsIsoTensorUnit (C : ChainComplex (Rep.{0} k G) ℕ) :
    ((Rep.coinvariantsFunctor k G).mapHomologicalComplex _ |>.obj C) ≅
      C.coinvariantsTensorObj (Rep.trivial k G k) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun i => (Rep.coinvariantsFunctor k G).mapIso (λ_ (C.X i)).symm) ?_
  intro i j _
  let F := Rep.coinvariantsFunctor k G
  change F.map (λ_ (C.X i)).inv ≫ F.map (𝟙_ (Rep.{0} k G) ◁ C.d i j) =
    F.map (C.d i j) ≫ F.map (λ_ (C.X j)).inv
  rw [← F.map_comp, ← F.map_comp, leftUnitor_inv_naturality]

/-- The coinvariants of the equivariant singular chains of a quotient covering calculate the
singular chains of the base. -/
def coinvariantChainsIsoBase {E X : TopCat.{0}} [MulAction G E] {q : E ⟶ X}
    (hq : IsQuotientCoveringMap q G) :
    letI := hq.toContinuousConstSMul
    ((Rep.coinvariantsFunctor k G).mapHomologicalComplex _ |>.obj (singularChainsRep k E G)) ≅
      (singularChains k).obj X :=
  letI := hq.toContinuousConstSMul
  coinvariantChainsIsoTensorUnit _ ≪≫ hq.singularChainsRepCoinvariantsTensorIso k

private def restrictSingularChainsRepIso (E : TopCat.{0}) [MulAction G E] [ContinuousConstSMul G E]
    (P : Subgroup G) : singularChainsRep k E P ≅
      ((Rep.resFunctor P.subtype).mapHomologicalComplex _ |>.obj (singularChainsRep k E G)) := by
  let hEq (g : P) (x : E) : (𝟙 E) (g • x) = P.subtype g • (𝟙 E) x := rfl
  let f := singularChainsRepResMap k (𝟙 E) (φ := P.subtype) hEq
  have hiso (i : ℕ) : IsIso (f.f i) := by
    have h (x : ((singularChains k).obj E).X i) : (f.f i).hom x = x := by
      exact (singularChainsRepResMap_f_hom_apply k (𝟙 E) hEq i x).trans (by
        rw [CategoryTheory.Functor.map_id, HomologicalComplex.id_f]
        rfl)
    have : Mono (f.f i) := (Rep.mono_iff_injective _).mpr fun x y hxy => by
      exact (h x).symm.trans (hxy.trans (h y))
    have : Epi (f.f i) := (Rep.epi_iff_surjective _).mpr fun x => ⟨x, h x⟩
    exact isIso_of_mono_of_epi _
  exact HomologicalComplex.Hom.isoOfComponents (fun i => asIso (f.f i)) (fun i j _ => f.comm i j)

private def groupActionOnForget (g : G) : (forget₂ (Rep.{0} k G) (ModuleCat.{0} k)) ⟶
    (forget₂ (Rep.{0} k G) (ModuleCat.{0} k)) where
  app A := ModuleCat.ofHom (A.ρ g)
  naturality _ _ f := ModuleCat.hom_ext (f.hom.isIntertwining' g).symm

/-- Translations that are homotopic to the identity induce the trivial representation on
singular homology. -/
theorem isTrivial_homology_of_translations_homotopic (E : TopCat.{0})
    [MulAction G E] [ContinuousConstSMul G E]
    (h : ∀ g : G, Nonempty (TopCat.Homotopy
      (TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩) (𝟙 E))) (j : ℕ) :
    ((singularChainsRep k E G).homology j).IsTrivial := by
  let C := singularChainsRep k E G
  let F := forget₂ (Rep.{0} k G) (ModuleCat.{0} k)
  let S := C.sc j
  refine ⟨fun g => ?_⟩
  let τ : F ⟶ F := groupActionOnForget g
  let φ := (NatTrans.mapHomologicalComplex τ (ComplexShape.down ℕ)).app C
  let act : E ⟶ E := TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩
  have hφ : φ ≫ (singularChainsRepForget₂Iso k E G).hom =
      (singularChainsRepForget₂Iso k E G).hom ≫ (singularChains k).map act := by
    apply HomologicalComplex.Hom.ext
    funext i
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, singularChainsRepForget₂Iso_hom_f]
    apply ModuleCat.hom_ext
    change LinearMap.id.comp ((C.X i).ρ g) = (((singularChains k).map act).f i).hom.comp LinearMap.id
    rw [LinearMap.id_comp, LinearMap.comp_id]
    exact singularChainsRepresentation_apply i g
  have hh := (h g).some.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of k k) j
  change HomologicalComplex.homologyMap ((singularChains k).map act) j =
    HomologicalComplex.homologyMap ((singularChains k).map (𝟙 E)) j at hh
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] at hh
  have hhom : HomologicalComplex.homologyMap φ j = 𝟙 _ := by
    apply (cancel_mono (HomologicalComplex.homologyMap (singularChainsRepForget₂Iso k E G).hom j)).mp
    rw [Category.id_comp, ← HomologicalComplex.homologyMap_comp, hφ,
      HomologicalComplex.homologyMap_comp, hh, Category.comp_id]
  have ha := NatTrans.app_homology τ S
  change ModuleCat.ofHom ((C.homology j).ρ g) =
    (S.mapHomologyIso F).inv ≫ HomologicalComplex.homologyMap φ j ≫ (S.mapHomologyIso F).hom at ha
  rw [hhom] at ha
  have he := congrArg ModuleCat.Hom.hom ha
  simp only [ModuleCat.hom_ofHom, ModuleCat.hom_comp] at he
  exact he.trans (congrArg ModuleCat.Hom.hom (S.mapHomologyIso F).inv_hom_id)

private theorem isZero_tateOne_of_isTrivial_of_perfect [Fintype G]
    [Subsingleton (Group.Abelianization G)]
    (A : Rep.{0} k G) [A.IsTrivial] : IsZero (tateCohomology A 1) := by
  let e := (_root_.TateCohomology.isoGroupCohomology 1).app A ≪≫ groupCohomology.H1IsoOfIsTrivial A
  refine (ModuleCat.isZero_iff_subsingleton.mpr ?_).of_iso e
  apply (subsingleton_iff_forall_eq 0).mpr
  intro f
  ext g
  have h : Group.Abelianization.of g = 1 := Subsingleton.elim _ _
  have hf := congrArg (Group.Abelianization.lift f.toMultiplicativeRight) h
  rw [Group.Abelianization.lift_apply_of, map_one] at hf
  exact congrArg Multiplicative.toAdd hf

private theorem restrict_quotientCovering {E X : TopCat.{0}} [MulAction G E] {q : E ⟶ X}
    (hq : IsQuotientCoveringMap q G) (P : Subgroup G) :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel P E)) P := by
  let := hq.toContinuousConstSMul
  refine ⟨isQuotientMap_quotient_mk', inferInstance, Quotient.eq'', ?_⟩
  intro x
  obtain ⟨U, hx, hU⟩ := hq.disjoint x
  exact ⟨U, hx, fun g hg => Subtype.ext (hU g hg)⟩

/-- A local homeomorphism pulls back the charted-space structure of its target. -/
@[instance_reducible]
def pullbackChartedSpace {M E X : Type} [TopologicalSpace M] [TopologicalSpace E]
    [TopologicalSpace X] [ChartedSpace M X] {r : E → X} (hr : IsLocalHomeomorph r) :
    ChartedSpace M E where
  atlas := Set.range (fun z => (hr.localInverseAt z).symm.trans (chartAt M (r z)))
  chartAt z := (hr.localInverseAt z).symm.trans (chartAt M (r z))
  mem_chart_source z := by simp
  chart_mem_atlas z := Set.mem_range_self z

/-- The coinvariants under a subgroup compute the singular chains of its orbit quotient. -/
def restrictedCoinvariantChainsIso {E X : TopCat.{0}} [MulAction G E] {q : E ⟶ X}
    (hq : IsQuotientCoveringMap q G) (P : Subgroup G) :
    letI := hq.toContinuousConstSMul
    ((Rep.resFunctor (k := k) P.subtype ⋙ Rep.coinvariantsFunctor k P).mapHomologicalComplex
      _ |>.obj (singularChainsRep k E G)) ≅
      (singularChains k).obj (TopCat.of (MulAction.orbitRel.Quotient P E)) := by
  let := hq.toContinuousConstSMul
  let qP : E ⟶ TopCat.of (MulAction.orbitRel.Quotient P E) :=
    TopCat.ofHom ⟨Quotient.mk _, continuous_quotient_mk'⟩
  have hqP : IsQuotientCoveringMap qP P := restrict_quotientCovering hq P
  let e := (Rep.coinvariantsFunctor k P).mapHomologicalComplex _ |>.mapIso
    (restrictSingularChainsRepIso (k := k) E P).symm
  exact e ≪≫ coinvariantChainsIsoBase hqP

/-- The intermediate orbit quotient inherits the charted-space structure and Hausdorffness
of the base of a quotient covering. -/
theorem orbitQuotient_chartedSpace {E X : TopCat.{0}} [MulAction G E] {q : E ⟶ X}
    (hq : IsQuotientCoveringMap q G) (P : Subgroup G)
    {M : Type} [TopologicalSpace M] [T2Space X] [ChartedSpace M X] :
    let Y := TopCat.of (MulAction.orbitRel.Quotient P E)
    T2Space Y ∧ Nonempty (ChartedSpace M Y) := by
  let Y := TopCat.of (MulAction.orbitRel.Quotient P E)
  let qP : E ⟶ Y := TopCat.ofHom ⟨Quotient.mk _, continuous_quotient_mk'⟩
  have hqP : IsQuotientCoveringMap qP P := restrict_quotientCovering hq P
  let r : Y → X := Quotient.lift q fun _ _ h => hq.apply_eq_iff_mem_orbit.mpr (by
    obtain ⟨p, hp⟩ := h
    exact ⟨p, hp⟩)
  have hr := hq.isCoveringMap_of_comp hqP (r := r) rfl
  exact ⟨hr.t2Space, ⟨pullbackChartedSpace hr.isLocalHomeomorph⟩⟩

/-- Coinvariants of equivariant singular chains under a subgroup have zero homology above
the dimension of the base manifold of the full quotient covering. -/
theorem isZero_restricted_coinvariantChains_above {E X : TopCat.{0}}
    [MulAction G E] {q : E ⟶ X} (hq : IsQuotientCoveringMap q G) (P : Subgroup G)
    {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [T2Space X] [ChartedSpace M X] (j : ℕ) (hj : Module.finrank ℝ M < j) :
    letI := hq.toContinuousConstSMul
    IsZero ((((Rep.resFunctor (k := k) P.subtype ⋙ Rep.coinvariantsFunctor k P).mapHomologicalComplex
      _).obj (singularChainsRep k E G)).homology j) := by
  let Y := TopCat.of (MulAction.orbitRel.Quotient P E)
  obtain ⟨hT2, ⟨hchart⟩⟩ := orbitQuotient_chartedSpace hq P (M := M)
  let : T2Space Y := hT2
  let : ChartedSpace M Y := hchart
  have hz := isZero_singularHomology_of_lt (M := Y) (E := M) (ModuleCat.of k k) rfl hj
  exact hz.of_iso ((HomologicalComplex.homologyFunctor _ _ j).mapIso
    (restrictedCoinvariantChainsIso hq P))

/-- Equivariant singular chains are exact in a degree where ordinary singular homology vanishes. -/
theorem exactAt_singularChainsRep_of_isZero (E : TopCat.{0}) [MulAction G E]
    [ContinuousConstSMul G E] (i : ℕ) (hz : IsZero (((singularChains k).obj E).homology i)) :
    (singularChainsRep k E G).ExactAt i := by
  let C := singularChainsRep k E G
  let F := forget₂ (Rep.{0} k G) (ModuleCat.{0} k)
  have hF : IsZero (F.obj (C.homology i)) := hz.of_iso
    (((C.sc i).mapHomologyIso F).symm ≪≫
      (HomologicalComplex.homologyFunctor _ _ i).mapIso (singularChainsRepForget₂Iso k E G))
  apply (C.exactAt_iff_isZero_homology i).mpr
  apply (IsZero.iff_id_eq_zero _).mpr
  apply F.map_injective
  rw [F.map_id, F.map_zero]
  exact hF.eq_of_src _ _

end Cover

open RegularFrame

/-- Every right deck translation of the binary simplex group on its connected compact Spin
cover is homotopic to the identity. -/
def spinDeckTranslationHomotopy (n : ℕ) (hn : 2 ≤ n) [NeZero (n + 1)]
    (g : (SpinSimplexGroup n).op) :
    letI := (spinSimplexQuotientCovering n).toContinuousConstSMul
    TopCat.Homotopy
      (TopCat.ofHom ⟨(g • · : realCliffordSpinGroupZero (n + 1) → _), continuous_const_smul g⟩)
      (𝟙 (TopCat.of (realCliffordSpinGroupZero (n + 1)))) := by
  let Spin := realCliffordSpinGroupZero (n + 1)
  letI : SimplyConnectedSpace Spin := simplyConnectedSpace_realCliffordSpinGroupZero _ (by omega)
  let γ : Path ((MulOpposite.unop g.val : Spin)) 1 := PathConnectedSpace.somePath _ _
  refine { toFun := fun z => z.2 * γ z.1
           continuous_toFun := continuous_snd.mul (γ.continuous.comp continuous_fst)
           map_zero_left := ?_
           map_one_left := ?_ }
  · intro z
    change z * γ 0 = z * MulOpposite.unop g.val
    rw [γ.source]
  · intro z
    change z * γ 1 = z
    rw [γ.target, mul_one]

private theorem isZero_coinvariant_cover_topPred {k G : Type} [Field k] [Group G] [Fintype G]
    [Subsingleton (Group.Abelianization G)] {p : ℕ} [Fact p.Prime] [CharP k p]
    {E X : TopCat.{0}} [MulAction G E] {q : E ⟶ X} (hq : IsQuotientCoveringMap q G)
    {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [T2Space X] [ChartedSpace M X] (j : ℕ) (hj : Module.finrank ℝ M = j + 2)
    (htrans : letI := hq.toContinuousConstSMul
      ∀ g : G, Nonempty (TopCat.Homotopy
        (TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩) (𝟙 E)))
    (hupper : IsZero (((singularChains k).obj E).homology (j + 3)))
    (hmiddle : IsZero (((singularChains k).obj E).homology (j + 1)))
    (hlower : IsZero (((singularChains k).obj E).homology j)) :
    IsZero (((singularChains k).obj X).homology (j + 1)) := by
  classical
  let := hq.toContinuousConstSMul
  let := hq.isCancelSMul
  let C := singularChainsRep k E G
  have hex (i : ℕ) (hz : IsZero (((singularChains k).obj E).homology i)) : C.ExactAt i :=
    exactAt_singularChainsRep_of_isZero E i hz
  have hproj (i : ℕ) : Module.Projective (MonoidAlgebra k G) (C.X i).ρ.asModule := by
    have : Projective (C.X i) := inferInstanceAs (Projective ((singularChainsRep k E G).X i))
    rwa [← Rep.equivalenceModuleMonoidAlgebra.map_projective_iff, ← IsProjective.iff_projective] at this
  let P : Sylow p G := Classical.arbitrary _
  let : Fintype P := Fintype.ofFinite P
  have hP := isZero_restricted_coinvariantChains_above (k := k) hq (P : Subgroup G) (j + 3)
    (show Module.finrank ℝ M < j + 3 by omega)
  let : (C.homology (j + 2)).IsTrivial :=
    isTrivial_homology_of_translations_homotopic E htrans (j + 2)
  have htop := isZero_tateOne_of_isTrivial_of_perfect (C.homology (j + 2))
  have hC := isZero_topPred_coinvariantHomology C j hproj (hex _ hupper)
    (hex _ hmiddle) (hex _ hlower) P ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr hP) htop
  exact hC.of_iso ((HomologicalComplex.homologyFunctor _ _ (j + 1)).mapIso
    (coinvariantChainsIsoBase hq).symm)

/-- The simplex rotation quotient has zero prime-field homology in codimension one. -/
theorem isZero_rotationQuotientCodimensionOnePrimeFieldHomology (n : ℕ) (hn : 3 ≤ n)
    (p : ℕ) (hp : p.Prime) :
    IsZero (((singularChains (ZMod p)).obj (TopCat.of (SimplexRotationQuotient n))).homology
      ((n + 1).choose 2 - 1)) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  let Spin := realCliffordSpinGroupZero (n + 1)
  let G := (SpinSimplexGroup n).op
  let M := EuclideanSpace ℝ (Fin ((n + 1).choose 2))
  let d := (n + 1).choose 2
  let j := d - 2
  let : ChartedSpace M (SimplexRotationQuotient n) := rotationQuotientChartedSpace n
  let : T2Space (SimplexRotationQuotient n) := (simplexModuliHomeomorph n).symm.t2Space
  let : Subsingleton (Group.Abelianization (SpinSimplexGroup n)) := by
    unfold Group.Abelianization
    rw [commutator_spinSimplexGroup n hn]
    exact QuotientGroup.subsingleton_quotient_top
  let e : SpinSimplexGroup n ≃* G :=
    { toFun := fun g => ⟨MulOpposite.op g.val⁻¹, inv_mem g.property⟩
      invFun := fun g => ⟨(MulOpposite.unop g.val)⁻¹, inv_mem g.property⟩
      left_inv := fun g => Subtype.ext (by simp)
      right_inv := fun g => Subtype.ext (by simp)
      map_mul' := fun g h => Subtype.ext (by simp [mul_inv_rev]) }
  let : Subsingleton (Group.Abelianization G) := e.abelianizationCongr.symm.injective.subsingleton
  let : Finite (SpinSimplexGroup n) := (finite_spinSimplexGroup n).to_subtype
  let : Fintype G := by
    have : Finite G := Finite.of_equiv (SpinSimplexGroup n) e.toEquiv
    exact Fintype.ofFinite G
  let q : TopCat.of Spin ⟶ TopCat.of (SimplexRotationQuotient n) := TopCat.ofHom
    ⟨(QuotientGroup.mk : Rotation n → SimplexRotationQuotient n) ∘ spinProjection n,
      continuous_quotient_mk'.comp (spinProjection n).continuous⟩
  let hQ := spinSimplexQuotientCovering n
  let := hQ.toContinuousConstSMul
  have htrans (g : G) : Nonempty (TopCat.Homotopy
      (TopCat.ofHom ⟨(g • · : Spin → Spin), continuous_const_smul g⟩) (𝟙 (TopCat.of Spin))) :=
    ⟨spinDeckTranslationHomotopy n (by omega) g⟩
  have hdim : 6 ≤ d := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  have hz := isZero_coinvariant_cover_topPred (k := ZMod p) (G := G) (p := p) (q := q) hQ (M := M) j
    (by simp [M, j, d]; omega) htrans
    (isZero_spinFieldHomology_high (ZMod p) n hn (j + 3) (by omega) (by omega))
    (isZero_spinFieldHomology_high (ZMod p) n hn (j + 1) (by omega) (by omega))
    (isZero_spinFieldHomology_high (ZMod p) n hn j (by omega) (by omega))
  rwa [show j + 1 = d - 1 by omega] at hz

/-- The integral homology of the simplex rotation quotient vanishes in codimension two. -/
theorem isZero_rotationQuotientCodimensionTwoHomology (n : ℕ) (hn : 3 ≤ n) :
    IsZero (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology
      ((n + 1).choose 2 - 2)) := by
  apply (isZero_rotationQuotientCodimensionTwoHomology_iff_forall_prime_field n hn).mpr
  exact fun p hp _ => isZero_rotationQuotientCodimensionOnePrimeFieldHomology n hn p hp

/-- Integral homology two degrees below the top vanishes for the critical geodesic thickening. -/
theorem isZero_criticalGeodesicSphereCodimensionTwoHomology (n : ℕ) (hn : 3 ≤ n) :
    IsZero (((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (AngSphere (SphereAmbient n))
        (Real.arccos (-1 / ((n : ℝ) + 1))))))).homology ((n + 1).choose 2 + n - 1)) := by
  let d := (n + 1).choose 2
  let k := d - 3
  have hd : 6 ≤ d := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  have hz := isZero_rotationQuotientCodimensionTwoHomology n hn
  change IsZero (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology (d - 2)) at hz
  rw [show d - 2 = k + 1 by omega] at hz
  change IsZero (((singularChains ℤ).obj _).homology (d + n - 1))
  rw [show d + n - 1 = (k + (n + 1)) + 1 by omega]
  exact hz.of_iso (criticalGeodesicSphereHomologySuccIso n k)

/-- Integral homology two degrees below the top vanishes for the critical chordal thickening. -/
theorem isZero_criticalChordalSphereCodimensionTwoHomology (n : ℕ) (hn : 3 ≤ n) :
    IsZero (((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (Examples.Sphere n)
        (Real.sqrt (2 + 2 / ((n : ℝ) + 1))))))).homology ((n + 1).choose 2 + n - 1)) := by
  let d := (n + 1).choose 2
  let k := d - 3
  have hd : 6 ≤ d := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  have hz := isZero_rotationQuotientCodimensionTwoHomology n hn
  change IsZero (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology (d - 2)) at hz
  rw [show d - 2 = k + 1 by omega] at hz
  change IsZero (((singularChains ℤ).obj _).homology (d + n - 1))
  rw [show d + n - 1 = (k + (n + 1)) + 1 by omega]
  exact hz.of_iso (criticalChordalSphereHomologySuccIso n k)

end MetricReconstruction
