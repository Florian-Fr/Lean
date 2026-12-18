module

public import MetricReconstruction.RotationQuotientCoverChains
public import MetricReconstruction.RotationQuotientGroupHomology
import MetricReconstruction.RotationQuotientBinarySylow
import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
import TauCeti.RepresentationTheory.Homological.TateCohomology.HomologySequence
import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

public section

/-!
# Prime torsion in codimension three

For the simplex rotation quotients the equivariant chain complex relates the prime-field
homology in codimension two to the degree-two cohomology of the deck group. The Bockstein
then identifies the subgroup killed by that prime in the integral homology in codimension three.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits Rep TauCeti TopComb
open scoped ContinuousMap

namespace MetricReconstruction

section Coinvariants

variable {k G : Type} [CommRing k] [Group G] [Fintype G]

private theorem coinvariantsKer_le_ker_norm (A : Rep.{0} k G) :
    Representation.Coinvariants.ker A.ρ ≤ LinearMap.ker A.ρ.norm :=
  Submodule.span_le.mpr fun _ ⟨⟨g, v⟩, hv⟩ => by
    rw [← hv]
    change A.ρ.norm (A.ρ g v - v) = 0
    rw [map_sub, Representation.norm_self_apply, sub_self]

private def tateNegOneIsoKernelCoinvariants {A B : Rep.{0} k G} (f : A ⟶ B) [Mono f]
    [Module.Projective (MonoidAlgebra k G) B.ρ.asModule] :
    tateCohomology A (-1) ≅ kernel ((Rep.coinvariantsFunctor k G).map f) := by
  let F := Rep.coinvariantsFunctor k G
  let g := (F.map f).hom
  let L := LinearMap.ker A.ρ.norm
  have hB := ker_norm_le_of_isZero_tateNegOne B (isZero_tate_of_projective B (-1))
  have hL (x : L) : Representation.Coinvariants.mk A.ρ x ∈ LinearMap.ker g := by
    change Representation.Coinvariants.mk B.ρ (f.hom x) = 0
    apply (Representation.Coinvariants.mk_eq_zero B.ρ).mpr
    apply hB
    rw [LinearMap.mem_ker, norm_hom_apply, LinearMap.mem_ker.mp x.property, map_zero]
  let β : L →ₗ[k] LinearMap.ker g :=
    ((Representation.Coinvariants.mk A.ρ).comp L.subtype).codRestrict _ hL
  have hsurj (y : LinearMap.ker g) : ∃ x, β x = y := by
    obtain ⟨x, hx⟩ := Representation.Coinvariants.mk_surjective A.ρ y.val
    have hy : f.hom x ∈ Representation.Coinvariants.ker B.ρ := by
      apply (Representation.Coinvariants.mk_eq_zero B.ρ).mp
      change g (Representation.Coinvariants.mk A.ρ x) = 0
      exact hx ▸ y.property
    have hx' : x ∈ L := by
      apply (Rep.mono_iff_injective f).mp inferInstance
      rw [← norm_hom_apply, map_zero]
      exact coinvariantsKer_le_ker_norm B hy
    exact ⟨⟨x, hx'⟩, Subtype.ext hx⟩
  have hker : LinearMap.ker β = (Representation.Coinvariants.ker A.ρ).submoduleOf L := by
    ext x
    rw [LinearMap.mem_ker, ← Subtype.val_inj]
    exact Representation.Coinvariants.mk_eq_zero A.ρ
  exact TauCeti.TateCohomology.HNegOneIsoNormKernelQuotient A ≪≫
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans (β.quotKerEquivOfSurjective hsurj)).toModuleIso ≪≫
    (ModuleCat.kernelIsoKer (F.map f)).symm

/-- In an exact short complex with projective last term, the homology of the coinvariant
complex identifies with degree-minus-one Tate cohomology of the opcycles. -/
def coinvariantHomologyIsoTateNegOne (S : ShortComplex (Rep.{0} k G)) (hS : S.Exact)
    [Module.Projective (MonoidAlgebra k G) S.X₃.ρ.asModule] :
    (S.map (Rep.coinvariantsFunctor k G)).homology ≅ tateCohomology S.opcycles (-1) := by
  let F := Rep.coinvariantsFunctor k G
  have hc := CokernelCofork.mapIsColimit _ S.opcyclesIsCokernel F
  let e := (S.map F).isoOpcyclesOfIsColimit hc
  have hπ := ShortComplex.π_isoOpcyclesOfIsColimit_hom (S.map F) hc
  have he : e.hom ≫ (S.map F).fromOpcycles = F.map S.fromOpcycles := by
    apply Cofork.IsColimit.hom_ext hc
    change _ ≫ (e.hom ≫ _) = _
    rw [← Category.assoc, show _ ≫ e.hom = (S.map F).pOpcycles from hπ,
      ShortComplex.p_fromOpcycles, CokernelCofork.map_π, ← F.map_comp]
    change F.map S.g = F.map (S.pOpcycles ≫ S.fromOpcycles)
    rw [ShortComplex.p_fromOpcycles]
  let g := (S.map F).fromOpcycles
  let : Mono S.fromOpcycles := hS.mono_fromOpcycles
  exact IsLimit.conePointUniqueUpToIso (S.map F).homologyIsKernel (kernelIsKernel g) ≪≫
    kernel.mapIso _ _ e.symm (Iso.refl _) (by rw [Iso.refl_hom, Category.comp_id, ← he]; simp [g]) ≪≫
    (tateNegOneIsoKernelCoinvariants S.fromOpcycles).symm

end Coinvariants

section TateShift

variable {k G : Type} [CommRing k] [Group G] [Fintype G]

omit [Fintype G] in
/-- In an exact short complex, the cycles embed into the middle object with the opcycles
as cokernel. -/
theorem shortExact_cycles_opcycles (S : ShortComplex (Rep.{0} k G)) (hS : S.Exact) :
    (ShortComplex.mk S.iCycles S.pOpcycles (S.exact_iff_iCycles_pOpcycles_zero.mp hS)).ShortExact := by
  let U := ShortComplex.mk S.iCycles S.pOpcycles (S.exact_iff_iCycles_pOpcycles_zero.mp hS)
  have hc : IsColimit (CokernelCofork.ofπ U.g U.zero) := by
    refine Cofork.IsColimit.mk _ (fun w => S.opcyclesIsCokernel.desc
      (CokernelCofork.ofπ w.π (by rw [← S.toCycles_i, Category.assoc, w.condition, zero_comp, comp_zero])))
      ?_ ?_
    · intro w
      exact Cofork.IsColimit.π_desc S.opcyclesIsCokernel
    · intro w m hm
      apply (cancel_epi S.pOpcycles).mp
      rw [show S.pOpcycles ≫ S.opcyclesIsCokernel.desc _ = w.π from Cofork.IsColimit.π_desc S.opcyclesIsCokernel]
      exact hm
  exact ShortComplex.ShortExact.mk' (U.exact_of_g_is_cokernel hc) inferInstance inferInstance

/-- A projective middle term gives the connecting isomorphism in Tate cohomology. -/
def tateShiftIso (S : ShortComplex (Rep.{0} k G)) (hS : S.ShortExact) (i : ℤ)
    [Module.Projective (MonoidAlgebra k G) S.X₂.ρ.asModule] :
    tateCohomology S.X₃ i ≅ tateCohomology S.X₁ (i + 1) :=
  (LinearEquiv.ofBijective (_root_.TateCohomology.δ hS i).hom
    (TauCeti.TateCohomology.δ_bijective_of_isZero_X₂ hS i
      (isZero_tate_of_projective _ _) (isZero_tate_of_projective _ _))).toModuleIso

/-- Quotienting by a projective subrepresentation preserves Tate cohomology. -/
def tateOfProjectiveKernelIso (S : ShortComplex (Rep.{0} k G)) (hS : S.ShortExact) (i : ℤ)
    [Module.Projective (MonoidAlgebra k G) S.X₁.ρ.asModule] :
    tateCohomology S.X₂ i ≅ tateCohomology S.X₃ i := by
  let g := (_root_.tateCohomologyFunctor i).map S.g
  have : Mono g := (_root_.TateCohomology.exact₂ hS i).mono_g
    ((isZero_tate_of_projective S.X₁ i).eq_of_src _ _)
  have : Epi g := (_root_.TateCohomology.exact₃ hS i).epi_f
    ((isZero_tate_of_projective S.X₁ (i + 1)).eq_of_tgt _ _)
  exact @asIso _ _ _ _ g (isIso_of_mono_of_epi g)

end TateShift

section PrimeFieldComparison

variable {k G : Type} [Field k] [Group G] [Fintype G]

private def coinvariantHomologyTopSecondIsoTate {p : ℕ} [Fact p.Prime] [CharP k p]
    (C : ChainComplex (Rep.{0} k G) ℕ) (j : ℕ)
    (hproj : ∀ i, Module.Projective (MonoidAlgebra k G) (C.X i).ρ.asModule)
    (hupper : C.ExactAt (j + 3)) (hmiddle : C.ExactAt (j + 1)) (hlower : C.ExactAt j)
    (P : Sylow p G) [Fintype P]
    (hP : (((Rep.resFunctor (k := k) (P : Subgroup G).subtype) ⋙
      Rep.coinvariantsFunctor k P).mapHomologicalComplex _ |>.obj C).ExactAt (j + 3)) :
    (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _ |>.obj C).homology j) ≅
      tateCohomology (C.homology (j + 2)) 2 := by
  let FP := Rep.resFunctor (k := k) (P : Subgroup G).subtype ⋙ Rep.coinvariantsFunctor k P
  have hnext := (ComplexShape.down ℕ).next_eq'
    (show (ComplexShape.down ℕ).Rel (j + 3) (j + 2) from rfl)
  have hmono := mono_coinvariant_map_fromOpcycles C (j + 3) (j + 2) hnext FP hP
  let : Module.Projective (MonoidAlgebra k G) (C.X (j + 2)).ρ.asModule := hproj _
  let : Module.Projective (MonoidAlgebra k G) (C.X (j + 1)).ρ.asModule := hproj _
  let : Module.Projective (MonoidAlgebra k G) (C.X j).ρ.asModule := hproj _
  let : Module.Projective (MonoidAlgebra k G) ((C.sc j).X₃).ρ.asModule := hproj _
  let : Module.Projective (MonoidAlgebra k G) (C.opcycles (j + 3)).ρ.asModule :=
    moduleProjective_of_mono_sylow_coinvariants (C.fromOpcycles (j + 3) (j + 2)) P hmono
  let f := (shortExact_topCycles C (j + 2) hupper).choose
  let hf := (shortExact_topCycles C (j + 2) hupper).choose_spec.choose
  have hS := (shortExact_topCycles C (j + 2) hupper).choose_spec.choose_spec
  have hS₁ := C.shortExact_mk_iCycles_toCycles (j + 2) (j + 1) rfl hmiddle
  have hS₂ := C.shortExact_mk_iCycles_toCycles (j + 1) j rfl hlower
  let S := ShortComplex.mk (C.sc j).iCycles (C.sc j).pOpcycles
    ((C.sc j).exact_iff_iCycles_pOpcycles_zero.mp hlower)
  have hS₃ : S.ShortExact := shortExact_cycles_opcycles (C.sc j) hlower
  let : Module.Projective (MonoidAlgebra k G) S.X₂.ρ.asModule := hproj j
  exact coinvariantHomologyIsoTateNegOne (C.sc j) hlower ≪≫
    tateShiftIso S hS₃ (-1) ≪≫ tateShiftIso _ hS₂ 0 ≪≫ tateShiftIso _ hS₁ 1 ≪≫
    tateOfProjectiveKernelIso (ShortComplex.mk f (C.homologyπ (j + 2)) hf) hS 2

end PrimeFieldComparison

open RegularFrame

/-- Over a prime field, the codimension-two homology of the rotation quotient is the second
cohomology of the binary simplex deck group. -/
def rotationQuotientCodimensionTwoPrimeFieldHomologyIsoGroupCohomology (n : ℕ) (hn : 3 ≤ n)
    (p : ℕ) (hp : p.Prime) [NeZero (n + 1)] :
    (((singularChains (ZMod p)).obj (TopCat.of (SimplexRotationQuotient n))).homology
      ((n + 1).choose 2 - 2)) ≅ groupCohomology (Rep.trivial (ZMod p) (SpinSimplexGroup n).op (ZMod p)) 2 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let K := ZMod p
  let Spin := realCliffordSpinGroupZero (n + 1)
  let G := (SpinSimplexGroup n).op
  let X := TopCat.of (SimplexRotationQuotient n)
  let M := EuclideanSpace ℝ (Fin ((n + 1).choose 2))
  let d := (n + 1).choose 2
  let j := d - 2
  have hd : 6 ≤ d := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  letI : ChartedSpace M X := rotationQuotientChartedSpace n
  letI : T2Space X := (simplexModuliHomeomorph n).symm.t2Space
  letI : SimplyConnectedSpace Spin := simplyConnectedSpace_realCliffordSpinGroupZero _ (by omega)
  letI : Finite (SpinSimplexGroup n) := (finite_spinSimplexGroup n).to_subtype
  letI : Finite G := Finite.of_equiv _ (SpinSimplexGroup n).equivOp
  letI : Fintype G := Fintype.ofFinite G
  let q : TopCat.of Spin ⟶ X := TopCat.ofHom
    ⟨(QuotientGroup.mk : Rotation n → SimplexRotationQuotient n) ∘ spinProjection n,
      continuous_quotient_mk'.comp (spinProjection n).continuous⟩
  let hq : IsQuotientCoveringMap q G := spinSimplexQuotientCovering n
  letI := hq.toContinuousConstSMul
  letI := hq.isCancelSMul
  letI : ChartedSpace M Spin := pullbackChartedSpace hq.isLocalHomeomorph
  let C := singularChainsRep K (TopCat.of Spin) G
  let F := forget₂ (Rep.{0} K G) (ModuleCat.{0} K)
  have hex (i : ℕ) (hi : j ≤ i) (hi' : i ≠ d) : C.ExactAt i :=
    exactAt_singularChainsRep_of_isZero (TopCat.of Spin) i (isZero_spinFieldHomology_high K n hn i hi hi')
  have hproj (i : ℕ) : Module.Projective (MonoidAlgebra K G) (C.X i).ρ.asModule := by
    have : Projective (C.X i) := inferInstanceAs (Projective ((singularChainsRep K (TopCat.of Spin) G).X i))
    rwa [← Rep.equivalenceModuleMonoidAlgebra.map_projective_iff, ← IsProjective.iff_projective] at this
  let P : Sylow p G := Classical.arbitrary _
  letI : Fintype P := Fintype.ofFinite P
  have hM : Module.finrank ℝ M = d := by simp [M, d]
  have hP := isZero_restricted_coinvariantChains_above (k := K) hq (P : Subgroup G) (j + 3)
    (show Module.finrank ℝ M < j + 3 by rw [hM]; omega)
  let top := C.homology (j + 2)
  letI : top.IsTrivial := isTrivial_homology_of_translations_homotopic (TopCat.of Spin)
    (fun g => ⟨spinDeckTranslationHomotopy n (by omega) g⟩) (j + 2)
  let eSpin := singularHomologyIsoOfSimplyConnectedSpace (M := Spin) (E := M) (ModuleCat.of K K)
    (n := j + 1) (by rw [hM]; omega) (1 : Spin)
  let eModule : F.obj top ≅ ModuleCat.of K K := ((C.sc (j + 2)).mapHomologyIso F).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ (j + 2)).mapIso
      (singularChainsRepForget₂Iso K (TopCat.of Spin) G) ≪≫ eSpin
  let eRep : top ≅ Rep.trivial K G K := Rep.mkIso
    (Representation.Equiv.mk eModule.toLinearEquiv (fun g => by
      ext x
      change eModule.toLinearEquiv (top.ρ g x) = eModule.toLinearEquiv x
      exact congrArg eModule.toLinearEquiv (Representation.isTrivial_apply top.ρ g x)))
  exact (HomologicalComplex.homologyFunctor _ _ j).mapIso (coinvariantChainsIsoBase hq).symm ≪≫
    coinvariantHomologyTopSecondIsoTate C j hproj (hex _ (by omega) (by omega))
      (hex _ (by omega) (by omega)) (hex _ le_rfl (by omega)) P
      ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr hP) ≪≫
    (tateCohomologyFunctor 2).mapIso eRep ≪≫ (_root_.TateCohomology.isoGroupCohomology 2).app _

/-- Field cohomology in degree two of the binary deck group is the dual of field
homology in degree two of the rotation quotient. -/
def binaryGroupSecondCohomologyIsoDual (K : Type) [Field K] (n : ℕ)
    (hn : 2 ≤ n) [NeZero (n + 1)] :
    groupCohomology (Rep.trivial K (SpinSimplexGroup n).op K) 2 ≅ ModuleCat.of K
      (Module.Dual K (((singularChains K).obj (TopCat.of (SimplexRotationQuotient n))).homology 2)) := by
  let G := (SpinSimplexGroup n).op
  let B := TopCat.of (classifyingSpace G)
  let e := rotationQuotientLowHomologyIsoBinaryGroup K n 2 hn le_rfl ≪≫
    (classifyingSpaceSingularHomologyIsoGroupHomology K G 2).symm
  exact (classifyingSpaceSingularCohomologyIsoGroupCohomology K G K 2).symm ≪≫
    (B.singularCohomologyDualEquiv (k := K) 2).toModuleIso ≪≫ e.toLinearEquiv.dualMap.toModuleIso

/-- In codimension three the kernel of multiplication by a prime on integral homology is
the dual of the degree-two homology over the prime field. -/
def rotationQuotientCodimensionThreePrimeTorsionLinearEquivDual (n : ℕ) (hn : 3 ≤ n)
    (p : ℕ) (hp : p.Prime) :
    LinearMap.ker (p • (LinearMap.id :
      ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology
        ((n + 1).choose 2 - 3) →ₗ[ℤ]
      ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology
        ((n + 1).choose 2 - 3))) ≃ₗ[ℤ]
      Module.Dual (ZMod p) (((singularChains (ZMod p)).obj
        (TopCat.of (SimplexRotationQuotient n))).homology 2) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  let X := TopCat.of (SimplexRotationQuotient n)
  let d := (n + 1).choose 2
  have hd : 6 ≤ d := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  have hs : d - 2 = d - 3 + 1 := by omega
  have hz : IsZero (((singularChains ℤ).obj X).homology (d - 3 + 1)) :=
    hs ▸ isZero_rotationQuotientCodimensionTwoHomology n hn
  let e₁ := singularHomologyZModLinearEquivKerNsmul X (d - 3) p hp.ne_zero hz
  let e₂ := singularHomologyRestrictModPrimeIso X p (d - 2)
  let e₃ := rotationQuotientCodimensionTwoPrimeFieldHomologyIsoGroupCohomology n hn p hp ≪≫
    binaryGroupSecondCohomologyIsoDual (ZMod p) n (by omega)
  let e₄ := (ModuleCat.restrictScalars (Int.castRingHom (ZMod p))).mapIso e₃
  let e := e₁.symm.trans (((eqToIso (congrArg (fun r =>
    ((singularHomologyFunctor _ r).obj (ModuleCat.of ℤ (ZMod p))).obj X) hs.symm)) ≪≫
    e₂.symm ≪≫ e₄).toLinearEquiv)
  exact e.toAddEquiv.toIntLinearEquiv

/-- A prime acts injectively on the codimension-three integral homology exactly when the
second homology over that prime field vanishes. -/
theorem injective_prime_nsmul_rotationQuotientCodimensionThree_iff (n : ℕ) (hn : 3 ≤ n)
    (p : ℕ) (hp : p.Prime) :
    Function.Injective (fun x : ((singularChains ℤ).obj
      (TopCat.of (SimplexRotationQuotient n))).homology ((n + 1).choose 2 - 3) => p • x) ↔
      IsZero (((singularChains (ZMod p)).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) := by
  let : Fact p.Prime := ⟨hp⟩
  let H := ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology
    ((n + 1).choose 2 - 3)
  change Function.Injective (p • (LinearMap.id : H →ₗ[ℤ] H)) ↔ _
  rw [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot, ModuleCat.isZero_iff_subsingleton]
  exact (rotationQuotientCodimensionThreePrimeTorsionLinearEquivDual n hn p hp).toEquiv.subsingleton_congr.trans
    (Module.subsingleton_dual_iff (ZMod p))

/-- The order of the binary deck group annihilates the torsion in integral homology in
codimension three. -/
theorem factorial_nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree
    (n : ℕ) (hn : 3 ≤ n) (x : ((singularChains ℤ).obj
      (TopCat.of (SimplexRotationQuotient n))).homology ((n + 1).choose 2 - 3))
    (hx : IsOfFinAddOrder x) : (n + 2).factorial • x = 0 := by
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  let E := TopCat.of (realCliffordSpinGroupZero (n + 1))
  let X := TopCat.of (SimplexRotationQuotient n)
  let G := (SpinSimplexGroup n).op
  let : Finite (SpinSimplexGroup n) := (finite_spinSimplexGroup n).to_subtype
  let : Finite G := Finite.of_equiv _ (SpinSimplexGroup n).equivOp
  let q : E ⟶ X := TopCat.ofHom
    ⟨(QuotientGroup.mk : Rotation n → SimplexRotationQuotient n) ∘ spinProjection n,
      continuous_quotient_mk'.comp (spinProjection n).continuous⟩
  let hq : IsQuotientCoveringMap q G := spinSimplexQuotientCovering n
  have hcard (y : X) : Nat.card (q ⁻¹' {y}) = (n + 2).factorial := by
    obtain ⟨e, rfl⟩ := hq.surjective y
    exact (Nat.card_congr (hq.fiberEquivGroup ⟨e, rfl⟩)).trans (card_binarySimplexGroup n)
  let d := (n + 1).choose 2
  let j := d - 3
  let R := ModuleCat.of ℤ ℤ
  let t : ((singularChains ℤ).obj X).homology j ⟶ ((singularChains ℤ).obj E).homology j :=
    HomologicalComplex.homologyMap (hq.isCoveringMap.singularTransfer hq.finite_fiber R) j
  let f : ((singularChains ℤ).obj E).homology j ⟶ ((singularChains ℤ).obj X).homology j :=
    SSet.homologyMap (TopCat.toSSet.map q) R j
  have htf : t ≫ f = (n + 2).factorial • 𝟙 _ :=
    hq.isCoveringMap.homologyMap_singularTransfer_comp_homologyMap hq.finite_fiber R hcard j
  have hd : 6 ≤ d := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  obtain ⟨m, hm, hmx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  have ht : t x = 0 := by
    apply (injective_nsmul_singularHomology_of_isZero_modPrime E j
      (fun p hp => by
        let : Fact p.Prime := ⟨hp⟩
        exact isZero_spinFieldHomology_high (ZMod p) n hn (j + 1) (by omega) (by omega)) m hm.ne')
    change m • t x = m • 0
    calc
      m • t x = t (m • x) := (map_nsmul t.hom m x).symm
      _ = t 0 := congrArg t.hom hmx
      _ = m • 0 := (map_zero t.hom).trans (nsmul_zero m).symm
  have h := ConcreteCategory.congr_hom htf.symm x
  change (n + 2).factorial • x = f (t x) at h
  exact h.trans ((congrArg f.hom ht).trans (map_zero f.hom))

/-- An integral second-homology annihilator prime to `p` forces second homology
over `ZMod p` to vanish when the rotation quotient has trivial first homology. -/
theorem isZero_rotationQuotientSecondPrimeFieldHomology_of_annihilator
    (n : ℕ) (hn : 3 ≤ n) (p m : ℕ) (hp : p.Prime) (hpm : ¬ p ∣ m)
    (hm : m • 𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) = 0) :
    IsZero (((singularChains (ZMod p)).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) := by
  let : Fact p.Prime := ⟨hp⟩
  let X := TopCat.of (SimplexRotationQuotient n)
  let S := modCoefficients p
  let hS := modCoefficients_shortExact p hp.ne_zero
  let f := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map S.g).app X
  let e := singularHomologyRestrictModPrimeIso X p 2
  have hf : Epi f := (X.singularHomology_exact_coefficient₃ hS 2 1 rfl).epi_f
    ((isZero_rotationQuotientFirstHomology n hn).eq_of_tgt _ _)
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine (subsingleton_iff_forall_eq 0).mpr fun y => ?_
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective f).mp hf (e.hom y)
  have hmx : m • x = 0 := ConcreteCategory.congr_hom hm x
  have hmy : m • y = 0 := by
    let y' : (ModuleCat.restrictScalars (Int.castRingHom (ZMod p))).obj
        (((singularChains (ZMod p)).obj X).homology 2) := y
    change m • y' = 0
    apply e.toLinearEquiv.injective
    calc
      e.toLinearEquiv (m • y') = m • e.hom y' := map_nsmul e.toLinearEquiv m y'
      _ = m • f x := congrArg (m • ·) hx.symm
      _ = f (m • x) := (map_nsmul f.hom m x).symm
      _ = 0 := (congrArg f.hom hmx).trans (map_zero f.hom)
      _ = e.toLinearEquiv 0 := (map_zero e.toLinearEquiv).symm
  rw [← Nat.cast_smul_eq_nsmul (ZMod p)] at hmy
  exact (smul_eq_zero.mp hmy).resolve_left fun h => hpm ((CharP.cast_eq_zero_iff (ZMod p) p m).mp h)

/-- Multiplication by any prime other than three is injective on the seventh integral
homology of the four-sphere simplex rotation quotient. -/
theorem injective_prime_nsmul_rotationQuotientFourHomology_seven (p : ℕ) (hp : p.Prime)
    (h₃ : p ≠ 3) :
    Function.Injective (fun x : ((singularChains ℤ).obj
      (TopCat.of (SimplexRotationQuotient 4))).homology 7 => p • x) := by
  apply (injective_prime_nsmul_rotationQuotientCodimensionThree_iff 4 (by decide) p hp).mpr
  apply isZero_rotationQuotientSecondPrimeFieldHomology_of_annihilator 4 (by decide) p 3 hp
    ?_ nsmul3_id_rotationQuotientFourSecondHomology_eq_zero
  exact fun h => h₃ ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)

/-- Multiplication by any prime other than three is injective on the twelfth integral
homology of the five-sphere simplex rotation quotient. -/
theorem injective_prime_nsmul_rotationQuotientFiveHomology_twelve (p : ℕ) (hp : p.Prime)
    (h₃ : p ≠ 3) :
    Function.Injective (fun x : ((singularChains ℤ).obj
      (TopCat.of (SimplexRotationQuotient 5))).homology 12 => p • x) := by
  apply (injective_prime_nsmul_rotationQuotientCodimensionThree_iff 5 (by decide) p hp).mpr
  apply isZero_rotationQuotientSecondPrimeFieldHomology_of_annihilator 5 (by decide) p 3 hp
    ?_ nsmul3_id_rotationQuotientFiveSecondHomology_eq_zero
  exact fun h => h₃ ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)

/-- Multiplication by nine annihilates the torsion in the seventh integral homology of the
four-sphere simplex rotation quotient. -/
theorem nsmul9_eq_zero_of_isOfFinAddOrder_rotationQuotientFourHomology_seven
    (x : ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 4))).homology 7)
    (hx : IsOfFinAddOrder x) : 9 • x = 0 := by
  have h : 720 • x = 0 :=
    factorial_nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree 4 (by decide) x hx
  have hinj₂ := injective_prime_nsmul_rotationQuotientFourHomology_seven 2 (by decide) (by decide)
  apply injective_prime_nsmul_rotationQuotientFourHomology_seven 5 (by decide) (by decide)
  iterate 4 apply hinj₂
  simpa only [← mul_nsmul, nsmul_zero] using h

/-- Multiplication by nine annihilates the torsion in the twelfth integral homology of the
five-sphere simplex rotation quotient. -/
theorem nsmul9_eq_zero_of_isOfFinAddOrder_rotationQuotientFiveHomology_twelve
    (x : ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 5))).homology 12)
    (hx : IsOfFinAddOrder x) : 9 • x = 0 := by
  have h : 5040 • x = 0 :=
    factorial_nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree 5 (by decide) x hx
  have hinj₂ := injective_prime_nsmul_rotationQuotientFiveHomology_twelve 2 (by decide) (by decide)
  apply injective_prime_nsmul_rotationQuotientFiveHomology_twelve 5 (by decide) (by decide)
  apply injective_prime_nsmul_rotationQuotientFiveHomology_twelve 7 (by decide) (by decide)
  iterate 4 apply hinj₂
  simpa only [← mul_nsmul, nsmul_zero] using h

end MetricReconstruction
