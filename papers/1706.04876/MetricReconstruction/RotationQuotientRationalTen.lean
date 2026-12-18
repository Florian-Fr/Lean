module

public import MetricReconstruction.RotationQuotientRationalNine
public import MetricReconstruction.RationalIndecomposableProducts

import TauCeti.LinearAlgebra.Exact
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.Topology.Algebra.Group.Quotient.LocalSection
import MetricReconstruction.RotationQuotientRationalTenKunneth
import MetricReconstruction.RotationQuotientRationalTenMV

@[expose] public section

/-! # Rational homology of the nine-sphere rotation quotient -/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits Metric Module Set TauCeti TopComb
  TopComb.Discontinuity TopologicalSpace
open scoped ContinuousMap MonoidalCategory

namespace MetricReconstruction

open RegularFrame

private abbrev Rat := ModuleCat.of ℚ ℚ
private abbrev H := fieldHomology ℚ
private abbrev G (n : ℕ) := realCliffordSpinGroupZero (n + 1)
private abbrev B (n : ℕ) := realCliffordUnitLevel (n + 1)
private abbrev F (n : ℕ) := realCliffordSpinGroupZero n
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
private abbrev basePoint (n : ℕ) := realCliffordSpinLastUnit n
private abbrev p (n : ℕ) : C(G n, B n) := realCliffordSpinOrbitMap (n + 1) (basePoint n)

attribute [local instance high] SubMulAction.smul' SubMulAction.mulAction

private abbrev K (n : ℕ) : Subgroup (G n) := MulAction.stabilizer (G n) (basePoint n)

private theorem orbit_eq_iff (n : ℕ) (a b : G n) : p n a = p n b ↔ a⁻¹ * b ∈ K n := by
  change realCliffordSpinOrbitMap (n + 1) (basePoint n) a =
    realCliffordSpinOrbitMap (n + 1) (basePoint n) b ↔
      a⁻¹ * b ∈ MulAction.stabilizer (G n) (basePoint n)
  rw [realCliffordSpinOrbitMap_apply, realCliffordSpinOrbitMap_apply,
    MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]

private def chooseTrivialization (n : ℕ) [NeZero n] (b : B n) :
    Bundle.Trivialization (F n) (p n) :=
  Classical.choose (exists_realCliffordSpinOrbitTrivialization n b)

private theorem chooseTrivialization_baseSet (n : ℕ) [NeZero n] (b : B n) :
    (chooseTrivialization n b).baseSet = {realCliffordUnitLevelAntipode b}ᶜ :=
  Classical.choose_spec (exists_realCliffordSpinOrbitTrivialization n b)

private abbrev opposite (n : ℕ) := realCliffordUnitLevelAntipode (basePoint n)
private abbrev ta (n : ℕ) [NeZero n] := chooseTrivialization n (basePoint n)
private abbrev tc (n : ℕ) [NeZero n] := chooseTrivialization n (opposite n)
private abbrev A (n : ℕ) [NeZero n] : Set (B n) := (ta n).baseSet
private abbrev C (n : ℕ) [NeZero n] : Set (B n) := (tc n).baseSet
private abbrev D (n : ℕ) [NeZero n] : Set (B n) := A n ∩ C n
private abbrev U (n : ℕ) [NeZero n] : Set (G n) := p n ⁻¹' A n
private abbrev V (n : ℕ) [NeZero n] : Set (G n) := p n ⁻¹' C n
private abbrev W (n : ℕ) [NeZero n] : Set (G n) := p n ⁻¹' D n

private def homSphere (n : ℕ) : B n ≃ₜ sphere (0 : E n) 1 :=
  realCliffordUnitLevelHomeomorphSphere (n + 1)

private theorem homSphere_antipode (n : ℕ) (x : B n) :
    homSphere n (realCliffordUnitLevelAntipode x) = -homSphere n x := by
  apply Subtype.ext
  simp only [homSphere, coe_realCliffordUnitLevelHomeomorphSphere_apply,
    coe_realCliffordUnitLevelAntipode, coe_neg_sphere, map_neg]

private theorem opposite_opposite (n : ℕ) : realCliffordUnitLevelAntipode (opposite n) = basePoint n := by
  apply (homSphere n).injective
  rw [homSphere_antipode, show homSphere n (opposite n) = -homSphere n (basePoint n) from
    homSphere_antipode n _, neg_neg]

private abbrev pole (n : ℕ) := homSphere n (basePoint n)

private theorem eq_A (n : ℕ) [NeZero n] :
    A n = homSphere n ⁻¹' {-pole n}ᶜ := by
  rw [show A n = {opposite n}ᶜ from chooseTrivialization_baseSet n _]
  rw [Set.preimage_compl, ← homSphere_antipode]
  ext x
  simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff]
  exact not_congr (homSphere n).injective.eq_iff.symm

private theorem eq_C (n : ℕ) [NeZero n] :
    C n = homSphere n ⁻¹' {pole n}ᶜ := by
  rw [show C n = {realCliffordUnitLevelAntipode (opposite n)}ᶜ from chooseTrivialization_baseSet n _,
    opposite_opposite, Set.preimage_compl]
  ext x
  simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff]
  exact not_congr (homSphere n).injective.eq_iff.symm

private theorem cover (n : ℕ) [NeZero n] : U n ∪ V n = univ := by
  let : HasUniqueDiv (E n) := .of_isTorsionFree ℝ (E n)
  rw [show U n = p n ⁻¹' A n from rfl, show V n = p n ⁻¹' C n from rfl,
    ← preimage_union, eq_A, eq_C, ← preimage_union,
    union_comm ({-pole n}ᶜ : Set (sphere (0 : E n) 1)),
    compl_singleton_union_compl_singleton_neg one_ne_zero (pole n), preimage_univ, preimage_univ]

private theorem open_U (n : ℕ) [NeZero n] : IsOpen (U n) :=
  (ta n).open_baseSet.preimage (p n).continuous

private theorem open_V (n : ℕ) [NeZero n] : IsOpen (V n) :=
  (tc n).open_baseSet.preimage (p n).continuous

private def aHomeo (n : ℕ) [NeZero n] : A n ≃ₜ ({-pole n}ᶜ : Set (sphere (0 : E n) 1)) :=
  (homSphere n).subtype fun x => Set.ext_iff.mp (eq_A n) x

private def cHomeo (n : ℕ) [NeZero n] : C n ≃ₜ ({pole n}ᶜ : Set (sphere (0 : E n) 1)) :=
  (homSphere n).subtype fun x => Set.ext_iff.mp (eq_C n) x

private theorem contractible_A (n : ℕ) [NeZero n] : ContractibleSpace (A n) := by
  let : ContractibleSpace ({-pole n}ᶜ : Set (sphere (0 : E n) 1)) :=
    contractibleSpace_sphere_compl_singleton (-pole n)
  exact (aHomeo n).contractibleSpace

private theorem contractible_C (n : ℕ) [NeZero n] : ContractibleSpace (C n) := by
  let : ContractibleSpace ({pole n}ᶜ : Set (sphere (0 : E n) 1)) :=
    contractibleSpace_sphere_compl_singleton (pole n)
  exact (cHomeo n).contractibleSpace

private def dHomotopyEquiv (n : ℕ) [NeZero n] :
    D n ≃ₕ TopCat.sphere.{0} (n - 1) := by
  let Eq := (ℝ ∙ (pole n : E n))ᗮ
  have hEq : finrank ℝ Eq = n := by
    let : Fact (finrank ℝ (E n) = n + 1) := ⟨by simp [E]⟩
    exact Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere (pole n))
  let gAC : D n ≃ₜ ({pole n}ᶜ ∩ {-pole n}ᶜ : Set (sphere (0 : E n) 1)) :=
    (homSphere n).subtype (fun x => by
      change x ∈ A n ∩ C n ↔ homSphere n x ∈ _
      rw [eq_A, eq_C]
      exact and_comm)
  have hdim : finrank ℝ Eq = n - 1 + 1 :=
    hEq.trans (Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne n))).symm
  let heq : sphere (0 : Eq) 1 ≃ₜ TopCat.sphere.{0} (n - 1) :=
    (sphereHomeomorphOfFinrankEq (hdim.trans
      (finrank_euclideanSpace_ulift_fin.{0} (n - 1 + 1)).symm)).trans
        (diskBoundaryHomeomorph (n - 1 + 1)).symm
  exact gAC.toHomotopyEquiv.trans ((equatorHomotopyEquiv (pole n)).trans heq.toHomotopyEquiv)

private def fiberHomeo (n : ℕ) [NeZero n] : K n ≃ₜ F n := by
  let e := ta n
  have hb : basePoint n ∈ e.baseSet := by
    change basePoint n ∈ A n
    rw [eq_A]
    change pole n ∉ {-pole n}
    rw [Set.mem_singleton_iff]
    exact ne_neg_of_mem_unit_sphere ℝ (pole n)
  let h : (K n : Set (G n)) = (p n ⁻¹' {basePoint n}) := by
    ext g
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_preimage, Set.mem_singleton_iff,
      realCliffordSpinOrbitMap_apply]
  exact (Homeomorph.setCongr h).trans (e.preimageSingletonHomeomorph hb)

private def sectionMap (n : ℕ) (e : Bundle.Trivialization (F n) (p n)) (x : B n) : G n :=
  e.toOpenPartialHomeomorph.symm (x, 1)

private theorem sectionMap_proj (n : ℕ) (e : Bundle.Trivialization (F n) (p n))
    {x : B n} (hx : x ∈ e.baseSet) : p n (sectionMap n e x) = x :=
  e.proj_symm_apply' (x := 1) hx

private def principalChart (n : ℕ) (e : Bundle.Trivialization (F n) (p n)) :
    Bundle.Trivialization (K n) (p n) :=
  Subgroup.localSectionTrivializationOfCosetFibers (K n) (p n).continuous (orbit_eq_iff n)
    e.baseSet e.open_baseSet (sectionMap n e) (e.continuousOn_symm_prodMk_left (v := 1))
    (fun _ hx => sectionMap_proj n e hx)

private theorem principalChart_baseSet (n : ℕ) (e : Bundle.Trivialization (F n) (p n)) :
    (principalChart n e).baseSet = e.baseSet := Subgroup.localSectionTrivializationOfCosetFibers_baseSet

private def chartU (n : ℕ) [NeZero n] : U n ≃ₜ A n × K n :=
  (principalChart n (ta n)).preimageHomeomorph (s := A n) (le_of_eq (principalChart_baseSet n _).symm)

private def chartV (n : ℕ) [NeZero n] : V n ≃ₜ C n × K n :=
  (principalChart n (tc n)).preimageHomeomorph (s := C n) (le_of_eq (principalChart_baseSet n _).symm)

private def chartW (n : ℕ) [NeZero n] : W n ≃ₜ D n × K n :=
  (principalChart n (ta n)).preimageHomeomorph (s := D n)
    (inter_subset_left.trans (le_of_eq (principalChart_baseSet n _).symm))

private def retractionU (n : ℕ) [NeZero n] : U n ≃ₕ K n :=
  (chartU n).toHomotopyEquiv.trans ((Homeomorph.prodComm (A n) (K n)).toHomotopyEquiv.trans (by
    let : ContractibleSpace (A n) := contractible_A n
    exact ContinuousMap.HomotopyEquiv.prodContractible (K n) (A n)))

private def retractionV (n : ℕ) [NeZero n] : V n ≃ₕ K n :=
  (chartV n).toHomotopyEquiv.trans ((Homeomorph.prodComm (C n) (K n)).toHomotopyEquiv.trans (by
    let : ContractibleSpace (C n) := contractible_C n
    exact ContinuousMap.HomotopyEquiv.prodContractible (K n) (C n)))

private def transition (n : ℕ) [NeZero n] : C(D n, K n) where
  toFun x := ⟨(sectionMap n (tc n) x)⁻¹ * sectionMap n (ta n) x,
    (orbit_eq_iff n _ _).mp ((sectionMap_proj n (tc n) x.property.2).trans
      (sectionMap_proj n (ta n) x.property.1).symm)⟩
  continuous_toFun := by
    have hA : Continuous (fun x : D n => sectionMap n (ta n) x) :=
      continuousOn_iff_continuous_domRestrict.mp
        (((ta n).continuousOn_symm_prodMk_left (v := 1)).mono inter_subset_left)
    have hC : Continuous (fun x : D n => sectionMap n (tc n) x) :=
      continuousOn_iff_continuous_domRestrict.mp
        (((tc n).continuousOn_symm_prodMk_left (v := 1)).mono inter_subset_right)
    exact (hC.inv.mul hA).subtype_mk _

private abbrev incU (n : ℕ) [NeZero n] : TopCat.of (W n) ⟶ TopCat.of (U n) :=
  TopCat.ofHom (ContinuousMap.inclusion (fun _ h => h.1))

private abbrev incV (n : ℕ) [NeZero n] : TopCat.of (W n) ⟶ TopCat.of (V n) :=
  TopCat.ofHom (ContinuousMap.inclusion (fun _ h => h.2))

private abbrev ww (n : ℕ) [NeZero n] : TopCat.of (D n × K n) ⟶ TopCat.of (W n) :=
  (TopCat.isoOfHomeo (chartW n)).inv

private abbrev ru (n : ℕ) [NeZero n] : TopCat.of (U n) ⟶ TopCat.of (K n) :=
  TopCat.ofHom (retractionU n).toFun

private abbrev rv (n : ℕ) [NeZero n] : TopCat.of (V n) ⟶ TopCat.of (K n) :=
  TopCat.ofHom (retractionV n).toFun

private theorem overlap_left (n : ℕ) [NeZero n] :
    ww n ≫ incU n ≫ ru n = TopCat.ofHom (ContinuousMap.snd : C(D n × K n, K n)) := by
  have hru (y : U n) : ru n y = (chartU n y).2 := by
    change retractionU n y = _
    simp [retractionU, ContinuousMap.HomotopyEquiv.trans_apply]
  ext x : 1
  simp only [ConcreteCategory.comp_apply, hru, ww, TopCat.isoOfHomeo_inv]
  change ((chartU n) ⟨(chartW n).symm x, _⟩).2 = x.2
  unfold chartU
  rw [Bundle.Trivialization.preimageHomeomorph_apply]
  have hx := congrArg Prod.snd ((chartW n).apply_symm_apply x)
  unfold chartW at hx
  rw [Bundle.Trivialization.preimageHomeomorph_apply] at hx
  exact hx

private theorem overlap_right (n : ℕ) [NeZero n] :
    ww n ≫ incV n ≫ rv n = TopCat.ofHom
      (⟨fun x => transition n x.1 * x.2, ((transition n).continuous.comp continuous_fst).mul continuous_snd⟩ :
        C(D n × K n, K n)) := by
  have hrv (y : V n) : rv n y = (chartV n y).2 := by
    change retractionV n y = _
    simp [retractionV, ContinuousMap.HomotopyEquiv.trans_apply]
  ext x : 1
  simp only [ConcreteCategory.comp_apply, hrv, ww, TopCat.isoOfHomeo_inv]
  change ((chartV n) ⟨(chartW n).symm x, _⟩).2 = transition n x.1 * x.2
  apply Subtype.ext
  let z : G n := (chartW n).symm x
  have hz : p n z ∈ (tc n).baseSet := ((chartW n).symm x).property.2
  have hp : p n z = x.1 := by
    have h := congrArg (fun v : D n × K n => (v.1 : B n)) ((chartW n).apply_symm_apply x)
    unfold chartW at h
    rw [Bundle.Trivialization.preimageHomeomorph_apply] at h
    exact h
  have hz' : z = sectionMap n (ta n) x.1 * x.2 := by
    change ((chartW n).symm x : G n) = _
    unfold chartW
    rw [Bundle.Trivialization.preimageHomeomorph_symm_apply]
    exact Subgroup.localSectionTrivializationOfCosetFibers_symm_apply _
  change ((chartV n ⟨z, hz⟩).2 : G n) = _
  unfold chartV
  rw [Bundle.Trivialization.preimageHomeomorph_apply]
  change ((principalChart n (tc n) z).2 : G n) = _
  have hcoord : ((principalChart n (tc n) z).2 : G n) =
      (sectionMap n (tc n) (p n z))⁻¹ * z :=
    Subgroup.localSectionTrivializationOfCosetFibers_fiberCoordinate
      (K := K n) (π := p n) (s := sectionMap n (tc n)) (hK := orbit_eq_iff n)
      (hπ := (p n).continuous) (hs := (tc n).continuousOn_symm_prodMk_left (v := 1))
      (hsec := fun _ hx => sectionMap_proj n (tc n) hx) hz
  rw [hcoord, hp, hz']
  change (sectionMap n (tc n) x.1)⁻¹ * (sectionMap n (ta n) x.1 * x.2) =
    ((sectionMap n (tc n) x.1)⁻¹ * sectionMap n (ta n) x.1) * x.2
  exact (mul_assoc _ _ _).symm

private abbrev Hmap {X Y : TopCat.{0}} (j : ℕ) (f : X ⟶ Y) : H X j ⟶ H Y j :=
  SSet.homologyMap (TopCat.toSSet.map f) Rat j

private theorem Hmap_comp {X Y Z : TopCat.{0}} (j : ℕ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hmap j (f ≫ g) = Hmap j f ≫ Hmap j g := by
  exact ((singularHomologyFunctor (ModuleCat.{0} ℚ) j).obj Rat).map_comp f g

private theorem Hmap_id (X : TopCat.{0}) (j : ℕ) : Hmap j (𝟙 X) = 𝟙 (H X j) :=
  ((singularHomologyFunctor (ModuleCat.{0} ℚ) j).obj Rat).map_id X

private theorem finite_rank_D (n : ℕ) [NeZero n] (j : ℕ) :
    Module.Finite ℚ (H (TopCat.of (D n)) j) ∧
      finrank ℚ (H (TopCat.of (D n)) j) = (if j = n - 1 then 1 else 0) + if j = 0 then 1 else 0 := by
  let e : H (TopCat.of (D n)) j ≅ H (TopCat.sphere.{0} (n - 1)) j :=
    (dHomotopyEquiv n).singularHomologyIso Rat j
  let : Module.Finite ℚ (H (TopCat.sphere.{0} (n - 1)) j) :=
    ModuleCat.finite_singularHomology_sphere Rat (n - 1) j
  exact ⟨Module.Finite.equiv e.symm.toLinearEquiv, e.toLinearEquiv.finrank_eq.trans
    (by simpa only [Module.finrank_self] using ModuleCat.finrank_singularHomology_sphere Rat (n - 1) j)⟩

private def fiberIso (n : ℕ) [NeZero n] (j : ℕ) : H (TopCat.of (K n)) j ≅ H (TopCat.of (F n)) j :=
  (fiberHomeo n).toHomotopyEquiv.singularHomologyIso Rat j

private abbrev snd (n : ℕ) [NeZero n] : TopCat.of (D n × K n) ⟶ TopCat.of (K n) :=
  TopCat.ofHom (ContinuousMap.snd : C(D n × K n, K n))

/-- Every map from a rational homology sphere kills top-dimensional homology
if all classes in the target degree are products of positive-degree classes. -/
theorem rationalHomologyMap_eq_zero_of_decomposable {X Y : TopCat.{0}} (f : X ⟶ Y) (d : ℕ)
    (hX : ∀ i, 0 < i → i < d → IsZero (fieldHomology ℚ X i))
    (hY : rationalCupDecomposables Y d = ⊤) :
    ((singularHomologyFunctor (ModuleCat.{0} ℚ) d).obj (ModuleCat.of ℚ ℚ)).map f = 0 := by
  have hz (z : ratCoh Y d) : pull f d z = 0 := by
    have h : z ∈ rationalCupDecomposables Y d := by rw [hY]; exact Submodule.mem_top
    induction h using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, j, hij, a, b, hi, hj, rfl⟩ := hz
      have ha : pull f i a = 0 := by
        apply (X.singularCohomologyDualEquiv i (k := ℚ)).injective
        rw [map_zero]
        ext x
        rw [(ModuleCat.isZero_iff_subsingleton.mp (hX i hi (by omega))).elim x 0, map_zero,
          LinearMap.zero_apply]
      rw [cup_natural, ha, map_zero, LinearMap.zero_apply]
    | zero => rw [map_zero]
    | add _ _ _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul _ _ _ ha => rw [map_smul, ha, smul_zero]
  ext x
  change Hmap d f x = 0
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro l
  obtain ⟨z, rfl⟩ := (Y.singularCohomologyDualEquiv d (k := ℚ)).surjective l
  have he := X.singularCohomologyDualEquiv_singularCohomologyMap (k := ℚ) f d z
  change X.singularCohomologyDualEquiv d (pull f d z) = _ at he
  rw [hz, map_zero] at he
  exact LinearMap.congr_fun he.symm x

private theorem homologyMap_eq_of_decomposable_target {X Y Z : TopCat.{0}}
    (f g : X ⟶ Y) (e : Y ≅ Z) (d : ℕ)
    (hX : ∀ i, 0 < i → i < d → IsZero (H X i)) (hZ : rationalCupDecomposables Z d = ⊤) :
    Hmap d f = Hmap d g := by
  have : IsIso (Hmap d e.hom) := by
    change IsIso (((singularHomologyFunctor (ModuleCat.{0} ℚ) d).obj Rat).map e.hom)
    infer_instance
  apply (cancel_mono (Hmap d e.hom)).mp
  rw [← Hmap_comp, ← Hmap_comp]
  exact (rationalHomologyMap_eq_zero_of_decomposable (f ≫ e.hom) _ hX hZ).trans
    (rationalHomologyMap_eq_zero_of_decomposable (g ≫ e.hom) _ hX hZ).symm

private theorem overlap_right_homology (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (hzero : rationalCupDecomposables (TopCat.of (F n)) (n - 1) = ⊤) (j : ℕ) :
    Hmap j (ww n ≫ incV n ≫ rv n) = Hmap j (snd n) := by
  let G := TopCat.of (K n)
  let f : TopCat.of (D n) ⟶ G := TopCat.ofHom (transition n)
  let g : TopCat.of (D n) ⟶ G := TopCat.ofHom (ContinuousMap.const _ (1 : K n))
  have hfg (i : ℕ) : Hmap i f = Hmap i g := by
    by_cases hi : i = 0
    · subst i
      let : SimplyConnectedSpace (F n) := simplyConnectedSpace_realCliffordSpinGroupZero n hn
      let : PathConnectedSpace G := (fiberHomeo n).symm.toHomotopyEquiv.pathConnectedSpace
      exact singularHomologyMap_zero_eq_of_pathConnected f g
    by_cases ht : i = n - 1
    · subst i
      have hD (k : ℕ) (hk : 0 < k) (hlt : k < n - 1) : IsZero (H (TopCat.of (D n)) k) := by
        obtain ⟨hf, hr⟩ := finite_rank_D n k
        rw [ite_eq_right hlt.ne, ite_eq_right hk.ne'] at hr
        exact ModuleCat.isZero_iff_subsingleton.mpr (Module.finrank_zero_iff.mp hr)
      exact homologyMap_eq_of_decomposable_target f g
        (TopCat.isoOfHomeo (fiberHomeo n)) _ hD hzero
    have hD := finite_rank_D n i
    let := hD.1
    have hr : finrank ℚ (H (TopCat.of (D n)) i) = 0 := by
      rw [hD.2, ite_eq_right ht, ite_eq_right hi]
    exact (ModuleCat.isZero_iff_subsingleton.mpr (Module.finrank_zero_iff.mp hr)).eq_of_src _ _
  let m : G ⊗ G ⟶ G := TopCat.ofHom ⟨fun x => x.1 * x.2, continuous_fst.mul continuous_snd⟩
  have hf : (f ⊗ₘ 𝟙 G) ≫ m = ww n ≫ incV n ≫ rv n := by
    rw [overlap_right]
    ext x : 1
    rfl
  have hg : (g ⊗ₘ 𝟙 G) ≫ m = snd n := by
    ext x : 1
    exact one_mul x.2
  calc
    _ = Hmap j ((f ⊗ₘ 𝟙 G) ≫ m) := (congrArg (Hmap j) hf).symm
    _ = Hmap j (f ⊗ₘ 𝟙 G) ≫ Hmap j m := Hmap_comp j _ _
    _ = Hmap j (g ⊗ₘ 𝟙 G) ≫ Hmap j m :=
      congrArg (· ≫ Hmap j m) (singularHomologyMap_prod_eq_of_factor_maps G f g hfg j)
    _ = Hmap j ((g ⊗ₘ 𝟙 G) ≫ m) := (Hmap_comp j _ _).symm
    _ = _ := congrArg (Hmap j) hg

private theorem inclusion_homology_equal (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (hzero : rationalCupDecomposables (TopCat.of (F n)) (n - 1) = ⊤) (j : ℕ) :
    Hmap j (incU n) ≫ ((retractionU n).singularHomologyIso Rat j).hom =
      Hmap j (incV n) ≫ ((retractionV n).singularHomologyIso Rat j).hom := by
  have : IsIso (Hmap j (ww n)) := by
    change IsIso (((singularHomologyFunctor (ModuleCat.{0} ℚ) j).obj Rat).map (ww n))
    infer_instance
  apply (cancel_epi (Hmap j (ww n))).mp
  rw [(retractionU n).singularHomologyIso_hom, (retractionV n).singularHomologyIso_hom]
  change Hmap j (ww n) ≫ Hmap j (incU n) ≫ Hmap j (ru n) =
    Hmap j (ww n) ≫ Hmap j (incV n) ≫ Hmap j (rv n)
  rw [← Hmap_comp, ← Hmap_comp, ← Hmap_comp, ← Hmap_comp, overlap_left]
  exact (overlap_right_homology n hn hzero j).symm

private theorem inclusion_left_epi (n : ℕ) [NeZero n] (j : ℕ) : Epi (Hmap j (incU n)) := by
  let b : D n := (dHomotopyEquiv n).symm (Classical.choice (inferInstance : Nonempty (TopCat.sphere.{0} (n - 1))))
  let s : TopCat.of (K n) ⟶ TopCat.of (D n × K n) :=
    TopCat.ofHom ((ContinuousMap.const _ b).prodMk (ContinuousMap.id _))
  have hs : s ≫ snd n = 𝟙 (TopCat.of (K n)) := by ext x : 1; rfl
  have hsec : ((Hmap j s ≫ Hmap j (ww n)) ≫ Hmap j (incU n)) ≫ Hmap j (ru n) =
      𝟙 (H (TopCat.of (K n)) j) := by
    rw [← Hmap_comp, ← Hmap_comp, ← Hmap_comp,
      Category.assoc, Category.assoc, overlap_left, hs, Hmap_id]
  have hc : Epi (Hmap j s ≫ Hmap j (ww n) ≫ Hmap j (incU n) ≫ Hmap j (ru n)) := by
    rw [← Category.assoc, ← Category.assoc, hsec]
    infer_instance
  have hc₁ : Epi (Hmap j (ww n) ≫ Hmap j (incU n) ≫ Hmap j (ru n)) := epi_of_epi (Hmap j s) _
  have hc₂ : Epi (Hmap j (incU n) ≫ Hmap j (ru n)) := epi_of_epi (Hmap j (ww n)) _
  have hru : ((retractionU n).singularHomologyIso Rat j).hom = Hmap j (ru n) :=
    (retractionU n).singularHomologyIso_hom Rat j
  have : IsIso (Hmap j (ru n)) := by rw [← hru]; infer_instance
  have he : Epi ((Hmap j (incU n) ≫ Hmap j (ru n)) ≫ inv (Hmap j (ru n))) := inferInstance
  rwa [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at he

private theorem finite_rank_overlap (n : ℕ) [NeZero n]
    (hfin : ∀ j, Module.Finite ℚ (H (TopCat.of (K n)) j)) (j : ℕ) :
    Module.Finite ℚ (H (TopCat.of (W n)) j) ∧
      finrank ℚ (H (TopCat.of (W n)) j) =
        finrank ℚ (H (TopCat.of (K n)) j) +
          if n - 1 ≤ j then finrank ℚ (H (TopCat.of (K n)) (j - (n - 1))) else 0 := by
  let D' := TopCat.of (D n)
  let G' := TopCat.of (K n)
  let : ∀ j, Module.Finite ℚ (H D' j) := fun j => (finite_rank_D n j).1
  let : ∀ j, Module.Finite ℚ (H G' j) := hfin
  let e : H (TopCat.of (W n)) j ≅ H (D' ⊗ G') j := (chartW n).toHomotopyEquiv.singularHomologyIso Rat j
  let : Module.Finite ℚ (H (D' ⊗ G') j) := (finite_finrank_fieldHomology_prod ℚ D' G' j).1
  refine ⟨Module.Finite.equiv e.symm.toLinearEquiv, e.toLinearEquiv.finrank_eq.trans ?_⟩
  rw [(finite_finrank_fieldHomology_prod ℚ D' G' j).2, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hD (i : ℕ) : finrank ℚ (fieldHomology ℚ D' i) =
      (if i = n - 1 then 1 else 0) + if i = 0 then 1 else 0 := (finite_rank_D n i).2
  simp only [hD, Nat.add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_range, Nat.sub_zero]
  rw [ite_eq_left (Nat.succ_pos j)]
  simp only [Nat.lt_succ_iff]
  exact Nat.add_comm _ _

private theorem rank_zero_spin (n : ℕ) (hn : 3 ≤ n) :
    Module.Finite ℚ (H (TopCat.of (realCliffordSpinGroupZero n)) 0) ∧
      finrank ℚ (H (TopCat.of (realCliffordSpinGroupZero n)) 0) = 1 := by
  let X := TopCat.of (realCliffordSpinGroupZero n)
  let : SimplyConnectedSpace X := simplyConnectedSpace_realCliffordSpinGroupZero n hn
  let e : H X 0 ≅ Rat := asIso (X.singularHomology₀ε Rat)
  exact ⟨Module.Finite.equiv e.symm.toLinearEquiv, e.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)⟩

/-- The Spin orbit over an `n`-sphere has additive rational Betti numbers
when all rational classes of the fiber in degree `n - 1` are decomposable. -/
theorem finite_finrank_spinOrbit_of_decomposable (n : ℕ) (hn : 3 ≤ n)
    (hfin : ∀ j, Module.Finite ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero n)) j))
    (hzero : rationalCupDecomposables (TopCat.of (realCliffordSpinGroupZero n)) (n - 1) = ⊤) (j : ℕ) :
    Module.Finite ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero (n + 1))) j) ∧
      finrank ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero (n + 1))) j) =
        finrank ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero n)) j) +
          if n ≤ j then
            finrank ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero n)) (j - n)) else 0 := by
  let : NeZero n := ⟨by omega⟩
  have hK (i : ℕ) : Module.Finite ℚ (H (TopCat.of (K n)) i) := by
    let := hfin i
    exact Module.Finite.equiv (fiberIso n i).symm.toLinearEquiv
  cases j with
  | zero =>
    obtain ⟨hf, hr⟩ := rank_zero_spin (n + 1) (by omega)
    refine ⟨hf, hr.trans ?_⟩
    rw [(rank_zero_spin n hn).2, ite_eq_right (by omega : ¬ n ≤ 0), add_zero]
  | succ j =>
    let eU (i : ℕ) : H (TopCat.of (U n)) i ≅ H (TopCat.of (K n)) i :=
      (retractionU n).singularHomologyIso Rat i
    let eV (i : ℕ) : H (TopCat.of (V n)) i ≅ H (TopCat.of (K n)) i :=
      (retractionV n).singularHomologyIso Rat i
    have hei (i : ℕ) :
        Hmap i (TopCat.ofHom (ContinuousMap.inclusion (inter_subset_left (s := U n) (t := V n)))) ≫ (eU i).hom =
        Hmap i (TopCat.ofHom (ContinuousMap.inclusion (inter_subset_right (s := U n) (t := V n)))) ≫ (eV i).hom :=
      inclusion_homology_equal n hn hzero i
    have hepi (i : ℕ) : Epi
        (Hmap i (TopCat.ofHom (ContinuousMap.inclusion (inter_subset_left (s := U n) (t := V n))))) :=
      inclusion_left_epi n i
    have hfi (i : ℕ) : Module.Finite ℚ (H (TopCat.of (U n ∩ V n : Set (G n))) i) :=
      (finite_rank_overlap n hK i).1
    obtain ⟨hf, hr⟩ := finite_finrank_fieldHomology_mayerVietoris_of_equal_inclusions ℚ
      (X := TopCat.of (G n)) (U := U n) (V := V n)
      (TopCat.of (K n)) (open_U n) (open_V n) (cover n) eU eV hei hepi hK hfi j
    change finrank ℚ (H (TopCat.of (G n)) (j + 1)) + finrank ℚ (H (TopCat.of (K n)) j) =
      finrank ℚ (H (TopCat.of (K n)) (j + 1)) + finrank ℚ (H (TopCat.of (W n)) j) at hr
    have hsub : j - (n - 1) = j + 1 - n := by omega
    have hle : n - 1 ≤ j ↔ n ≤ j + 1 := by omega
    rw [(finite_rank_overlap n hK j).2, hsub, (fiberIso n (j + 1)).toLinearEquiv.finrank_eq,
      (fiberIso n (j + 1 - n)).toLinearEquiv.finrank_eq] at hr
    simp only [hle] at hr
    refine ⟨hf, ?_⟩
    change finrank ℚ (H (TopCat.of (G n)) (j + 1)) =
      finrank ℚ (H (TopCat.of (F n)) (j + 1)) +
        if n ≤ j + 1 then finrank ℚ (H (TopCat.of (F n)) (j + 1 - n)) else 0
    omega

/-- The Spin orbit over an `n`-sphere has additive rational Betti numbers
when the rational homology of the fiber in degree `n - 1` vanishes. -/
theorem finite_finrank_spinOrbit_of_isZero_previous (n : ℕ) (hn : 3 ≤ n)
    (hfin : ∀ j, Module.Finite ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero n)) j))
    (hzero : IsZero (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero n)) (n - 1))) (j : ℕ) :
    Module.Finite ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero (n + 1))) j) ∧
      finrank ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero (n + 1))) j) =
        finrank ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero n)) j) +
          if n ≤ j then
            finrank ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero n)) (j - n)) else 0 := by
  apply finite_finrank_spinOrbit_of_decomposable n hn hfin _ j
  let X := TopCat.of (realCliffordSpinGroupZero n)
  let := hfin (n - 1)
  let : Module.Finite ℚ (ratCoh X (n - 1)) := (X.finite_singularCohomology_iff _).2 inferInstance
  let : Subsingleton (fieldHomology ℚ X (n - 1)) := ModuleCat.isZero_iff_subsingleton.mp hzero
  have hr : finrank ℚ (ratCoh X (n - 1)) = 0 :=
    (X.finrank_singularCohomology _).trans (Module.finrank_zero_of_subsingleton)
  let := Module.finrank_zero_iff.mp hr
  exact Submodule.eq_top_iff'.mpr fun x => by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _

private theorem spinNine_zero_eight : IsZero (H (TopCat.of (realCliffordSpinGroupZero 9)) 8) := by
  let : Module.Finite ℚ (H (TopCat.of (realCliffordSpinGroupZero 9)) 8) := finite_spinNine 8
  exact ModuleCat.isZero_iff_subsingleton.mpr
    (Module.finrank_zero_iff.mp ((finrank_spinNineRationalHomology 8).trans (by decide)))

/-- All rational homology groups of `Spin(10)` are finite-dimensional. -/
theorem finite_spinTen (j : ℕ) :
    Module.Finite ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero 10)) j) :=
  (finite_finrank_spinOrbit_of_isZero_previous 9 (by decide) finite_spinNine spinNine_zero_eight j).1

/-- The full rational Betti table for `Spin(10)`. -/
theorem finrank_spinTenRationalHomology (j : ℕ) :
    finrank ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero 10)) j) =
      if j = 18 ∨ j = 27 then 2 else
      if j ∈ ({0, 3, 7, 9, 10, 11, 12, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26,
        29, 30, 31, 33, 34, 35, 36, 38, 42, 45} : Finset ℕ) then 1 else 0 := by
  rw [(finite_finrank_spinOrbit_of_isZero_previous 9 (by decide) finite_spinNine spinNine_zero_eight j).2]
  simp only [finrank_spinNineRationalHomology, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> omega

/-- The full rational Betti table for the nine-sphere rotation quotient. -/
theorem finrank_rotationQuotientNineRationalHomology (j : ℕ) :
    finrank ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient 9)) j) =
      if j = 18 ∨ j = 27 then 2 else
      if j ∈ ({0, 3, 7, 9, 10, 11, 12, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26,
        29, 30, 31, 33, 34, 35, 36, 38, 42, 45} : Finset ℕ) then 1 else 0 :=
  (spinRationalHomologyIsoRotation 9 j (by decide) ≪≫
    rotationQuotientRationalHomologyIso 9 j).toLinearEquiv.finrank_eq.symm.trans
      (finrank_spinTenRationalHomology j)

/-- The full rational Betti table for the critical geodesic thickening of the nine-sphere. -/
theorem finrank_criticalGeodesicNineSphereRationalHomology (j : ℕ) :
    finrank ℚ (((singularChains ℚ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 9))
        (Real.arccos (-1 / ((9 : ℝ) + 1))))))).homology j) =
      if j = 28 ∨ j = 37 then 2 else
      if j ∈ ({0, 13, 17, 19, 20, 21, 22, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35, 36,
        39, 40, 41, 43, 44, 45, 46, 48, 52, 55} : Finset ℕ) then 1 else 0 := by
  by_cases hj₀ : j = 0
  · subst j
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    let X := TopCat.of (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 9))
      (Real.arccos (-1 / ((9 : ℝ) + 1)))))
    let : PathConnectedSpace X :=
      ((isConnBelow_one_iff X).1 ((isConnBelow_criticalGeodesicThickening 9).mono (by decide))).2
    exact (asIso (X.singularHomology₀ε Rat)).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)
  by_cases hj₁₁ : 11 ≤ j
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hj₁₁
    have htwo : b + 1 = 18 ∨ b + 1 = 27 ↔ b + 11 = 28 ∨ b + 11 = 37 := by omega
    have hone : b + 1 ∈ ({0, 3, 7, 9, 10, 11, 12, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26,
        29, 30, 31, 33, 34, 35, 36, 38, 42, 45} : Finset ℕ) ↔
        b + 11 ∈ ({0, 13, 17, 19, 20, 21, 22, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35, 36,
        39, 40, 41, 43, 44, 45, 46, 48, 52, 55} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    let e := rationalHomologyIsoOfIntegralIso (criticalGeodesicSphereHomologySuccIso 9 b)
    refine e.toLinearEquiv.finrank_eq.trans ?_
    change finrank ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient 9)) (b + 1)) = _
    simp only [finrank_rotationQuotientNineRationalHomology, htwo, hone]
  rw [ite_eq_right (by omega), ite_eq_right (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega)]
  have hc := isConnBelow_succ_iff_isNConnected'.mp (isConnBelow_criticalGeodesicThickening 9)
  exact ModuleCat.finrank_eq_zero_of_isZero (hc.isZero_singularHomology ℚ (by omega) (by omega))

/-- The full rational Betti table for the critical chordal thickening of the nine-sphere. -/
theorem finrank_criticalChordalNineSphereRationalHomology (j : ℕ) :
    finrank ℚ (((singularChains ℚ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (Examples.Sphere 9)
        (Real.sqrt (2 + 2 / ((9 : ℝ) + 1))))))).homology j) =
      if j = 28 ∨ j = 37 then 2 else
      if j ∈ ({0, 13, 17, 19, 20, 21, 22, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35, 36,
        39, 40, 41, 43, 44, 45, 46, 48, 52, 55} : Finset ℕ) then 1 else 0 :=
  let e := ((theorem_5_4_chordal 9).trans (theorem_5_4_geodesic 9).symm).singularHomologyIso Rat j
  e.toLinearEquiv.finrank_eq.trans (finrank_criticalGeodesicNineSphereRationalHomology j)

end MetricReconstruction
