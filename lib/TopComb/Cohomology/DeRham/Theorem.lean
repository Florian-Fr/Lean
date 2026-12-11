module

public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham
public import TauCeti.Geometry.Manifold.SmoothSingular.MayerVietoris
public import TauCeti.Geometry.Manifold.DeRham.MayerVietoris
public import TauCeti.Algebra.Homology.LinearYoneda
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import TauCeti.Geometry.Manifold.DeRham.HomotopyInvariance
public import TauCeti.Geometry.Manifold.SmoothSingular.Contractible
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Algebra.Homology.DerivedCategory.KProjective
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TopComb.Cohomology.DeRham.SmoothSingular
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Homology.ShortComplex.Limit
import TauCeti.Geometry.Manifold.SmoothSingular.Additivity
import TauCeti.Geometry.Manifold.DifferentialForm.Opens

public section

/-!
# De Rham's theorem

De Rham's theorem: on a finite-dimensional, Hausdorff, second-countable manifold,
integration over smooth simplices is a quasi-isomorphism from the de Rham complex to the real
smooth singular cochains. The proof is the Mayer–Vietoris induction over convex chart pieces:
both sides vanish in positive degrees on a contractible piece, agree in degree zero, satisfy
Mayer–Vietoris, and turn disjoint unions into products.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/DeRhamTheorem.lean`.
-/

noncomputable section
namespace TopComb.Geometry.DeRham
open CategoryTheory Limits Set TopologicalSpace TauCeti Opposite Function
open scoped Manifold ContDiff

/-- Real smooth singular cochains of a simplicial set. -/
abbrev Dual (X : SSet.{0}) : CochainComplex (ModuleCat ℝ) ℕ :=
  (X.chainComplex (ModuleCat.of ℝ ℝ)).linearYonedaObj ℝ (ModuleCat.of ℝ ℝ)

/-- The contravariant functor of real cochains. -/
abbrev D := TauCeti.ChainComplex.linearYonedaFunctor (C := ModuleCat ℝ) (α := ℕ) ℝ
  (ModuleCat.of ℝ ℝ)

instance : Projective (ModuleCat.of ℝ ℝ) :=
  ModuleCat.projective_of_free (Module.Basis.singleton Unit ℝ)

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The open sets on which integration is a quasi-isomorphism. -/
def Good (U : Opens M) : Prop := QuasiIso (deRhamIntegration I U)

section MV
variable {U V : Opens M}

/-- The isomorphism between the smooth simplices of `U` and the smooth simplices of a larger open
set lying in `U`. -/
def lying (h : U ≤ V) : (smoothSingularSubcomplex I U : SSet) ≅
    ((smoothSingularSubcomplex I V ⊓ SSet.Subcomplex.range
      (TopCat.toSSet.map (TopCat.ofHom ⟨Opens.inclusion h, continuous_inclusion h⟩)) :
        (TopCat.toSSet.obj (TopCat.of V)).Subcomplex) : SSet) :=
  have : Mono (smoothSingularSubcomplexMap (Opens.inclusion h) (contMDiff_inclusion h) ≫
      (smoothSingularSubcomplex I V).ι) := by
    have : Mono (TopCat.ofHom ⟨Opens.inclusion h, continuous_inclusion h⟩) :=
      (TopCat.mono_iff_injective _).2 (Set.inclusion_injective h)
    have : Mono (TopCat.toSSet.map (TopCat.ofHom ⟨Opens.inclusion h, continuous_inclusion h⟩)) :=
      Functor.map_mono _ _
    rw [smoothSingularSubcomplexMap_ι]
    exact mono_comp _ _
  asIso (SSet.Subcomplex.toRange (smoothSingularSubcomplexMap (Opens.inclusion h)
    (contMDiff_inclusion h) ≫ (smoothSingularSubcomplex I V).ι)) ≪≫
      SSet.Subcomplex.eqToIso (range_smoothSingularSubcomplexMap_inclusion_ι h)

omit [IsManifold I ∞ M] in
theorem lying_ι (h : U ≤ V) : (lying I h).hom ≫ SSet.Subcomplex.ι _ =
    smoothSingularSubcomplexMap (Opens.inclusion h) (contMDiff_inclusion h) ≫
      (smoothSingularSubcomplex I V).ι := by
  simp [lying]

omit [IsManifold I ∞ M] in
theorem lying_inv_map (h : U ≤ V) :
    (lying I h).inv ≫ smoothSingularSubcomplexMap (Opens.inclusion h) (contMDiff_inclusion h) =
      SSet.Subcomplex.homOfLE inf_le_left := by
  rw [← cancel_mono (smoothSingularSubcomplex I V).ι, Category.assoc, ← lying_ι,
    Iso.inv_hom_id_assoc, SSet.Subcomplex.homOfLE_ι]

omit [IsManifold I ∞ M] in
theorem lying_inv_comp {W : Opens M} (h₁ : U ≤ V) (h₂ : V ≤ W) :
    (lying I (h₁.trans h₂)).inv ≫
        smoothSingularSubcomplexMap (Opens.inclusion h₁) (contMDiff_inclusion h₁) =
      SSet.Subcomplex.homOfLE (by
        refine inf_le_inf_left _ ?_
        rintro n _ ⟨σ, rfl⟩
        exact ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨Opens.inclusion h₁, continuous_inclusion h₁⟩)).app
          n σ, rfl⟩) ≫ (lying I h₂).inv := by
  rw [← cancel_mono (lying I h₂).hom, ← cancel_mono (SSet.Subcomplex.ι _), Category.assoc,
    Category.assoc, lying_ι, ← Category.assoc _ _ (smoothSingularSubcomplex I W).ι,
    ← smoothSingularSubcomplexMap_comp, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    SSet.Subcomplex.homOfLE_ι]
  exact (lying_ι I (h₁.trans h₂) ▸ Iso.inv_hom_id_assoc _ _ :)

omit [IsManifold I ∞ M] in
theorem iso_cochain (h : U ≤ V) : IsIso (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ)
    (M := ModuleCat.of ℝ ℝ) (lying I h).inv) :=
  inferInstanceAs (IsIso (D.map (SSet.chainComplexMap (lying I h).inv (ModuleCat.of ℝ ℝ)).op))

@[reassoc]
theorem integration_inclusion (h : U ≤ V) :
    deRhamComplex.map (I := I) (I' := I) (Opens.inclusion h) (contMDiff_inclusion h) ≫
      deRhamIntegration I U =
    deRhamIntegration I V ≫ SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ)
      (M := ModuleCat.of ℝ ℝ) (smoothSingularSubcomplexMap (I := I) (J := I) (Opens.inclusion h)
        (contMDiff_inclusion h)) :=
  deRhamIntegration_naturality I U (contMDiff_inclusion h)

end MV

section Abstract
variable {X₁ X₂ X₃ X₄ : SSet.{0}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}

local notation "cc" f => SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ)
  (M := ModuleCat.of ℝ ℝ) f

/-- A morphism from a short exact sequence into the cochain Mayer–Vietoris sequence of a pushout
square of simplicial sets is a quasi-isomorphism on the first term when it is one on the other
two terms. -/
theorem quasiIso_of_mayerVietoris (sq : IsPushout t l r b) [Mono t]
    {T : ShortComplex (CochainComplex (ModuleCat ℝ) ℕ)} (hT : T.ShortExact)
    (τ₁ : T.X₁ ⟶ Dual X₄) (τ₂ : T.X₂ ⟶ Dual X₂ ⊞ Dual X₃) (τ₃ : T.X₃ ⟶ Dual X₁)
    (c₁ : T.f ≫ τ₂ = τ₁ ≫ biprod.lift (cc r) (cc b))
    (c₂ : T.g ≫ τ₃ = τ₂ ≫ biprod.desc (cc t) (-(cc l)))
    (h₂ : QuasiIso τ₂) (h₃ : QuasiIso τ₃) : QuasiIso τ₁ :=
  HomologicalComplex.HomologySequence.quasiIso_τ₁
    (S₂ := SSet.mayerVietorisCochainShortComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)
      sq.toCommSq)
    { τ₁ := τ₁, τ₂ := τ₂, τ₃ := τ₃, comm₁₂ := c₁.symm, comm₂₃ := c₂.symm } hT
    (SSet.shortExact_mayerVietorisCochainShortComplex _ _ _ sq) h₂ h₃

section Biprod
variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C] {A B B' P Q P' Q' Z : C}

theorem lift_map_fst (a : A ⟶ P) (b : A ⟶ Q) (f : P ⟶ P') (g : Q ⟶ Q') :
    (biprod.lift a b ≫ biprod.map f g) ≫ biprod.fst = a ≫ f := by simp

theorem lift_map_snd (a : A ⟶ P) (b : A ⟶ Q) (f : P ⟶ P') (g : Q ⟶ Q') :
    (biprod.lift a b ≫ biprod.map f g) ≫ biprod.snd = b ≫ g := by simp

theorem comp_lift_fst (h : A ⟶ B) (x : B ⟶ P) (y : B ⟶ Q) :
    (h ≫ biprod.lift x y) ≫ biprod.fst = h ≫ x := by simp

theorem comp_lift_snd (h : A ⟶ B) (x : B ⟶ P) (y : B ⟶ Q) :
    (h ≫ biprod.lift x y) ≫ biprod.snd = h ≫ y := by simp

theorem inl_desc_neg (a : P ⟶ B) (b : Q ⟶ B) (τ : B ⟶ Z) :
    biprod.inl ≫ biprod.desc a (-b) ≫ τ = a ≫ τ := by simp

theorem inr_desc_neg (a : P ⟶ B) (b : Q ⟶ B) (τ : B ⟶ Z) :
    biprod.inr ≫ biprod.desc a (-b) ≫ τ = -(b ≫ τ) := by simp

theorem inl_map_desc_neg (f : P ⟶ P') (g : Q ⟶ Q') (x : P' ⟶ Z) (y : Q' ⟶ Z) :
    biprod.inl ≫ biprod.map f g ≫ biprod.desc x (-y) = f ≫ x := by simp

theorem inr_map_desc_neg (f : P ⟶ P') (g : Q ⟶ Q') (x : P' ⟶ Z) (y : Q' ⟶ Z) :
    biprod.inr ≫ biprod.map f g ≫ biprod.desc x (-y) = -(g ≫ y) := by simp

end Biprod

end Abstract

section Step
variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

set_option synthInstance.maxHeartbeats 200000 in
/-- **Mayer–Vietoris step.** If integration is a quasi-isomorphism on `U`, `V` and `U ⊓ V`, then
it is one on `U ⊔ V`. -/
theorem good_sup (U V : Opens M) (hU : Good I U) (hV : Good I V)
    (hUV : Good I (U ⊓ V : Opens M)) : Good I (U ⊔ V : Opens M) := by
  let S := smoothSingularSubcomplex I ↥(U ⊔ V)
  have sq₂ := TopCat.bicartSq_range_toSSet_map_inclusion U V
  have sq₁ : SSet.Subcomplex.BicartSq _ _ _ _ := sq₂.inf_left S
  let R := ModuleCat.of ℝ ℝ
  have hcov : ⋃ i, ![{x : ↥(U ⊔ V) | (x : M) ∈ U}, {x | (x : M) ∈ V}] i = Set.univ := by
    rw [Set.iUnion_vecCons_pair]
    exact Set.eq_univ_of_forall fun x ↦ Opens.mem_sup.1 x.2
  have hopen : ∀ i, IsOpen (![{x : ↥(U ⊔ V) | (x : M) ∈ U}, {x | (x : M) ∈ V}] i) :=
    IsOpen.vecCons (U.isOpen.preimage continuous_subtype_val)
    (V.isOpen.preimage continuous_subtype_val)
  have hs := quasiIso_chainComplexMap_homOfLE_inf_smallSingularSubcomplex R S _ hopen hcov
  let ι := SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_left :
      S ⊓ (TopCat.of ↥(U ⊔ V)).smallSingularSubcomplex
        ![{x : ↥(U ⊔ V) | (x : M) ∈ U}, {x | (x : M) ∈ V}] ≤ S)) R
  have hs' : QuasiIso (SSet.cochainComplexMap (R := R) (k := ℝ) (M := R)
      (SSet.Subcomplex.homOfLE (inf_le_left : S ⊓ (TopCat.of ↥(U ⊔ V)).smallSingularSubcomplex
        ![{x : ↥(U ⊔ V) | (x : M) ∈ U}, {x | (x : M) ∈ V}] ≤ S))) :=
    _root_.ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective ι ℝ R
  refine (quasiIso_iff_comp_right (deRhamIntegration I ↥(U ⊔ V)) _ (hφ' := hs')).1 ?_
  refine quasiIso_of_mayerVietoris sq₁.isPushout (mayerVietorisShortComplex_shortExact U V) _
    (biprod.map
        (deRhamIntegration I U ≫ SSet.cochainComplexMap (R := R) (k := ℝ) (M := R)
          (lying I (le_sup_left : U ≤ U ⊔ V)).inv)
        (deRhamIntegration I V ≫ SSet.cochainComplexMap (R := R) (k := ℝ) (M := R)
          (lying I (le_sup_right : V ≤ U ⊔ V)).inv))
    (deRhamIntegration I ↥(U ⊓ V) ≫ SSet.cochainComplexMap (R := R) (k := ℝ) (M := R)
      (lying I (inf_le_left.trans le_sup_left : U ⊓ V ≤ U ⊔ V)).inv) ?_ ?_ ?_ ?_
  · apply biprod.hom_ext
    · refine (lift_map_fst _ _ _ _).trans (Eq.trans ?_ (comp_lift_fst _ _ _).symm)
      erw [integration_inclusion_assoc, Category.assoc]
      rw [← SSet.cochainComplexMap_comp, ← SSet.cochainComplexMap_comp, lying_inv_map,
        SSet.Subcomplex.homOfLE_comp]
      rfl
    · refine (lift_map_snd _ _ _ _).trans (Eq.trans ?_ (comp_lift_snd _ _ _).symm)
      erw [integration_inclusion_assoc, Category.assoc]
      rw [← SSet.cochainComplexMap_comp, ← SSet.cochainComplexMap_comp, lying_inv_map,
        SSet.Subcomplex.homOfLE_comp]
      rfl
  · apply biprod.hom_ext'
    · refine (inl_desc_neg _ _ _).trans (Eq.trans ?_ (inl_map_desc_neg _ _ _ _).symm)
      erw [integration_inclusion_assoc]
      rw [Category.assoc, ← SSet.cochainComplexMap_comp, ← SSet.cochainComplexMap_comp,
        lying_inv_comp I inf_le_left le_sup_left]
    · refine (inr_desc_neg _ _ _).trans (Eq.trans ?_ (inr_map_desc_neg _ _ _ _).symm)
      congr 1
      erw [integration_inclusion_assoc]
      rw [Category.assoc, ← SSet.cochainComplexMap_comp, ← SSet.cochainComplexMap_comp,
        lying_inv_comp I inf_le_right le_sup_right]
  · have : QuasiIso (deRhamIntegration I U) := hU
    have : QuasiIso (deRhamIntegration I V) := hV
    have := iso_cochain I (le_sup_left : U ≤ U ⊔ V)
    have := iso_cochain I (le_sup_right : V ≤ U ⊔ V)
    have : QuasiIso (deRhamIntegration I U ≫ SSet.cochainComplexMap (R := R) (k := ℝ) (M := R)
      (lying I (le_sup_left : U ≤ U ⊔ V)).inv) := quasiIso_comp _ _
    have : QuasiIso (deRhamIntegration I V ≫ SSet.cochainComplexMap (R := R) (k := ℝ) (M := R)
      (lying I (le_sup_right : V ≤ U ⊔ V)).inv) := quasiIso_comp _ _
    exact HomologicalComplex.quasiIso_biprod_map _ _
  · have := iso_cochain I (inf_le_left.trans le_sup_left : U ⊓ V ≤ U ⊔ V)
    exact quasiIso_comp _ _ (hφ := hUV)

end Step

section Linear

/-- Over a field, real cochains of a chain complex are exact wherever the complex is. -/
theorem dual_exactAt_succ (K : ChainComplex (ModuleCat ℝ) ℕ) (n : ℕ) (h : K.ExactAt (n + 1)) :
    (K.linearYonedaObj ℝ (ModuleCat.of ℝ ℝ)).ExactAt (n + 1) := by
  rw [ChainComplex.exactAt_linearYonedaObj_succ_iff]
  intro f hf
  rw [HomologicalComplex.exactAt_iff' K (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at h
  let d₁ := (K.d (n + 1) n).hom
  have hle : LinearMap.ker d₁ ≤ LinearMap.ker f.hom := by
    intro x hx
    obtain ⟨y, rfl⟩ := h x hx
    exact ConcreteCategory.congr_hom hf y
  obtain ⟨g, hg⟩ := LinearMap.exists_extend
    ((LinearMap.ker d₁).liftQ f.hom hle ∘ₗ (d₁.quotKerEquivRange).symm.toLinearMap)
  refine ⟨ModuleCat.ofHom g, ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  have := LinearMap.congr_fun hg ⟨d₁ x, LinearMap.mem_range_self d₁ x⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe] at this
  rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
    Submodule.liftQ_apply] at this
  exact this

end Linear

section Base
variable {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

theorem mpullback_const_succ (c : N) {k : ℕ} (φ : SmoothForm I N ℝ (k + 1)) :
    SmoothForm.mpullback (I := I) (I' := I) (fun _ : N => c) contMDiff_const φ = 0 := by
  apply Subtype.ext
  funext x
  ext v
  simp only [SmoothForm.coe_mpullback, mpullback_apply, mfderiv_const,
    zero_apply]
  exact ContinuousAlternatingMap.map_coord_zero _ (0 : Fin (k + 1)) rfl

theorem deRham_succ_eq_zero {F : ℝ × N → N} (hF : ContMDiff (𝓘(ℝ).prod I) I ∞ F) (c : N)
    (h₀ : ∀ x, F (0, x) = x) (h₁ : ∀ x, F (1, x) = c) (k : ℕ)
    (a : deRhamCohomology I N (k + 1)) : a = 0 := by
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I (k + 1) a
  have hG : ContMDiff (I.prod (𝓡∂ 1)) I ∞ (fun p : N × Icc (0 : ℝ) 1 => F ((p.2 : ℝ), p.1)) :=
    hF.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk contMDiff_fst)
  have e := LinearMap.congr_fun (deRhamCohomology.map_eq_of_homotopy contMDiff_id
    (contMDiff_const (c := c)) hG (by simp [h₀]) (by simp [h₁]) (k + 1))
    (deRhamCohomology.mk I (k + 1) φ)
  rw [deRhamCohomology.map_id, LinearMap.id_apply, deRhamCohomology.map_mk] at e
  rw [e]
  have : closedForms.mpullback (I := I) (I' := I) (fun _ : N => c) contMDiff_const (k + 1) φ = 0 :=
    Subtype.ext (by rw [closedForms.coe_mpullback]; exact mpullback_const_succ I c φ.1)
  rw [this, map_zero]

theorem integration_zero_injective :
    Function.Injective (deRhamCohomology.integration I N 0) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I 0 a
  rw [deRhamCohomology.integration_mk] at ha
  have h1 : integrationCocycle I N 0 φ = 0 := by
    have := (ConcreteCategory.isIso_iff_bijective _).1 (inferInstance : IsIso ((Dual (smoothSingularSubcomplex I N : SSet)).homologyπ 0))
    exact this.1 (ha.trans (map_zero _).symm)
  have h2 : integrationCochain φ.1.1 = 0 := by
    rw [← iCycles_integrationCocycle, h1, map_zero]
    rfl
  have h3 : φ = 0 := by
    apply (closedFormsZeroEquiv I N).injective
    ext x
    have := congrArg (fun g => g.hom (((smoothSingularSubcomplex I N : SSet).ιChainComplex
      (R := ModuleCat.of ℝ ℝ) ((SmoothSimplex.equiv₀ I N).symm x)).hom 1)) h2
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply] at this
    erw [integrationCochain_ιChainComplex] at this
    rw [one_smul, RoughForm.eq_ofFunction φ.1.1, SmoothSimplex.integral_ofFunction] at this
    rw [closedFormsZeroEquiv_apply, closedFormsZeroEquiv_apply]
    rwa [SmoothSimplex.toContinuousMap_equiv₀_symm_apply] at this
  rw [h3, map_zero]

omit [IsManifold I ∞ N] in
theorem cocycle_zero_const {F : ℝ × N → N} (hF : ContMDiff (𝓘(ℝ).prod I) I ∞ F)
    (c : N) (h₀ : ∀ x, F (0, x) = x) (h₁ : ∀ x, F (1, x) = c)
    (g : ((smoothSingularSubcomplex I N : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X 0 ⟶
      ModuleCat.of ℝ ℝ)
    (hg : ((smoothSingularSubcomplex I N : SSet).chainComplex (ModuleCat.of ℝ ℝ)).d 1 0 ≫ g = 0)
    (x : N) :
    g.hom (((smoothSingularSubcomplex I N : SSet).ιChainComplex (R := ModuleCat.of ℝ ℝ)
      ((SmoothSimplex.equiv₀ I N).symm x)).hom 1) =
    g.hom (((smoothSingularSubcomplex I N : SSet).ιChainComplex (R := ModuleCat.of ℝ ℝ)
      ((SmoothSimplex.equiv₀ I N).symm c)).hom 1) := by
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => F (t, x)) :=
    hF.comp (contMDiff_id.prodMk contMDiff_const)
  have := congrArg (fun h => h.hom (1 : ℝ))
    (congrArg ((smoothSingularSubcomplex I N : SSet).ιChainComplex (R := ModuleCat.of ℝ ℝ)
      (SmoothSimplex.ofCurve hγ) ≫ ·) hg)
  simp only [Limits.comp_zero] at this
  rw [← Category.assoc, SSet.ιChainComplex_d, Fin.sum_univ_two] at this
  erw [SmoothSimplex.δ_zero_ofCurve, SmoothSimplex.δ_one_ofCurve] at this
  simp only [h₀, h₁] at this
  simp only [Preadditive.add_comp, ModuleCat.hom_add, LinearMap.add_apply, Fin.val_zero,
    pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Preadditive.neg_comp,
    ModuleCat.hom_neg, LinearMap.neg_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] at this
  linarith

theorem integration_zero_surjective {F : ℝ × N → N} (hF : ContMDiff (𝓘(ℝ).prod I) I ∞ F)
    (c : N) (h₀ : ∀ x, F (0, x) = x) (h₁ : ∀ x, F (1, x) = c) :
    Function.Surjective (deRhamCohomology.integration I N 0) := by
  intro y
  obtain ⟨z, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).1
    (inferInstance : IsIso ((Dual (smoothSingularSubcomplex I N : SSet)).homologyπ 0))).2 y
  have hg := ChainComplex.d_comp_linearYonedaObj_iCycles 0 1 z
  let φ := (closedFormsZeroEquiv I N).symm (LocallyConstant.const N
    (((Dual (smoothSingularSubcomplex I N : SSet)).iCycles 0 z).hom
      (((smoothSingularSubcomplex I N : SSet).ιChainComplex (R := ModuleCat.of ℝ ℝ)
        ((SmoothSimplex.equiv₀ I N).symm c)).hom 1)))
  refine ⟨deRhamCohomology.mk I 0 φ, ?_⟩
  rw [deRhamCohomology.integration_mk]
  congr 1
  apply (ModuleCat.mono_iff_injective ((Dual (smoothSingularSubcomplex I N : SSet)).iCycles 0)).1
    inferInstance
  rw [iCycles_integrationCocycle]
  apply SSet.chainComplex_hom_ext
  intro σ
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  erw [integrationCochain_ιChainComplex]
  rw [one_smul, coe_closedFormsZeroEquiv_symm_apply, SmoothSimplex.integral_ofFunction,
    LocallyConstant.coe_const, Function.const_apply]
  obtain ⟨x, rfl⟩ := (SmoothSimplex.equiv₀ I N).symm.surjective σ
  exact (cocycle_zero_const I hF c h₀ h₁ _ hg x).symm

/-- **Base case.** Integration is a quasi-isomorphism on a manifold with a smooth contraction to
a point. -/
theorem quasiIso_of_contraction {F : ℝ × N → N} (hF : ContMDiff (𝓘(ℝ).prod I) I ∞ F)
    (c : N) (h₀ : ∀ x, F (0, x) = x) (h₁ : ∀ x, F (1, x) = c) :
    QuasiIso (deRhamIntegration I N) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap, deRhamCohomology.homologyMap_deRhamIntegration,
    ConcreteCategory.isIso_iff_bijective]
  cases n with
  | zero => exact ⟨integration_zero_injective I, integration_zero_surjective I hF c h₀ h₁⟩
  | succ k =>
    have hz : IsZero ((Dual (smoothSingularSubcomplex I N : SSet)).homology (k + 1)) :=
      (dual_exactAt_succ _ k ((HomologicalComplex.exactAt_iff_isZero_homology _ _).2
        (isZero_homology_smoothSingularSubcomplex_of_contMDiff (R := ModuleCat.of ℝ ℝ) hF c h₀ h₁
          (Nat.succ_ne_zero k)))).isZero_homology
    have : Subsingleton ((Dual (smoothSingularSubcomplex I N : SSet)).homology (k + 1)) :=
      ModuleCat.subsingleton_of_isZero hz
    refine ⟨fun a b _ => ?_, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
    exact (deRham_succ_eq_zero I hF c h₀ h₁ k a).trans (deRham_succ_eq_zero I hF c h₀ h₁ k b).symm

end Base

section Disjoint

def isLimitFanOfBijective {Z : ℕ → ModuleCat.{0} ℝ} {P : ModuleCat.{0} ℝ} (f : ∀ i, P ⟶ Z i)
    (h : Function.Bijective (fun x i => f i x)) : IsLimit (Fan.mk P f) :=
  IsLimit.ofIsoLimit (ModuleCat.productConeIsLimit Z)
    (Fan.ext (LinearEquiv.ofBijective (LinearMap.pi fun i => (f i).hom) h).toModuleIso
      (fun _ => by ext; rfl)).symm

section Glue
variable {s : ℕ → Opens M}

theorem eq_of_mem_disjoint (hs : Pairwise (Disjoint on s)) {x : M} {i j : ℕ} (hi : x ∈ s i)
    (hj : x ∈ s j) : i = j := by
  by_contra h
  have := (hs h).le_bot ⟨hi, hj⟩
  exact this

/-- Smooth forms on a disjoint union of open sets are families of forms on the pieces. -/
theorem restrict_bijective (hs : Pairwise (Disjoint on s)) (k : ℕ) : Function.Bijective
    (fun (φ : SmoothForm I ↥(⨆ n, s n) ℝ k) n =>
      SmoothForm.mpullback (I := I) (I' := I) (Opens.inclusion (le_iSup s n))
        (contMDiff_inclusion _) φ) := by
  have idx (x : ↥(⨆ n, s n)) : ∃ n, (x : M) ∈ s n := Opens.mem_iSup.1 x.2
  constructor
  · intro φ ψ h
    apply Subtype.ext
    funext x
    obtain ⟨n, hn⟩ := idx x
    have := congrArg (fun α : SmoothForm I ↥(s n) ℝ k => α.1 ⟨x, hn⟩) (congrFun h n)
    simp only [SmoothForm.coe_mpullback, mpullback_inclusion_apply] at this
    exact this
  · intro ψ
    classical
    let γ : RoughForm I ↥(⨆ n, s n) ℝ k := fun x =>
      RoughForm.extendByZero (⨆ n, s n) (ψ (idx x).choose).1 x
    have hγ (n : ℕ) (x : ↥(⨆ n, s n)) (hx : (x : M) ∈ s n) : γ x = (ψ n).1 ⟨x, hx⟩ := by
      have e : (idx x).choose = n := eq_of_mem_disjoint hs (idx x).choose_spec hx
      change RoughForm.extendByZero (⨆ n, s n) (ψ (idx x).choose).1 x = _
      rw [e, RoughForm.extendByZero_apply_of_mem]
    have hres (n : ℕ) : mpullback I I (Opens.inclusion (le_iSup s n)) γ = (ψ n).1 := by
      funext y
      rw [mpullback_inclusion_apply]
      exact hγ n _ y.2
    have hsm : IsSmoothForm I ∞ γ :=
      IsSmoothForm.of_mpullback_inclusion (fun n => le_iSup s n) idx
        (fun n => (hres n).symm ▸ (ψ n).isSmoothForm)
    refine ⟨⟨γ, hsm.mem_smoothBundleForms⟩, funext fun n => Subtype.ext ?_⟩
    rw [SmoothForm.coe_mpullback]
    exact hres n

def isLimitDeRham (hs : Pairwise (Disjoint on s)) :
    IsLimit (Fan.mk (deRhamComplex I ↥(⨆ n, s n)) (fun n => deRhamComplex.map (I := I) (I' := I)
      (Opens.inclusion (le_iSup s n)) (contMDiff_inclusion _))) :=
  HomologicalComplex.isLimitOfEval _ _ fun k => by
    refine (isLimitMapConeFanMkEquiv (HomologicalComplex.eval _ _ k) _ _).symm
      (isLimitFanOfBijective _ ?_)
    have e : (fun x n => ((HomologicalComplex.eval _ _ k).map (deRhamComplex.map (I := I) (I' := I)
        (Opens.inclusion (le_iSup s n)) (contMDiff_inclusion _))) x) =
        (fun ψ n => (deRhamComplexXIso I k).inv (ψ n)) ∘
          (fun (φ : SmoothForm I ↥(⨆ n, s n) ℝ k) n =>
            SmoothForm.mpullback (I := I) (I' := I) (Opens.inclusion (le_iSup s n))
              (contMDiff_inclusion _) φ) ∘ (deRhamComplexXIso I k).hom := by
      funext x n
      conv_lhs => rw [← Iso.hom_inv_id_apply (deRhamComplexXIso I k) x]
      exact deRhamComplex.map_f_inv_apply _ _ k _
    rw [e]
    refine Bijective.comp ⟨fun a b h => funext fun n => ?_, fun b =>
      ⟨fun n => (deRhamComplexXIso I k).hom (b n), funext fun n => Iso.hom_inv_id_apply _ _⟩⟩
      ((restrict_bijective I hs k).comp ?_)
    · have := congrArg (ConcreteCategory.hom (deRhamComplexXIso I k).hom) (congrFun h n)
      simpa only [Iso.inv_hom_id_apply] using this
    · exact (deRhamComplexXIso I k).toLinearEquiv.bijective

def isLimitDual (hs : Pairwise (Disjoint on s)) :
    IsLimit (Fan.mk (Dual (smoothSingularSubcomplex I ↥(⨆ n, s n) : SSet)) (fun n =>
      SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
        (smoothSingularSubcomplexMap (I := I) (J := I) (Opens.inclusion (le_iSup s n))
          (contMDiff_inclusion _)))) :=
  (isLimitMapConeFanMkEquiv D _ _)
    (isLimitOfPreserves D (Cofan.IsColimit.op
      (isColimitCofanSmoothSingularChainComplexOpens I s (ModuleCat ℝ) (ModuleCat.of ℝ ℝ) hs)))

/-- **Disjoint unions.** Integration is a quasi-isomorphism on a countable disjoint union of open
sets on which it is one. -/
theorem good_iSup (hs : Pairwise (Disjoint on s)) (h : ∀ n, Good I (s n)) :
    Good I (⨆ n, s n) := by
  let e₁ := (isLimitDeRham I hs).conePointUniqueUpToIso (limit.isLimit _)
  let e₂ := (isLimitDual I hs).conePointUniqueUpToIso (limit.isLimit _)
  have comm : deRhamIntegration I ↥(⨆ n, s n) ≫ e₂.hom =
      e₁.hom ≫ Limits.Pi.map (fun n => deRhamIntegration I (s n)) := by
    refine Limits.limit.hom_ext fun ⟨n⟩ => ?_
    have a := (isLimitDual I hs).conePointUniqueUpToIso_hom_comp (limit.isLimit _) ⟨n⟩
    have b := (isLimitDeRham I hs).conePointUniqueUpToIso_hom_comp (limit.isLimit _) ⟨n⟩
    simp only [Category.assoc, e₁, e₂, Limits.Pi.map_π]
    erw [a, reassoc_of% b]
    exact (deRhamIntegration_naturality I _ (contMDiff_inclusion (le_iSup s n))).symm
  have : QuasiIso (Limits.Pi.map (fun n => deRhamIntegration I (s n))) :=
    quasiIso_pi_map _ h
  have : QuasiIso (deRhamIntegration I ↥(⨆ n, s n) ≫ e₂.hom) := by
    rw [comm]; infer_instance
  exact (quasiIso_iff_comp_right _ e₂.hom).1 this

end Glue
section Assemble
variable {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

omit [IsManifold I ∞ N] in
/-- Integration is a quasi-isomorphism on the empty manifold. -/
theorem quasiIso_of_isEmpty [IsEmpty N] : QuasiIso (deRhamIntegration I N) := by
  have hA (k : ℕ) : IsZero ((deRhamComplex I N).X k) := by
    refine @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun a b => ?_⟩
    exact (deRhamComplexXIso I k).toLinearEquiv.injective
      (Subtype.ext (funext fun x => (IsEmpty.false x).elim))
  have hB (k : ℕ) : IsZero ((Dual (smoothSingularSubcomplex I N : SSet)).X k) := by
    refine @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun f g => ?_⟩
    refine SSet.chainComplex_hom_ext fun σ => ?_
    exact (IsEmpty.false (SmoothSimplex.toContinuousMap (I := I) (M := N) (p := k) σ
      ⟨0, zero_mem_fullSimplex k⟩)).elim
  have (k : ℕ) : IsIso ((deRhamIntegration I N).f k) :=
    ⟨⟨0, (hA k).eq_of_src _ _, (hB k).eq_of_src _ _⟩⟩
  have := HomologicalComplex.Hom.isIso_of_components (deRhamIntegration I N)
  infer_instance

theorem good_bot : Good I (⊥ : Opens M) := by
  have : IsEmpty ↥(⊥ : Opens M) := ⟨fun y => y.property⟩
  exact quasiIso_of_isEmpty I

omit [IsManifold I ∞ M] [IsManifold I ∞ N] in
theorem map_congr {A B : Type} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A]
    [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B] {f g : A → B} (h : f = g)
    (hf : ContMDiff I I ∞ f) (hg : ContMDiff I I ∞ g) :
    deRhamComplex.map (I := I) (I' := I) f hf = deRhamComplex.map g hg := by
  subst h; rfl

omit [IsManifold I ∞ M] [IsManifold I ∞ N] in
theorem ssmap_congr {A B : Type} [TopologicalSpace A] [ChartedSpace H A]
    [TopologicalSpace B] [ChartedSpace H B] {f g : A → B} (h : f = g)
    (hf : ContMDiff I I ∞ f) (hg : ContMDiff I I ∞ g) :
    smoothSingularSubcomplexMap (I := I) (J := I) f hf = smoothSingularSubcomplexMap g hg := by
  subst h; rfl

/-- The open set `⊤` is the manifold itself. -/
theorem quasiIso_of_top (h : Good I (⊤ : Opens M)) : QuasiIso (deRhamIntegration I M) := by
  let Φ := Diffeomorph.ofTop (I := I) (n := ∞) (⊤ : Opens M) rfl
  have hf : ContMDiff I I ∞ Φ := Φ.contMDiff
  have hg : ContMDiff I I ∞ Φ.symm := Φ.symm.contMDiff
  have i1 : IsIso (deRhamComplex.map (I := I) (I' := I) Φ hf) :=
    ⟨⟨deRhamComplex.map Φ.symm hg,
      (deRhamComplex.map_comp _ _ hg hf).symm.trans ((map_congr I
        (funext Φ.apply_symm_apply) _ contMDiff_id).trans deRhamComplex.map_id),
      (deRhamComplex.map_comp _ _ hf hg).symm.trans ((map_congr I
        (funext Φ.symm_apply_apply) _ contMDiff_id).trans deRhamComplex.map_id)⟩⟩
  have i2 : IsIso (smoothSingularSubcomplexMap (I := I) (J := I) Φ hf) :=
    ⟨⟨smoothSingularSubcomplexMap Φ.symm hg,
      (smoothSingularSubcomplexMap_comp hg hf).symm.trans ((ssmap_congr I
        (funext Φ.symm_apply_apply) _ contMDiff_id).trans smoothSingularSubcomplexMap_id),
      (smoothSingularSubcomplexMap_comp hf hg).symm.trans ((ssmap_congr I
        (funext Φ.apply_symm_apply) _ contMDiff_id).trans smoothSingularSubcomplexMap_id)⟩⟩
  have i3 : IsIso (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ)
      (M := ModuleCat.of ℝ ℝ) (smoothSingularSubcomplexMap (I := I) (J := I) Φ hf)) :=
    inferInstanceAs (IsIso (D.map (SSet.chainComplexMap
      (smoothSingularSubcomplexMap (I := I) (J := I) Φ hf) (ModuleCat.of ℝ ℝ)).op))
  have : QuasiIso (deRhamIntegration I ↥(⊤ : Opens M)) := h
  have : QuasiIso (deRhamIntegration I M ≫ SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ)
      (M := ModuleCat.of ℝ ℝ) (smoothSingularSubcomplexMap (I := I) (J := I) Φ hf)) := by
    rw [← deRhamIntegration_naturality]; infer_instance
  exact (quasiIso_iff_comp_right _ _).1 this

variable [FiniteDimensional ℝ E] [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]

/-- Integration is a quasi-isomorphism on every open subset, by Mayer–Vietoris induction over
convex chart pieces. -/
theorem good (U : Opens M) : Good I U :=
  mayerVietoris_induction_extChartAt I (Good I) (good_bot I)
    (fun x C V _ hc ht hu hne => by
      obtain ⟨F, hF, b, h₀, h₁⟩ := exists_chart_contraction I x C V hc ht hu hne
      exact quasiIso_of_contraction I hF b h₀ h₁)
    (good_sup I) (fun s hs h => good_iSup I (fun i j hij => hs i j hij) h) U

/-- **De Rham's theorem.** Integration of smooth forms over smooth singular simplices is a
quasi-isomorphism onto the real smooth singular cochains. -/
theorem quasiIso_deRhamIntegration : QuasiIso (deRhamIntegration I M) :=
  quasiIso_of_top I (good I ⊤)

/-- **De Rham's theorem in cohomology.** Integration identifies de Rham cohomology with real
smooth singular cohomology in every degree. -/
theorem integration_bijective (k : ℕ) : Function.Bijective (deRhamCohomology.integration I M k) := by
  have := quasiIso_deRhamIntegration (I := I) (M := M)
  have h := (quasiIsoAt_iff_isIso_homologyMap (deRhamIntegration I M) k).1 inferInstance
  rw [deRhamCohomology.homologyMap_deRhamIntegration] at h
  exact (ConcreteCategory.isIso_iff_bijective _).1 h

end Assemble

end Disjoint

end TopComb.Geometry.DeRham
