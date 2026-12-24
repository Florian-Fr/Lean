module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Resolution
public import TauCeti.RepresentationTheory.Homological.Resolution
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Connecting.GroupCohomology
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Unit

/-!
# Classes of cocycles on a projective resolution

Let `P` be a projective resolution of the trivial representation `k` of a finite group `G`. A
cocycle `f : Pₙ → M` has a class in `Hⁿ(Hom_G(P, M))`, hence in group cohomology and in Tate
cohomology. The connecting map of a short exact sequence is computed by lifting cocycles, without
a sign, and the augmentation of `P` represents the unit of Tate cohomology in degree zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

namespace TopComb.PeriodicExtensions

variable {k G : Type} [CommRing k] [Group G]

section Complex

variable (P : ChainComplex (Rep k G) ℕ) {M N : Rep k G} {n m : ℕ}

/-- The class in the cohomology of `Hom_G(P, M)` of a cocycle `f : Pₙ → M`. -/
def cocycleClass (f : P.X n ⟶ M) (hf : P.d (n + 1) n ≫ f = 0) :
    (P.linearYonedaObj k M).homology n :=
  (P.linearYonedaObj k M).homologyπ n
    ((P.linearYonedaObj k M).cyclesMk f (n + 1) (by simp) hf)

theorem iCycles_cyclesMk (f : P.X n ⟶ M) (hf : P.d (n + 1) n ≫ f = 0) :
    (P.linearYonedaObj k M).iCycles n
      ((P.linearYonedaObj k M).cyclesMk f (n + 1) (by simp) hf) = f :=
  (P.linearYonedaObj k M).i_cyclesMk f (n + 1) (by simp) hf

theorem cyclesMk_unique (f : P.X n ⟶ M) (hf : P.d (n + 1) n ≫ f = 0)
    (z : (P.linearYonedaObj k M).cycles n) (hz : (P.linearYonedaObj k M).iCycles n z = f) :
    (P.linearYonedaObj k M).cyclesMk f (n + 1) (by simp) hf = z :=
  (ModuleCat.mono_iff_injective ((P.linearYonedaObj k M).iCycles n)).mp inferInstance
    ((iCycles_cyclesMk P f hf).trans hz.symm)

theorem cocycleClass_surjective (x : (P.linearYonedaObj k M).homology n) :
    ∃ (f : P.X n ⟶ M) (hf : P.d (n + 1) n ≫ f = 0), cocycleClass P f hf = x := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective ((P.linearYonedaObj k M).homologyπ n)).mp
    inferInstance x
  exact ⟨(P.linearYonedaObj k M).iCycles n z,
    TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles n (n + 1) z,
    congrArg _ (cyclesMk_unique P _ _ z rfl)⟩

theorem cocycleClass_add (f g : P.X n ⟶ M) (hf : P.d (n + 1) n ≫ f = 0)
    (hg : P.d (n + 1) n ≫ g = 0) :
    cocycleClass P (f + g) (by rw [Preadditive.comp_add, hf, hg, add_zero]) =
      cocycleClass P f hf + cocycleClass P g hg := by
  refine (congrArg _ (cyclesMk_unique P _ _ (_ + _) ?_)).trans (map_add _ _ _)
  exact (map_add _ _ _).trans (congrArg₂ _ (iCycles_cyclesMk P f hf) (iCycles_cyclesMk P g hg))

theorem cocycleClass_smul (c : k) (f : P.X n ⟶ M) (hf : P.d (n + 1) n ≫ f = 0) :
    cocycleClass P (c • f) (by rw [Linear.comp_smul, hf, smul_zero]) =
      c • cocycleClass P f hf := by
  refine (congrArg _ (cyclesMk_unique P _ _ (c • _) ?_)).trans (map_smul _ _ _)
  exact (map_smul _ _ _).trans (congrArg (c • ·) (iCycles_cyclesMk P f hf))

theorem cocycleClass_eq_zero_iff (f : P.X (n + 1) ⟶ M) (hf : P.d (n + 2) (n + 1) ≫ f = 0) :
    cocycleClass P f hf = 0 ↔ ∃ g : P.X n ⟶ M, P.d (n + 1) n ≫ g = f := by
  constructor
  · intro h
    have hex : (ShortComplex.mk ((P.linearYonedaObj k M).toCycles n (n + 1))
        ((P.linearYonedaObj k M).homologyπ (n + 1)) (by simp)).Exact :=
      ShortComplex.exact_of_g_is_cokernel _
        ((P.linearYonedaObj k M).homologyIsCokernel n (n + 1) (by simp))
    obtain ⟨g, hg⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex _ h
    refine ⟨g, ?_⟩
    have := congrArg ((P.linearYonedaObj k M).iCycles (n + 1)) hg
    exact (TauCeti.ChainComplex.linearYonedaObj_iCycles_toCycles_apply n (n + 1) g).symm.trans
      (this.trans (iCycles_cyclesMk P f hf))
  · rintro ⟨g, rfl⟩
    refine (congrArg _ (cyclesMk_unique P _ _ _
      (TauCeti.ChainComplex.linearYonedaObj_iCycles_toCycles_apply n (n + 1) g))).trans ?_
    exact TauCeti.ChainComplex.linearYonedaObj_homologyπ_toCycles_apply n (n + 1) g

theorem map_cocycleClass (φ : M ⟶ N) (f : P.X n ⟶ M) (hf : P.d (n + 1) n ≫ f = 0) :
    homologyMap (P.linearYonedaObjMap k φ) n (cocycleClass P f hf) =
      cocycleClass P (f ≫ φ) (by rw [reassoc_of% hf, zero_comp]) := by
  refine (ConcreteCategory.congr_hom (homologyπ_naturality (P.linearYonedaObjMap k φ) n) _).trans
    ((ConcreteCategory.comp_apply _ _ _).trans (congrArg _ (cyclesMk_unique P _ _ _ ?_).symm))
  refine (ConcreteCategory.congr_hom (cyclesMap_i (P.linearYonedaObjMap k φ) n) _).trans ?_
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  refine (P.linearYonedaObjMap_f_hom_apply k φ n _).trans ?_
  exact congrArg (· ≫ φ) (iCycles_cyclesMk P f hf)

variable [∀ i, Projective (P.X i)]

/-- The connecting map on classes of cocycles: lift `f₃` to `f₂ : Pₙ → S.X₂` and factor `f₂ ∘ d`
through `f₁ : Pₙ₊₁ → S.X₁`. -/
theorem δ_cocycleClass {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    (f₃ : P.X n ⟶ S.X₃) (hf₃ : P.d (n + 1) n ≫ f₃ = 0) (f₂ : P.X n ⟶ S.X₂) (h₂ : f₂ ≫ S.g = f₃)
    (f₁ : P.X (n + 1) ⟶ S.X₁) (h₁ : f₁ ≫ S.f = P.d (n + 1) n ≫ f₂)
    (hf₁ : P.d (n + 1 + 1) (n + 1) ≫ f₁ = 0) :
    (P.shortExact_map_linearYonedaObjFunctor k hS).δ n (n + 1) rfl (cocycleClass P f₃ hf₃) =
      cocycleClass P f₁ hf₁ :=
  (P.shortExact_map_linearYonedaObjFunctor k hS).δ_apply n (n + 1) rfl f₃ hf₃ f₂
    ((P.linearYonedaObjMap_f_hom_apply k S.g n f₂).trans h₂) f₁
    ((P.linearYonedaObjMap_f_hom_apply k S.f (n + 1) f₁).trans h₁) (n + 2) (by simp)

end Complex

variable (P : ProjectiveResolution (Rep.trivial k G k)) {M N : Rep k G} {n : ℕ}

instance (i : ℕ) : Projective (P.complex.X i) := P.projective i

/-- The class in group cohomology of a cocycle on a projective resolution. -/
def groupClass (f : P.complex.X n ⟶ M) (hf : P.complex.d (n + 1) n ≫ f = 0) :
    groupCohomology M n :=
  (groupCohomologyIso M n P).inv (cocycleClass P.complex f hf)

theorem map_groupClass (φ : M ⟶ N) (f : P.complex.X n ⟶ M) (hf : P.complex.d (n + 1) n ≫ f = 0) :
    groupCohomology.map (MonoidHom.id G) φ n (groupClass P f hf) =
      groupClass P (f ≫ φ) (by rw [reassoc_of% hf, zero_comp]) := by
  have h := ConcreteCategory.congr_hom (TauCeti.Rep.groupCohomologyIso_inv_naturality φ P n)
    (cocycleClass P.complex f hf)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, map_cocycleClass] at h
  exact h.symm

theorem δ_groupClass {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    (f₃ : P.complex.X n ⟶ S.X₃) (hf₃ : P.complex.d (n + 1) n ≫ f₃ = 0)
    (f₂ : P.complex.X n ⟶ S.X₂) (h₂ : f₂ ≫ S.g = f₃)
    (f₁ : P.complex.X (n + 1) ⟶ S.X₁) (h₁ : f₁ ≫ S.f = P.complex.d (n + 1) n ≫ f₂)
    (hf₁ : P.complex.d (n + 1 + 1) (n + 1) ≫ f₁ = 0) :
    groupCohomology.δ hS n (n + 1) rfl (groupClass P f₃ hf₃) = groupClass P f₁ hf₁ := by
  have h : (groupCohomologyIso S.X₁ (n + 1) P).inv
      ((P.complex.shortExact_map_linearYonedaObjFunctor k hS).δ n (n + 1) rfl
        (cocycleClass P.complex f₃ hf₃)) = groupCohomology.δ hS n (n + 1) rfl
      ((groupCohomologyIso S.X₃ n P).inv (cocycleClass P.complex f₃ hf₃)) :=
    ConcreteCategory.congr_hom
      (TauCeti.Rep.δ_comp_groupCohomologyIso_inv hS P n (n + 1) rfl) (cocycleClass P.complex f₃ hf₃)
  rw [δ_cocycleClass P.complex hS f₃ hf₃ f₂ h₂ f₁ h₁ hf₁] at h
  exact h.symm

variable [Fintype G]

/-- The class in Tate cohomology of a cocycle on a projective resolution. -/
def tateClass (f : P.complex.X n ⟶ M) (hf : P.complex.d (n + 1) n ≫ f = 0) :
    tateCohomology M n :=
  Rep.fromGroupCohomology M n (groupClass P f hf)

theorem δ_tateClass {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    (f₃ : P.complex.X n ⟶ S.X₃) (hf₃ : P.complex.d (n + 1) n ≫ f₃ = 0)
    (f₂ : P.complex.X n ⟶ S.X₂) (h₂ : f₂ ≫ S.g = f₃)
    (f₁ : P.complex.X (n + 1) ⟶ S.X₁) (h₁ : f₁ ≫ S.f = P.complex.d (n + 1) n ≫ f₂)
    (hf₁ : P.complex.d (n + 1 + 1) (n + 1) ≫ f₁ = 0) :
    TateCohomology.δ hS n (tateClass P f₃ hf₃) = tateClass P f₁ hf₁ := by
  have h := ConcreteCategory.congr_hom
    (TauCeti.TateCohomology.δ_comp_fromGroupCohomology hS n) (groupClass P f₃ hf₃)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply,
    δ_groupClass P hS f₃ hf₃ f₂ h₂ f₁ h₁ hf₁] at h
  exact h.symm

theorem map_fromGroupCohomology (φ : M ⟶ N) (n : ℕ) (x : groupCohomology M n) :
    (tateCohomologyFunctor n).map φ (Rep.fromGroupCohomology M n x) =
      Rep.fromGroupCohomology N n (groupCohomology.map (MonoidHom.id G) φ n x) := by
  cases n with
  | zero =>
    rw [Rep.fromGroupCohomology_zero, Rep.fromGroupCohomology_zero, ModuleCat.comp_apply,
      ModuleCat.comp_apply]
    refine (TauCeti.TateCohomology.H0π_comp_tateCohomologyFunctor_map_apply φ _).trans ?_
    exact congrArg _ (groupCohomology.map_id_comp_H0Iso_hom_apply φ x).symm
  | succ n =>
    rw [Rep.fromGroupCohomology_succ, Rep.fromGroupCohomology_succ]
    have h := ConcreteCategory.congr_hom
      ((TateCohomology.isoGroupCohomology (R := k) (G := G) (n + 1)).inv.naturality φ) x
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h
    exact h.symm

theorem map_tateClass (φ : M ⟶ N) (f : P.complex.X n ⟶ M) (hf : P.complex.d (n + 1) n ≫ f = 0) :
    (tateCohomologyFunctor n).map φ (tateClass P f hf) =
      tateClass P (f ≫ φ) (by rw [reassoc_of% hf, zero_comp]) := by
  rw [tateClass, map_fromGroupCohomology, map_groupClass, tateClass]

omit [Fintype G] in
theorem H0Iso_groupClass_augmentation (h : P.complex.d (0 + 1) 0 ≫ P.π.f 0 = 0) :
    (groupCohomology.H0Iso (Rep.trivial k G k)).hom
      (groupClass P (n := 0) (M := Rep.trivial k G k) (P.π.f 0) h) = ⟨1, fun _ => rfl⟩ := by
  let φ := ProjectiveResolution.lift (𝟙 _) (Rep.barResolution k G) P
  have hφ : φ.f 0 ≫ P.π.f 0 = (Rep.barResolution k G).π.f 0 :=
    (ProjectiveResolution.lift_commutes_zero (𝟙 _) (Rep.barResolution k G) P).trans
      (Category.comp_id _)
  change (groupCohomology.H0Iso (Rep.trivial k G k)).hom ((groupCohomologyIso _ 0 P).inv _) = _
  rw [TauCeti.Rep.groupCohomologyIso_inv_eq_homologyMap _ P φ hφ]
  let ψ : P.complex.linearYonedaObj k (Rep.trivial k G k) ⟶
      groupCohomology.inhomogeneousCochains (Rep.trivial k G k) :=
    ((unopFunctor _ _).map ((((linearYoneda k (Rep k G)).obj
      (Rep.trivial k G k)).rightOp.mapHomologicalComplex _).map φ).op ≫
        (groupCohomology.inhomogeneousCochainsIso (Rep.trivial k G k)).inv)
  let z := (P.complex.linearYonedaObj k (Rep.trivial k G k)).cyclesMk (P.π.f 0) (0 + 1) (by simp) h
  have h1 : homologyMap ψ 0 ((P.complex.linearYonedaObj k (Rep.trivial k G k)).homologyπ 0 z) =
      groupCohomology.π (Rep.trivial k G k) 0 (cyclesMap ψ 0 z) := by
    have h := ConcreteCategory.congr_hom (homologyπ_naturality ψ 0) z
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h
    exact h
  have h2 : (groupCohomology.inhomogeneousCochains (Rep.trivial k G k)).iCycles 0
      (cyclesMap ψ 0 z) = ψ.f 0 (P.π.f 0) := by
    have h' := ConcreteCategory.congr_hom (cyclesMap_i ψ 0) z
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h'
    exact h'.trans (congrArg _ (iCycles_cyclesMk P.complex (M := Rep.trivial k G k) (P.π.f 0) h))
  refine (congrArg (groupCohomology.H0Iso (Rep.trivial k G k)).hom h1).trans ?_
  apply Subtype.ext
  have h3 := ConcreteCategory.congr_hom
    (groupCohomology.π_comp_H0IsoOfIsTrivial_hom (Rep.trivial k G k)) (cyclesMap ψ 0 z)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h3
  refine Eq.trans ?_ (h3.trans ?_)
  · rfl
  refine (congrArg (groupCohomology.cochainsIso₀ (Rep.trivial k G k)).hom h2).trans ?_
  change (φ.f 0 ≫ P.π.f 0).hom (Finsupp.single default (MonoidAlgebra.single 1 1)) = (1 : k)
  rw [hφ]
  exact TauCeti.Rep.barResolution_π_f_zero_single _ _ _

/-- The unit of Tate cohomology is the class of the invariant `1`. -/
theorem cupUnit_eq : TauCeti.TateCohomology.cupUnit (k := k) (G := G) =
    TauCeti.TateCohomology.H0π (𝟙_ (Rep k G)) ⟨(1 : k), fun _ => rfl⟩ := by
  obtain ⟨v, hv⟩ := (ModuleCat.epi_iff_surjective
    (TauCeti.TateCohomology.H0π (𝟙_ (Rep k G)))).mp inferInstance
      (TauCeti.TateCohomology.cupUnit (k := k) (G := G))
  have h := TauCeti.TateCohomology.cup_right_unit (𝟙_ (Rep k G)) 0
    (TauCeti.TateCohomology.H0π (𝟙_ (Rep k G)) ⟨(1 : k), fun _ => rfl⟩)
  rw [← hv] at h ⊢
  rw [← h]
  erw [TauCeti.TateCohomology.cupH0_H0π,
    TauCeti.TateCohomology.H0π_comp_tateCohomologyFunctor_map_apply,
    TauCeti.TateCohomology.H0π_comp_tateCohomologyFunctor_map_apply]
  congr 1
  apply Subtype.ext
  have ht := Rep.tensorInvariant_hom_apply (𝟙_ (Rep k G)) v (1 : k)
  exact ((congrArg (TensorProduct.rid k k) ht).trans
    ((TensorProduct.rid_tmul _ _).trans (mul_one (v : k)))).symm

theorem tateClass_augmentation (h : P.complex.d (0 + 1) 0 ≫ P.π.f 0 = 0) :
    tateClass P (n := 0) (M := 𝟙_ (Rep k G)) (P.π.f 0) h =
      TauCeti.TateCohomology.cupUnit (k := k) (G := G) := by
  have h1 : tateClass P (n := 0) (M := Rep.trivial k G k) (P.π.f 0) h =
      TauCeti.TateCohomology.H0π (Rep.trivial k G k) ⟨1, fun _ => rfl⟩ := by
    change Rep.fromGroupCohomology (Rep.trivial k G k) 0 _ = _
    rw [Rep.fromGroupCohomology_zero, ModuleCat.comp_apply]
    exact congrArg _ (H0Iso_groupClass_augmentation P h)
  exact h1.trans cupUnit_eq.symm

end TopComb.PeriodicExtensions
