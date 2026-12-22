module

public import TopComb.Algebra.CategoryModules.Splitting
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Extension and splitting at an object

T. tom Dieck, *Transformation Groups*, I.11.B, (11.16). The unit of extension followed by
restriction is invertible. In an EI-category the singular part at the inducing object vanishes,
so the same holds for extension followed by splitting.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

variable {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]

section Extension

variable (x : Γ) (A : (PointCat x)ᵒᵖ ⥤ ModuleCat.{u} R)

/-- Evaluation of `a ⊗ g` as `a g` over the full subcategory on `x`. -/
def extensionEvalBalanced :
    CatTensor.Balanced A (indBimodule R (pointInclusion x) ⋙ (evaluation _ _).obj (op x))
      (A.obj (op (pointObj x))) where
  toFun _ := (Finsupp.lift (A.obj (op (pointObj x)) →ₗ[R] A.obj (op (pointObj x))) R
    (x ⟶ x) fun g => (A.map (InducedCategory.homMk g : pointObj x ⟶ pointObj x).op).hom).flip
  balanced {a b} f m n := by
    induction n using Finsupp.induction_linear with
    | zero => simp
    | add n n' hn hn' => simp only [map_add, hn, hn']
    | single g r =>
      have hn : (indBimodule R (pointInclusion x) ⋙ (evaluation _ _).obj (op x)).map f
          (Finsupp.single g r) = Finsupp.single (g ≫ f.hom) r := by
        change Finsupp.lmapDomain R R (fun h => h ≫ f.hom) (Finsupp.single g r) = _
        rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rw [hn]
      have he : (InducedCategory.homMk (g ≫ f.hom) : pointObj x ⟶ pointObj x) =
          (InducedCategory.homMk g : pointObj x ⟶ a) ≫ f := rfl
      simp [he]

/-- The unit at the full inclusion of a single object is an isomorphism. -/
theorem pointUnit_isIso :
    IsIso ((indAdjunction (R := R) (pointInclusion x)).unit.app A) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro a
  let η := ((indAdjunction (R := R) (pointInclusion x)).unit.app A).app a
  let ε := CatTensor.lift (extensionEvalBalanced x A)
  have h₁ : ∀ m, ε (η m) = m := by
    intro m
    change ε (CatTensor.mk A _ (pointObj x) m (Finsupp.single (𝟙 x) 1)) = _
    have he : (InducedCategory.homMk (𝟙 x) : pointObj x ⟶ pointObj x) = 𝟙 _ := rfl
    unfold ε
    rw [CatTensor.lift_mk]
    simp [extensionEvalBalanced, he]
  have h₂ : η.hom.comp ε = LinearMap.id := by
    refine CatTensor.ext fun y m n => ?_
    change _ = CatTensor.mk A _ y m n
    induction n using Finsupp.induction_linear with
    | zero => simp; rfl
    | add n n' hn hn' => simp only [map_add, hn, hn']; rfl
    | single g r =>
      let f : pointObj x ⟶ y := InducedCategory.homMk g
      have he : ε (CatTensor.mk A _ y m (Finsupp.single g r)) = r • A.map f.op m := by
        unfold ε
        rw [CatTensor.lift_mk]
        simp [extensionEvalBalanced, f]
      rw [LinearMap.comp_apply, he, map_smul]
      change r • CatTensor.bimoduleMk A (indBimodule R (pointInclusion x)) (op x)
        (pointObj x) (A.map f.op m) (Finsupp.single (𝟙 x) 1) = _
      rw [CatTensor.bimoduleMk_balanced, ← map_smul]
      apply congrArg (CatTensor.bimoduleMk A (indBimodule R (pointInclusion x)) (op x) y m)
      change r • (Finsupp.lmapDomain R R (fun h => h ≫ g) (Finsupp.single (𝟙 x) 1)) =
        Finsupp.single g r
      simp
  exact ⟨⟨ModuleCat.ofHom ε, ModuleCat.hom_ext (LinearMap.ext h₁), ModuleCat.hom_ext h₂⟩⟩

end Extension

/-- The extension has support only below the inducing object. -/
theorem extension_subsingleton {x y : Γ} (h : IsEmpty (y ⟶ x))
    (A : (PointCat x)ᵒᵖ ⥤ ModuleCat.{u} R) :
    Subsingleton (((inductionFunctor R (pointInclusion x)).obj A).obj (op y)) := by
  let T := (CatTensor.bimodule A (indBimodule R (pointInclusion x))).obj (op y)
  have hz : (LinearMap.id : T →ₗ[R] T) = 0 := by
    refine CatTensor.bimodule_ext fun z a b => ?_
    have hb : b = 0 := Finsupp.ext fun f => (h.false f).elim
    rw [hb, map_zero, map_zero, map_zero]
  exact ⟨fun m n => (LinearMap.congr_fun hz m).trans (LinearMap.congr_fun hz n).symm⟩

/-- A maximal object of the support, allowing `M(x) = 0`. -/
def IsModuleMaximal (M : Γᵒᵖ ⥤ ModuleCat.{u} R) (x : Γ) : Prop :=
  ∀ (y : Γ) (f : x ⟶ y), ¬ IsIso f → Subsingleton (M.obj (op y))

theorem IsModuleMaximal.singularPart_eq_bot {M : Γᵒᵖ ⥤ ModuleCat.{u} R} {x : Γ}
    (h : IsModuleMaximal M x) : singularPart M x = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨y, f, hf, n, rfl⟩
  have := h y f hf
  rw [Subsingleton.elim n 0, map_zero]
  exact Submodule.zero_mem _

variable [IsEICategory Γ]

theorem extension_maximal {x : Γ} (A : (PointCat x)ᵒᵖ ⥤ ModuleCat.{u} R) :
    IsModuleMaximal ((inductionFunctor R (pointInclusion x)).obj A) x :=
  fun _ f hf => extension_subsingleton ⟨fun g =>
    hf (IsEICategory.isIso_of_isIso_comp f g (IsEICategory.isIso_of_endo _))⟩ A

variable (R) in
/-- The projection onto the quotient by the singular part, natural in the module. -/
def splittingProjection (x : Γ) : restrictionFunctor R (pointInclusion x) ⟶ splitting R x where
  app M :=
    { app := fun _ => ModuleCat.ofHom (singularPart M x).mkQ
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := by ext a : 2; rfl

instance splittingProjection_epi (x : Γ) (M : Γᵒᵖ ⥤ ModuleCat.{u} R) :
    Epi ((splittingProjection R x).app M) :=
  (NatTrans.epi_iff_epi_app _).2 fun _ =>
    (ModuleCat.epi_iff_surjective _).2 (singularPart M x).mkQ_surjective

theorem IsModuleMaximal.projection_isIso {M : Γᵒᵖ ⥤ ModuleCat.{u} R} {x : Γ}
    (h : IsModuleMaximal M x) : IsIso ((splittingProjection R x).app M) := by
  have : Mono ((splittingProjection R x).app M) := by
    rw [NatTrans.mono_iff_mono_app]
    intro a
    rw [ModuleCat.mono_iff_injective]
    exact LinearMap.ker_eq_bot.mp ((singularPart M x).ker_mkQ.trans h.singularPart_eq_bot)
  exact isIso_of_mono_of_epi _

variable (R) in
/-- **(11.16)(i)** Extension followed by splitting at the same object is naturally isomorphic
to the identity. -/
def splittingExtensionIso (x : Γ) :
    inductionFunctor R (pointInclusion x) ⋙ splitting R x ≅ 𝟭 _ :=
  (NatIso.ofComponents (fun A => by
    have := pointUnit_isIso x A
    have := (extension_maximal A).projection_isIso
    exact asIso ((indAdjunction (R := R) (pointInclusion x)).unit.app A ≫
      (splittingProjection R x).app ((inductionFunctor R (pointInclusion x)).obj A)))
    (by
      intro A B f
      simp only [asIso_hom, Functor.comp_map, ← Category.assoc]
      rw [(indAdjunction (R := R) (pointInclusion x)).unit.naturality f]
      simp only [Functor.comp_map, Category.assoc, (splittingProjection R x).naturality])).symm

instance splitting_additive (x : Γ) : (splitting R x).Additive where
  map_add {M N f g} := by
    ext a : 2
    apply ModuleCat.hom_ext
    refine Submodule.linearMap_qext _ (LinearMap.ext fun m => ?_)
    exact map_add (singularPart N x).mkQ (f.app (op x) m) (g.app (op x) m)

omit [IsEICategory Γ] in
instance inductionFunctor_additive {Λ : Type u} [SmallCategory Λ] (F : Γ ⥤ Λ) :
    (inductionFunctor R F).Additive where
  map_add {M N f g} := by
    refine CatTensor.fromBimodule_ext fun y x a b => ?_
    refine (inductionFunctor_map_app_mk F (f + g) y x a b).trans ?_
    change CatTensor.bimoduleMk N (indBimodule R F) y x
      (f.app (op x) a + g.app (op x) a) b =
        ((inductionFunctor R F).map f).app y _ + ((inductionFunctor R F).map g).app y _
    rw [map_add, LinearMap.add_apply, inductionFunctor_map_app_mk, inductionFunctor_map_app_mk]
    rfl

instance splitting_preservesEpimorphisms (x : Γ) : (splitting R x).PreservesEpimorphisms where
  preserves {M N} f hf := by
    have : Epi ((restrictionFunctor R (pointInclusion x)).map f) :=
      (NatTrans.epi_iff_epi_app _).2 fun _ => (NatTrans.epi_iff_epi_app _).1 hf _
    suffices Epi ((splittingProjection R x).app M ≫ (splitting R x).map f) from
      epi_of_epi ((splittingProjection R x).app M) _
    rw [← NatTrans.naturality]
    infer_instance

omit [IsEICategory Γ] in
instance inductionFunctor_preservesEpimorphisms {Λ : Type u} [SmallCategory Λ] (F : Γ ⥤ Λ) :
    (inductionFunctor R F).PreservesEpimorphisms :=
  Functor.preservesEpimorphisms_of_adjunction (indAdjunction F)

section Coproduct

variable {x : Γ} {M : Γᵒᵖ ⥤ ModuleCat.{u} R} {A : (PointCat x)ᵒᵖ ⥤ ModuleCat.{u} R}

/-- Descent of maps out of the restriction that vanish on all nonisomorphism images. -/
def splittingDesc (g : (restrictionFunctor R (pointInclusion x)).obj M ⟶ A)
    (hg : ∀ (a : (PointCat x)ᵒᵖ) (y : Γ) (f : x ⟶ y), ¬ IsIso f →
      M.map f.op ≫ g.app a = 0) : (splitting R x).obj M ⟶ A where
  app a := ModuleCat.ofHom ((singularPart M x).liftQ (g.app a).hom (by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, f, hf, n, rfl⟩
    exact ConcreteCategory.congr_hom (hg a y f hf) n))
  naturality a b f := by
    apply ModuleCat.hom_ext
    refine Submodule.linearMap_qext _ (LinearMap.ext fun m => ?_)
    exact ConcreteCategory.congr_hom (g.naturality f) m

@[reassoc (attr := simp)]
theorem splittingProjection_desc (g : (restrictionFunctor R (pointInclusion x)).obj M ⟶ A)
    (hg) : (splittingProjection R x).app M ≫ splittingDesc g hg = g := by
  ext a : 2
  rfl

omit [IsEICategory Γ] in
private theorem map_sigma_hom_ext {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) {ι : Type u} (f : ι → C) [HasCoproduct f]
    [HasCoproduct fun i => G.obj (f i)] [PreservesColimit (Discrete.functor f) G]
    {Y : D} {g h : G.obj (∐ f) ⟶ Y}
    (H : ∀ i, G.map (Sigma.ι f i) ≫ g = G.map (Sigma.ι f i) ≫ h) : g = h := by
  rw [← cancel_epi (sigmaComparison G f)]
  apply Sigma.hom_ext
  intro i
  simpa using H i

/-- The splitting functor commutes with arbitrary direct sums. -/
instance splitting_preservesCoproduct (x : Γ) {ι : Type u}
    (F : ι → Γᵒᵖ ⥤ ModuleCat.{u} R) :
    PreservesColimit (Discrete.functor F) (splitting R x) := by
  let U := restrictionFunctor R (pointInclusion x)
  let S := splitting R x
  let π := splittingProjection R x
  let g : U.obj (∐ F) ⟶ ∐ (fun i => S.obj (F i)) :=
    inv (sigmaComparison U F) ≫ Sigma.desc (fun i => π.app (F i) ≫ Sigma.ι (fun j => S.obj (F j)) i)
  have hg (i : ι) : U.map (Sigma.ι F i) ≫ g = π.app (F i) ≫ Sigma.ι (fun j => S.obj (F j)) i := by
    simp [g]
  have hzero (a : (PointCat x)ᵒᵖ) (y : Γ) (f : x ⟶ y) (hf : ¬ IsIso f) :
      (∐ F).map f.op ≫ g.app a = 0 := by
    apply map_sigma_hom_ext ((evaluation _ _).obj (op y)) F
    intro i
    have e : (Sigma.ι F i).app (op x) ≫ g.app a =
        (π.app (F i)).app a ≫ (Sigma.ι (fun j => S.obj (F j)) i).app a := NatTrans.congr_app (hg i) a
    change (Sigma.ι F i).app (op y) ≫ _ = _
    rw [← Category.assoc, ← NatTrans.naturality, Category.assoc, e, ← Category.assoc]
    have hz : (F i).map f.op ≫ (π.app (F i)).app a = 0 := by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun n => ?_
      exact (Submodule.Quotient.mk_eq_zero _).2 (map_mem_singularPart (F i) f hf n)
    rw [hz, zero_comp, comp_zero]
  let d := splittingDesc g hzero
  have hd : π.app (∐ F) ≫ d = g := splittingProjection_desc _ _
  have : IsIso (sigmaComparison S F) := by
    refine ⟨⟨d, ?_, ?_⟩⟩
    · apply Sigma.hom_ext
      intro i
      rw [ι_comp_sigmaComparison_assoc, Category.comp_id, ← cancel_epi (π.app (F i))]
      rw [← Category.assoc, ← π.naturality, Category.assoc, hd, hg]
    · rw [← cancel_epi (π.app (∐ F))]
      apply map_sigma_hom_ext U F
      intro i
      rw [Category.comp_id, ← Category.assoc (π.app (∐ F)), hd, ← Category.assoc, hg, Category.assoc,
        ι_comp_sigmaComparison, π.naturality]
  exact PreservesCoproduct.of_iso_comparison S F

end Coproduct

end TopComb
