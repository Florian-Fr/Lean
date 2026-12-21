module

public import TopComb.Algebra.CategoryModules.Tensor
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Free modules, restriction and induction over small categories

Free modules, restriction and induction of modules over small categories, after T. tom Dieck,
*Transformation Groups* (de Gruyter, 1987), Section I.11.A (pp. 79–81). Right `RΓ`-modules are
functors `Γᵒᵖ ⥤ ModuleCat R`.

* `freeModule B`: for a `Γ`-set `B = (B_x)`, the free right `RΓ`-module
  `⊕_{b ∈ B} R Hom(?, t(b))`, with basis `basisElem x b`; `freeModuleHomEquiv`: maps out of it are
  the `Γ`-maps `B → N`. `freeYoneda y = R Hom(?, y)` and `freeYonedaHomEquiv`: it is free with
  basis `id_y` (Yoneda), `R`-linearly.
* `projective_freeModule`, `projective_freeYoneda`: free modules are projective.
* `restrictionFunctor F`: restriction along a functor `F : Γ ⥤ Λ`; `inductionFunctor F`: induction
  `Ind_F M = M ⊗_Γ R(Λ(?, F ?))`; `indAdjunction F`: `Ind_F` is left adjoint to `Res_F`;
  `indCompIso`: induction along a composite.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

variable {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]

/-! ### Free modules -/

section Free

variable (R) in
/-- **The free right `RΓ`-module on a `Γ`-set `B`** (tom Dieck, *Transformation Groups*,
(11.12)): `⊕_{b ∈ B} R Hom(?, t(b))`, where `t(b) = x` for `b ∈ B_x`; its value at `w` is the
free `R`-module on the pairs `(b, f)` with `b ∈ B_x`, `f : w → x`. -/
abbrev freeModule (B : Γ → Type u) : Γᵒᵖ ⥤ ModuleCat.{u} R where
  obj w := ModuleCat.of R ((Σ x : Γ, B x × (w.unop ⟶ x)) →₀ R)
  map g := ModuleCat.ofHom (Finsupp.lmapDomain R R fun p => ⟨p.1, p.2.1, g.unop ≫ p.2.2⟩)
  map_id w := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    simp
  map_comp g g' := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    simp

variable {B : Γ → Type u}

/-- The basis element of `b ∈ B_x`, that is `id_x` in the summand `R Hom(?, x)` of `b`. -/
def basisElem (x : Γ) (b : B x) : (freeModule R B).obj (op x) :=
  Finsupp.single (⟨x, b, 𝟙 x⟩ : Σ x' : Γ, B x' × (x ⟶ x')) 1

variable (N : Γᵒᵖ ⥤ ModuleCat.{u} R)

/-- The map out of the free module with given values `c x b` on the basis. -/
def freeModuleDesc (c : ∀ x, B x → N.obj (op x)) : freeModule R B ⟶ N where
  app w := ModuleCat.ofHom (Finsupp.lift (N.obj w) R (Σ x : Γ, B x × (w.unop ⟶ x))
    fun p => N.map p.2.2.op (c p.1 p.2.1))
  naturality w w' g := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    simp [freeModule]

theorem freeModuleDesc_app_single (c : ∀ x, B x → N.obj (op x)) (w : Γᵒᵖ)
    (p : Σ x : Γ, B x × (w.unop ⟶ x)) :
    (freeModuleDesc N c).app w (Finsupp.single p 1) = N.map p.2.2.op (c p.1 p.2.1) := by
  simp [freeModuleDesc]

@[simp]
theorem freeModuleDesc_basisElem (c : ∀ x, B x → N.obj (op x)) (x : Γ) (b : B x) :
    (freeModuleDesc N c).app (op x) (basisElem x b) = c x b := by
  rw [basisElem, freeModuleDesc_app_single]
  simp

theorem freeModule_hom_ext {φ ψ : freeModule R B ⟶ N}
    (h : ∀ x b, φ.app (op x) (basisElem x b) = ψ.app (op x) (basisElem x b)) : φ = ψ := by
  refine NatTrans.ext (funext fun w => ModuleCat.hom_ext
    (Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_))
  have key : ∀ χ : freeModule R B ⟶ N, χ.app w (Finsupp.single p 1) =
      N.map p.2.2.op (χ.app (op p.1) (basisElem p.1 p.2.1)) := fun χ => by
    have := ConcreteCategory.congr_hom (χ.naturality p.2.2.op) (basisElem p.1 p.2.1)
    simp only [ConcreteCategory.comp_apply] at this
    rw [← this]
    simp [freeModule, basisElem]
  simpa using (key φ).trans ((congrArg _ (h p.1 p.2.1)).trans (key ψ).symm)

/-- **Free modules** (tom Dieck, *Transformation Groups*, (11.12)): maps from the free module on
`B` to `N` are the `Γ`-maps `B → N`, through the values on the basis. -/
def freeModuleHomEquiv : (freeModule R B ⟶ N) ≃ (∀ x, B x → N.obj (op x)) where
  toFun φ x b := φ.app (op x) (basisElem x b)
  invFun c := freeModuleDesc N c
  left_inv φ := freeModule_hom_ext N fun x b =>
    freeModuleDesc_basisElem N (fun x b => φ.app (op x) (basisElem x b)) x b
  right_inv c := by
    funext x b
    exact freeModuleDesc_basisElem N c x b

variable (R) in
/-- `R Hom(?, y)`, the free right `RΓ`-module of the representable presheaf (tom Dieck,
*Transformation Groups*, p. 79). -/
abbrev freeYoneda (y : Γ) : Γᵒᵖ ⥤ ModuleCat.{u} R where
  obj w := ModuleCat.of R ((w.unop ⟶ y) →₀ R)
  map g := ModuleCat.ofHom (Finsupp.lmapDomain R R fun f => g.unop ≫ f)
  map_id w := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    simp
  map_comp g g' := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    simp

/-- The map out of `R Hom(?, y)` sending `id_y` to `n ∈ N(y)`. -/
def freeYonedaDesc {y : Γ} (n : N.obj (op y)) : freeYoneda R y ⟶ N where
  app w := ModuleCat.ofHom (Finsupp.lift (N.obj w) R (w.unop ⟶ y) fun f => N.map f.op n)
  naturality w w' g := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    simp [freeYoneda]

theorem freeYoneda_hom_ext {y : Γ} {φ ψ : freeYoneda R y ⟶ N}
    (h : φ.app (op y) (Finsupp.single (𝟙 y) 1) = ψ.app (op y) (Finsupp.single (𝟙 y) 1)) :
    φ = ψ := by
  refine NatTrans.ext (funext fun w => ModuleCat.hom_ext
    (Finsupp.lhom_ext' fun f => LinearMap.ext_ring ?_))
  have key : ∀ χ : freeYoneda R y ⟶ N, χ.app w (Finsupp.single f 1) =
      N.map f.op (χ.app (op y) (Finsupp.single (𝟙 y) 1)) := fun χ => by
    have := ConcreteCategory.congr_hom (χ.naturality f.op) (Finsupp.single (𝟙 y) 1)
    simp only [ConcreteCategory.comp_apply] at this
    rw [← this]
    simp [freeYoneda]
  simpa using (key φ).trans ((congrArg _ h).trans (key ψ).symm)

/-- **`R Hom(?, y)` is free with basis `id_y`** (tom Dieck, *Transformation Groups*, (11.12),
Yoneda lemma): `Hom_Γ(R Hom(?, y), N) ≅ N(y)`, `R`-linearly. -/
def freeYonedaHomEquiv (y : Γ) : (freeYoneda R y ⟶ N) ≃ₗ[R] N.obj (op y) where
  toFun φ := φ.app (op y) (Finsupp.single (𝟙 y) 1)
  invFun n := freeYonedaDesc N n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := freeYoneda_hom_ext N (by simp [freeYonedaDesc])
  right_inv n := by
    simp [freeYonedaDesc]

@[simp]
theorem freeYonedaHomEquiv_apply (y : Γ) (φ : freeYoneda R y ⟶ N) :
    freeYonedaHomEquiv N y φ = φ.app (op y) (Finsupp.single (𝟙 y) 1) :=
  rfl

/-- **Free modules are projective** (tom Dieck, *Transformation Groups*, (11.13)). -/
theorem projective_freeModule (B : Γ → Type u) : Projective (freeModule R B) where
  factors {E X} f e he := by
    have hs : ∀ w, Function.Surjective (e.app w) := fun w =>
      (ModuleCat.epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app e).1 he w)
    let c : ∀ x, B x → E.obj (op x) := fun x b =>
      (hs (op x) (f.app (op x) (basisElem x b))).choose
    refine ⟨freeModuleDesc E c, freeModule_hom_ext X fun x b => ?_⟩
    change e.app (op x) ((freeModuleDesc E c).app (op x) (basisElem x b)) = _
    rw [freeModuleDesc_basisElem]
    exact (hs (op x) (f.app (op x) (basisElem x b))).choose_spec

/-- **`R Hom(?, y)` is projective** (tom Dieck, *Transformation Groups*, (11.12), (11.13)). -/
theorem projective_freeYoneda (y : Γ) : Projective (freeYoneda R y) where
  factors {E X} f e he := by
    have hs : Function.Surjective (e.app (op y)) :=
      (ModuleCat.epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app e).1 he (op y))
    obtain ⟨n, hn⟩ := hs (f.app (op y) (Finsupp.single (𝟙 y) 1))
    refine ⟨freeYonedaDesc E n, freeYoneda_hom_ext X ?_⟩
    change e.app (op y) ((freeYonedaDesc E n).app (op y) (Finsupp.single (𝟙 y) 1)) = _
    simpa [freeYonedaDesc] using hn

end Free

/-! ### Restriction and induction -/

section Induction

variable {Λ : Type u} [SmallCategory Λ] (F : Γ ⥤ Λ)

variable (R) in
/-- **Restriction `Res_F` along `F : Γ → Λ`** (tom Dieck, *Transformation Groups*, (11.8)):
`Res_F N = N ∘ F`. -/
abbrev restrictionFunctor : (Λᵒᵖ ⥤ ModuleCat.{u} R) ⥤ (Γᵒᵖ ⥤ ModuleCat.{u} R) :=
  (Functor.whiskeringLeft _ _ _).obj F.op

variable (R Λ) in
/-- The functor `y ↦ R Hom(?, y)`. -/
abbrev freeYonedaFunctor : Λ ⥤ Λᵒᵖ ⥤ ModuleCat.{u} R where
  obj y := freeYoneda R y
  map h :=
    { app := fun w => ModuleCat.ofHom (Finsupp.lmapDomain R R fun f => f ≫ h)
      naturality := fun w w' g => by
        apply ModuleCat.hom_ext
        refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
        simp [freeYoneda] }
  map_id y := by
    ext w : 2
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    simp
  map_comp h h' := by
    ext w : 2
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    simp

variable (R) in
/-- The `RΓ`-`RΛ`-bimodule `R(Λ(?, F(?)))`, `(x, y) ↦ R Hom(y, F x)` (tom Dieck, *Transformation
Groups*, (11.9)). -/
abbrev indBimodule : Γ ⥤ Λᵒᵖ ⥤ ModuleCat.{u} R :=
  F ⋙ freeYonedaFunctor R Λ

variable (R) in
/-- **Induction `Ind_F` along `F : Γ → Λ`** (tom Dieck, *Transformation Groups*, (11.9)):
`Ind_F M = M ⊗_Γ R(Λ(?, F(?)))`. -/
def inductionFunctor : (Γᵒᵖ ⥤ ModuleCat.{u} R) ⥤ (Λᵒᵖ ⥤ ModuleCat.{u} R) where
  obj M := CatTensor.bimodule M (indBimodule R F)
  map {M _} ψ := CatTensor.bimoduleMapLeft M (indBimodule R F) ψ
  map_id M := CatTensor.fromBimodule_ext fun y x a b =>
    CatTensor.bimoduleMapLeft_app_mk M (indBimodule R F) (𝟙 M) y x a b
  map_comp {M M' _} ψ ψ' := CatTensor.fromBimodule_ext fun y x a b =>
    (CatTensor.bimoduleMapLeft_app_mk M (indBimodule R F) (ψ ≫ ψ') y x a b).trans
      ((congrArg ((CatTensor.bimoduleMapLeft M' (indBimodule R F) ψ').app y)
        (CatTensor.bimoduleMapLeft_app_mk M (indBimodule R F) ψ y x a b)).trans
        (CatTensor.bimoduleMapLeft_app_mk M' (indBimodule R F) ψ' y x _ b)).symm

theorem inductionFunctor_map_app_mk {M M' : Γᵒᵖ ⥤ ModuleCat.{u} R} (ψ : M ⟶ M') (y : Λᵒᵖ) (x : Γ)
    (a : M.obj (op x)) (b : ((indBimodule R F).obj x).obj y) :
    ((inductionFunctor R F).map ψ).app y (CatTensor.bimoduleMk M (indBimodule R F) y x a b) =
      CatTensor.bimoduleMk M' (indBimodule R F) y x ((ψ.app (op x)).hom a) b :=
  CatTensor.bimoduleMapLeft_app_mk M (indBimodule R F) ψ y x a b

variable (N : Λᵒᵖ ⥤ ModuleCat.{u} R)

/-- `Hom_Λ(R(Λ(?, F(?))), N) ≅ Res_F N` (Yoneda). -/
def homModuleIndIso : CatTensor.homModule (indBimodule R F) N ≅ (restrictionFunctor R F).obj N :=
  NatIso.ofComponents (fun x => (freeYonedaHomEquiv N (F.obj x.unop)).toModuleIso)
    fun {x x'} f => by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun α => ?_
      change ((indBimodule R F).map f.unop ≫ α).app (op (F.obj x'.unop)) (Finsupp.single (𝟙 _) 1) =
          N.map (F.map f.unop).op (α.app (op (F.obj x.unop)) (Finsupp.single (𝟙 _) 1))
      have := ConcreteCategory.congr_hom (α.naturality (F.map f.unop).op) (Finsupp.single (𝟙 _) 1)
      simp only [ConcreteCategory.comp_apply] at this
      rw [← this]
      change α.app (op (F.obj x'.unop)) ((Finsupp.lmapDomain R R fun g => g ≫ F.map f.unop)
        (Finsupp.single (𝟙 (F.obj x'.unop)) 1)) = _
      simp

/-- The bijection `Hom_Λ(Ind_F M, N) ≅ Hom_Γ(M, Res_F N)`: (11.7) and the Yoneda lemma. -/
def indHomEquiv (M : Γᵒᵖ ⥤ ModuleCat.{u} R) :
    ((inductionFunctor R F).obj M ⟶ N) ≃ (M ⟶ (restrictionFunctor R F).obj N) where
  toFun φ := CatTensor.curry M (indBimodule R F) N φ ≫ (homModuleIndIso F N).hom
  invFun ψ := CatTensor.uncurry M (indBimodule R F) N (ψ ≫ (homModuleIndIso F N).inv)
  left_inv φ := by
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact (CatTensor.homEquiv M (indBimodule R F) N).left_inv φ
  right_inv ψ := by
    have := (CatTensor.homEquiv M (indBimodule R F) N).right_inv (ψ ≫ (homModuleIndIso F N).inv)
    change CatTensor.curry _ _ _ (CatTensor.uncurry _ _ _ _) = _ at this
    simp only
    rw [this, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem indHomEquiv_app_apply (M : Γᵒᵖ ⥤ ModuleCat.{u} R) (φ : (inductionFunctor R F).obj M ⟶ N)
    (x : Γ)
    (a : M.obj (op x)) :
    (indHomEquiv F N M φ).app (op x) a = φ.app (op (F.obj x))
      (CatTensor.bimoduleMk M (indBimodule R F) (op (F.obj x)) x a (Finsupp.single (𝟙 _) 1)) :=
  rfl

theorem indHomEquiv_naturality_left {M M' : Γᵒᵖ ⥤ ModuleCat.{u} R} (f : M ⟶ M')
    (Φ : (inductionFunctor R F).obj M' ⟶ N) :
    indHomEquiv F N M ((inductionFunctor R F).map f ≫ Φ) = f ≫ indHomEquiv F N M' Φ := by
  refine NatTrans.ext (funext fun x => ModuleCat.hom_ext (LinearMap.ext fun a => ?_))
  induction x with
  | op x =>
    exact congrArg (Φ.app (op (F.obj x)))
      (inductionFunctor_map_app_mk F f (op (F.obj x)) x a _)

/-- **Induction is left adjoint to restriction** (tom Dieck, *Transformation Groups*,
Proposition (11.11)(iii)): `Hom_Λ(Ind_F M, N) ≅ Hom_Γ(M, Res_F N)`, naturally in `M` and `N`. -/
def indAdjunction : inductionFunctor R F ⊣ restrictionFunctor R F :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N => indHomEquiv F N M
      homEquiv_naturality_left_symm := fun {M M' N} f g => by
        apply (indHomEquiv F N M).injective
        rw [Equiv.apply_symm_apply, indHomEquiv_naturality_left, Equiv.apply_symm_apply]
      homEquiv_naturality_right := fun {M N N'} f g => by
        ext x a
        induction x with
        | op x => rfl }

/-- **Induction preserves colimits** (tom Dieck, *Transformation Groups*, Proposition
(11.11)(i)), in particular direct sums: it is a left adjoint. -/
theorem inductionFunctor_preservesColimits :
    PreservesColimitsOfSize.{u, u} (inductionFunctor R F) :=
  (indAdjunction F).leftAdjoint_preservesColimits

/-- **Restriction preserves colimits** (tom Dieck, *Transformation Groups*, Proposition
(11.11)(i)), in particular direct sums: colimits of modules are formed objectwise. -/
theorem restrictionFunctor_preservesColimits :
    PreservesColimitsOfSize.{u, u} (restrictionFunctor R F) :=
  inferInstance

/-- **Restriction along a composite** (tom Dieck, *Transformation Groups*, Proposition
(11.11)(ii)): `Res_{F' F} = Res_F Res_{F'}`. -/
theorem restrictionFunctor_comp {Θ : Type u} [SmallCategory Θ] (F' : Λ ⥤ Θ) :
    restrictionFunctor R (F ⋙ F') = restrictionFunctor R F' ⋙ restrictionFunctor R F :=
  rfl

/-- **Induction along a composite** (tom Dieck, *Transformation Groups*, Proposition
(11.11)(ii)): `Ind_{F' F} ≅ Ind_{F'} Ind_F`, by uniqueness of left adjoints. -/
def indCompIso {Θ : Type u} [SmallCategory Θ] (F' : Λ ⥤ Θ) :
    inductionFunctor R (F ⋙ F') ≅ inductionFunctor R F ⋙ inductionFunctor R F' :=
  (indAdjunction (F ⋙ F')).leftAdjointUniq ((indAdjunction F).comp (indAdjunction F'))

end Induction

end TopComb
