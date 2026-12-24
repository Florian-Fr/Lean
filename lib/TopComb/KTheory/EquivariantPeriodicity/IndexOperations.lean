module

public import TopComb.KTheory.EquivariantPeriodicity.IndexBundles

/-!
# Isomorphisms, direct sums, products and pullbacks of index sequences

Index sequences of `G`-bundles over `X × S²` are compatible with

* isomorphisms of bundles (`TopComb.BurnsideRing.IsIndex.of_iso`);
* direct sums (`TopComb.BurnsideRing.IsIndex.biprod`);
* the product with a bundle over `X` (`TopComb.BurnsideRing.IsIndex.tensor`);
* pullbacks along `G`-maps `X' → X` (`TopComb.BurnsideRing.IsIndex.pull`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology
open scoped Classical MonoidalCategory

namespace TopComb.BurnsideRing

open SphereKernel ContinuousBundle
open KTheory (Sphere2)

universe u v w

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]

/-- The linear map `A ↦ f ≫ A ≫ g`. -/
def sandwich {A B C D : FGModuleCat.{0} ℂ} (f : A ⟶ B) (g : C ⟶ D) : (B ⟶ C) →ₗ[ℂ] (A ⟶ D) :=
  Linear.leftComp ℂ D f ∘ₗ Linear.rightComp ℂ B g

theorem sandwich_apply {A B C D : FGModuleCat.{0} ℂ} (f : A ⟶ B) (g : C ⟶ D) (h : B ⟶ C) :
    sandwich f g h = f ≫ h ≫ g := rfl

namespace IndexMaps

variable {E E' : ContinuousBundle G (SphereProd G X)} {F F' : ContinuousBundle G X}

theorem matrixContinuous_ambientFun_spherePt (u : E ⟶ E') :
    MatrixContinuous fun p : X × Param ↦ ambientFun u (spherePt G p.1 p.2) :=
  (matrixContinuous_ambientFun u).pull continuous_spherePt

/-- The composite of the maps of an index presentation with morphisms of bundles. -/
def map (D : IndexMaps E F) (a : F' ⟶ F) (u : E ⟶ E') (v : E' ⟶ E) (b : F ⟶ F') :
    IndexMaps E' F' where
  incl x s := ambientFun a x ≫ D.incl x s ≫ ambientFun u (spherePt G x s)
  retr x s := ambientFun v (spherePt G x s) ≫ D.retr x s ≫ ambientFun b x
  continuous_incl := ((matrixContinuous_ambientFun a).pull continuous_fst).comp
    (D.continuous_incl.comp (matrixContinuous_ambientFun_spherePt u))
  continuous_retr := (matrixContinuous_ambientFun_spherePt v).comp
    (D.continuous_retr.comp ((matrixContinuous_ambientFun b).pull continuous_fst))
  smul_incl g x s := by
    rw [← smul_spherePt, ← Category.assoc, ambientFun_naturality, Category.assoc, ← Category.assoc
      (actionHom _ g), D.smul_incl, Category.assoc, ambientFun_naturality]
    simp only [Category.assoc]
  smul_retr g x s := by
    rw [← smul_spherePt, ← Category.assoc, ambientFun_naturality, Category.assoc, ← Category.assoc
      (actionHom _ g), D.smul_retr, Category.assoc, ambientFun_naturality]
    simp only [Category.assoc]
  idem_incl x s := by rw [← Category.assoc, idemFun_comp_ambientFun]
  incl_idem x s := by rw [Category.assoc, Category.assoc, ambientFun_comp_idemFun]
  idem_retr x s := by rw [← Category.assoc, idemFun_comp_ambientFun]
  retr_idem x s := by rw [Category.assoc, Category.assoc, ambientFun_comp_idemFun]

/-- The integrand of an index presentation is continuous. -/
theorem continuous_incl_comp_retr (D : IndexMaps E F) (x : X) :
    MatrixContinuous fun s ↦ D.incl x s ≫ D.retr x s :=
  (D.continuous_incl.pull (h := fun s ↦ (x, s)) (by fun_prop)).comp
    (D.continuous_retr.pull (h := fun s ↦ (x, s)) (by fun_prop))

section MapComp

variable {E₁ E₂ : ContinuousBundle G (SphereProd G X)} {F₁ F₂ : ContinuousBundle G X}
  (D : IndexMaps E F) (D' : IndexMaps E₁ F₁)

theorem map_incl_comp_retr_eq_zero (a : F₂ ⟶ F) (u : E ⟶ E₂) (v : E₂ ⟶ E) (b : F ⟶ F₂)
    (a' : F₂ ⟶ F₁) (u' : E₁ ⟶ E₂) (v' : E₂ ⟶ E₁) (b' : F₁ ⟶ F₂) (h : u ≫ v' = 0)
    (x : X) (s : Param) : (D.map a u v b).incl x s ≫ (D'.map a' u' v' b').retr x s = 0 := by
  change (ambientFun a x ≫ D.incl x s ≫ ambientFun u (spherePt G x s)) ≫
    ambientFun v' (spherePt G x s) ≫ D'.retr x s ≫ ambientFun b' x = 0
  rw [Category.assoc, Category.assoc, ← Category.assoc (ambientFun u _), ← ambientFun_comp_apply,
    h, ambientFun_zero_apply, zero_comp, comp_zero, comp_zero]

theorem map_retr_comp_incl_eq_zero (a : F₂ ⟶ F) (u : E ⟶ E₂) (v : E₂ ⟶ E) (b : F ⟶ F₂)
    (a' : F₂ ⟶ F₁) (u' : E₁ ⟶ E₂) (v' : E₂ ⟶ E₁) (b' : F₁ ⟶ F₂) (h : b ≫ a' = 0)
    (x : X) (s t : Param) : (D.map a u v b).retr x t ≫ (D'.map a' u' v' b').incl x s = 0 := by
  change (ambientFun v (spherePt G x t) ≫ D.retr x t ≫ ambientFun b x) ≫
    ambientFun a' x ≫ D'.incl x s ≫ ambientFun u' (spherePt G x s) = 0
  rw [Category.assoc, Category.assoc, ← Category.assoc (ambientFun b _), ← ambientFun_comp_apply,
    h, ambientFun_zero_apply, zero_comp, comp_zero, comp_zero]

theorem map_incl_comp_retr (a : F' ⟶ F) (u : E ⟶ E') (v : E' ⟶ E) (b : F ⟶ F')
    (h : u ≫ v = 𝟙 E) (x : X) (s : Param) :
    (D.map a u v b).incl x s ≫ (D.map a u v b).retr x s =
      ambientFun a x ≫ (D.incl x s ≫ D.retr x s) ≫ ambientFun b x := by
  change (ambientFun a x ≫ D.incl x s ≫ ambientFun u (spherePt G x s)) ≫
    ambientFun v (spherePt G x s) ≫ D.retr x s ≫ ambientFun b x = _
  rw [Category.assoc, Category.assoc, ← Category.assoc (ambientFun u _), ← ambientFun_comp_apply,
    h, ← Category.assoc (ambientFun (𝟙 E) _), Category.assoc (D.incl x s)]
  exact congrArg (fun m ↦ ambientFun a x ≫ D.incl x s ≫ m ≫ ambientFun b x) (D.idem_retr x s)

theorem map_kernelFun (a : F' ⟶ F) (u : E ⟶ E') (v : E' ⟶ E) (b : F ⟶ F') (h : b ≫ a = 𝟙 F)
    (x : X) (s t : Param) : (D.map a u v b).kernelFun x s t =
      ambientFun v (spherePt G x t) ≫ D.kernelFun x s t ≫ ambientFun u (spherePt G x s) := by
  change (ambientFun v (spherePt G x t) ≫ D.retr x t ≫ ambientFun b x) ≫
    ambientFun a x ≫ D.incl x s ≫ ambientFun u (spherePt G x s) = _
  rw [Category.assoc, Category.assoc, ← Category.assoc (ambientFun b _), ← ambientFun_comp_apply,
    h, ← Category.assoc (ambientFun (𝟙 F) _), kernelFun, Category.assoc (D.retr x t)]
  exact congrArg (fun m ↦ ambientFun v (spherePt G x t) ≫ D.retr x t ≫ m ≫
    ambientFun u (spherePt G x s)) (D.idem_incl x s)

theorem integral_map_incl_comp_retr (D : IndexDatum E F) (a : F' ⟶ F) (u : E ⟶ E') (v : E' ⟶ E)
    (b : F ⟶ F') (h : u ≫ v = 𝟙 E) (x : X) :
    fibreIntegral (fun s ↦ (D.toIndexMaps.map a u v b).incl x s ≫
      (D.toIndexMaps.map a u v b).retr x s) = ambientFun (a ≫ b) x := by
  simp only [D.toIndexMaps.map_incl_comp_retr a u v b h]
  refine (map_fibreIntegral (D.toIndexMaps.continuous_incl_comp_retr x)
    (sandwich (ambientFun a x) (ambientFun b x))).symm.trans ?_
  rw [D.integral_eq, sandwich_apply, idemFun_comp_ambientFun, ambientFun_comp_apply]

end MapComp

/-- The sum of two families of maps. -/
def sum (D D' : IndexMaps E F) : IndexMaps E F where
  incl x s := D.incl x s + D'.incl x s
  retr x s := D.retr x s + D'.retr x s
  continuous_incl := D.continuous_incl.add D'.continuous_incl
  continuous_retr := D.continuous_retr.add D'.continuous_retr
  smul_incl g x s := by
    rw [Preadditive.comp_add, D.smul_incl, D'.smul_incl, Preadditive.add_comp]
  smul_retr g x s := by
    rw [Preadditive.comp_add, D.smul_retr, D'.smul_retr, Preadditive.add_comp]
  idem_incl x s := by rw [Preadditive.comp_add, D.idem_incl, D'.idem_incl]
  incl_idem x s := by rw [Preadditive.add_comp, D.incl_idem, D'.incl_idem]
  idem_retr x s := by rw [Preadditive.comp_add, D.idem_retr, D'.idem_retr]
  retr_idem x s := by rw [Preadditive.add_comp, D.retr_idem, D'.retr_idem]

end IndexMaps

section Transport

variable {E E' : ContinuousBundle G (SphereProd G X)} {F : ℕ → ContinuousBundle G X}

theorem kernelNull_map [CompactSpace X] {D : ∀ n, IndexDatum E (F n)}
    (h : KernelNull (indexDefect D)) (u : E ⟶ E') (v : E' ⟶ E) :
    KernelNull fun n x s t ↦ (ambientFun v (spherePt G x t) ≫ (D n).kernelFun x s t ≫
      ambientFun u (spherePt G x s) - kernel n s t •
        (ambientFun v (spherePt G x t) ≫ ambientFun u (spherePt G x s)) :
          E'.ambient.V ⟶ E'.ambient.V) := by
  have h1 := h.family
    (fun x s t ↦ sandwich (ambientFun v (spherePt G x t)) (ambientFun u (spherePt G x s)))
    fun A ↦ ((IndexMaps.matrixContinuous_ambientFun_spherePt v).pull
      (h := fun p : X × Param × Param ↦ (p.1, p.2.2)) (by fun_prop)).comp
        ((MatrixContinuous.const A).comp ((IndexMaps.matrixContinuous_ambientFun_spherePt u).pull
          (h := fun p : X × Param × Param ↦ (p.1, p.2.1)) (by fun_prop)))
  refine h1.congr fun n x s t ↦ ?_
  rw [indexDefect, map_sub, map_smul, sandwich_apply, sandwich_apply, IndexMaps.modelFun,
    Category.assoc, idemFun_comp_ambientFun, ← Category.assoc (ambientFun v _) (idemFun E _),
    ambientFun_comp_idemFun]

/-- A family of kernels `Kₙ(s, t) A(x, s, t)` such that `A(x, s, t) = e(x, s)` for parameters
`s, t` of the same point may be replaced by the kernels `Kₙ(s, t) e(x, t) e(x, s)`. -/
theorem kernelNull_model [CompactSpace X] {A : X → Param → Param → (E.ambient.V ⟶ E.ambient.V)}
    (hA : MatrixContinuous fun p : X × Param × Param ↦ A p.1 p.2.1 p.2.2)
    (h0 : ∀ x s t, spherePt G x s = spherePt G x t → A x s t = idemFun E (spherePt G x s)) :
    KernelNull fun n x s t ↦ kernel n s t • (A x s t - IndexMaps.modelFun E x s t) := by
  refine KernelNull.kernel_smul (B := fun x s t ↦ A x s t - IndexMaps.modelFun E x s t) ?_
    fun x s t hst ↦ ?_
  · simp only [sub_eq_add_neg]
    exact hA.add (IndexMaps.continuous_modelFun E).neg
  · have h1 := spherePt_eq (G := G) hst x
    rw [h0 x s t h1, IndexMaps.modelFun, ← h1, idemFun_idem, sub_self]

theorem matrixContinuous_ambient_mul (u : E ⟶ E') (v : E' ⟶ E) :
    MatrixContinuous fun p : X × Param × Param ↦
      ambientFun v (spherePt G p.1 p.2.2) ≫ ambientFun u (spherePt G p.1 p.2.1) :=
  ((IndexMaps.matrixContinuous_ambientFun_spherePt v).pull
    (h := fun p : X × Param × Param ↦ (p.1, p.2.2)) (by fun_prop)).comp
      ((IndexMaps.matrixContinuous_ambientFun_spherePt u).pull
        (h := fun p : X × Param × Param ↦ (p.1, p.2.1)) (by fun_prop))

end Transport

/-! ### Isomorphisms and direct sums -/

section Sum

variable {E E' : ContinuousBundle G (SphereProd G X)} {F F' : ContinuousBundle G X}

/-- The index presentation of an isomorphic bundle. -/
def IndexDatum.ofIso (D : IndexDatum E F) (e : E ≅ E') : IndexDatum E' F where
  toIndexMaps := D.toIndexMaps.map (𝟙 F) e.hom e.inv (𝟙 F)
  integral_eq x := by
    refine (IndexMaps.integral_map_incl_comp_retr D _ _ _ _ e.hom_inv_id x).trans ?_
    rw [Category.comp_id]
    rfl

/-- Index sequences are invariant under isomorphisms. -/
theorem IsIndex.of_iso [CompactSpace X] {F : ℕ → ContinuousBundle G X} (h : IsIndex E F)
    (e : E ≅ E') : IsIndex E' F := by
  obtain ⟨D, hD⟩ := h
  refine ⟨fun n ↦ (D n).ofIso e, ?_⟩
  have h1 := kernelNull_map hD e.hom e.inv
  have h2 := kernelNull_model (E := E') (A := fun x s t ↦
    ambientFun e.inv (spherePt G x t) ≫ ambientFun e.hom (spherePt G x s))
    (matrixContinuous_ambient_mul e.hom e.inv) fun x s t hst ↦ by
      rw [← hst, ← ambientFun_comp_apply, e.inv_hom_id]
      rfl
  refine (h1.add h2).congr fun n x s t ↦ ?_
  have h3 := (D n).toIndexMaps.map_kernelFun (𝟙 _) e.hom e.inv (𝟙 _) (Category.id_comp _) x s t
  rw [indexDefect]
  refine (congrArg (· - _) h3).trans ?_
  rw [smul_sub]
  abel

/-- The direct sum of two index presentations. -/
def IndexDatum.biprod (D : IndexDatum E F) (D' : IndexDatum E' F') :
    IndexDatum (E ⊞ E') (F ⊞ F') where
  toIndexMaps := (D.toIndexMaps.map biprod.fst biprod.inl biprod.fst biprod.inl).sum
    (D'.toIndexMaps.map biprod.snd biprod.inr biprod.snd biprod.inr)
  integral_eq x := by
    let A := D.toIndexMaps.map (biprod.fst : F ⊞ F' ⟶ F) biprod.inl
      (biprod.fst : E ⊞ E' ⟶ E) biprod.inl
    let B := D'.toIndexMaps.map (biprod.snd : F ⊞ F' ⟶ F') biprod.inr
      (biprod.snd : E ⊞ E' ⟶ E') biprod.inr
    have h (s : Param) : (A.incl x s + B.incl x s) ≫ (A.retr x s + B.retr x s) =
        A.incl x s ≫ A.retr x s + B.incl x s ≫ B.retr x s := by
      have h1 : A.incl x s ≫ B.retr x s = 0 :=
        IndexMaps.map_incl_comp_retr_eq_zero _ _ _ _ _ _ _ _ _ _ biprod.inl_snd x s
      have h2 : B.incl x s ≫ A.retr x s = 0 :=
        IndexMaps.map_incl_comp_retr_eq_zero _ _ _ _ _ _ _ _ _ _ biprod.inr_fst x s
      rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add, h1, h2, add_zero,
        zero_add]
    refine (congrArg fibreIntegral (funext h)).trans ?_
    rw [fibreIntegral_add (A.continuous_incl_comp_retr x) (B.continuous_incl_comp_retr x)]
    refine (congrArg₂ (· + ·)
      (IndexMaps.integral_map_incl_comp_retr D _ _ _ _ biprod.inl_fst x)
      (IndexMaps.integral_map_incl_comp_retr D' _ _ _ _ biprod.inr_snd x)).trans ?_
    rw [← ambientFun_add_apply, biprod.total]
    rfl

/-- The direct sums of the bundles of two index sequences form an index sequence of the direct
sum. -/
theorem IsIndex.biprod [CompactSpace X] {F F' : ℕ → ContinuousBundle G X} (h : IsIndex E F)
    (h' : IsIndex E' F') : IsIndex (E ⊞ E') fun n ↦ F n ⊞ F' n := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨D', hD'⟩ := h'
  refine ⟨fun n ↦ (D n).biprod (D' n), ?_⟩
  let i : E ⟶ E ⊞ E' := biprod.inl
  let i' : E' ⟶ E ⊞ E' := biprod.inr
  let p : E ⊞ E' ⟶ E := biprod.fst
  let p' : E ⊞ E' ⟶ E' := biprod.snd
  have h1 := kernelNull_map hD i p
  have h1' := kernelNull_map hD' i' p'
  have h2 := kernelNull_model (E := E ⊞ E') (A := fun x s t ↦
    ambientFun p (spherePt G x t) ≫ ambientFun i (spherePt G x s) +
      ambientFun p' (spherePt G x t) ≫ ambientFun i' (spherePt G x s))
    ((matrixContinuous_ambient_mul i p).add (matrixContinuous_ambient_mul i' p'))
    fun x s t hst ↦ by
      rw [← hst, ← ambientFun_comp_apply, ← ambientFun_comp_apply, ← ambientFun_add_apply,
        biprod.total]
      rfl
  refine ((h1.add h1').add h2).congr fun n x s t ↦ ?_
  let A := (D n).toIndexMaps.map (biprod.fst : F n ⊞ F' n ⟶ F n) i p biprod.inl
  let B := (D' n).toIndexMaps.map (biprod.snd : F n ⊞ F' n ⟶ F' n) i' p' biprod.inr
  have h3 := (D n).toIndexMaps.map_kernelFun (biprod.fst : F n ⊞ F' n ⟶ F n) i p biprod.inl
    biprod.inl_fst x s t
  have h3' := (D' n).toIndexMaps.map_kernelFun (biprod.snd : F n ⊞ F' n ⟶ F' n) i' p' biprod.inr
    biprod.inr_snd x s t
  have h4 : ((D n).biprod (D' n)).kernelFun x s t = A.kernelFun x s t + B.kernelFun x s t := by
    change (A.retr x t + B.retr x t) ≫ (A.incl x s + B.incl x s) = _
    have h5 : A.retr x t ≫ B.incl x s = 0 :=
      IndexMaps.map_retr_comp_incl_eq_zero _ _ _ _ _ _ _ _ _ _ biprod.inl_snd x s t
    have h6 : B.retr x t ≫ A.incl x s = 0 :=
      IndexMaps.map_retr_comp_incl_eq_zero _ _ _ _ _ _ _ _ _ _ biprod.inr_fst x s t
    rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add, h5, h6, add_zero,
      zero_add]
    rfl
  rw [indexDefect, h4]
  refine (congrArg (· - _) (congrArg₂ (· + ·) h3 h3')).trans ?_
  rw [smul_sub, smul_add]
  abel

end Sum

/-! ### Products with bundles over `X` -/

section Tensor

variable {E : ContinuousBundle G (SphereProd G X)} {F : ContinuousBundle G X}

/-- The projection `X × S² → X`. -/
def sphereFst (G : Type u) [Group G] (X : Type v) [MulAction G X] : SphereProd G X →[G] X where
  toFun := Prod.fst
  map_smul' _ _ := rfl

omit [MulAction G X] in
theorem continuous_sphereFst [MulAction G X] : Continuous (sphereFst G X) := continuous_fst

/-- The tensor product of linear maps of representations. -/
def tensorFun {V₁ V₂ W₁ W₂ : FDRep ℂ G} (f : V₁.V ⟶ V₂.V) (g : W₁.V ⟶ W₂.V) :
    (V₁ ⊗ W₁).V ⟶ (V₂ ⊗ W₂).V := (f ⊗ₘ g :)

theorem tensorFun_comp {V₁ V₂ V₃ W₁ W₂ W₃ : FDRep ℂ G} (f : V₁.V ⟶ V₂.V) (g : W₁.V ⟶ W₂.V)
    (f' : V₂.V ⟶ V₃.V) (g' : W₂.V ⟶ W₃.V) :
    tensorFun f g ≫ tensorFun f' g' = tensorFun (f ≫ f') (g ≫ g') :=
  MonoidalCategory.tensorHom_comp_tensorHom f g f' g'

/-- The linear map `A ↦ f ⊗ A` for linear maps of representations. -/
def tensorLeftHom {V₁ V₂ : FDRep ℂ G} (f : V₁.V ⟶ V₂.V) (W₁ W₂ : FDRep ℂ G) :
    (W₁.V ⟶ W₂.V) →ₗ[ℂ] ((V₁ ⊗ W₁).V ⟶ (V₂ ⊗ W₂).V) where
  toFun g := tensorFun f g
  map_add' g h := MonoidalPreadditive.tensor_add _ _ _
  map_smul' c g := by
    have h : (f ⊗ₘ (c • g)) = c • (f ⊗ₘ g) := by
      rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
        MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
    exact h

theorem tensorLeftHom_apply {V₁ V₂ : FDRep ℂ G} (f : V₁.V ⟶ V₂.V) (W₁ W₂ : FDRep ℂ G)
    (g : W₁.V ⟶ W₂.V) : tensorLeftHom f W₁ W₂ g = tensorFun f g := rfl

theorem matrixContinuous_tensorFun {Y : Type*} [TopologicalSpace Y] {V₁ V₂ W₁ W₂ : FDRep ℂ G}
    {f : Y → (V₁.V ⟶ V₂.V)} {g : Y → (W₁.V ⟶ W₂.V)} (hf : MatrixContinuous f)
    (hg : MatrixContinuous g) : MatrixContinuous fun y ↦ tensorFun (f y) (g y) :=
  MatrixContinuous.tensor hf hg

variable (M : ContinuousBundle G X)

theorem idemFun_tensor (N : ContinuousBundle G X) (x : X) :
    idemFun (M ⊗ N) x = tensorFun (idemFun M x) (idemFun N x) := by
  let y := ActionCategory.objEquiv G X x
  have h (L : ContinuousBundle G X) : idemFun L x = L.proj.app y ≫ L.incl.app y := by
    change L.proj.app y ≫ 𝟙 _ ≫ L.incl.app y = _
    rw [Category.id_comp]
  rw [h M, h N]
  exact (h (M ⊗ N)).trans (MonoidalCategory.tensorHom_comp_tensorHom (M.proj.app y)
    (N.proj.app y) (M.incl.app y) (N.incl.app y))

theorem idemFun_pull_sphereFst (x : X) (s : Param) :
    idemFun ((ContinuousBundle.pull (sphereFst G X) continuous_sphereFst).obj M)
      (spherePt G x s) = idemFun M x := rfl

theorem smul_tensorFun {V₁ V₂ W₁ W₂ : FDRep ℂ G} {g : G} {f f' : V₁.V ⟶ V₂.V} {h h' : W₁.V ⟶ W₂.V}
    (hf : actionHom V₁ g ≫ f' = f ≫ actionHom V₂ g)
    (hh : actionHom W₁ g ≫ h' = h ≫ actionHom W₂ g) :
    actionHom (V₁ ⊗ W₁) g ≫ tensorFun f' h' = tensorFun f h ≫ actionHom (V₂ ⊗ W₂) g := by
  have h1 (V W : FDRep ℂ G) : actionHom (V ⊗ W) g = tensorFun (actionHom V g) (actionHom W g) := rfl
  rw [h1, h1, tensorFun_comp, tensorFun_comp, hf, hh]

/-- The product of an index presentation with a bundle over `X`. -/
def IndexDatum.tensor (D : IndexDatum E F) :
    IndexDatum ((ContinuousBundle.pull (sphereFst G X) continuous_sphereFst).obj M ⊗ E)
      (M ⊗ F) where
  incl x s := tensorFun (idemFun M x) (D.incl x s)
  retr x s := tensorFun (idemFun M x) (D.retr x s)
  continuous_incl := matrixContinuous_tensorFun
    ((matrixContinuous_idemFun M).pull continuous_fst) D.continuous_incl
  continuous_retr := matrixContinuous_tensorFun
    ((matrixContinuous_idemFun M).pull continuous_fst) D.continuous_retr
  smul_incl g x s := smul_tensorFun (ambientFun_naturality (𝟙 M) g x) (D.smul_incl g x s)
  smul_retr g x s := smul_tensorFun (ambientFun_naturality (𝟙 M) g x) (D.smul_retr g x s)
  idem_incl x s := (congrArg (· ≫ _) (idemFun_tensor M F x)).trans
    ((tensorFun_comp _ _ _ _).trans (congrArg₂ tensorFun (idemFun_idem M x) (D.idem_incl x s)))
  incl_idem x s := (congrArg (_ ≫ ·) (idemFun_tensor _ E _)).trans
    ((tensorFun_comp _ _ _ _).trans (congrArg₂ tensorFun (idemFun_idem M x) (D.incl_idem x s)))
  idem_retr x s := (congrArg (· ≫ _) (idemFun_tensor _ E _)).trans
    ((tensorFun_comp _ _ _ _).trans (congrArg₂ tensorFun (idemFun_idem M x) (D.idem_retr x s)))
  retr_idem x s := (congrArg (_ ≫ ·) (idemFun_tensor M F x)).trans
    ((tensorFun_comp _ _ _ _).trans (congrArg₂ tensorFun (idemFun_idem M x) (D.retr_idem x s)))
  integral_eq x := by
    let L : (F.ambient.V ⟶ F.ambient.V) →ₗ[ℂ] ((M ⊗ F).ambient.V ⟶ (M ⊗ F).ambient.V) :=
      tensorLeftHom (idemFun M x) _ _
    have h : (fun s ↦ tensorFun (idemFun M x) (D.incl x s) ≫ tensorFun (idemFun M x)
        (D.retr x s) : Param → ((M ⊗ F).ambient.V ⟶ (M ⊗ F).ambient.V)) =
          fun s ↦ L (D.incl x s ≫ D.retr x s) := funext fun s ↦
      (tensorFun_comp _ _ _ _).trans (congrArg (tensorFun · _) (idemFun_idem M x))
    refine (congrArg (fibreIntegral (H := (M ⊗ F).ambient.V ⟶ (M ⊗ F).ambient.V)) h).trans
      ((map_fibreIntegral (D.toIndexMaps.continuous_incl_comp_retr x) L).symm.trans ?_)
    rw [D.integral_eq, idemFun_tensor]
    rfl

/-- The products of the bundles of an index sequence with a bundle over `X` form an index sequence
of the product. -/
theorem IsIndex.tensor [CompactSpace X] {F : ℕ → ContinuousBundle G X} (h : IsIndex E F) :
    IsIndex ((ContinuousBundle.pull (sphereFst G X) continuous_sphereFst).obj M ⊗ E)
      fun n ↦ M ⊗ F n := by
  obtain ⟨D, hD⟩ := h
  refine ⟨fun n ↦ (D n).tensor M, ?_⟩
  let E' := (ContinuousBundle.pull (sphereFst G X) continuous_sphereFst).obj M ⊗ E
  let L (x : X) : (E.ambient.V ⟶ E.ambient.V) →ₗ[ℂ] (E'.ambient.V ⟶ E'.ambient.V) :=
    tensorLeftHom (idemFun M x) _ _
  refine (hD.family (fun x _ _ ↦ L x) fun A ↦
    matrixContinuous_tensorFun ((matrixContinuous_idemFun M).pull continuous_fst)
      (MatrixContinuous.const A)).congr fun n x s t ↦ ?_
  have h1 : ((D n).tensor M).kernelFun x s t =
      L x ((D n).kernelFun x s t) :=
    (tensorFun_comp _ _ _ _).trans (congrArg (tensorFun · _) (idemFun_idem M x))
  have h2 : IndexMaps.modelFun E' x s t = L x (IndexMaps.modelFun E x s t) := by
    rw [IndexMaps.modelFun, idemFun_tensor, idemFun_tensor]
    exact (tensorFun_comp _ _ _ _).trans (congrArg (tensorFun · _) (idemFun_idem M x))
  rw [indexDefect, indexDefect, map_sub, map_smul]
  exact congrArg₂ (fun a b ↦ a - kernel n s t • b) h1 h2

end Tensor

/-! ### Pullbacks -/

section Pull

variable {X' : Type w} [TopologicalSpace X'] [MulAction G X']

/-- The map `f × id : X' × S² → X × S²`. -/
def sphereMap (f : X' →[G] X) : SphereProd G X' →[G] SphereProd G X where
  toFun p := (f p.1, p.2)
  map_smul' g p := Prod.ext (map_smul f g p.1) rfl

theorem continuous_sphereMap (f : X' →[G] X) (hf : Continuous f) : Continuous (sphereMap f) :=
  (hf.comp continuous_fst).prodMk continuous_snd

variable {E : ContinuousBundle G (SphereProd G X)}

/-- The pullback of an index presentation. -/
def IndexDatum.pull {F : ContinuousBundle G X} (D : IndexDatum E F) (f : X' →[G] X)
    (hf : Continuous f) :
    IndexDatum ((ContinuousBundle.pull (sphereMap f) (continuous_sphereMap f hf)).obj E)
      ((ContinuousBundle.pull f hf).obj F) where
  incl x s := D.incl (f x) s
  retr x s := D.retr (f x) s
  continuous_incl := D.continuous_incl.pull (h := fun p : X' × Param ↦ (f p.1, p.2))
    ((hf.comp continuous_fst).prodMk continuous_snd)
  continuous_retr := D.continuous_retr.pull (h := fun p : X' × Param ↦ (f p.1, p.2))
    ((hf.comp continuous_fst).prodMk continuous_snd)
  smul_incl g x s := by rw [map_smul]; exact D.smul_incl g (f x) s
  smul_retr g x s := by rw [map_smul]; exact D.smul_retr g (f x) s
  idem_incl x s := D.idem_incl (f x) s
  incl_idem x s := D.incl_idem (f x) s
  idem_retr x s := D.idem_retr (f x) s
  retr_idem x s := D.retr_idem (f x) s
  integral_eq x := D.integral_eq (f x)

/-- The pullbacks of the bundles of an index sequence form an index sequence of the pullback. -/
theorem IsIndex.pull {F : ℕ → ContinuousBundle G X} (h : IsIndex E F) (f : X' →[G] X)
    (hf : Continuous f) :
    IsIndex ((ContinuousBundle.pull (sphereMap f) (continuous_sphereMap f hf)).obj E)
      fun n ↦ (ContinuousBundle.pull f hf).obj (F n) := by
  obtain ⟨D, hD⟩ := h
  exact ⟨fun n ↦ (D n).pull f hf, hD.pull f⟩

end Pull

end TopComb.BurnsideRing
