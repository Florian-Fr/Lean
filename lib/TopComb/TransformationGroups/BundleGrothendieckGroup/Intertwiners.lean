module

public import TopComb.TransformationGroups.BundleGrothendieckGroup.Tensor

/-!
# The classes of the bundles `Hom_G(V, E)`

Let the compact group `G` act trivially on `X` and let `V` be a finite-dimensional representation of
`G`. For a `G`-vector bundle `E` over `X` there is the vector bundle `Hom_G(V, E)` over `X`,
`EquivariantVectorBundle.homBundle`. It is additive in `E`:

* `homClasses`: the homomorphism `[E] ↦ [Hom_G(V, E)]` on isomorphism classes.

Let `V_j` be a skeleton of the irreducible complex representations of `G`.

* `homClasses_tensorRepClasses_self`, `homClasses_tensorRepClasses_of_ne`: `Hom_G(V_i, F ⊗ V_j)` is
  isomorphic to `F` for `i = j`, and it is zero for `i ≠ j`;
-/

@[expose] public section

noncomputable section

open Bundle Set Topology CategoryTheory Function Representation TauCeti
open scoped TensorProduct

/-! ### Intertwining maps -/

namespace Representation

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {J : Type*} {models : J → IrrepModel ℂ G} (hm : IsIrrepSkeleton models)
  (ρ : Representation ℂ G W)
  (hρ : ∀ (ℓ : Module.Dual ℂ W) (w : W), Continuous fun g => ℓ (ρ g w))

include hm hρ

/-- For an irreducible representation `V` the evaluation `Hom_G(V, W) ⊗ V → W` is injective. -/
theorem injective_homEval (j : J) : Injective (homEval (models j).rep.toRepresentation ρ) := by
  classical
  intro s t h
  refine DFinsupp.single_injective (i := j) ((bijective_isotypicSum hm ρ hρ).1 ?_)
  rwa [isotypicSum_single, isotypicSum_single]

/-- The images of the evaluations `Hom_G(V_i, W) ⊗ V_i → W` and `Hom_G(V_j, W) ⊗ V_j → W` have
intersection zero for `i ≠ j`. -/
theorem eq_zero_of_homEval_eq {i j : J} (hij : i ≠ j)
    (s : IntertwiningMap (models i).rep.toRepresentation ρ ⊗[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim))
    (t : IntertwiningMap (models j).rep.toRepresentation ρ ⊗[ℂ]
      EuclideanSpace ℂ (Fin (models j).dim))
    (h : homEval _ ρ s = homEval _ ρ t) : s = 0 := by
  classical
  have h1 : (DFinsupp.single i s : Π₀ j, IntertwiningMap (models j).rep.toRepresentation ρ ⊗[ℂ]
      EuclideanSpace ℂ (Fin (models j).dim)) = DFinsupp.single j t := by
    refine (bijective_isotypicSum hm ρ hρ).1 ?_
    rwa [isotypicSum_single, isotypicSum_single]
  have h2 := DFunLike.congr_fun h1 i
  rwa [DFinsupp.single_eq_same, DFinsupp.single_eq_of_ne hij] at h2

end Representation

namespace TopComb

universe u v v' w t

open LinearBundle

namespace EquivariantVectorBundle

/-! ### Morphisms over trivial `G`-spaces -/

section Morphisms

variable {𝕜 : Type w} [RCLike 𝕜] {G : Type t} [Group G]
  [TopologicalSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  (hX : ∀ (g : G) (x : X), g • x = x) {E F : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X}

/-- A continuous family of linear maps `E_x → F_x` which commute with the representations of `G` on
the fibres is a morphism of `G`-vector bundles. -/
def homOfFibers (L : ∀ x, E.Fiber x →ₗ[𝕜] F.Fiber x)
    (hL : Continuous fun e : E.Total => (⟨e.proj, L e.proj e.2⟩ : F.Total))
    (h : ∀ x g v, L x (E.trivialRep hX x g v) = F.trivialRep hX x g (L x v)) : E ⟶ F :=
  homMk (fun e => ⟨e.proj, L e.proj e.2⟩) hL (fun x => ⟨L x, fun _ => rfl⟩) fun g ⟨x, v⟩ => by
    rw [← E.mk_trivialRep hX x g v]
    exact (congrArg (TotalSpace.mk x) (h x g v)).trans (F.mk_trivialRep hX x g (L x v))

/-- The maps of the fibres of `homOfFibers`. -/
theorem fiberMap_homOfFibers (L : ∀ x, E.Fiber x →ₗ[𝕜] F.Fiber x)
    (hL : Continuous fun e : E.Total => (⟨e.proj, L e.proj e.2⟩ : F.Total))
    (h : ∀ x g v, L x (E.trivialRep hX x g v) = F.trivialRep hX x g (L x v)) (x : X)
    (v : E.Fiber x) : fiberMap (homOfFibers hX L hL h) x v = L x v :=
  TotalSpace.mk_injective (F := Unit) (E := F.Fiber) x (total_homMk _ _ _ _ ⟨x, v⟩)

/-- The maps of the fibres of a morphism commute with the representations of `G`. -/
theorem fiberMap_trivialRep (f : E ⟶ F) (x : X) (g : G) (v : E.Fiber x) :
    fiberMap f x (E.trivialRep hX x g v) = F.trivialRep hX x g (fiberMap f x v) := by
  refine TotalSpace.mk_injective (F := Unit) (E := F.Fiber) x ?_
  rw [← total_mk, mk_trivialRep, mk_trivialRep, total_smul, total_mk]

end Morphisms

/-! ### Bundles of intertwining maps -/

section HomClasses

variable {𝕜 : Type w} [RCLike 𝕜] {G : Type t} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] (hX : ∀ (g : G) (x : X), g • x = x)
  {V : Type v'} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V] (σ : Representation 𝕜 G V)

/-- Isomorphic `G`-vector bundles `E ≅ E'` have isomorphic bundles `Hom_G(V, E) ≅ Hom_G(V, E')`. -/
def homBundleCongr {E E' : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X} (i : E ≅ E') :
    E.homBundle hX σ ≅ E'.homBundle hX σ :=
  have hb (x : X) : Bijective (fiberMap i.hom x) :=
    bijective_fiberMap_iff.2 (linearEquivAt_iso i x)
  TopVectorBundle.isoMk
    (fun e => ⟨e.proj, intertwiningCongr σ (.ofBijective (fiberMap i.hom e.proj) (hb e.proj))
      (fiberMap_trivialRep hX i.hom e.proj) e.2⟩)
    (continuous_homBundle_iff.2 ⟨(E.homBundle hX σ).continuous_proj, fun v =>
      (continuous_total i.hom).comp (E.continuous_homBundleEval hX σ v)⟩)
    fun x => ⟨intertwiningCongr σ (.ofBijective (fiberMap i.hom x) (hb x))
      (fiberMap_trivialRep hX i.hom x), fun _ => rfl⟩

variable (E F : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X)

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The first component of the action of `G` on the fibre of `E ⊕ F`. -/
theorem fst_trivialRep_whitneySum (x : X) (g : G) (a : (E.whitneySum F).Fiber x) :
    ((E.whitneySum F).trivialRep hX x g a).1 = E.trivialRep hX x g a.1 := by
  refine TotalSpace.mk_injective (F := Unit) (E := E.Fiber) x ?_
  exact (congrArg (E.sumFst F) ((E.whitneySum F).mk_trivialRep hX x g a)).trans
    ((sumFst_smul E F g ⟨x, a⟩).trans (E.mk_trivialRep hX x g a.1).symm)

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The second component of the action of `G` on the fibre of `E ⊕ F`. -/
theorem snd_trivialRep_whitneySum (x : X) (g : G) (a : (E.whitneySum F).Fiber x) :
    ((E.whitneySum F).trivialRep hX x g a).2 = F.trivialRep hX x g a.2 := by
  refine TotalSpace.mk_injective (F := Unit) (E := F.Fiber) x ?_
  exact (congrArg (E.sumSnd F) ((E.whitneySum F).mk_trivialRep hX x g a)).trans
    ((sumSnd_smul E F g ⟨x, a⟩).trans (F.mk_trivialRep hX x g a.2).symm)

/-- `Hom_G(V, E_x ⊕ F_x) ≅ Hom_G(V, E_x) ⊕ Hom_G(V, F_x)`. -/
def intertwiningSum (x : X) : IntertwiningMap σ ((E.whitneySum F).trivialRep hX x) ≃ₗ[𝕜]
    IntertwiningMap σ (E.trivialRep hX x) × IntertwiningMap σ (F.trivialRep hX x) where
  toFun f :=
    ((LinearMap.fst 𝕜 (E.Fiber x) (F.Fiber x) ∘ₗ
        f.toLinearMap).intertwiningMap_of_isIntertwiningMap σ _ fun g v =>
          (congrArg Prod.fst (f.isIntertwining _ _ g v)).trans
            (fst_trivialRep_whitneySum hX E F x g _),
      (LinearMap.snd 𝕜 (E.Fiber x) (F.Fiber x) ∘ₗ
        f.toLinearMap).intertwiningMap_of_isIntertwiningMap σ _ fun g v =>
          (congrArg Prod.snd (f.isIntertwining _ _ g v)).trans
            (snd_trivialRep_whitneySum hX E F x g _))
  invFun p := (p.1.toLinearMap.prod p.2.toLinearMap).intertwiningMap_of_isIntertwiningMap σ _
    fun g v => Prod.ext
      ((p.1.isIntertwining _ _ g v).trans
        (fst_trivialRep_whitneySum hX E F x g (p.1 v, p.2 v)).symm)
      ((p.2.isIntertwining _ _ g v).trans
        (snd_trivialRep_whitneySum hX E F x g (p.1 v, p.2 v)).symm)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Hom_G(V, E ⊕ F) ≅ Hom_G(V, E) ⊕ Hom_G(V, F)`. -/
def homBundleSum : (E.whitneySum F).homBundle hX σ ≅
    (E.homBundle hX σ).whitneySum (F.homBundle hX σ) :=
  TopVectorBundle.isoMk (fun e => ⟨e.proj, intertwiningSum hX σ E F e.proj e.2⟩)
    (TopVectorBundle.continuous_whitneySum_iff.2 ⟨((E.whitneySum F).homBundle hX σ).continuous_proj,
      continuous_homBundle_iff.2 ⟨((E.whitneySum F).homBundle hX σ).continuous_proj, fun v =>
        (E.continuous_sumFst F).comp ((E.whitneySum F).continuous_homBundleEval hX σ v)⟩,
      continuous_homBundle_iff.2 ⟨((E.whitneySum F).homBundle hX σ).continuous_proj, fun v =>
        (E.continuous_sumSnd F).comp ((E.whitneySum F).continuous_homBundleEval hX σ v)⟩⟩)
    fun x => ⟨intertwiningSum hX σ E F x, fun _ => rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [FiniteDimensional 𝕜 V] in
/-- There is only the zero map from a representation to a zero space. -/
theorem subsingleton_intertwiningMap {W : Type*} [AddCommGroup W] [Module 𝕜 W] [Subsingleton W]
    (ρ : Representation 𝕜 G W) : Subsingleton (IntertwiningMap σ ρ) :=
  ⟨fun _ _ => IntertwiningMap.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩

/-- **The homomorphism `[E] ↦ [Hom_G(V, E)]`** on isomorphism classes. -/
def homClasses : IsoClasses.{u, max v v', w, t} 𝕜 G X →+
    TopVectorBundle.IsoClasses.{u, max v v', w} 𝕜 X where
  toFun := Quotient.map (fun E => homBundle.{u, max v v', v'} E hX σ) fun _ _ ⟨i⟩ =>
    ⟨homBundleCongr.{u, max v v', v'} hX σ i⟩
  map_zero' := TopVectorBundle.cls_eq_zero _ fun x =>
    haveI : Subsingleton ((zeroBundle.{u, max v v', w, t} 𝕜 G X).Fiber x) :=
      inferInstanceAs (Subsingleton PUnit)
    subsingleton_intertwiningMap σ _
  map_add' := by
    rintro ⟨E⟩ ⟨F⟩
    exact TopVectorBundle.cls_eq_cls_iff.2 ⟨homBundleSum.{u, max v v', v'} hX σ E F⟩

/-- The value of `homClasses` on the class of `E` is the class of `Hom_G(V, E)`. -/
theorem homClasses_cls (E : EquivariantVectorBundle.{u, max v v', w, t} 𝕜 G X) :
    homClasses.{u, v, v'} hX σ E.cls = (homBundle.{u, max v v', v'} E hX σ).cls :=
  rfl

end HomClasses

section Irreducible

variable {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (hX : ∀ (g : G) (x : X), g • x = x)

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The matrix coefficients of an irreducible representation of a skeleton are continuous. -/
theorem continuous_irrepModel (m : IrrepModel ℂ G)
    (ℓ : Module.Dual ℂ (EuclideanSpace ℂ (Fin m.dim))) (v : EuclideanSpace ℂ (Fin m.dim)) :
    Continuous fun g => ℓ ((m.rep.toRepresentation : Representation ℂ G _) g v) :=
  ℓ.continuous_of_finiteDimensional.comp (continuous_clm_apply.1 m.continuous_rep v)

/-- The homomorphism `[F] ↦ [F ⊗ V]` for an irreducible representation `V`. -/
def irrepClasses (m : IrrepModel ℂ G) :
    TopVectorBundle.IsoClasses.{u, v, 0} ℂ X →+ IsoClasses.{u, v, 0, t} ℂ G X :=
  tensorRepClasses.{u, v, 0} hX m.rep.toRepresentation (continuous_irrepModel m)

/-- The homomorphism `[E] ↦ [Hom_G(V, E)]` for an irreducible representation `V`. -/
def homIrrepClasses (m : IrrepModel ℂ G) :
    IsoClasses.{u, v, 0, t} ℂ G X →+ TopVectorBundle.IsoClasses.{u, v, 0} ℂ X :=
  homClasses.{u, v, 0} hX m.rep.toRepresentation

/-- The class of `Hom_G(V, E) ⊗ V`. -/
theorem cls_isotypicPart (E : EquivariantVectorBundle.{u, v, 0, t} ℂ G X) (m : IrrepModel ℂ G) :
    (E.isotypicPart hX m).cls = irrepClasses hX m (homIrrepClasses hX m E.cls) :=
  rfl

variable (F : TopVectorBundle.{u, v, 0} ℂ X)

/-- The `G`-vector bundle `F ⊗ V` for an irreducible representation `V`. -/
abbrev tensorIrrep (m : IrrepModel ℂ G) : EquivariantVectorBundle.{u, v, 0, t} ℂ G X :=
  tensorRep.{u, v, 0} hX F m.rep.toRepresentation (continuous_irrepModel m)

omit [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X] in
/-- The representation of `G` on the fibre `F_x ⊗ V`. -/
theorem trivialRep_tensorIrrep (m : IrrepModel ℂ G) (x : X) (g : G)
    (t : F.Fiber x ⊗[ℂ] EuclideanSpace ℂ (Fin m.dim)) :
    (tensorIrrep hX F m).trivialRep hX x g t =
      LinearMap.lTensor _ ((m.rep.toRepresentation : Representation ℂ G _) g) t :=
  TotalSpace.mk_injective (F := Unit) (E := (tensorIrrep hX F m).Fiber) x
    ((tensorIrrep hX F m).mk_trivialRep hX x g t)

/-- The map `F_x → Hom_G(V, F_x ⊗ V)`, `w ↦ (v ↦ w ⊗ v)`. -/
def tmulIntertwining (m : IrrepModel ℂ G) (x : X) : F.Fiber x →ₗ[ℂ]
    IntertwiningMap m.rep.toRepresentation ((tensorIrrep hX F m).trivialRep hX x) where
  toFun w := (TensorProduct.mk ℂ (F.Fiber x) _ w).intertwiningMap_of_isIntertwiningMap _ _
    fun g v => (trivialRep_tensorIrrep hX F m x g (w ⊗ₜ v)).symm
  map_add' w w' := IntertwiningMap.ext (LinearMap.ext fun v => TensorProduct.add_tmul w w' v)
  map_smul' a w := IntertwiningMap.ext (LinearMap.ext fun v => TensorProduct.smul_tmul' a w v)

variable {J : Type v'} {models : J → IrrepModel ℂ G} (hm : IsIrrepSkeleton models)

include hm

omit [ContinuousSMul G X] in
/-- **Schur's lemma**: `F_x ≅ Hom_G(V, F_x ⊗ V)` for an irreducible representation `V`. -/
theorem bijective_tmulIntertwining (j : J) (x : X) :
    Bijective (tmulIntertwining hX F (models j) x) := by
  let ρ := (tensorIrrep hX F (models j)).trivialRep hX x
  have hρ := (tensorIrrep hX F (models j)).continuous_trivialRep hX x
  have hne : Nontrivial (EuclideanSpace ℂ (Fin (models j).dim)) :=
    (models j).isIrreducible.nontrivial
  have hinj : Injective (tmulIntertwining hX F (models j) x) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℂ (Fin (models j).dim))
    have h1 : w ⊗ₜ[ℂ] v = 0 := DFunLike.congr_fun hw v
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual ℂ (EuclideanSpace ℂ (Fin (models j).dim)), ℓ v ≠ 0 := by
      by_contra! h
      exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 h)
    have h2 : ℓ v • w = 0 := by
      have := congrArg ((TensorProduct.rid ℂ (F.Fiber x)).toLinearMap ∘ₗ
        LinearMap.lTensor (F.Fiber x) ℓ) h1
      simpa using this
    exact (smul_eq_zero.1 h2).resolve_left hℓ
  have : FiniteDimensional ℂ (IntertwiningMap (models j).rep.toRepresentation ρ) :=
    finiteDimensional_intertwiningMap _ ρ
  have h2 := LinearMap.finrank_le_finrank_of_injective (injective_homEval hm ρ hρ j)
  have h3 : Module.finrank ℂ (F.Fiber x ⊗[ℂ] EuclideanSpace ℂ (Fin (models j).dim)) =
      Module.finrank ℂ (F.Fiber x) * Module.finrank ℂ (EuclideanSpace ℂ (Fin (models j).dim)) :=
    Module.finrank_tensorProduct
  rw [Module.finrank_tensorProduct] at h2
  have h4 := Nat.le_of_mul_le_mul_right (h2.trans h3.le) Module.finrank_pos
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) h4)).1 hinj⟩

/-- `Hom_G(V, F ⊗ V) ≅ F` for an irreducible representation `V`. -/
theorem homIrrepClasses_irrepClasses_self (j : J) (a : TopVectorBundle.IsoClasses.{u, v, 0} ℂ X) :
    homIrrepClasses hX (models j) (irrepClasses hX (models j) a) = a := by
  obtain ⟨F, rfl⟩ := TopVectorBundle.cls_surjective a
  refine (TopVectorBundle.cls_eq_cls_iff.2 ⟨TopVectorBundle.isoMk
    (fun e => ⟨e.proj, tmulIntertwining hX F (models j) e.proj e.2⟩)
    (continuous_homBundle_iff.2 ⟨F.continuous_proj, fun v =>
      (F.continuous_tmul v).congr fun _ => rfl⟩)
    fun x => ⟨.ofBijective _ (bijective_tmulIntertwining hX F hm j x), fun _ => rfl⟩⟩).symm

/-- `Hom_G(V_i, F ⊗ V_j) = 0` for non-isomorphic irreducible representations. -/
theorem homIrrepClasses_irrepClasses_of_ne {i j : J} (hij : i ≠ j)
    (a : TopVectorBundle.IsoClasses.{u, v, 0} ℂ X) :
    homIrrepClasses hX (models i) (irrepClasses hX (models j) a) = 0 := by
  obtain ⟨F, rfl⟩ := TopVectorBundle.cls_surjective a
  refine TopVectorBundle.cls_eq_zero _ fun x => ?_
  let ρ := (tensorIrrep hX F (models j)).trivialRep hX x
  have hρ := (tensorIrrep hX F (models j)).continuous_trivialRep hX x
  refine (subsingleton_of_forall_eq 0 fun f : IntertwiningMap (models i).rep.toRepresentation ρ =>
    IntertwiningMap.ext (LinearMap.ext fun v => ?_) :
      Subsingleton (IntertwiningMap (models i).rep.toRepresentation ρ))
  -- The evaluation `Hom_G(V_j, F_x ⊗ V_j) ⊗ V_j → F_x ⊗ V_j` is surjective.
  obtain ⟨t, ht⟩ : ∃ t, homEval (models j).rep.toRepresentation ρ t = f v := by
    refine ⟨TensorProduct.map (tmulIntertwining hX F (models j) x) .id (f v), ?_⟩
    generalize f v = s
    induction s using TensorProduct.inductionOn with
    | tmul w u => rfl
    | add s t hs ht => exact (congrArg _ (map_add _ s t)).trans ((map_add _ _ _).trans
        (congrArg₂ (· + ·) hs ht))
  have h := eq_zero_of_homEval_eq hm ρ hρ hij (f ⊗ₜ v) t ht.symm
  exact (congrArg (homEval _ ρ) h).trans (map_zero _)

end Irreducible

end EquivariantVectorBundle

end TopComb
