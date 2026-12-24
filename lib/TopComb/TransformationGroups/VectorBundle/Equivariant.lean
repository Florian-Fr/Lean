module

public import TopComb.TransformationGroups.VectorBundle.Pullback
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.MulAction

/-!
# Equivariant vector bundles

Let `G` be a topological group acting on a space `X`. An equivariant vector bundle over `X`
(`EquivariantVectorBundle 𝕜 G X`) is a vector bundle over `X` with a continuous action of `G` on
its total space such that every `g ∈ G` maps the fibre over `x` linearly to the fibre over `g x`
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, Section I.9, p. 67). Morphisms are the
bundle maps over `X` which are equivariant.

* `EquivariantVectorBundle.isoOfBijective`: a morphism which is bijective on each fibre is an
  isomorphism.
* `EquivariantVectorBundle.fiberRep`: a group acting through `φ : K → G` and fixing `x` acts
  linearly on the fibre over `x`; for `K = G_x` this is `stabilizerRep`.
* `EquivariantVectorBundle.pullback`: the pull-back along an equivariant map `f : Y → X`, with
  respect to a homomorphism `φ : K → G`.
* `EquivariantVectorBundle.trivial`: the product bundle `X × V` of a representation `V`.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology CategoryTheory Function

namespace TopComb

universe u u' u'' v v' w t t' t''

open LinearBundle

/-- **An equivariant vector bundle** over the `G`-space `X`: a vector bundle over `X` with a
continuous action of `G` on the total space, such that `g ∈ G` maps the fibre over `x` linearly to
the fibre over `g x` (tom Dieck, *Transformation Groups*, p. 67). -/
structure EquivariantVectorBundle (𝕜 : Type w) [NontriviallyNormedField 𝕜] (G : Type t) [Group G]
    [TopologicalSpace G] (X : Type u) [TopologicalSpace X] [MulAction G X] extends
    TopVectorBundle.{u, v, w} 𝕜 X where
  /-- An equivariant vector bundle from a vector bundle and an action on its total space. -/
  ofAction ::
  /-- The action on the total space. -/
  [mulAction : MulAction G (TotalSpace Unit Fiber)]
  [continuousSMul : ContinuousSMul G (TotalSpace Unit Fiber)]
  linearAt_smul : ∀ (g : G) (x : X),
    LinearAt 𝕜 (fun e : TotalSpace Unit Fiber => g • e) x (g • x)

attribute [instance] EquivariantVectorBundle.mulAction EquivariantVectorBundle.continuousSMul

namespace EquivariantVectorBundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] {G : Type t} [Group G] [TopologicalSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X]

section Basic

variable (E : EquivariantVectorBundle 𝕜 G X)

/-- The projection of an equivariant vector bundle is equivariant. -/
theorem proj_smul (g : G) (e : E.Total) : (g • e).proj = g • e.proj :=
  (E.linearAt_smul g e.proj).proj

/-- Translations are isomorphisms on the fibres. -/
theorem linearEquivAt_smul (g : G) (x : X) :
    LinearEquivAt 𝕜 (fun e : E.Total => g • e) x (g • x) :=
  (E.linearAt_smul g x).linearEquivAt_of_inverse (S := fun e : E.Total => g⁻¹ • e)
    (fun _ => inv_smul_smul g _) (fun w => by rw [proj_smul, inv_smul_smul])
    fun _ => smul_inv_smul g _

/-- The same, with the base point of the image given by an equation. -/
theorem linearEquivAt_smul_of_eq {g : G} {x y : X} (h : g • x = y) :
    LinearEquivAt 𝕜 (fun e : E.Total => g • e) x y :=
  h ▸ E.linearEquivAt_smul g x

/-! ### Representations on the fibres -/

variable {K : Type t'} [Group K]

/-- If `K` acts through `φ : K → G` and fixes `x`, then `K` acts linearly on the fibre over `x`. -/
def fiberRep (φ : K →* G) (x : X) (hx : ∀ k, φ k • x = x) : Representation 𝕜 K (E.Fiber x) where
  toFun k := (E.linearEquivAt_smul_of_eq (hx k)).linearAt.choose
  map_one' := by
    ext v
    refine TotalSpace.mk_injective (F := Unit) x ?_
    refine ((E.linearEquivAt_smul_of_eq (hx 1)).linearAt.choose_spec v).symm.trans ?_
    simp
  map_mul' k l := by
    ext v
    refine TotalSpace.mk_injective (F := Unit) x ?_
    refine ((E.linearEquivAt_smul_of_eq (hx (k * l))).linearAt.choose_spec v).symm.trans ?_
    change φ (k * l) • (⟨x, v⟩ : E.Total) = ⟨x, (E.linearEquivAt_smul_of_eq (hx k)).linearAt.choose
      ((E.linearEquivAt_smul_of_eq (hx l)).linearAt.choose v)⟩
    rw [← (E.linearEquivAt_smul_of_eq (hx k)).linearAt.choose_spec,
      ← (E.linearEquivAt_smul_of_eq (hx l)).linearAt.choose_spec, map_mul, mul_smul]

theorem mk_fiberRep (φ : K →* G) (x : X) (hx : ∀ k, φ k • x = x) (k : K) (v : E.Fiber x) :
    (⟨x, E.fiberRep φ x hx k v⟩ : E.Total) = φ k • ⟨x, v⟩ :=
  ((E.linearEquivAt_smul_of_eq (hx k)).linearAt.choose_spec v).symm

theorem continuous_fiberRep [TopologicalSpace K] {φ : K →* G} (hφ : Continuous φ) (x : X)
    (hx : ∀ k, φ k • x = x) :
    Continuous fun p : K × E.Fiber x => E.fiberRep φ x hx p.1 p.2 := by
  rw [(E.isEmbedding_mk x).continuous_iff]
  exact ((hφ.comp continuous_fst).smul ((E.continuous_mk x).comp continuous_snd)).congr
    fun p => (E.mk_fiberRep φ x hx p.1 p.2).symm

/-- The representation of the isotropy group `G_x` on the fibre over `x` (tom Dieck,
*Transformation Groups*, p. 67). -/
def stabilizerRep (x : X) : Representation 𝕜 (MulAction.stabilizer G x) (E.Fiber x) :=
  E.fiberRep (MulAction.stabilizer G x).subtype x fun k => k.2

theorem mk_stabilizerRep (x : X) (k : MulAction.stabilizer G x) (v : E.Fiber x) :
    (⟨x, E.stabilizerRep x k v⟩ : E.Total) = (k : G) • ⟨x, v⟩ :=
  E.mk_fiberRep _ x _ k v

theorem continuous_stabilizerRep (x : X) :
    Continuous fun p : MulAction.stabilizer G x × E.Fiber x => E.stabilizerRep x p.1 p.2 :=
  E.continuous_fiberRep continuous_subtype_val x _

end Basic

/-! ### Morphisms -/

/-- A morphism of equivariant vector bundles over `X`: an equivariant bundle map. -/
structure Hom (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X)
    (F : EquivariantVectorBundle.{u, v', w, t} 𝕜 G X) extends
    TopVectorBundle.Hom E.toTopVectorBundle F.toTopVectorBundle where
  total_smul : ∀ (g : G) (e : E.Total), toHom.total (g • e) = g • toHom.total e

namespace Hom

variable {E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X}
  {F : EquivariantVectorBundle.{u, v', w, t} 𝕜 G X}

theorem ext_total {f g : Hom E F} (h : ∀ e, f.total e = g.total e) : f = g := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  obtain rfl : f = g := TopVectorBundle.Hom.ext_total h
  rfl

/-- A continuous equivariant map of total spaces over `X` which is linear on the fibres is a
morphism. -/
def ofLinearAt (T : E.Total → F.Total) (hT : Continuous T) (h : ∀ x, LinearAt 𝕜 T x x)
    (hG : ∀ (g : G) e, T (g • e) = g • T e) : Hom E F where
  toHom := .ofLinearAt T hT h
  total_smul g e := by simp [hG]

@[simp]
theorem total_ofLinearAt (T : E.Total → F.Total) (hT : Continuous T) (h : ∀ x, LinearAt 𝕜 T x x)
    (hG : ∀ (g : G) e, T (g • e) = g • T e) (e : E.Total) :
    (ofLinearAt T hT h hG).total e = T e :=
  TopVectorBundle.Hom.total_ofLinearAt T hT h e

/-- The inverse of a morphism which is bijective on each fibre. -/
def inverse [CompleteSpace 𝕜] (f : Hom E F) (hf : ∀ x, Bijective (f.app x)) : Hom F E where
  toHom := f.toHom.inverse hf
  total_smul g e := by
    obtain ⟨e, rfl⟩ := (f.toHom.totalHomeomorph hf).surjective e
    change (f.toHom.inverse hf).total (g • f.total e) = g • (f.toHom.inverse hf).total (f.total e)
    rw [← f.total_smul, f.toHom.inverse_total, f.toHom.inverse_total]

end Hom

/-- The category of equivariant vector bundles over the `G`-space `X`. -/
instance : Category (EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) where
  Hom := Hom
  id E := { toHom := .id _, total_smul := fun _ _ => rfl }
  comp f g :=
    { toHom := g.toHom.comp f.toHom
      total_smul := fun a e => by
        change g.total (f.total (a • e)) = a • g.total (f.total e)
        rw [f.total_smul, g.total_smul] }

/-- The map of total spaces of a morphism. -/
def total {E F : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X} (f : E ⟶ F) (e : E.Total) : F.Total :=
  TopVectorBundle.Hom.total (Hom.toHom f) e

/-- The linear map of the fibres over `x` of a morphism. -/
def fiberMap {E F : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X} (f : E ⟶ F) (x : X) :
    E.Fiber x →ₗ[𝕜] F.Fiber x :=
  (Hom.toHom f).app x

/-- A morphism from a continuous equivariant map of total spaces over `X` which is linear on the
fibres. -/
def homMk {E F : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X} (T : E.Total → F.Total)
    (hT : Continuous T) (h : ∀ x, LinearAt 𝕜 T x x) (hG : ∀ (g : G) e, T (g • e) = g • T e) :
    E ⟶ F :=
  Hom.ofLinearAt T hT h hG

section Morphisms

variable {E F D : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X}

@[ext]
theorem hom_ext {f g : E ⟶ F} (h : ∀ e, total f e = total g e) : f = g :=
  Hom.ext_total h

@[simp]
theorem total_homMk (T : E.Total → F.Total) (hT : Continuous T) (h : ∀ x, LinearAt 𝕜 T x x)
    (hG : ∀ (g : G) e, T (g • e) = g • T e) (e : E.Total) : total (homMk T hT h hG) e = T e :=
  Hom.total_ofLinearAt T hT h hG e

theorem total_mk (f : E ⟶ F) (x : X) (v : E.Fiber x) : total f ⟨x, v⟩ = ⟨x, fiberMap f x v⟩ :=
  rfl

@[simp]
theorem proj_total (f : E ⟶ F) (e : E.Total) : (total f e).proj = e.proj :=
  rfl

@[simp]
theorem total_smul (f : E ⟶ F) (g : G) (e : E.Total) : total f (g • e) = g • total f e :=
  Hom.total_smul f g e

theorem continuous_total (f : E ⟶ F) : Continuous (total f) :=
  (Hom.toHom f).continuous

theorem linearAt_total (f : E ⟶ F) (x : X) : LinearAt 𝕜 (total f) x x :=
  ⟨fiberMap f x, fun _ => rfl⟩

@[simp]
theorem total_id (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) (e : E.Total) :
    total (𝟙 E) e = e :=
  rfl

@[simp]
theorem total_comp (f : E ⟶ F) (g : F ⟶ D) (e : E.Total) :
    total (f ≫ g) e = total g (total f e) :=
  rfl

theorem bijective_fiberMap_iff {f : E ⟶ F} {x : X} :
    Bijective (fiberMap f x) ↔ LinearEquivAt 𝕜 (total f) x x := by
  constructor
  · exact fun h => ⟨.ofBijective (fiberMap f x) h, fun _ => rfl⟩
  · rintro ⟨L, hL⟩
    have : fiberMap f x = L := by
      ext v
      exact TotalSpace.mk_injective (F := Unit) x (hL v)
    rw [this]
    exact L.bijective

/-- **A morphism which is bijective on each fibre is an isomorphism.** -/
def isoOfBijective [CompleteSpace 𝕜] (f : E ⟶ F) (hf : ∀ x, Bijective (fiberMap f x)) : E ≅ F where
  hom := f
  inv := Hom.inverse f hf
  hom_inv_id := hom_ext ((Hom.toHom f).inverse_total hf)
  inv_hom_id := hom_ext ((Hom.toHom f).total_inverse hf)

@[simp]
theorem isoOfBijective_hom [CompleteSpace 𝕜] (f : E ⟶ F) (hf : ∀ x, Bijective (fiberMap f x)) :
    (isoOfBijective f hf).hom = f :=
  rfl

/-- An isomorphism from a map of total spaces which is an isomorphism on each fibre. -/
def isoMk [CompleteSpace 𝕜] (T : E.Total → F.Total) (hT : Continuous T)
    (h : ∀ x, LinearEquivAt 𝕜 T x x) (hG : ∀ (g : G) e, T (g • e) = g • T e) : E ≅ F :=
  isoOfBijective (homMk T hT (fun x => (h x).linearAt) hG) fun x =>
    bijective_fiberMap_iff.2 ((h x).congr fun v => total_homMk T hT _ hG ⟨x, v⟩)

@[simp]
theorem total_isoMk_hom [CompleteSpace 𝕜] (T : E.Total → F.Total) (hT : Continuous T)
    (h : ∀ x, LinearEquivAt 𝕜 T x x) (hG : ∀ (g : G) e, T (g • e) = g • T e) (e : E.Total) :
    total (isoMk T hT h hG).hom e = T e :=
  total_homMk T hT _ hG e

@[simp]
theorem total_hom_inv (i : E ≅ F) (e : F.Total) : total i.hom (total i.inv e) = e := by
  rw [← total_comp, i.inv_hom_id, total_id]

@[simp]
theorem total_inv_hom (i : E ≅ F) (e : E.Total) : total i.inv (total i.hom e) = e := by
  rw [← total_comp, i.hom_inv_id, total_id]

theorem linearEquivAt_iso (i : E ≅ F) (x : X) : LinearEquivAt 𝕜 (total i.hom) x x :=
  (linearAt_total i.hom x).linearEquivAt_of_inverse (S := total i.inv) (fun _ => total_inv_hom i _)
    (fun _ => rfl) fun _ => total_hom_inv i _

/-- Isomorphisms are the morphisms which are bijective on each fibre. -/
theorem isIso_iff_bijective [CompleteSpace 𝕜] (f : E ⟶ F) :
    IsIso f ↔ ∀ x, Bijective (fiberMap f x) :=
  ⟨fun _ x => bijective_fiberMap_iff.2 (linearEquivAt_iso (asIso f) x),
    fun h => (isoOfBijective f h).isIso_hom⟩

/-- The homeomorphism of total spaces of an isomorphism. -/
def totalHomeomorph (i : E ≅ F) : E.Total ≃ₜ F.Total where
  toFun := total i.hom
  invFun := total i.inv
  left_inv := total_inv_hom i
  right_inv := total_hom_inv i
  continuous_toFun := continuous_total i.hom
  continuous_invFun := continuous_total i.inv

@[simp]
theorem totalHomeomorph_apply (i : E ≅ F) (e : E.Total) : totalHomeomorph i e = total i.hom e :=
  rfl

end Morphisms

variable (𝕜 G X) in
/-- The functor which forgets the action. -/
def forget : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X ⥤ TopVectorBundle.{u, v, w} 𝕜 X where
  obj E := E.toTopVectorBundle
  map f := Hom.toHom f

/-! ### Pull-backs -/

section Pullback

variable {K : Type t'} [Group K] [TopologicalSpace K] {Y : Type u'} [TopologicalSpace Y]
  [MulAction K Y] [CompleteSpace 𝕜] (φ : K →* G) (hφ : Continuous φ) (f : C(Y, X))
  (hf : ∀ (k : K) (y : Y), f (k • y) = φ k • f y)

/-- Translation by `k ∈ K` on the pull-back `f*E`: `k • (y, e) = (k y, φ(k) e)`. -/
def pullbackSMul (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) (k : K)
    (e : (E.toTopVectorBundle.pullback f).Total) : (E.toTopVectorBundle.pullback f).Total :=
  E.toTopVectorBundle.toPullback f (k • e.proj) (φ k • E.pullbackMap f e) (by
    rw [proj_smul, hf]; rfl)

omit [TopologicalSpace K] in
@[simp]
theorem proj_pullbackSMul (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) (k : K)
    (e : (E.toTopVectorBundle.pullback f).Total) : (E.pullbackSMul φ f hf k e).proj = k • e.proj :=
  rfl

omit [TopologicalSpace K] in
@[simp]
theorem pullbackMap_pullbackSMul (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) (k : K)
    (e : (E.toTopVectorBundle.pullback f).Total) :
    E.pullbackMap f (E.pullbackSMul φ f hf k e) = φ k • E.pullbackMap f e :=
  E.pullbackMap_toPullback f _ _ _

/-- The action of `K` on the pull-back `f*E` along an equivariant map `f : Y → X`, for the action of
`K` on `E` through `φ : K → G`: `k • (y, e) = (k y, φ(k) e)`. -/
abbrev pullbackAction (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) :
    MulAction K (E.toTopVectorBundle.pullback f).Total where
  smul := E.pullbackSMul φ f hf
  one_smul e := by
    change E.pullbackSMul φ f hf 1 e = e
    exact TopVectorBundle.pullback_total_ext (one_smul K e.proj) (by simp)
  mul_smul k l e := by
    change E.pullbackSMul φ f hf (k * l) e =
      E.pullbackSMul φ f hf k (E.pullbackSMul φ f hf l e)
    exact TopVectorBundle.pullback_total_ext (mul_smul k l e.proj) (by simp [mul_smul])

include hφ hf in
theorem pullback_action_spec [ContinuousSMul K Y]
    (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) :
    letI := E.pullbackAction φ f hf
    ContinuousSMul K (E.toTopVectorBundle.pullback f).Total ∧ ∀ (k : K) (y : Y),
      LinearAt 𝕜 (fun e : (E.toTopVectorBundle.pullback f).Total => k • e) y (k • y) := by
  let _ := E.pullbackAction φ f hf
  have hmap : ∀ (k : K) (e : (E.toTopVectorBundle.pullback f).Total),
      E.pullbackMap f (k • e) = φ k • E.pullbackMap f e := fun k e =>
    E.pullbackMap_pullbackSMul φ f hf k e
  refine ⟨⟨TopVectorBundle.continuous_pullback_iff.2 ⟨?_, ?_⟩⟩, fun k y => ?_⟩
  · exact continuous_fst.smul
      ((E.toTopVectorBundle.pullback f).continuous_proj.comp continuous_snd)
  · simp only [hmap]
    exact (hφ.comp continuous_fst).smul ((E.continuous_pullbackMap f).comp continuous_snd)
  · refine TopVectorBundle.linearAt_pullback (fun _ => rfl) ?_
    rw [hf]
    exact ((E.linearAt_smul (φ k) (f y)).comp
      (E.linearEquivAt_pullbackMap f y).linearAt).congr fun v => hmap k _

variable [ContinuousSMul K Y]

/-- **The pull-back** `f*E` of an equivariant vector bundle along an equivariant map `f : Y → X`
(with respect to a continuous homomorphism `φ : K → G`), as a `K`-vector bundle over `Y`. -/
def pullback (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) :
    EquivariantVectorBundle.{u', v, w, t'} 𝕜 K Y where
  toTopVectorBundle := E.toTopVectorBundle.pullback f
  mulAction := E.pullbackAction φ f hf
  continuousSMul := (E.pullback_action_spec φ hφ f hf).1
  linearAt_smul := (E.pullback_action_spec φ hφ f hf).2

variable (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X)

/-- The map of total spaces `f*E → E`. -/
def pullbackTo (e : (E.pullback φ hφ f hf).Total) : E.Total :=
  E.pullbackMap f e

theorem pullbackTo_mk (y : Y) (v : E.Fiber (f y)) :
    E.pullbackTo φ hφ f hf ⟨y, v⟩ = ⟨f y, v⟩ :=
  rfl

@[simp]
theorem proj_pullbackTo (e : (E.pullback φ hφ f hf).Total) :
    (E.pullbackTo φ hφ f hf e).proj = f e.proj :=
  rfl

@[simp]
theorem pullbackTo_smul (k : K) (e : (E.pullback φ hφ f hf).Total) :
    E.pullbackTo φ hφ f hf (k • e) = φ k • E.pullbackTo φ hφ f hf e :=
  E.pullbackMap_pullbackSMul φ f hf k e

theorem continuous_pullbackTo : Continuous (E.pullbackTo φ hφ f hf) :=
  E.continuous_pullbackMap f

theorem linearEquivAt_pullbackTo (y : Y) :
    LinearEquivAt 𝕜 (E.pullbackTo φ hφ f hf) y (f y) :=
  E.linearEquivAt_pullbackMap f y

/-- The point of `f*E` over `y` defined by a point of `E` over `f y`. -/
def toPullback (y : Y) (e : E.Total) (h : e.proj = f y) : (E.pullback φ hφ f hf).Total :=
  E.toTopVectorBundle.toPullback f y e h

@[simp]
theorem proj_toPullback (y : Y) (e : E.Total) (h : e.proj = f y) :
    (E.toPullback φ hφ f hf y e h).proj = y :=
  rfl

@[simp]
theorem pullbackTo_toPullback (y : Y) (e : E.Total) (h : e.proj = f y) :
    E.pullbackTo φ hφ f hf (E.toPullback φ hφ f hf y e h) = e :=
  E.pullbackMap_toPullback f y e h

variable {E φ f}


theorem pullback_ext {e e' : (E.pullback φ hφ f hf).Total} (h : e.proj = e'.proj)
    (h' : E.pullbackTo φ hφ f hf e = E.pullbackTo φ hφ f hf e') : e = e' :=
  TopVectorBundle.pullback_total_ext h h'

theorem continuous_pullback_iff {Z : Type*} [TopologicalSpace Z]
    {T : Z → (E.pullback φ hφ f hf).Total} :
    Continuous T ↔
      Continuous (fun z => (T z).proj) ∧ Continuous fun z => E.pullbackTo φ hφ f hf (T z) :=
  TopVectorBundle.continuous_pullback_iff

theorem linearAt_pullback {Z : Type*} {A : Z → Type*} [∀ z, AddCommGroup (A z)]
    [∀ z, Module 𝕜 (A z)] {T : LinearBundle.Total A → (E.pullback φ hφ f hf).Total} {z : Z} {y : Y}
    (hproj : ∀ v, (T ⟨z, v⟩).proj = y)
    (h : LinearAt 𝕜 (E.pullbackTo φ hφ f hf ∘ T) z (f y)) : LinearAt 𝕜 T z y :=
  TopVectorBundle.linearAt_pullback hproj h

theorem linearEquivAt_pullback {Z : Type*} {A : Z → Type*} [∀ z, AddCommGroup (A z)]
    [∀ z, Module 𝕜 (A z)] {T : LinearBundle.Total A → (E.pullback φ hφ f hf).Total} {z : Z} {y : Y}
    (hproj : ∀ v, (T ⟨z, v⟩).proj = y)
    (h : LinearEquivAt 𝕜 (E.pullbackTo φ hφ f hf ∘ T) z (f y)) : LinearEquivAt 𝕜 T z y :=
  TopVectorBundle.linearEquivAt_pullback hproj h

variable (φ f)

/-- The pull-back functor along an equivariant map `f : Y → X`. -/
def pullbackFunctor :
    EquivariantVectorBundle.{u, v, w, t} 𝕜 G X ⥤ EquivariantVectorBundle.{u', v, w, t'} 𝕜 K Y where
  obj E := E.pullback φ hφ f hf
  map {E F} a :=
    { toHom := TopVectorBundle.Hom.pullback f (Hom.toHom a)
      total_smul := fun k e => pullback_ext hφ hf rfl (by
        rw [pullbackTo_smul]
        change total a (E.pullbackTo φ hφ f hf (k • e)) = φ k • total a (E.pullbackTo φ hφ f hf e)
        rw [pullbackTo_smul, EquivariantVectorBundle.total_smul]) }

@[simp]
theorem pullbackFunctor_obj (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) :
    (pullbackFunctor φ hφ f hf).obj E = E.pullback φ hφ f hf :=
  rfl

theorem pullbackTo_total_map {E F : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X} (a : E ⟶ F)
    (e : (E.pullback φ hφ f hf).Total) :
    F.pullbackTo φ hφ f hf (total ((pullbackFunctor φ hφ f hf).map a) e) =
      total a (E.pullbackTo φ hφ f hf e) :=
  rfl

variable {φ f} in
/-- **Bundle maps are pull-backs**: if `T : F → E` is a continuous map over the equivariant map
`f : Y → X`, equivariant with respect to `φ : K → G`, which is an isomorphism on each fibre, then
`F ≅ f*E`. -/
def isoPullback {F : EquivariantVectorBundle.{u', v, w, t'} 𝕜 K Y}
    {E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X} (T : F.Total → E.Total) (hT : Continuous T)
    (h : ∀ y, LinearEquivAt 𝕜 T y (f y)) (hG : ∀ (k : K) (e : F.Total), T (k • e) = φ k • T e) :
    F ≅ E.pullback φ hφ f hf :=
  isoMk (fun e => E.toPullback φ hφ f hf e.proj (T e) (h e.proj).linearAt.proj)
    ((continuous_pullback_iff hφ hf).2 ⟨F.continuous_proj, by simpa using hT⟩)
    (fun y => linearEquivAt_pullback hφ hf (fun _ => rfl)
      ((h y).congr fun _ => E.pullbackTo_toPullback ..))
    fun k e => pullback_ext hφ hf (F.proj_smul k e) (by simp [hG])

variable {φ f} in
@[simp]
theorem pullbackTo_total_isoPullback {F : EquivariantVectorBundle.{u', v, w, t'} 𝕜 K Y}
    {E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X} (T : F.Total → E.Total) (hT : Continuous T)
    (h : ∀ y, LinearEquivAt 𝕜 T y (f y)) (hG : ∀ (k : K) (e : F.Total), T (k • e) = φ k • T e)
    (e : F.Total) :
    E.pullbackTo φ hφ f hf (total (isoPullback hφ hf T hT h hG).hom e) = T e := by
  rw [isoPullback, total_isoMk_hom, pullbackTo_toPullback]

end Pullback

/-! ### Trivial bundles -/

section Trivial

variable (𝕜 X) (V : Type v) [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]
  [CompleteSpace 𝕜] [ContinuousSMul G X] [DistribMulAction G V] [SMulCommClass G 𝕜 V]
  [ContinuousSMul G V]

variable (G) in
/-- **The trivial bundle** `X × V` of a finite-dimensional representation `V` of `G`, with the
diagonal action (tom Dieck, *Transformation Groups*, p. 67). -/
def trivial : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X where
  toTopVectorBundle := .product 𝕜 X V
  mulAction :=
    { smul := fun g e => ⟨g • e.proj, (g • (show V from e.2) : V)⟩
      one_smul := fun e => (TopVectorBundle.productHomeomorph 𝕜 X V).injective
        (Prod.ext (one_smul G e.proj) (one_smul G (show V from e.2)))
      mul_smul := fun g h e => (TopVectorBundle.productHomeomorph 𝕜 X V).injective
        (Prod.ext (mul_smul g h e.proj) (mul_smul g h (show V from e.2))) }
  continuousSMul := by
    refine @ContinuousSMul.mk _ _ (_) _ _ ?_
    rw [(TopVectorBundle.productHomeomorph 𝕜 X V).isInducing.continuous_iff]
    have h := (TopVectorBundle.productHomeomorph 𝕜 X V).continuous.comp
      (continuous_snd (X := G))
    exact (continuous_fst.smul (continuous_fst.comp h)).prodMk
      (continuous_fst.smul (continuous_snd.comp h))
  linearAt_smul g x := ⟨DistribMulAction.toModuleEnd 𝕜 V g, fun _ => rfl⟩

/-- The total space of the trivial bundle is `X × V`. -/
def trivialHomeomorph : (trivial 𝕜 G X V).Total ≃ₜ X × V :=
  TopVectorBundle.productHomeomorph 𝕜 X V

@[simp]
theorem trivialHomeomorph_mk (x : X) (v : V) : trivialHomeomorph 𝕜 X V (G := G) ⟨x, v⟩ = (x, v) :=
  rfl

theorem trivialHomeomorph_smul (g : G) (e : (trivial 𝕜 G X V).Total) :
    trivialHomeomorph 𝕜 X V (g • e) = g • trivialHomeomorph 𝕜 X V e :=
  rfl

end Trivial

end EquivariantVectorBundle

end TopComb
