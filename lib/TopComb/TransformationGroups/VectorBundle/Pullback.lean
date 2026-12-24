module

public import TopComb.TransformationGroups.VectorBundle.Basic
public import Mathlib.CategoryTheory.Functor.Basic

/-!
# Pull-backs of vector bundles and product bundles

The pull-back `f*E` of a vector bundle `E` over `X` along a continuous map `f : Y → X`
(`TopVectorBundle.pullback`): its fibre over `y` is the fibre of `E` over `f y`, and its total
space is topologized as a subspace of `Y × E` (`TopVectorBundle.isEmbedding_pullback`). The product
bundle `X × V` with fibre a finite-dimensional vector space `V` is `TopVectorBundle.product`.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology CategoryTheory Function

namespace TopComb

universe u u' v v' w

open LinearBundle

namespace TopVectorBundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X] {Y : Type u'}
  [TopologicalSpace Y]

/-! ### Pull-backs -/

section Pullback

variable (E : TopVectorBundle.{u, v, w} 𝕜 X)

section

variable (f : Y → X)

/-- The map `f*E → E` over `f`. -/
def pullbackLift (e : LinearBundle.Total fun y => E.Fiber (f y)) : E.Total :=
  ⟨f e.proj, e.2⟩

/-- The point of `f*E` over `y` defined by a point of `E` over `f y`. -/
def pullbackMk (y : Y) (e : E.Total) (h : e.proj = f y) :
    LinearBundle.Total fun y => E.Fiber (f y) :=
  ⟨y, h ▸ e.2⟩

omit [TopologicalSpace Y] in
theorem proj_pullbackMk (y : Y) (e : E.Total) (h : e.proj = f y) :
    (E.pullbackMk f y e h).proj = y :=
  rfl

omit [TopologicalSpace Y] in
@[simp]
theorem pullbackLift_pullbackMk (y : Y) (e : E.Total) (h : e.proj = f y) :
    E.pullbackLift f (E.pullbackMk f y e h) = e := by
  obtain ⟨x, v⟩ := e
  obtain rfl : x = f y := h
  rfl

variable {E f} in
omit [TopologicalSpace Y] in
theorem pullback_ext {e e' : LinearBundle.Total fun y => E.Fiber (f y)} (h : e.proj = e'.proj)
    (h' : E.pullbackLift f e = E.pullbackLift f e') : e = e' := by
  obtain ⟨y, v⟩ := e
  obtain ⟨y', v'⟩ := e'
  obtain rfl : y = y' := h
  have : v = v' := TotalSpace.mk_injective (F := Unit) (f y) h'
  rw [this]

end

variable (f : C(Y, X))

/-- The topology of the total space of `f*E`, as a subspace of `Y × E`. -/
abbrev pullbackTopology : TopologicalSpace (LinearBundle.Total fun y => E.Fiber (f y)) :=
  .induced (fun e => (e.proj, E.pullbackLift f e)) inferInstance

theorem pullback_trivialization [CompleteSpace 𝕜] (y : Y) :
    letI := E.pullbackTopology f
    ∃ (n : ℕ) (e : Trivialization (Fin n → 𝕜) (π Unit fun y => E.Fiber (f y))), y ∈ e.baseSet ∧
      ∀ z ∈ e.baseSet, IsLinearMap 𝕜 fun v : E.Fiber (f z) => (e ⟨z, v⟩).2 := by
  classical
  let _ := E.pullbackTopology f
  have hind : IsInducing fun e : LinearBundle.Total fun y => E.Fiber (f y) =>
    (e.proj, E.pullbackLift f e) := ⟨rfl⟩
  have hc := hind.continuous
  let S : Y × E.Total → LinearBundle.Total fun y => E.Fiber (f y) := fun p =>
    if h : p.2.proj = f p.1 then E.pullbackMk f p.1 p.2 h else ⟨p.1, 0⟩
  have hS : ∀ p : Y × E.Total, p.2.proj = f p.1 →
      ((S p).proj, E.pullbackLift f (S p)) = p := fun p hp => by
    simp only [S, hp, dite_true, pullbackLift_pullbackMk, proj_pullbackMk]
  refine exists_trivialization_of_model (continuous_fst.comp hc) E isOpen_univ
    f.continuous.continuousOn (T := E.pullbackLift f) (continuous_snd.comp hc).continuousOn
    (S := S) ?_ (fun z _ => ⟨.refl 𝕜 _, fun v => rfl, fun w => ?_⟩) (mem_univ y)
  · rw [hind.continuousOn_iff]
    exact continuousOn_id.congr fun p hp => hS p hp.2
  · have h := hS (z, ⟨f z, w⟩) rfl
    exact pullback_ext (congrArg Prod.fst h) (congrArg Prod.snd h)

variable [CompleteSpace 𝕜]

/-- **The pull-back** `f*E` of a vector bundle `E` over `X` along `f : Y → X`. -/
def pullback : TopVectorBundle.{u', v, w} 𝕜 Y where
  Fiber y := E.Fiber (f y)
  topologicalSpace := E.pullbackTopology f
  exists_trivialization := E.pullback_trivialization f

/-- The bundle map `f*E → E` over `f`. -/
def pullbackMap (e : (E.pullback f).Total) : E.Total :=
  E.pullbackLift f e

@[simp]
theorem pullbackMap_mk (y : Y) (v : E.Fiber (f y)) : E.pullbackMap f ⟨y, v⟩ = ⟨f y, v⟩ :=
  rfl

theorem proj_pullbackMap (e : (E.pullback f).Total) : (E.pullbackMap f e).proj = f e.proj :=
  rfl

/-- The point of `f*E` over `y` defined by a point of `E` over `f y`. -/
def toPullback (y : Y) (e : E.Total) (h : e.proj = f y) : (E.pullback f).Total :=
  E.pullbackMk f y e h

@[simp]
theorem proj_toPullback (y : Y) (e : E.Total) (h : e.proj = f y) :
    (E.toPullback f y e h).proj = y :=
  rfl

@[simp]
theorem pullbackMap_toPullback (y : Y) (e : E.Total) (h : e.proj = f y) :
    E.pullbackMap f (E.toPullback f y e h) = e :=
  E.pullbackLift_pullbackMk f y e h

/-- The total space of `f*E` is the subspace `{(y, e) | f y = p e}` of `Y × E`. -/
theorem isEmbedding_pullback :
    IsEmbedding fun e : (E.pullback f).Total => (e.proj, E.pullbackMap f e) :=
  ⟨⟨rfl⟩, fun _ _ h => pullback_ext (E := E) (f := f) (congrArg Prod.fst h) (congrArg Prod.snd h)⟩

theorem range_pullback :
    range (fun e : (E.pullback f).Total => (e.proj, E.pullbackMap f e)) =
      {p | p.2.proj = f p.1} := by
  ext p
  constructor
  · rintro ⟨e, rfl⟩
    rfl
  · intro hp
    exact ⟨E.pullbackMk f p.1 p.2 hp, Prod.ext rfl (E.pullbackLift_pullbackMk f p.1 p.2 hp)⟩

theorem continuous_pullbackMap : Continuous (E.pullbackMap f) :=
  continuous_snd.comp (E.isEmbedding_pullback f).continuous

theorem linearEquivAt_pullbackMap (y : Y) : LinearEquivAt 𝕜 (E.pullbackMap f) y (f y) :=
  ⟨.refl 𝕜 _, fun _ => rfl⟩

variable {E f}

theorem pullback_total_ext {e e' : (E.pullback f).Total} (h : e.proj = e'.proj)
    (h' : E.pullbackMap f e = E.pullbackMap f e') : e = e' :=
  pullback_ext (E := E) (f := f) h h'

theorem continuous_pullback_iff {Z : Type*} [TopologicalSpace Z] {T : Z → (E.pullback f).Total} :
    Continuous T ↔ Continuous (fun z => (T z).proj) ∧ Continuous fun z => E.pullbackMap f (T z) :=
  (E.isEmbedding_pullback f).continuous_iff.trans continuous_prodMk

/-- A map of total spaces which covers `f` and is linear on the fibres factors through `f*E`. -/
theorem linearAt_pullback {Z : Type*} {A : Z → Type*} [∀ z, AddCommGroup (A z)]
    [∀ z, Module 𝕜 (A z)] {T : LinearBundle.Total A → (E.pullback f).Total} {z : Z} {y : Y}
    (hproj : ∀ v, (T ⟨z, v⟩).proj = y) (h : LinearAt 𝕜 (E.pullbackMap f ∘ T) z (f y)) :
    LinearAt 𝕜 T z y := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L, fun v => pullback_total_ext (hproj v) (hL v)⟩

theorem linearEquivAt_pullback {Z : Type*} {A : Z → Type*} [∀ z, AddCommGroup (A z)]
    [∀ z, Module 𝕜 (A z)] {T : LinearBundle.Total A → (E.pullback f).Total} {z : Z} {y : Y}
    (hproj : ∀ v, (T ⟨z, v⟩).proj = y) (h : LinearEquivAt 𝕜 (E.pullbackMap f ∘ T) z (f y)) :
    LinearEquivAt 𝕜 T z y := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L, fun v => pullback_total_ext (hproj v) (hL v)⟩

variable (f) in
/-- The pull-back of a bundle map. -/
def Hom.pullback {E : TopVectorBundle.{u, v, w} 𝕜 X} {F : TopVectorBundle.{u, v', w} 𝕜 X}
    (φ : Hom E F) : Hom (E.pullback f) (F.pullback f) where
  app y := φ.app (f y)
  continuous_total := by
    rw [continuous_pullback_iff]
    exact ⟨(E.pullback f).continuous_proj, φ.continuous.comp (E.continuous_pullbackMap f)⟩

@[simp]
theorem pullbackMap_total {E : TopVectorBundle.{u, v, w} 𝕜 X} {F : TopVectorBundle.{u, v', w} 𝕜 X}
    (φ : Hom E F) (e : (E.pullback f).Total) :
    F.pullbackMap f ((φ.pullback f).total e) = φ.total (E.pullbackMap f e) :=
  rfl

variable (𝕜 f) in
/-- The pull-back functor. -/
@[simps]
def pullbackFunctor : TopVectorBundle.{u, v, w} 𝕜 X ⥤ TopVectorBundle.{u', v, w} 𝕜 Y where
  obj E := E.pullback f
  map φ := Hom.pullback f φ

end Pullback

/-! ### Product bundles -/

section Product

variable (𝕜 X) (V : Type v) [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]
  [CompleteSpace 𝕜]

/-- The product bundle `X × V`. -/
def product : TopVectorBundle.{u, v, w} 𝕜 X where
  Fiber _ := V
  topologicalSpace := .induced (fun e => (e.proj, e.2)) (inferInstanceAs (TopologicalSpace (X × V)))
  exists_trivialization x := by
    let _ : TopologicalSpace (LinearBundle.Total fun _ : X => V) :=
      .induced (fun e => (e.proj, e.2)) (inferInstanceAs (TopologicalSpace (X × V)))
    have hind : IsInducing fun e : LinearBundle.Total fun _ : X => V => (e.proj, e.2) := ⟨rfl⟩
    let φ : LocalFrame 𝕜 (fun _ : X => V) V :=
      { base := univ
        isOpen_base := isOpen_univ
        coord _ := .id
        frame _ := .id
        frame_coord _ _ _ := rfl
        coord_frame _ _ _ := rfl
        continuousOn_coord := (continuous_snd.comp hind.continuous).continuousOn
        continuousOn_frame := by
          have : Continuous fun q : X × V => (⟨q.1, q.2⟩ : LinearBundle.Total fun _ : X => V) :=
            hind.continuous_iff.2 (by exact continuous_id)
          exact this.continuousOn }
    exact φ.exists_trivialization (continuous_fst.comp hind.continuous) (mem_univ x)

/-- The total space of the product bundle is `X × V`. -/
def productHomeomorph : (product 𝕜 X V).Total ≃ₜ X × V where
  toFun e := (e.proj, e.2)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

@[simp]
theorem productHomeomorph_apply (x : X) (v : V) : productHomeomorph 𝕜 X V ⟨x, v⟩ = (x, v) :=
  rfl

@[simp]
theorem productHomeomorph_symm_apply (p : X × V) :
    (productHomeomorph 𝕜 X V).symm p = ⟨p.1, p.2⟩ :=
  rfl

end Product

end TopVectorBundle

end TopComb
