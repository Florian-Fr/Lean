/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.TransformationGroups.BundleExercises.TwistedFamilies
public import TopComb.TransformationGroups.VectorBundle.LocalObject

/-!
# The vector bundle associated with an equivariant principal bundle

Let `p : X → B` be a `(Γ, K)`-bundle, that is, a principal `K`-bundle with a commuting action of
`Γ`, and let `ρ` be a finite-dimensional representation of `K` on `V`. The associated `Γ`-vector
bundle `X ×_K V → B` (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, Section I.9) is
`IsTwistedBundle.vectorBundle`. Its fibre over `b` is the vector space of the maps
`f : p⁻¹(b) → V` with `f(k x) = ρ(k) f(x)`; the point `[x, v]` is the map with `f(x) = v`.

* `associatedPoint p ρ (x, v)`: the point `[x, v]`;
* `isOpenQuotientMap_associatedPoint`: the total space is the orbit space of `X × V`;
* `IsTwistedBundle.exists_vectorPoint_equiv`: `v ↦ [x, v]` is a linear isomorphism of `V`
  with the fibre over `p x`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Bundle

namespace TopComb

open LinearBundle

universe u u' v w t

section Fibres

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] {K : Type*} [Group K] {X : Type u}
  [MulAction K X] {B : Type u'} (p : X → B) {V : Type v} [AddCommGroup V] [Module 𝕜 V]
  (ρ : Representation 𝕜 K V)

/-- The fibre over `b` of the vector bundle `X ×_K V`: the maps `f : p⁻¹(b) → V` with
`f(k x) = ρ(k) f(x)`. -/
def associatedFiber (b : B) : Submodule 𝕜 ({x : X // p x = b} → V) where
  carrier := {f | ∀ (k : K) (x y : {x : X // p x = b}), (y : X) = k • (x : X) → f y = ρ k (f x)}
  add_mem' hf hg k x y h := by
    simp only [Pi.add_apply, hf k x y h, hg k x y h, map_add]
  zero_mem' k x y _ := by simp
  smul_mem' c f hf k x y h := by
    simp only [Pi.smul_apply, hf k x y h, map_smul]

variable {p ρ}

/-- An element of a fibre is determined by its value at one point. -/
theorem associatedFiber_ext (hp : ∀ x y, p x = p y → ∃ k : K, k • x = y) {b : B}
    {f f' : associatedFiber p ρ b} (x : {x : X // p x = b}) (h : f.1 x = f'.1 x) : f = f' := by
  refine Subtype.ext (funext fun y => ?_)
  obtain ⟨k, hk⟩ := hp x y (x.2.trans y.2.symm)
  rw [f.2 k x y hk.symm, f'.2 k x y hk.symm, h]

variable (p ρ)

open scoped Classical in
/-- The element of the fibre over `p x` with value `v` at `x`. -/
def associatedVector (x : X) (v : V) : associatedFiber p ρ (p x) :=
  if h : (∀ x y, p x = p y → ∃ k : K, k • x = y) ∧ ∀ (k : K) (x : X), k • x = x → k = 1 then
    ⟨fun y => ρ (h.1 x y y.2.symm).choose v, fun k y z hyz => by
      have h1 : (h.1 x z z.2.symm).choose = k * (h.1 x y y.2.symm).choose := by
        rw [eq_comm, ← inv_mul_eq_one]
        refine h.2 _ x ?_
        rw [mul_smul, inv_smul_eq_iff, mul_smul, (h.1 x y y.2.symm).choose_spec, ← hyz,
          (h.1 x z z.2.symm).choose_spec]
      change ρ (h.1 x z z.2.symm).choose v = _
      rw [h1, map_mul]
      rfl⟩ else 0

/-- The point `[x, v]` of `X ×_K V`. -/
def associatedPoint (q : X × V) : Total fun b => associatedFiber p ρ b :=
  ⟨p q.1, associatedVector p ρ q.1 q.2⟩

/-- The topology of the total space, coinduced from `X × V`. -/
instance [TopologicalSpace X] [TopologicalSpace V] :
    TopologicalSpace (Total fun b => associatedFiber p ρ b) :=
  .coinduced (associatedPoint p ρ) inferInstance

@[simp]
theorem proj_associatedPoint (q : X × V) : (associatedPoint p ρ q).proj = p q.1 :=
  rfl

theorem continuous_associatedPoint [TopologicalSpace X] [TopologicalSpace V] :
    Continuous (associatedPoint p ρ) :=
  continuous_coinduced_rng

end Fibres

section Bundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] {K : Type*} [Group K] [TopologicalSpace K]
  {X : Type u} [TopologicalSpace X] [MulAction K X] {B : Type u'} [TopologicalSpace B]
  {p : X → B} {V : Type v} [AddCommGroup V] [Module 𝕜 V] (ρ : Representation 𝕜 K V)
  (h : HasEquivariantCharts K p)

include h

namespace HasEquivariantCharts

/-- The value of `[x, v]` at `k x` is `ρ(k) v`. -/
theorem associatedVector_apply (x : X) (v : V) (k : K) (y : {y : X // p y = p x})
    (hy : (y : X) = k • x) : (associatedVector p ρ x v).1 y = ρ k v := by
  have h0 : (∀ x y, p x = p y → ∃ k : K, k • x = y) ∧ ∀ (k : K) (x : X), k • x = x → k = 1 :=
    ⟨fun _ _ => h.exists_smul_eq, fun _ _ => h.eq_one_of_smul_eq⟩
  have h1 : (h0.1 x y y.2.symm).choose = k := by
    rw [eq_comm, ← inv_mul_eq_one]
    refine h0.2 _ x ?_
    rw [mul_smul, inv_smul_eq_iff, (h0.1 x y y.2.symm).choose_spec, hy]
  rw [associatedVector, dite_eq_left h0]
  change ρ (h0.1 x y y.2.symm).choose v = _
  rw [h1]

theorem associatedVector_self (x : X) (v : V) : (associatedVector p ρ x v).1 ⟨x, rfl⟩ = v := by
  rw [h.associatedVector_apply ρ x v 1 _ (one_smul K x).symm, map_one]
  rfl

/-- Every point is of the form `[x, v]`, for any `x` over its projection. -/
theorem associatedPoint_value (e : Total fun b => associatedFiber p ρ b) (x : X)
    (hx : p x = e.proj) : associatedPoint p ρ (x, e.2.1 ⟨x, hx⟩) = e := by
  obtain ⟨b, f⟩ := e
  revert hx
  intro (hx : p x = b)
  subst hx
  refine congrArg (TotalSpace.mk (p x)) ?_
  exact associatedFiber_ext (fun _ _ => h.exists_smul_eq) ⟨x, rfl⟩ (h.associatedVector_self ρ x _)

theorem surjective_associatedPoint : Function.Surjective (associatedPoint p ρ) := fun e =>
  let ⟨x, hx⟩ := h.surjective e.proj
  ⟨_, h.associatedPoint_value ρ e x hx⟩

/-- `[k x, ρ(k) v] = [x, v]`. -/
theorem associatedPoint_smul (k : K) (x : X) (v : V) :
    associatedPoint p ρ (k • x, ρ k v) = associatedPoint p ρ (x, v) := by
  have h1 := h.associatedPoint_value ρ (associatedPoint p ρ (x, v)) (k • x) (h.proj_smul k x)
  rwa [show (associatedPoint p ρ (x, v)).2.1 ⟨k • x, h.proj_smul k x⟩ = ρ k v from
    h.associatedVector_apply ρ x v k ⟨k • x, h.proj_smul k x⟩ rfl] at h1

theorem associatedPoint_eq_iff {x y : X} {v w : V} :
    associatedPoint p ρ (x, v) = associatedPoint p ρ (y, w) ↔ ∃ k : K, k • x = y ∧ ρ k v = w := by
  constructor
  · intro he
    obtain ⟨k, rfl⟩ := h.exists_smul_eq (congrArg TotalSpace.proj he)
    refine ⟨k, rfl, ?_⟩
    rw [← h.associatedPoint_smul ρ k] at he
    have h1 := TotalSpace.mk_injective (F := Unit) _ he
    rw [← h.associatedVector_self ρ (k • x) (ρ k v), ← h.associatedVector_self ρ (k • x) w]
    exact congrFun (congrArg Subtype.val h1) _
  · rintro ⟨k, rfl, rfl⟩
    exact (h.associatedPoint_smul ρ k x v).symm

/-- The map `v ↦ [x, v]` is a linear isomorphism of `V` with the fibre over `p x`. -/
theorem exists_fiberEquiv (x : X) : ∃ L : V ≃ₗ[𝕜] associatedFiber p ρ (p x),
    ∀ v, associatedPoint p ρ (x, v) = ⟨p x, L v⟩ := by
  let M : associatedFiber p ρ (p x) →ₗ[𝕜] V :=
    { toFun := fun f => f.1 ⟨x, rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hM : Function.Bijective M := by
    refine ⟨fun f f' hf => associatedFiber_ext (fun _ _ => h.exists_smul_eq) ⟨x, rfl⟩ hf,
      fun v => ⟨associatedVector p ρ x v, h.associatedVector_self ρ x v⟩⟩
  refine ⟨(LinearEquiv.ofBijective M hM).symm, fun v => ?_⟩
  refine congrArg (TotalSpace.mk (p x)) ?_
  refine ((LinearEquiv.ofBijective M hM).symm_apply_eq.2 ?_).symm
  exact (h.associatedVector_self ρ x v).symm

variable [TopologicalSpace V]

section Quotient

variable [ContinuousSMul K X] (hρ : Continuous fun q : K × V => ρ q.1 q.2)
include hρ

/-- The total space of `X ×_K V` is an open quotient of `X × V`. -/
theorem isOpenQuotientMap_associatedPoint : IsOpenQuotientMap (associatedPoint p ρ) := by
  refine ⟨h.surjective_associatedPoint ρ, continuous_coinduced_rng, fun U hU => ?_⟩
  rw [isOpen_coinduced]
  have h1 : associatedPoint p ρ ⁻¹' (associatedPoint p ρ '' U) =
      ⋃ k : K, (fun q : X × V => (k • q.1, ρ k q.2)) ⁻¹' U := by
    ext ⟨x, v⟩
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨⟨y, w⟩, hU', he⟩
      obtain ⟨k, rfl, rfl⟩ := (h.associatedPoint_eq_iff ρ).1 he.symm
      exact ⟨k, hU'⟩
    · rintro ⟨k, hk⟩
      exact ⟨_, hk, h.associatedPoint_smul ρ k x v⟩
  rw [h1]
  refine isOpen_iUnion fun k => hU.preimage ?_
  exact ((continuous_const_smul k).comp continuous_fst).prodMk
    (hρ.comp (continuous_const.prodMk continuous_snd))

omit hρ [ContinuousSMul K X] in
theorem continuous_proj_associated :
    Continuous (π Unit fun b => associatedFiber p ρ b) :=
  continuous_coinduced_dom.2 (h.continuous_proj.comp continuous_fst)

variable [IsTopologicalGroup K]

open scoped Classical in
/-- The local frames of `X ×_K V` given by the charts of the principal bundle. -/
theorem exists_localFrame_associated (b : B) :
    ∃ φ : LocalFrame 𝕜 (fun b => associatedFiber p ρ b) V, b ∈ φ.base := by
  obtain ⟨φ, hφ, hb⟩ := h.exists_chart b
  let s : φ.base → X := fun u => φ (1, u)
  have hs (u : φ.base) : p (s u) = u := φ.proj_apply _
  have hsc : Continuous s := continuous_subtype_val.comp
    (φ.toHomeomorph.continuous.comp (Continuous.prodMk_right 1))
  let c : Total (fun b => associatedFiber p ρ b) → V := fun e =>
    if he : e.proj ∈ φ.base then e.2.1 ⟨s ⟨e.proj, he⟩, hs _⟩ else 0
  let d : B × V → Total fun b => associatedFiber p ρ b := fun q =>
    if hq : q.1 ∈ φ.base then associatedPoint p ρ (s ⟨q.1, hq⟩, q.2) else ⟨q.1, 0⟩
  refine ⟨.ofMaps φ.isOpen_base c d ?_ ?_ fun x hx => ?_, hb⟩
  · have ho := φ.isOpen_base.preimage (h.continuous_proj_associated ρ)
    refine ho.continuousOn_iff.2 fun e he => ?_
    obtain ⟨⟨x, v⟩, rfl⟩ := h.surjective_associatedPoint ρ e
    rw [(h.isOpenQuotientMap_associatedPoint ρ hρ).continuousAt_comp_iff.symm]
    have hU : IsOpen {q : X × V | p q.1 ∈ φ.base} :=
      φ.isOpen_base.preimage (h.continuous_proj.comp continuous_fst)
    refine ContinuousOn.continuousAt (s := {q : X × V | p q.1 ∈ φ.base}) ?_ (hU.mem_nhds he)
    rw [continuousOn_iff_continuous_domRestrict]
    let τ : {q : X × V | p q.1 ∈ φ.base} → translationDomain K X := fun q =>
      ⟨(q.1.1, s ⟨p q.1.1, q.2⟩), h.exists_smul_eq (hs ⟨p q.1.1, q.2⟩).symm⟩
    have hτ : Continuous τ := by
      refine Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
        (hsc.comp (Continuous.subtype_mk ?_ _))) _
      exact h.continuous_proj.comp (continuous_fst.comp continuous_subtype_val)
    have h2 := hρ.comp ((h.continuous_translationFunction.comp hτ).prodMk
      (continuous_snd.comp (continuous_subtype_val (p := fun q : X × V => p q.1 ∈ φ.base))))
    refine h2.congr fun q => ?_
    have hq : (associatedPoint p ρ q.1).proj ∈ φ.base := q.2
    refine Eq.trans ?_ (dite_eq_left hq).symm
    exact (h.associatedVector_apply ρ q.1.1 q.1.2 _ _ (translationFunction_smul (τ q)).symm).symm
  · rw [continuousOn_iff_continuous_domRestrict]
    have h2 := (continuous_associatedPoint p ρ).comp
      ((hsc.comp (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val)
        fun q : (φ.base ×ˢ univ : Set (B × V)) => q.2.1)).prodMk
          (continuous_snd.comp continuous_subtype_val))
    refine h2.congr fun q => ?_
    change _ = dite _ _ _
    rw [dite_eq_left q.2.1]
    rfl
  · obtain ⟨L, hL⟩ := h.exists_fiberEquiv ρ (s ⟨x, hx⟩)
    have hsx : p (s ⟨x, hx⟩) = x := hs _
    have hd (w : V) : d (x, w) = associatedPoint p ρ (s ⟨x, hx⟩, w) := dite_eq_left hx
    have hc (f : associatedFiber p ρ x) : c ⟨x, f⟩ = f.1 ⟨s ⟨x, hx⟩, hsx⟩ := dite_eq_left hx
    simp only [hc, hd]
    generalize s ⟨x, hx⟩ = y at hsx L hL
    subst hsx
    refine ⟨L.symm, fun f => ?_, hL⟩
    have h3 : associatedVector p ρ y (L.symm f) = L (L.symm f) :=
      TotalSpace.mk_injective (F := Unit) (E := fun b => associatedFiber p ρ b) _ (hL (L.symm f))
    rw [L.apply_symm_apply] at h3
    exact (congrArg (fun e : associatedFiber p ρ (p y) => e.1 ⟨y, rfl⟩) h3).symm.trans
      (h.associatedVector_self ρ y _)

end Quotient

end HasEquivariantCharts

end Bundle

namespace IsTwistedBundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {Γ : Type t} [Group Γ]
  [TopologicalSpace Γ] {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  {X : Type u} [TopologicalSpace X] [MulAction K X] [MulAction Γ X] {B : Type u'}
  [TopologicalSpace B] [MulAction Γ B] {p : X → B} {V : Type v} [AddCommGroup V] [Module 𝕜 V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V]
  [FiniteDimensional 𝕜 V] (h : IsTwistedBundle (1 : Γ →* MulAut K) p) (ρ : Representation 𝕜 K V)

omit [CompleteSpace 𝕜] [IsTopologicalGroup K] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V] in
include h in
theorem associatedPoint_smul_congr (γ : Γ) {x y : X} {v w : V}
    (he : associatedPoint p ρ (x, v) = associatedPoint p ρ (y, w)) :
    associatedPoint p ρ (γ • x, v) = associatedPoint p ρ (γ • y, w) := by
  obtain ⟨k, rfl, rfl⟩ := (h.principal.associatedPoint_eq_iff ρ).1 he
  exact (h.principal.associatedPoint_eq_iff ρ).2 ⟨k, (h.twist γ k x).symm, rfl⟩

/-- The action `γ [x, v] = [γ x, v]` on the total space. -/
abbrev associatedAction : MulAction Γ (Total fun b => associatedFiber p ρ b) :=
  letI : SMul Γ (Total fun b => associatedFiber p ρ b) := ⟨fun γ e =>
    associatedPoint p ρ (γ • (h.principal.surjective_associatedPoint ρ e).choose.1,
      (h.principal.surjective_associatedPoint ρ e).choose.2)⟩
  have hs (γ : Γ) (x : X) (v : V) :
      γ • associatedPoint p ρ (x, v) = associatedPoint p ρ (γ • x, v) :=
    h.associatedPoint_smul_congr ρ γ
      (h.principal.surjective_associatedPoint ρ (associatedPoint p ρ (x, v))).choose_spec
  { one_smul := fun e => by
      obtain ⟨⟨x, v⟩, rfl⟩ := h.principal.surjective_associatedPoint ρ e
      rw [hs, one_smul]
    mul_smul := fun γ δ e => by
      obtain ⟨⟨x, v⟩, rfl⟩ := h.principal.surjective_associatedPoint ρ e
      rw [hs, hs, hs, mul_smul] }

omit [CompleteSpace 𝕜] [IsTopologicalGroup K] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V] in
theorem associatedAction_smul (γ : Γ) (x : X) (v : V) :
    letI := h.associatedAction ρ
    γ • associatedPoint p ρ (x, v) = associatedPoint p ρ (γ • x, v) :=
  h.associatedPoint_smul_congr ρ γ
    (h.principal.surjective_associatedPoint ρ (associatedPoint p ρ (x, v))).choose_spec

variable (hρ : Continuous fun q : K × V => ρ q.1 q.2)

/-- **The associated vector bundle** `X ×_K V → B` of a `(Γ, K)`-bundle `X → B` and a
finite-dimensional representation `V` of `K`, a `Γ`-vector bundle with `γ [x, v] = [γ x, v]`. -/
def vectorBundle : EquivariantVectorBundle.{u', max u v, w, t} 𝕜 Γ B where
  Fiber b := associatedFiber p ρ b
  topologicalSpace := inferInstance
  exists_trivialization b := by
    have := h.continuous_fiber
    obtain ⟨φ, hb⟩ := h.principal.exists_localFrame_associated ρ hρ b
    exact φ.exists_trivialization (h.principal.continuous_proj_associated ρ) hb
  mulAction := h.associatedAction ρ
  continuousSMul := by
    let := h.associatedAction ρ
    have := h.continuous_fiber
    have := h.continuous_total
    refine ⟨((IsOpenQuotientMap.id (X := Γ)).prodMap
      (h.principal.isOpenQuotientMap_associatedPoint ρ hρ)).isQuotientMap.continuous_iff.2 ?_⟩
    have h1 : Continuous fun q : Γ × (X × V) => associatedPoint p ρ (q.1 • q.2.1, q.2.2) :=
      (continuous_associatedPoint p ρ).comp
        ((continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))
    exact h1.congr fun q => (h.associatedAction_smul ρ q.1 q.2.1 q.2.2).symm
  linearAt_smul γ b := by
    let := h.associatedAction ρ
    obtain ⟨x, rfl⟩ := h.principal.surjective b
    obtain ⟨L, hL⟩ := h.principal.exists_fiberEquiv ρ x
    obtain ⟨M, hM⟩ := h.principal.exists_fiberEquiv ρ (γ • x)
    rw [← h.proj_smul]
    refine ⟨(L.symm.trans M).toLinearMap, fun v => ?_⟩
    have h1 := hL (L.symm v)
    rw [L.apply_symm_apply] at h1
    change γ • (⟨p x, v⟩ : Total fun b => associatedFiber p ρ b) = _
    rw [← h1, h.associatedAction_smul]
    exact hM _

/-- The point `[x, v]` of the associated vector bundle. -/
def vectorPoint (x : X) (v : V) : (h.vectorBundle ρ hρ).Total :=
  associatedPoint p ρ (x, v)

@[simp]
theorem proj_vectorPoint (x : X) (v : V) : (h.vectorPoint ρ hρ x v).proj = p x :=
  rfl

theorem smul_vectorPoint (γ : Γ) (x : X) (v : V) :
    γ • h.vectorPoint ρ hρ x v = h.vectorPoint ρ hρ (γ • x) v :=
  h.associatedAction_smul ρ γ x v

theorem vectorPoint_smul (k : K) (x : X) (v : V) :
    h.vectorPoint ρ hρ (k • x) (ρ k v) = h.vectorPoint ρ hρ x v :=
  h.principal.associatedPoint_smul ρ k x v

theorem isOpenQuotientMap_vectorPoint :
    IsOpenQuotientMap fun q : X × V => h.vectorPoint ρ hρ q.1 q.2 :=
  have := h.continuous_fiber
  h.principal.isOpenQuotientMap_associatedPoint ρ hρ

/-- The map `v ↦ [x, v]` is a linear isomorphism of `V` with the fibre over `p x`. -/
theorem exists_vectorPoint_equiv (x : X) : ∃ L : V ≃ₗ[𝕜] (h.vectorBundle ρ hρ).Fiber (p x),
    ∀ v, h.vectorPoint ρ hρ x v = ⟨p x, L v⟩ :=
  h.principal.exists_fiberEquiv ρ x

end IsTwistedBundle

end TopComb
