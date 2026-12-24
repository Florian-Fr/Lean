module

public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.EpiMono

/-!
# Vector bundles of locally constant finite rank

A vector bundle over a space `X` over a complete nontrivially normed field `𝕜` (the cases of
interest are `ℝ` and `ℂ`) is here a family of vector spaces `E.Fiber x`, `x ∈ X`, with a topology on
the total space and local trivializations `p⁻¹(U) ≅ U × 𝕜ⁿ` which are linear on the fibres
(`TopVectorBundle`). The trivializations are Mathlib's `Bundle.Trivialization`; in contrast to
Mathlib's `VectorBundle 𝕜 F E`, which prescribes one model fibre `F`, the rank `n` depends on the
point. Morphisms are the continuous maps over `X` which are linear on the fibres.

* `LinearBundle.LinearAt`: a map of total spaces restricts to a linear map from the fibre over `x`
  to the fibre over `y`.
* `LinearBundle.LocalFrame`: a local trivialization given by linear maps on the fibres.
* `LinearBundle.exists_trivialization_of_model`: a family which is locally isomorphic to the
  pull-back of a vector bundle has local trivializations.
* `TopVectorBundle.isoOfBijective`: a bundle map which is bijective on each fibre is an
  isomorphism.

Used for the bundles of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section I.9.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology CategoryTheory Function

namespace TopComb

universe u v v' w

namespace LinearBundle

/-- The total space of a family of modules. -/
abbrev Total {X : Type*} (A : X → Type*) : Type _ :=
  TotalSpace Unit A

/-! ### Fibrewise linear maps -/

section LinearAt

variable (𝕜 : Type*) [Field 𝕜] {X Y Z : Type*} {A : X → Type*} {B : Y → Type*} {C : Z → Type*}
  [∀ x, AddCommGroup (A x)] [∀ x, Module 𝕜 (A x)] [∀ y, AddCommGroup (B y)] [∀ y, Module 𝕜 (B y)]
  [∀ z, AddCommGroup (C z)] [∀ z, Module 𝕜 (C z)]

/-- The map `T` of total spaces restricts to a linear map from the fibre over `x` to the fibre
over `y`. -/
def LinearAt (T : Total A → Total B) (x : X) (y : Y) : Prop :=
  ∃ L : A x →ₗ[𝕜] B y, ∀ v, T ⟨x, v⟩ = ⟨y, L v⟩

/-- The map `T` of total spaces restricts to a linear isomorphism from the fibre over `x` to the
fibre over `y`. -/
def LinearEquivAt (T : Total A → Total B) (x : X) (y : Y) : Prop :=
  ∃ L : A x ≃ₗ[𝕜] B y, ∀ v, T ⟨x, v⟩ = ⟨y, L v⟩

variable {𝕜}

theorem LinearEquivAt.linearAt {T : Total A → Total B} {x : X} {y : Y}
    (h : LinearEquivAt 𝕜 T x y) : LinearAt 𝕜 T x y :=
  let ⟨L, hL⟩ := h
  ⟨L, hL⟩

variable (𝕜) in
theorem linearEquivAt_id (x : X) : LinearEquivAt 𝕜 (id : Total A → Total A) x x :=
  ⟨.refl 𝕜 _, fun _ => rfl⟩

theorem LinearAt.comp {T : Total A → Total B} {S : Total B → Total C} {x : X} {y : Y} {z : Z}
    (hS : LinearAt 𝕜 S y z) (hT : LinearAt 𝕜 T x y) : LinearAt 𝕜 (S ∘ T) x z := by
  obtain ⟨L, hL⟩ := hT
  obtain ⟨M, hM⟩ := hS
  exact ⟨M ∘ₗ L, fun v => by simp [hL, hM]⟩

theorem LinearEquivAt.comp {T : Total A → Total B} {S : Total B → Total C} {x : X} {y : Y} {z : Z}
    (hS : LinearEquivAt 𝕜 S y z) (hT : LinearEquivAt 𝕜 T x y) : LinearEquivAt 𝕜 (S ∘ T) x z := by
  obtain ⟨L, hL⟩ := hT
  obtain ⟨M, hM⟩ := hS
  exact ⟨L.trans M, fun v => by simp [hL, hM]⟩

theorem LinearAt.congr {T T' : Total A → Total B} {x : X} {y : Y} (h : LinearAt 𝕜 T x y)
    (hT : ∀ v, T' ⟨x, v⟩ = T ⟨x, v⟩) : LinearAt 𝕜 T' x y :=
  let ⟨L, hL⟩ := h
  ⟨L, fun v => (hT v).trans (hL v)⟩

theorem LinearEquivAt.congr {T T' : Total A → Total B} {x : X} {y : Y}
    (h : LinearEquivAt 𝕜 T x y) (hT : ∀ v, T' ⟨x, v⟩ = T ⟨x, v⟩) : LinearEquivAt 𝕜 T' x y :=
  let ⟨L, hL⟩ := h
  ⟨L, fun v => (hT v).trans (hL v)⟩

theorem LinearAt.proj {T : Total A → Total B} {e : Total A} {y : Y}
    (h : LinearAt 𝕜 T e.proj y) : (T e).proj = y := by
  obtain ⟨L, hL⟩ := h
  exact congrArg TotalSpace.proj (hL e.2)

/-- A left inverse of a fibrewise isomorphism is a fibrewise isomorphism. -/
theorem LinearEquivAt.symm {T : Total A → Total B} {S : Total B → Total A} {x : X} {y : Y}
    (h : LinearEquivAt 𝕜 T x y) (hS : ∀ v, S (T ⟨x, v⟩) = ⟨x, v⟩) : LinearEquivAt 𝕜 S y x := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L.symm, fun w => ?_⟩
  have := hS (L.symm w)
  rwa [hL, L.apply_symm_apply] at this

theorem LinearEquivAt.injOn {T : Total A → Total B} {x : X} {y : Y} (h : LinearEquivAt 𝕜 T x y)
    {v w : A x} (hvw : T ⟨x, v⟩ = T ⟨x, w⟩) : v = w := by
  obtain ⟨L, hL⟩ := h
  rw [hL, hL, TotalSpace.mk_inj] at hvw
  exact L.injective hvw

/-- A fibrewise linear map which is bijective on the fibre over `x` is an isomorphism there. -/
theorem LinearAt.linearEquivAt {T : Total A → Total B} {x : X} {y : Y} (h : LinearAt 𝕜 T x y)
    (hinj : ∀ v w : A x, T ⟨x, v⟩ = T ⟨x, w⟩ → v = w)
    (hsurj : ∀ w : B y, ∃ v : A x, T ⟨x, v⟩ = ⟨y, w⟩) : LinearEquivAt 𝕜 T x y := by
  obtain ⟨L, hL⟩ := h
  refine ⟨LinearEquiv.ofBijective L ⟨fun v w hvw => hinj v w (by rw [hL, hL, hvw]), fun w => ?_⟩,
    hL⟩
  obtain ⟨v, hv⟩ := hsurj w
  rw [hL, TotalSpace.mk_inj] at hv
  exact ⟨v, hv⟩

/-- A fibrewise linear map with a two-sided inverse on the fibre over `x` is an isomorphism
there. -/
theorem LinearAt.linearEquivAt_of_inverse {T : Total A → Total B} {S : Total B → Total A} {x : X}
    {y : Y} (h : LinearAt 𝕜 T x y) (hS : ∀ v, S (T ⟨x, v⟩) = ⟨x, v⟩)
    (hproj : ∀ w, (S ⟨y, w⟩).proj = x) (hT : ∀ w, T (S ⟨y, w⟩) = ⟨y, w⟩) :
    LinearEquivAt 𝕜 T x y := by
  refine h.linearEquivAt (fun v w hvw => ?_) fun w => ?_
  · have := congrArg S hvw
    rwa [hS, hS, TotalSpace.mk_inj] at this
  · have h1 := hT w
    have h2 := hproj w
    generalize S ⟨y, w⟩ = e at h1 h2
    subst h2
    exact ⟨e.2, h1⟩

end LinearAt

/-! ### Continuity of inverses -/

section Inverse

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {P W W' : Type*}
  [TopologicalSpace P] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]
  [NormedAddCommGroup W'] [NormedSpace 𝕜 W'] [FiniteDimensional 𝕜 W']

omit [FiniteDimensional 𝕜 W'] in
/-- A family of linear maps between finite-dimensional spaces which is pointwise continuous in the
parameter is jointly continuous. -/
theorem continuousOn_linear_apply (A : P → W →ₗ[𝕜] W') {S : Set P}
    (hA : ∀ w, ContinuousOn (fun p => A p w) S) :
    ContinuousOn (fun q : P × W => A q.1 q.2) (S ×ˢ univ) := by
  have h : ContinuousOn (fun p => LinearMap.toContinuousLinearMap (A p)) S := by
    rw [continuousOn_clm_apply]
    exact hA
  exact (h.comp continuousOn_fst fun q (hq : q ∈ S ×ˢ univ) => hq.1).clm_apply continuousOn_snd

/-- The inverses of a continuous family of linear isomorphisms between finite-dimensional spaces
depend continuously on the parameter. -/
theorem continuousOn_linear_inverse (A : P → W →ₗ[𝕜] W') (B : P → W' →ₗ[𝕜] W) {S : Set P}
    (hA : ∀ w, ContinuousOn (fun p => A p w) S) (hAB : ∀ p ∈ S, ∀ w, A p (B p w) = w)
    (hBA : ∀ p ∈ S, ∀ w, B p (A p w) = w) :
    ContinuousOn (fun q : P × W' => B q.1 q.2) (S ×ˢ univ) := by
  have : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
  have h : ContinuousOn (fun p => LinearMap.toContinuousLinearMap (A p)) S := by
    rw [continuousOn_clm_apply]
    exact hA
  refine continuousOn_linear_apply B fun w p hp => ?_
  let e : ∀ p ∈ S, W ≃L[𝕜] W' := fun p hp =>
    (LinearEquiv.ofLinearMap (A p) (B p) (LinearMap.ext (hAB p hp))
      (LinearMap.ext (hBA p hp))).toContinuousLinearEquiv
  have hinv : ∀ (p) (hp : p ∈ S),
      ContinuousLinearMap.inverse (LinearMap.toContinuousLinearMap (A p)) =
        LinearMap.toContinuousLinearMap (B p) := fun p hp => by
    have h1 : LinearMap.toContinuousLinearMap (A p) = (e p hp : W →L[𝕜] W') := by
      ext; rfl
    rw [h1, ContinuousLinearMap.inverse_equiv]
    ext; rfl
  have hc : ContinuousAt (ContinuousLinearMap.inverse : (W →L[𝕜] W') → (W' →L[𝕜] W))
      (LinearMap.toContinuousLinearMap (A p)) := by
    have h1 : LinearMap.toContinuousLinearMap (A p) = (e p hp : W →L[𝕜] W') := by
      ext; rfl
    rw [h1]
    exact (contDiffAt_map_inverse (𝕜 := 𝕜) (n := 0) (e p hp)).continuousAt
  have hw := (ContinuousAt.comp_continuousWithinAt (f := fun p =>
    LinearMap.toContinuousLinearMap (A p)) hc (h p hp)).clm_apply
      (continuousWithinAt_const (b := w))
  refine hw.congr (fun q hq => ?_) ?_
  · simp [hinv q hq]
  · simp [hinv p hp]

end Inverse

/-! ### Local frames -/

section LocalFrame

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {X : Type*} [TopologicalSpace X]
  (A : X → Type*) [∀ x, AddCommGroup (A x)] [∀ x, Module 𝕜 (A x)] [TopologicalSpace (Total A)]
  (W : Type*) [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]

/-- A local frame of a family of vector spaces over an open set `base`: linear isomorphisms
`A x ≅ W`, `x ∈ base`, given by linear maps `coord x` and `frame x` (whose values for `x ∉ base` do
not matter), with continuous total maps in both directions. -/
structure LocalFrame where
  /-- The open set over which the frame is defined. -/
  base : Set X
  isOpen_base : IsOpen base
  /-- The coordinates of a vector. -/
  coord : ∀ x, A x →ₗ[𝕜] W
  /-- The vector with given coordinates. -/
  frame : ∀ x, W →ₗ[𝕜] A x
  frame_coord : ∀ x ∈ base, ∀ v, frame x (coord x v) = v
  coord_frame : ∀ x ∈ base, ∀ w, coord x (frame x w) = w
  continuousOn_coord : ContinuousOn (fun e : Total A => coord e.proj e.2) (π Unit A ⁻¹' base)
  continuousOn_frame :
    ContinuousOn (fun q : X × W => (⟨q.1, frame q.1 q.2⟩ : Total A)) (base ×ˢ univ)

variable {𝕜 A W}

namespace LocalFrame

/-- A local frame from maps of total spaces. -/
def ofMaps {U : Set X} (hU : IsOpen U) (c : Total A → W) (d : X × W → Total A)
    (hc : ContinuousOn c (π Unit A ⁻¹' U)) (hd : ContinuousOn d (U ×ˢ univ))
    (h : ∀ x ∈ U, ∃ L : A x ≃ₗ[𝕜] W, (∀ v, c ⟨x, v⟩ = L v) ∧ ∀ w, d (x, w) = ⟨x, L.symm w⟩) :
    LocalFrame 𝕜 A W := by
  classical
  exact
  { base := U
    isOpen_base := hU
    coord := fun x => if hx : x ∈ U then (h x hx).choose else 0
    frame := fun x => if hx : x ∈ U then (h x hx).choose.symm else 0
    frame_coord := fun x hx v => by simp [hx]
    coord_frame := fun x hx v => by simp [hx]
    continuousOn_coord := hc.congr fun e he => by
      have he' : e.proj ∈ U := he
      simpa [he'] using ((h _ he').choose_spec.1 e.2).symm
    continuousOn_frame := hd.congr fun q hq => by
      have hq' : q.1 ∈ U := hq.1
      simpa [hq'] using ((h _ hq').choose_spec.2 q.2).symm }

theorem ofMaps_base {U : Set X} (hU : IsOpen U) (c : Total A → W) (d : X × W → Total A)
    (hc : ContinuousOn c (π Unit A ⁻¹' U)) (hd : ContinuousOn d (U ×ˢ univ))
    (h : ∀ x ∈ U, ∃ L : A x ≃ₗ[𝕜] W, (∀ v, c ⟨x, v⟩ = L v) ∧ ∀ w, d (x, w) = ⟨x, L.symm w⟩) :
    (ofMaps hU c d hc hd h).base = U :=
  rfl

variable (φ : LocalFrame 𝕜 A W)

/-- The linear isomorphism of a local frame at a point of its base. -/
def equivAt {x : X} (hx : x ∈ φ.base) : A x ≃ₗ[𝕜] W :=
  .ofLinearMap (φ.coord x) (φ.frame x) (LinearMap.ext (φ.coord_frame x hx))
    (LinearMap.ext (φ.frame_coord x hx))

@[simp]
theorem equivAt_apply {x : X} (hx : x ∈ φ.base) (v : A x) : φ.equivAt hx v = φ.coord x v :=
  rfl

@[simp]
theorem equivAt_symm_apply {x : X} (hx : x ∈ φ.base) (w : W) :
    (φ.equivAt hx).symm w = φ.frame x w :=
  rfl

/-- Restriction of a local frame to a smaller open set. -/
def restrict (U : Set X) (hU : IsOpen U) (hUφ : U ⊆ φ.base) : LocalFrame 𝕜 A W where
  base := U
  isOpen_base := hU
  coord := φ.coord
  frame := φ.frame
  frame_coord x hx := φ.frame_coord x (hUφ hx)
  coord_frame x hx := φ.coord_frame x (hUφ hx)
  continuousOn_coord := φ.continuousOn_coord.mono fun _ he => hUφ he
  continuousOn_frame := φ.continuousOn_frame.mono (prod_mono_left hUφ)

/-- The coordinates in another model space. -/
def trans {W' : Type*} [AddCommGroup W'] [Module 𝕜 W'] [TopologicalSpace W'] (L : W ≃L[𝕜] W') :
    LocalFrame 𝕜 A W' where
  base := φ.base
  isOpen_base := φ.isOpen_base
  coord x := L ∘ₗ φ.coord x
  frame x := φ.frame x ∘ₗ L.symm
  frame_coord x hx v := by simp [φ.frame_coord x hx]
  coord_frame x hx v := by simp [φ.coord_frame x hx]
  continuousOn_coord := L.continuous.comp_continuousOn φ.continuousOn_coord
  continuousOn_frame := φ.continuousOn_frame.comp
    (continuous_fst.prodMk (L.symm.continuous.comp continuous_snd)).continuousOn
    fun _ hq => ⟨hq.1, mem_univ _⟩

/-- The local trivialization `p⁻¹(U) ≅ U × W` of a local frame. -/
def trivialization (hπ : Continuous (π Unit A)) : Trivialization W (π Unit A) where
  toFun e := (e.proj, φ.coord e.proj e.2)
  invFun q := ⟨q.1, φ.frame q.1 q.2⟩
  source := π Unit A ⁻¹' φ.base
  target := φ.base ×ˢ univ
  map_source' _ he := ⟨he, mem_univ _⟩
  map_target' _ hq := hq.1
  left_inv' e he := by simp [φ.frame_coord e.proj he]
  right_inv' q hq := by simp [φ.coord_frame q.1 hq.1]
  open_source := φ.isOpen_base.preimage hπ
  open_target := φ.isOpen_base.prod isOpen_univ
  continuousOn_toFun := hπ.continuousOn.prodMk φ.continuousOn_coord
  continuousOn_invFun := φ.continuousOn_frame
  baseSet := φ.base
  open_baseSet := φ.isOpen_base
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem trivialization_apply (hπ : Continuous (π Unit A)) (e : Total A) :
    φ.trivialization hπ e = (e.proj, φ.coord e.proj e.2) :=
  rfl

/-- The local frame of a local trivialization which is linear on the fibres. -/
def ofTrivialization (e : Trivialization W (π Unit A))
    (he : ∀ x ∈ e.baseSet, IsLinearMap 𝕜 fun v : A x => (e ⟨x, v⟩).2) : LocalFrame 𝕜 A W :=
  ofMaps e.open_baseSet (fun p => (e p).2) (fun q => e.toOpenPartialHomeomorph.symm q)
    (by
      have := e.toOpenPartialHomeomorph.continuousOn
      rw [e.source_eq] at this
      exact continuous_snd.comp_continuousOn this)
    (by
      have := e.toOpenPartialHomeomorph.continuousOn_symm
      rwa [e.target_eq] at this)
    fun x hx => by
      have hleft : ∀ v : A x, e.toOpenPartialHomeomorph.symm (x, (e ⟨x, v⟩).2) = ⟨x, v⟩ :=
        fun v => e.symm_apply_mk_proj (x := ⟨x, v⟩) (e.mem_source.2 hx)
      let S : W → Total A := fun w => e.toOpenPartialHomeomorph.symm (x, w)
      have hS : ∀ w, (S w).proj = x := fun w => e.proj_symm_apply' hx
      have hright : ∀ w, (e (S w)).2 = w := fun w => congrArg Prod.snd (e.apply_symm_apply' hx)
      let L : A x →ₗ[𝕜] W := (he x hx).mk'
      have hbij : Bijective L := by
        refine ⟨fun v w hvw => ?_, fun w => ?_⟩
        · have h : (e ⟨x, v⟩).2 = (e ⟨x, w⟩).2 := hvw
          have := hleft v
          rw [h, hleft w, TotalSpace.mk_inj] at this
          exact this.symm
        · obtain ⟨p, hp⟩ : ∃ p, p = S w := ⟨_, rfl⟩
          have h1 := hS w
          have h2 := hright w
          rw [← hp] at h1 h2
          subst h1
          exact ⟨p.2, h2⟩
      refine ⟨LinearEquiv.ofBijective L hbij, fun v => rfl, fun w => ?_⟩
      have h2 : (e ⟨x, (LinearEquiv.ofBijective L hbij).symm w⟩).2 = w :=
        (LinearEquiv.ofBijective L hbij).apply_symm_apply w
      conv_lhs => rw [← h2]
      exact hleft _

end LocalFrame

variable [CompleteSpace 𝕜] [IsTopologicalAddGroup W] [ContinuousSMul 𝕜 W] [T2Space W]
  [FiniteDimensional 𝕜 W]

/-- A local frame with values in a finite-dimensional Hausdorff space gives a trivialization with
model `𝕜ⁿ`. -/
theorem LocalFrame.exists_trivialization (φ : LocalFrame 𝕜 A W) (hπ : Continuous (π Unit A)) {x : X}
    (hx : x ∈ φ.base) : ∃ (n : ℕ) (e : Trivialization (Fin n → 𝕜) (π Unit A)), x ∈ e.baseSet ∧
      ∀ y ∈ e.baseSet, IsLinearMap 𝕜 fun v : A y => (e ⟨y, v⟩).2 := by
  let b := Module.finBasis 𝕜 W
  exact ⟨_, (φ.trans b.equivFun.toContinuousLinearEquiv).trivialization hπ, hx,
    fun y _ => ((φ.trans b.equivFun.toContinuousLinearEquiv).coord y).isLinear⟩

end LocalFrame

end LinearBundle

open LinearBundle

/-! ### Vector bundles -/

/-- A vector bundle over `X`: a family of vector spaces with a topology on the total space, such
that each point of `X` has an open neighbourhood `U` with a trivialization `p⁻¹(U) ≅ U × 𝕜ⁿ` over
`U` which is linear on the fibres. The rank `n` depends on the point. -/
structure TopVectorBundle (𝕜 : Type w) [NontriviallyNormedField 𝕜] (X : Type u)
    [TopologicalSpace X] where
  /-- The fibre over a point. -/
  Fiber : X → Type v
  [addCommGroup : ∀ x, AddCommGroup (Fiber x)]
  [module : ∀ x, Module 𝕜 (Fiber x)]
  /-- The topology of the total space. -/
  [topologicalSpace : TopologicalSpace (TotalSpace Unit Fiber)]
  exists_trivialization : ∀ x, ∃ (n : ℕ) (e : Trivialization (Fin n → 𝕜) (π Unit Fiber)),
    x ∈ e.baseSet ∧ ∀ y ∈ e.baseSet, IsLinearMap 𝕜 fun v : Fiber y => (e ⟨y, v⟩).2

attribute [instance] TopVectorBundle.addCommGroup TopVectorBundle.module
  TopVectorBundle.topologicalSpace

namespace TopVectorBundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]

/-- The total space of a vector bundle. -/
abbrev Total (E : TopVectorBundle 𝕜 X) : Type _ :=
  TotalSpace Unit E.Fiber

section Charts

variable (E : TopVectorBundle 𝕜 X)

theorem exists_localFrame (x : X) :
    ∃ (n : ℕ) (φ : LocalFrame 𝕜 E.Fiber (Fin n → 𝕜)), x ∈ φ.base := by
  obtain ⟨n, e, hx, he⟩ := E.exists_trivialization x
  exact ⟨n, .ofTrivialization e he, hx⟩

theorem continuous_proj : Continuous fun e : E.Total => e.proj := by
  refine continuous_iff_continuousAt.2 fun e => ?_
  obtain ⟨n, t, hx, -⟩ := E.exists_trivialization e.proj
  exact t.continuousAt_proj (t.mem_source.2 hx)

instance finiteDimensional_fiber (x : X) : FiniteDimensional 𝕜 (E.Fiber x) := by
  obtain ⟨n, φ, hx⟩ := E.exists_localFrame x
  exact (φ.equivAt hx).symm.finiteDimensional

/-- The topology of a fibre, as a subspace of the total space. -/
instance topologicalSpaceFiber (x : X) : TopologicalSpace (E.Fiber x) :=
  .induced (fun v => (⟨x, v⟩ : E.Total)) inferInstance

theorem isEmbedding_mk (x : X) : IsEmbedding fun v : E.Fiber x => (⟨x, v⟩ : E.Total) :=
  ⟨⟨rfl⟩, TotalSpace.mk_injective x⟩

theorem continuous_mk (x : X) : Continuous fun v : E.Fiber x => (⟨x, v⟩ : E.Total) :=
  continuous_induced_dom

/-- The coordinates of a local frame define homeomorphisms on the fibres. -/
theorem isHomeomorph_equivAt {W : Type*} [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
    (φ : LocalFrame 𝕜 E.Fiber W) {x : X} (hx : x ∈ φ.base) : IsHomeomorph (φ.equivAt hx) := by
  have h1 : Continuous (φ.equivAt hx) :=
    φ.continuousOn_coord.comp_continuous (E.continuous_mk x) fun _ => hx
  have h2 : Continuous (φ.equivAt hx).symm := (E.isEmbedding_mk x).continuous_iff.2
    (φ.continuousOn_frame.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ => ⟨hx, mem_univ _⟩)
  exact (Homeomorph.mk (φ.equivAt hx).toEquiv h1 h2).isHomeomorph

theorem isInducing_equivAt {n : ℕ} (φ : LocalFrame 𝕜 E.Fiber (Fin n → 𝕜)) {x : X}
    (hx : x ∈ φ.base) : IsInducing (φ.equivAt hx : E.Fiber x →ₗ[𝕜] (Fin n → 𝕜)) :=
  (E.isHomeomorph_equivAt φ hx).isInducing

instance (x : X) : IsTopologicalAddGroup (E.Fiber x) := by
  obtain ⟨n, φ, hx⟩ := E.exists_localFrame x
  have := (E.isInducing_equivAt φ hx).eq_induced
  rw [this]
  exact isTopologicalAddGroup_induced _

instance (x : X) : ContinuousSMul 𝕜 (E.Fiber x) := by
  obtain ⟨n, φ, hx⟩ := E.exists_localFrame x
  have := (E.isInducing_equivAt φ hx).eq_induced
  rw [this]
  exact continuousSMul_induced _

instance (x : X) : T2Space (E.Fiber x) := by
  obtain ⟨n, φ, hx⟩ := E.exists_localFrame x
  exact (E.isHomeomorph_equivAt φ hx).isEmbedding.t2Space

variable {E}

/-- A linear map between fibres which underlies a continuous map of total spaces is continuous. -/
theorem continuous_of_total {Y : Type*} [TopologicalSpace Y] {F : TopVectorBundle 𝕜 Y} {x : X}
    {y : Y} {T : E.Total → F.Total} (hT : Continuous T) {L : E.Fiber x → F.Fiber y}
    (hL : ∀ v, T ⟨x, v⟩ = ⟨y, L v⟩) : Continuous L := by
  rw [(F.isEmbedding_mk y).continuous_iff]
  exact (hT.comp (E.continuous_mk x)).congr hL

end Charts

/-- **Local models.** Let `A` be a family of vector spaces over `Z` with a topology on the total
space, `E` a vector bundle over `Y`, `r` a map from the open set `U ⊆ Z` to `Y`, and suppose that
over `U` the family `A` is isomorphic to the pull-back of `E` along `r`, by a map `T` with inverse
`S`. Then `A` has linear local trivializations over `U`. -/
theorem exists_trivialization_of_model [CompleteSpace 𝕜] {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] {A : Z → Type*} [∀ z, AddCommGroup (A z)] [∀ z, Module 𝕜 (A z)]
    [TopologicalSpace (LinearBundle.Total A)] (hπ : Continuous (π Unit A))
    (E : TopVectorBundle 𝕜 Y) {U : Set Z} (hU : IsOpen U) {r : Z → Y} (hr : ContinuousOn r U)
    {T : LinearBundle.Total A → E.Total} (hT : ContinuousOn T (π Unit A ⁻¹' U))
    {S : Z × E.Total → LinearBundle.Total A}
    (hS : ContinuousOn S {p | p.1 ∈ U ∧ p.2.proj = r p.1})
    (hTS : ∀ z ∈ U, ∃ L : A z ≃ₗ[𝕜] E.Fiber (r z), (∀ v, T ⟨z, v⟩ = ⟨r z, L v⟩) ∧
      ∀ w, S (z, ⟨r z, w⟩) = ⟨z, L.symm w⟩) {z : Z} (hz : z ∈ U) :
    ∃ (n : ℕ) (e : Trivialization (Fin n → 𝕜) (π Unit A)), z ∈ e.baseSet ∧
      ∀ y ∈ e.baseSet, IsLinearMap 𝕜 fun v : A y => (e ⟨y, v⟩).2 := by
  obtain ⟨n, φ, hφ⟩ := E.exists_localFrame (r z)
  let ψ : LocalFrame 𝕜 A (Fin n → 𝕜) := .ofMaps (hr.isOpen_inter_preimage hU φ.isOpen_base)
    (fun e => φ.coord (T e).proj (T e).2) (fun q => S (q.1, ⟨r q.1, φ.frame (r q.1) q.2⟩))
    (φ.continuousOn_coord.comp (hT.mono fun e he => he.1) fun e he => by
      obtain ⟨L, hL, -⟩ := hTS e.proj he.1
      have : (T e).proj = r e.proj := congrArg TotalSpace.proj (hL e.2)
      change (T e).proj ∈ φ.base
      rw [this]
      exact he.2)
    (hS.comp (continuousOn_fst.prodMk (φ.continuousOn_frame.comp
      ((hr.comp continuousOn_fst fun q (hq : q ∈ (U ∩ r ⁻¹' φ.base) ×ˢ univ) => hq.1.1).prodMk
        continuousOn_snd) fun q hq => ⟨hq.1.2, mem_univ _⟩))
      fun q hq => ⟨hq.1.1, rfl⟩)
    fun y hy => by
      obtain ⟨L, hL, hL'⟩ := hTS y hy.1
      refine ⟨L.trans (φ.equivAt hy.2), fun v => ?_, fun w => hL' _⟩
      rw [hL]
      rfl
  exact ψ.exists_trivialization hπ ⟨hz, hφ⟩

/-! ### Bundle maps -/

/-- A map of vector bundles over `X`: linear maps of the fibres which define a continuous map of
the total spaces. -/
@[ext]
structure Hom (E : TopVectorBundle.{u, v, w} 𝕜 X) (F : TopVectorBundle.{u, v', w} 𝕜 X) where
  /-- The linear map of the fibres over `x`. -/
  app : ∀ x, E.Fiber x →ₗ[𝕜] F.Fiber x
  continuous_total : Continuous fun e : E.Total => (⟨e.proj, app e.proj e.2⟩ : F.Total)

namespace Hom

variable {E : TopVectorBundle.{u, v, w} 𝕜 X} {F : TopVectorBundle.{u, v', w} 𝕜 X}

/-- The map of total spaces of a bundle map. -/
def total (f : Hom E F) (e : E.Total) : F.Total :=
  ⟨e.proj, f.app e.proj e.2⟩

theorem total_mk (f : Hom E F) (x : X) (v : E.Fiber x) : f.total ⟨x, v⟩ = ⟨x, f.app x v⟩ :=
  rfl

theorem proj_total (f : Hom E F) (e : E.Total) : (f.total e).proj = e.proj :=
  rfl

theorem continuous (f : Hom E F) : Continuous f.total :=
  f.continuous_total

theorem linearAt (f : Hom E F) (x : X) : LinearAt 𝕜 f.total x x :=
  ⟨f.app x, fun _ => rfl⟩

theorem ext_total {f g : Hom E F} (h : ∀ e, f.total e = g.total e) : f = g := by
  ext x v
  exact TotalSpace.mk_injective (F := Unit) x (h ⟨x, v⟩)

/-- A continuous map of total spaces over `X` which is linear on the fibres is a bundle map. -/
def ofLinearAt (T : E.Total → F.Total) (hT : Continuous T) (h : ∀ x, LinearAt 𝕜 T x x) :
    Hom E F where
  app x := (h x).choose
  continuous_total := hT.congr fun e => (h e.proj).choose_spec e.2

@[simp]
theorem total_ofLinearAt (T : E.Total → F.Total) (hT : Continuous T)
    (h : ∀ x, LinearAt 𝕜 T x x) (e : E.Total) : (ofLinearAt T hT h).total e = T e :=
  ((h e.proj).choose_spec e.2).symm

/-- The identity map of a vector bundle. -/
protected def id (E : TopVectorBundle.{u, v, w} 𝕜 X) : Hom E E where
  app _ := .id
  continuous_total := continuous_id

/-- The composition of bundle maps. -/
protected def comp {D : TopVectorBundle 𝕜 X} (g : Hom F D) (f : Hom E F) : Hom E D where
  app x := g.app x ∘ₗ f.app x
  continuous_total := g.continuous_total.comp f.continuous_total

theorem linearEquivAt {f : Hom E F} (hf : ∀ x, Bijective (f.app x)) (x : X) :
    LinearEquivAt 𝕜 f.total x x :=
  ⟨.ofBijective (f.app x) (hf x), fun _ => rfl⟩

/-- The inverse of a bundle map which is an isomorphism on each fibre is continuous. -/
theorem continuous_inverse [CompleteSpace 𝕜] (f : Hom E F) (g : ∀ x, F.Fiber x →ₗ[𝕜] E.Fiber x)
    (hfg : ∀ x v, f.app x (g x v) = v) (hgf : ∀ x v, g x (f.app x v) = v) :
    Continuous fun e : F.Total => (⟨e.proj, g e.proj e.2⟩ : E.Total) := by
  refine continuous_iff_continuousAt.2 fun e => ?_
  obtain ⟨n, φ, hφ⟩ := E.exists_localFrame e.proj
  obtain ⟨m, ψ, hψ⟩ := F.exists_localFrame e.proj
  let U := φ.base ∩ ψ.base
  have hU : IsOpen U := φ.isOpen_base.inter ψ.isOpen_base
  let A : X → (Fin n → 𝕜) →ₗ[𝕜] (Fin m → 𝕜) := fun x => ψ.coord x ∘ₗ f.app x ∘ₗ φ.frame x
  let B : X → (Fin m → 𝕜) →ₗ[𝕜] (Fin n → 𝕜) := fun x => φ.coord x ∘ₗ g x ∘ₗ ψ.frame x
  have hA : ∀ w, ContinuousOn (fun x => A x w) U := fun w =>
    ψ.continuousOn_coord.comp (f.continuous.comp_continuousOn (φ.continuousOn_frame.comp
      (continuousOn_id.prodMk continuousOn_const) fun x (hx : x ∈ U) => ⟨hx.1, mem_univ _⟩))
      fun x hx => hx.2
  have hAB : ∀ x ∈ U, ∀ w, A x (B x w) = w := fun x hx w => by
    simp [A, B, φ.frame_coord x hx.1, hfg, ψ.coord_frame x hx.2]
  have hBA : ∀ x ∈ U, ∀ w, B x (A x w) = w := fun x hx w => by
    simp [A, B, ψ.frame_coord x hx.2, hgf, φ.coord_frame x hx.1]
  have hB := continuousOn_linear_inverse A B hA hAB hBA
  have hc : ContinuousOn (fun e : F.Total => (⟨e.proj, g e.proj e.2⟩ : E.Total))
      (π Unit F.Fiber ⁻¹' U) := by
    have h1 : ContinuousOn (fun e : F.Total => (e.proj, B e.proj (ψ.coord e.proj e.2)))
        (π Unit F.Fiber ⁻¹' U) :=
      F.continuous_proj.continuousOn.prodMk (hB.comp (F.continuous_proj.continuousOn.prodMk
        (ψ.continuousOn_coord.mono (preimage_mono inter_subset_right)))
        fun e (he : e.proj ∈ U) => ⟨he, mem_univ _⟩)
    refine (φ.continuousOn_frame.comp h1 fun e he => ⟨he.1, mem_univ _⟩).congr fun e he => ?_
    simp [B, ψ.frame_coord e.proj he.2, φ.frame_coord e.proj he.1]
  exact hc.continuousAt ((hU.preimage F.continuous_proj).mem_nhds ⟨hφ, hψ⟩)

/-- The inverse of a bundle map which is bijective on each fibre. -/
def inverse [CompleteSpace 𝕜] (f : Hom E F) (hf : ∀ x, Bijective (f.app x)) : Hom F E where
  app x := (LinearEquiv.ofBijective (f.app x) (hf x)).symm
  continuous_total := f.continuous_inverse
    (fun x => ((LinearEquiv.ofBijective (f.app x) (hf x)).symm : F.Fiber x →ₗ[𝕜] E.Fiber x))
    (fun x v => (LinearEquiv.ofBijective (f.app x) (hf x)).apply_symm_apply v)
    fun x v => (LinearEquiv.ofBijective (f.app x) (hf x)).symm_apply_apply v

theorem total_inverse [CompleteSpace 𝕜] (f : Hom E F) (hf : ∀ x, Bijective (f.app x))
    (e : F.Total) : f.total ((f.inverse hf).total e) = e :=
  congrArg (TotalSpace.mk (F := Unit) e.proj)
    ((LinearEquiv.ofBijective (f.app e.proj) (hf e.proj)).apply_symm_apply e.2)

theorem inverse_total [CompleteSpace 𝕜] (f : Hom E F) (hf : ∀ x, Bijective (f.app x))
    (e : E.Total) : (f.inverse hf).total (f.total e) = e :=
  congrArg (TotalSpace.mk (F := Unit) e.proj)
    ((LinearEquiv.ofBijective (f.app e.proj) (hf e.proj)).symm_apply_apply e.2)

/-- A bundle map which is bijective on each fibre is a homeomorphism of the total spaces. -/
def totalHomeomorph [CompleteSpace 𝕜] (f : Hom E F) (hf : ∀ x, Bijective (f.app x)) :
    E.Total ≃ₜ F.Total where
  toFun := f.total
  invFun := (f.inverse hf).total
  left_inv := f.inverse_total hf
  right_inv := f.total_inverse hf
  continuous_toFun := f.continuous
  continuous_invFun := (f.inverse hf).continuous

end Hom

/-- The category of vector bundles over `X`. -/
instance : Category (TopVectorBundle.{u, v, w} 𝕜 X) where
  Hom := Hom
  id := Hom.id
  comp f g := g.comp f

@[ext]
theorem hom_ext {E F : TopVectorBundle.{u, v, w} 𝕜 X} {f g : E ⟶ F}
    (h : ∀ e, Hom.total f e = Hom.total g e) : f = g :=
  Hom.ext_total h

@[simp]
theorem total_id (E : TopVectorBundle.{u, v, w} 𝕜 X) (e : E.Total) : Hom.total (𝟙 E) e = e :=
  rfl

@[simp]
theorem total_comp {E F D : TopVectorBundle.{u, v, w} 𝕜 X} (f : E ⟶ F) (g : F ⟶ D) (e : E.Total) :
    Hom.total (f ≫ g) e = Hom.total g (Hom.total f e) :=
  rfl

/-- A bundle map which is bijective on each fibre is an isomorphism. -/
def isoOfBijective [CompleteSpace 𝕜] {E F : TopVectorBundle.{u, v, w} 𝕜 X} (f : E ⟶ F)
    (hf : ∀ x, Bijective (Hom.app f x)) : E ≅ F where
  hom := f
  inv := Hom.inverse f hf
  hom_inv_id := hom_ext (Hom.inverse_total f hf)
  inv_hom_id := hom_ext (Hom.total_inverse f hf)

/-- An isomorphism from a map of total spaces which is an isomorphism on each fibre. -/
def isoMk [CompleteSpace 𝕜] {E F : TopVectorBundle.{u, v, w} 𝕜 X} (T : E.Total → F.Total)
    (hT : Continuous T) (h : ∀ x, LinearEquivAt 𝕜 T x x) : E ≅ F :=
  isoOfBijective (Hom.ofLinearAt T hT fun x => (h x).linearAt) fun x => by
    obtain ⟨L, hL⟩ := h x
    have : Hom.app (Hom.ofLinearAt T hT fun x => (h x).linearAt) x = L := by
      ext v
      exact TotalSpace.mk_injective (F := Unit) x
        ((Hom.total_ofLinearAt T hT _ ⟨x, v⟩).trans (hL v))
    rw [this]
    exact L.bijective

@[simp]
theorem total_isoMk_hom [CompleteSpace 𝕜] {E F : TopVectorBundle.{u, v, w} 𝕜 X}
    (T : E.Total → F.Total) (hT : Continuous T) (h : ∀ x, LinearEquivAt 𝕜 T x x) (e : E.Total) :
    Hom.total (isoMk T hT h).hom e = T e :=
  Hom.total_ofLinearAt T hT _ e

theorem bijective_app_of_isIso {E F : TopVectorBundle.{u, v, w} 𝕜 X} (f : E ⟶ F) [IsIso f] (x : X) :
    Bijective (Hom.app f x) := by
  have h1 : Hom.app (f ≫ inv f) x = .id := by rw [IsIso.hom_inv_id]; rfl
  have h2 : Hom.app (inv f ≫ f) x = .id := by rw [IsIso.inv_hom_id]; rfl
  exact ⟨LeftInverse.injective (g := Hom.app (inv f) x) (LinearMap.congr_fun h1),
    RightInverse.surjective (g := Hom.app (inv f) x) (LinearMap.congr_fun h2)⟩

/-- Isomorphisms of vector bundles are the bundle maps which are bijective on each fibre. -/
theorem isIso_iff_bijective [CompleteSpace 𝕜] {E F : TopVectorBundle.{u, v, w} 𝕜 X} (f : E ⟶ F) :
    IsIso f ↔ ∀ x, Bijective (Hom.app f x) :=
  ⟨fun _ => bijective_app_of_isIso f, fun h => (isoOfBijective f h).isIso_hom⟩

end TopVectorBundle

end TopComb
