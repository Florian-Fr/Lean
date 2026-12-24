/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.TransformationGroups.SmoothBundles.PrincipalFrameBundle
public import TopComb.TransformationGroups.SmoothBundles.AssociatedBundleMaps

/-!
# The classification of equivariant complex vector bundles

Let `Γ` be a compact Lie group and `p : X → B` a universal `(Γ, U(n))`-bundle, so that `B` is a
model of the classifying space `B(Γ, U(n))`. The associated vector bundle
`IsTwistedBundle.unitaryBundle`, `X ×_{U(n)} ℂⁿ → B`, is the universal `n`-dimensional complex
`Γ`-vector bundle (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, Section I.9, p. 69):

* `IsTwistedBundle.IsUniversal.exists_isBundleMap`: every numerable `n`-dimensional complex
  `Γ`-vector bundle over a `Γ`-space `C` has a bundle map to it over a `Γ`-map `C → B`;
* `IsTwistedBundle.IsUniversal.homotopic_of_isBundleMap`: two such `Γ`-maps `C → B` are
  `Γ`-homotopic.

A bundle map is a continuous `Γ`-map of the total spaces which is a linear isomorphism on each
fibre, `IsBundleMap`; it exhibits its source as a bundle induced from its target
(`IsBundleMap.nonempty_iso`).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Bundle Matrix CategoryTheory

namespace TopComb

open LinearBundle TwistedBundle EquivariantVectorBundle

universe u u' u'' v v' v'' t

/-! ### Bundle maps -/

section BundleMap

variable {Γ : Type t} [Group Γ] [TopologicalSpace Γ] {X : Type u} [TopologicalSpace X]
  [MulAction Γ X] {X' : Type u'} [TopologicalSpace X'] [MulAction Γ X'] {X'' : Type u''}
  [TopologicalSpace X''] [MulAction Γ X'']
  {E : EquivariantVectorBundle.{u, v, 0, t} ℂ Γ X}
  {E' : EquivariantVectorBundle.{u', v', 0, t} ℂ Γ X'}
  {E'' : EquivariantVectorBundle.{u'', v'', 0, t} ℂ Γ X''}

/-- **A bundle map** over the `Γ`-map `f`: a continuous `Γ`-map of the total spaces which maps the
fibre over `x` by a linear isomorphism to the fibre over `f x`. -/
structure IsBundleMap (T : E.Total → E'.Total) (f : EquivariantMap Γ X X') : Prop where
  continuous : Continuous T
  linearEquivAt : ∀ x, LinearEquivAt ℂ T x (f x)
  map_smul : ∀ (γ : Γ) e, T (γ • e) = γ • T e

theorem IsBundleMap.comp {T : E.Total → E'.Total} {f : EquivariantMap Γ X X'}
    {T' : E'.Total → E''.Total} {f' : EquivariantMap Γ X' X''} (h' : IsBundleMap T' f')
    (h : IsBundleMap T f) : IsBundleMap (T' ∘ T) (f'.comp f) where
  continuous := h'.continuous.comp h.continuous
  linearEquivAt x := (h'.linearEquivAt (f x)).comp (h.linearEquivAt x)
  map_smul γ e := (congrArg T' (h.map_smul γ e)).trans (h'.map_smul γ (T e))

/-- A bundle map over `f` exhibits its source as the bundle induced along `f`. -/
theorem IsBundleMap.nonempty_iso [ContinuousSMul Γ X]
    {E' : EquivariantVectorBundle.{u', v, 0, t} ℂ Γ X'} {T : E.Total → E'.Total}
    {f : EquivariantMap Γ X X'} (h : IsBundleMap T f) : Nonempty (E ≅ E'.induced f) :=
  ⟨isoInduced f T h.continuous h.linearEquivAt h.map_smul⟩

/-- The map from an induced bundle is a bundle map. -/
theorem isBundleMap_inducedTo [ContinuousSMul Γ X] (f : EquivariantMap Γ X X') :
    IsBundleMap (E'.inducedTo f) f :=
  ⟨E'.continuous_inducedTo f, E'.linearEquivAt_inducedTo f, fun γ e => inducedTo_smul f E' γ e⟩

/-- An isomorphism to an induced bundle defines a bundle map. -/
theorem isBundleMap_of_iso [ContinuousSMul Γ X] {E' : EquivariantVectorBundle.{u', v, 0, t} ℂ Γ X'}
    {f : EquivariantMap Γ X X'} (i : E ≅ E'.induced f) :
    IsBundleMap (fun e => E'.inducedTo f (total i.hom e)) f where
  continuous := (E'.continuous_inducedTo f).comp (continuous_total i.hom)
  linearEquivAt x := (E'.linearEquivAt_inducedTo f x).comp (linearEquivAt_iso i x)
  map_smul γ e := by rw [total_smul, inducedTo_smul]

/-- A bundle map over the identity has an inverse. -/
theorem IsBundleMap.exists_inverse {F : EquivariantVectorBundle.{u, v', 0, t} ℂ Γ X}
    {T : E.Total → F.Total} (h : IsBundleMap T (EquivariantMap.id Γ X)) :
    ∃ T' : F.Total → E.Total, IsBundleMap T' (EquivariantMap.id Γ X) ∧ ∀ e, T (T' e) = e := by
  let i : EquivariantVectorBundle.Hom E F :=
    .ofLinearAt T h.continuous (fun x => (h.linearEquivAt x).linearAt) h.map_smul
  have hi (e : E.Total) : i.total e = T e := Hom.total_ofLinearAt _ _ _ _ e
  have hb (x : X) : Function.Bijective (i.app x) := by
    obtain ⟨L, hL⟩ := h.linearEquivAt x
    have h1 : ⇑(i.app x) = L := funext fun v =>
      TotalSpace.mk_injective (F := Unit) x ((hi ⟨x, v⟩).trans (hL v))
    rw [h1]
    exact L.bijective
  let j := i.inverse hb
  have hij (e : F.Total) : T (j.total e) = e :=
    (hi _).symm.trans (i.toHom.total_inverse hb e)
  refine ⟨j.total, ⟨j.continuous, fun x => ?_, j.total_smul⟩, hij⟩
  exact ⟨(LinearEquiv.ofBijective (i.app x) (hb x)).symm, fun _ => rfl⟩

end BundleMap

/-! ### The vector bundle of a `(Γ, U(n))`-bundle -/

/-- The standard representation of `U(n)` on `ℂⁿ`. -/
def unitaryRep (n : ℕ) : Representation ℂ (unitaryGroup (Fin n) ℂ) (Fin n → ℂ) where
  toFun u := Matrix.mulVecLin (u : Matrix (Fin n) (Fin n) ℂ)
  map_one' := by
    rw [Submonoid.coe_one, Matrix.mulVecLin_one]
    rfl
  map_mul' u u' := by
    rw [Submonoid.coe_mul, Matrix.mulVecLin_mul]
    rfl

@[simp]
theorem unitaryRep_apply (n : ℕ) (u : unitaryGroup (Fin n) ℂ) (a : Fin n → ℂ) :
    unitaryRep n u a = (u : Matrix (Fin n) (Fin n) ℂ) *ᵥ a :=
  rfl

theorem continuous_unitaryRep (n : ℕ) :
    Continuous fun q : unitaryGroup (Fin n) ℂ × (Fin n → ℂ) => unitaryRep n q.1 q.2 :=
  (continuous_subtype_val.comp continuous_fst).matrix_mulVec continuous_snd

section Unitary

variable {Γ : Type t} [Group Γ] [TopologicalSpace Γ] {n : ℕ} {X : Type u} [TopologicalSpace X]
  [MulAction (unitaryGroup (Fin n) ℂ) X] [MulAction Γ X] {B : Type v} [TopologicalSpace B]
  [MulAction Γ B] {p : X → B}

/-- The `n`-dimensional complex `Γ`-vector bundle `X ×_{U(n)} ℂⁿ` of a `(Γ, U(n))`-bundle. -/
abbrev IsTwistedBundle.unitaryBundle
    (h : IsTwistedBundle (1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ)) p) :
    EquivariantVectorBundle.{v, u, 0, t} ℂ Γ B :=
  h.vectorBundle (unitaryRep n) (continuous_unitaryRep n)

/-- The point `[x, a]` of `X ×_{U(n)} ℂⁿ`. -/
abbrev IsTwistedBundle.unitaryPoint
    (h : IsTwistedBundle (1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ)) p) (x : X) (a : Fin n → ℂ) :
    h.unitaryBundle.Total :=
  h.vectorPoint (unitaryRep n) (continuous_unitaryRep n) x a

theorem IsTwistedBundle.finrank_unitaryBundle
    (h : IsTwistedBundle (1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ)) p) (b : B) :
    Module.finrank ℂ (h.unitaryBundle.Fiber b) = n := by
  obtain ⟨x, rfl⟩ := h.principal.surjective b
  obtain ⟨L, -⟩ := h.exists_vectorPoint_equiv (unitaryRep n) (continuous_unitaryRep n) x
  rw [← L.finrank_eq, Module.finrank_fin_fun]

variable {X' : Type u'} [TopologicalSpace X'] [MulAction (unitaryGroup (Fin n) ℂ) X']
  [MulAction Γ X'] {B' : Type v'} [TopologicalSpace B'] [MulAction Γ B'] {p' : X' → B'}

/-- A map of `(Γ, U(n))`-bundles induces a bundle map of the vector bundles. -/
theorem TwistedBundleMap.exists_isBundleMap (φ : TwistedBundleMap Γ (unitaryGroup (Fin n) ℂ) p p')
    (h : IsTwistedBundle (1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ)) p)
    (h' : IsTwistedBundle (1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ)) p') :
    ∃ T : h.unitaryBundle.Total → h'.unitaryBundle.Total, IsBundleMap T ⟨φ.base, φ.map_base⟩ ∧
      ∀ x a, T (h.unitaryPoint x a) = h'.unitaryPoint (φ.total x) a := by
  have := h.continuous_base
  obtain ⟨T, h1, h2, h3⟩ := h.exists_vectorBundleMap h' (unitaryRep n) (continuous_unitaryRep n) ⊤
    isOpen_univ (φ.total.comp ⟨Subtype.val, continuous_subtype_val⟩)
    (EquivariantMap.comp ⟨φ.base, φ.map_base⟩ (subspaceInclusion ⊤))
    (fun k x y hy => (congrArg φ.total hy).trans (φ.map_left k x.1))
    (fun γ x y hy => (congrArg φ.total hy).trans (φ.map_right γ x.1)) fun x => φ.proj x.1
  refine ⟨fun e => T ⟨e, mem_univ _⟩, ⟨T.continuous.comp (continuous_id.subtype_mk _), fun b => ?_,
    fun γ e => h3 γ _ _ rfl⟩, fun x a => h1 ⟨x, mem_univ _⟩ a⟩
  exact h2 ⟨b, mem_univ _⟩

end Unitary

/-! ### Frames and associated bundles -/

section Frames

variable {Γ : Type t} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  {n : ℕ} {C : Type u} [TopologicalSpace C] [MulAction Γ C] [ContinuousSMul Γ C]
  {E : EquivariantVectorBundle.{u, v, 0, t} ℂ Γ C} {m : E.InvariantInnerProduct}

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
/-- A vector bundle is the vector bundle of its bundle of frames. -/
theorem OrthonormalFrame.exists_isBundleMap
    (h : IsTwistedBundle (1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ))
      (base : OrthonormalFrame m n → C)) (hE : ∀ x, Module.finrank ℂ (E.Fiber x) = n) :
    ∃ T : E.Total → h.unitaryBundle.Total, IsBundleMap T (EquivariantMap.id Γ C) := by
  let g : OrthonormalFrame m n × (Fin n → ℂ) → E.Total := fun z => ⟨z.1.base, z.1.linearMap z.2⟩
  have hg : Continuous g := by
    exact E.continuous_sum Finset.univ (Z := OrthonormalFrame m n × (Fin n → ℂ))
      (r := fun z => z.1.base) (continuous_base.comp continuous_fst) (fun i z => z.2 i)
      (fun i _ => (continuous_apply i).comp continuous_snd) (fun i z => z.1.vec i)
      fun i _ => (continuous_point i).comp continuous_fst
  let q : C(OrthonormalFrame m n × (Fin n → ℂ), h.unitaryBundle.Total) :=
    ⟨fun z => h.unitaryPoint z.1 z.2, (h.isOpenQuotientMap_vectorPoint _ _).continuous⟩
  have hq : IsQuotientMap q := (h.isOpenQuotientMap_vectorPoint _ _).isQuotientMap
  have hgq : Function.FactorsThrough g q := by
    rintro ⟨x, a⟩ ⟨y, b⟩ he
    obtain ⟨u, rfl, rfl⟩ := (h.principal.associatedPoint_eq_iff (unitaryRep n)).1 he
    exact (congrArg (TotalSpace.mk x.base) (x.linearMap_unitary_smul u a)).symm
  let T : C(h.unitaryBundle.Total, E.Total) := hq.lift ⟨g, hg⟩ hgq
  have hT (x : OrthonormalFrame m n) (a : Fin n → ℂ) :
      T (h.unitaryPoint x a) = ⟨x.base, x.linearMap a⟩ :=
    ContinuousMap.congr_fun (hq.lift_comp ⟨g, hg⟩ hgq) (x, a)
  have hb : IsBundleMap T (EquivariantMap.id Γ C) := by
    refine ⟨T.continuous, fun b => ?_, fun γ e => ?_⟩
    · obtain ⟨x, rfl⟩ := h.principal.surjective b
      obtain ⟨L, hL⟩ := h.exists_vectorPoint_equiv (unitaryRep n) (continuous_unitaryRep n) x
      refine ⟨L.symm.trans (LinearEquiv.ofBijective x.linearMap
        (x.bijective_linearMap (hE _))), fun v => ?_⟩
      have h1 := hL (L.symm v)
      rw [L.apply_symm_apply] at h1
      exact (congrArg T h1.symm).trans (hT x _)
    · obtain ⟨⟨x, a⟩, rfl⟩ := hq.surjective e
      refine (congrArg T (h.smul_vectorPoint _ _ γ x a)).trans ((hT _ _).trans ?_)
      exact (mk_linearMap_smul γ x a).trans (congrArg (γ • ·) (hT x a).symm)
  obtain ⟨T', hT', -⟩ := hb.exists_inverse
  exact ⟨T', hT'⟩

variable {C' : Type u'} [TopologicalSpace C'] [MulAction Γ C'] [ContinuousSMul Γ C']
  {E' : EquivariantVectorBundle.{u', v', 0, t} ℂ Γ C'}

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
/-- A bundle map induces a map of the frame bundles over the same map of the bases. -/
theorem IsBundleMap.exists_frameMap {T : E.Total → E'.Total} {f : EquivariantMap Γ C C'}
    (h : IsBundleMap T f) (m : E.InvariantInnerProduct) (m' : E'.InvariantInnerProduct) (n : ℕ) :
    ∃ φ : TwistedBundleMap Γ (unitaryGroup (Fin n) ℂ) (OrthonormalFrame.base (m := m) (n := n))
      (OrthonormalFrame.base (m := m') (n := n)), φ.base = f.toContinuousMap := by
  choose L hL using h.linearEquivAt
  let f' : EquivariantMap Γ (⊤ : SubMulAction Γ C) C' := f.comp (subspaceInclusion ⊤)
  let L' (x : (⊤ : SubMulAction Γ C)) : E.Fiber x ≃ₗ[ℂ] E'.Fiber (f' x) := L x
  have hL' (e : {e : E.Total // e.proj ∈ (⊤ : SubMulAction Γ C)}) :
      OrthonormalFrame.totalOn (f := f') L' e = T e.1 := (hL e.1.proj e.1.2).symm
  have hc : Continuous (OrthonormalFrame.mapOn (m := m) (n := n) m' (f := f') L') :=
    OrthonormalFrame.continuous_mapOn m' (f := f') L'
      ((h.continuous.comp continuous_subtype_val).congr fun e => (hL' e).symm)
  have hs (γ : Γ) (e : {e : E.Total // e.proj ∈ (⊤ : SubMulAction Γ C)})
      (he : (γ • e.1).proj ∈ (⊤ : SubMulAction Γ C)) :
      OrthonormalFrame.totalOn (f := f') L' ⟨γ • e.1, he⟩ =
        γ • OrthonormalFrame.totalOn (f := f') L' e := by
    rw [hL', hL', h.map_smul]
  exact ⟨⟨⟨fun q => OrthonormalFrame.mapOn m' (f := f') L' ⟨q, mem_univ _⟩,
    hc.comp (continuous_id.subtype_mk _)⟩, f.toContinuousMap,
    fun u q => OrthonormalFrame.mapOn_unitary_smul m' (f := f') L' u ⟨q, mem_univ _⟩,
    fun γ q => OrthonormalFrame.mapOn_smul m' (f := f') L' hs γ ⟨q, mem_univ _⟩, f.map_smul',
    fun _ => rfl⟩, rfl⟩

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
/-- A `(Γ, U(n))`-bundle maps, over the identity, to the frame bundle of its vector bundle. -/
theorem IsTwistedBundle.exists_toFrames {X : Type u'} [TopologicalSpace X]
    [MulAction (unitaryGroup (Fin n) ℂ) X] [MulAction Γ X] {p : X → C}
    (h : IsTwistedBundle (1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ)) p)
    (m : h.unitaryBundle.InvariantInnerProduct) :
    ∃ φ : TwistedBundleMap Γ (unitaryGroup (Fin n) ℂ) p (OrthonormalFrame.base (m := m) (n := n)),
      φ.base = .id C := by
  choose L hL using h.exists_vectorPoint_equiv (unitaryRep n) (continuous_unitaryRep n)
  have := h.continuous_base
  let e (i : Fin n) : Fin n → ℂ := Pi.single i 1
  have he : LinearIndependent ℂ e := by
    have := (Pi.basisFun ℂ (Fin n)).linearIndependent
    rwa [show ⇑(Pi.basisFun ℂ (Fin n)) = e from funext fun i => Pi.basisFun_apply ℂ (Fin n) i]
      at this
  have hi (x : X) : LinearIndependent ℂ fun i => L x (e i) :=
    he.map' (L x).toLinearMap (L x).ker
  let F (x : X) : OrthonormalFrame m n := .polar m (p x) (fun i => L x (e i)) (hi x)
  have hF : Continuous F := by
    refine OrthonormalFrame.continuous_polar h.principal.continuous_proj hi fun i => ?_
    refine Continuous.congr ?_ fun x => hL x (e i)
    exact (h.isOpenQuotientMap_vectorPoint _ _).continuous.comp (continuous_id.prodMk
      continuous_const)
  refine ⟨⟨⟨F, hF⟩, .id C, fun u x => ?_, fun γ x => ?_, fun _ _ => rfl, fun _ => rfl⟩, rfl⟩
  · refine Eq.trans ?_ (OrthonormalFrame.polar_frameComb (hi x) u)
    refine OrthonormalFrame.polar_congr (hi _) _ (h.principal.proj_smul u x) fun i => ?_
    rw [← hL]
    have h1 : e i = unitaryRep n u (unitaryRep n u⁻¹ (e i)) := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [h1, h.vectorPoint_smul, hL]
    refine congrArg (TotalSpace.mk (p x)) ?_
    have h2 : unitaryRep n u⁻¹ (e i) =
        ∑ j, ((u⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) j i • e j := by
      ext k
      simp [e, Pi.single_apply, Finset.sum_apply]
    rw [h2, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  · refine Eq.trans ?_ (OrthonormalFrame.polar_translate γ (hi x))
    refine OrthonormalFrame.polar_congr (hi _) _ (h.proj_smul γ x) fun i => ?_
    rw [← OrthonormalFrame.smul_mk_translate, ← hL, ← hL, h.smul_vectorPoint]

end Frames

/-! ### Universal vector bundles -/

namespace IsTwistedBundle

variable {Γ : Type t} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  {n : ℕ}

/-- **Existence of classifying maps.** Let `X → B` be a universal `(Γ, U(n))`-bundle. Every
numerable `n`-dimensional complex `Γ`-vector bundle `E` over `C` has a bundle map to
`X ×_{U(n)} ℂⁿ`, over a `Γ`-map `C → B`. -/
theorem IsUniversal.exists_isBundleMap {X : Type u} [TopologicalSpace X]
    [MulAction (unitaryGroup (Fin n) ℂ) X] [MulAction Γ X] {B : Type v} [TopologicalSpace B]
    [MulAction Γ B] {p : X → B} {h : IsTwistedBundle (1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ)) p}
    (hu : h.IsUniversal) (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) {C : Type u'}
    [TopologicalSpace C] [MulAction Γ C] [ContinuousSMul Γ C]
    {E : EquivariantVectorBundle.{u', v', 0, t} ℂ Γ C} (hn : E.IsNumerable)
    (hE : ∀ x, Module.finrank ℂ (E.Fiber x) = n) :
    ∃ (f : EquivariantMap Γ C B) (T : E.Total → h.unitaryBundle.Total), IsBundleMap T f := by
  have : T2Space Γ := hΓ.1
  obtain ⟨m⟩ := hn.exists_invariantInnerProduct (hasLocalSection_of_isFiniteDimRealLieGroup hΓ)
  have hP := OrthonormalFrame.isTwistedBundle (m := m) hΓ hn hE
  obtain ⟨φ⟩ := hu.nonempty_bundleMap hP (OrthonormalFrame.isNumerable hΓ hn hE)
  obtain ⟨T, hT⟩ := OrthonormalFrame.exists_isBundleMap hP hE
  obtain ⟨T', hT', -⟩ := φ.exists_isBundleMap hP h
  exact ⟨_, _, hT'.comp hT⟩

variable {X B : Type t} [TopologicalSpace X] [MulAction (unitaryGroup (Fin n) ℂ) X] [MulAction Γ X]
  [TopologicalSpace B] [MulAction Γ B] {p : X → B}
  {h : IsTwistedBundle (1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ)) p}

/-- **Uniqueness of classifying maps.** Let `X → B` be a universal `(Γ, U(n))`-bundle. Two `Γ`-maps
`C → B` which are covered by bundle maps of a numerable complex `Γ`-vector bundle to
`X ×_{U(n)} ℂⁿ` are `Γ`-homotopic. -/
theorem IsUniversal.homotopic_of_isBundleMap (hu : h.IsUniversal)
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) {C : Type u'} [TopologicalSpace C]
    [MulAction Γ C] [ContinuousSMul Γ C] {E : EquivariantVectorBundle.{u', v', 0, t} ℂ Γ C}
    (hn : E.IsNumerable) {f₀ f₁ : EquivariantMap Γ C B} {T₀ T₁ : E.Total → h.unitaryBundle.Total}
    (h₀ : IsBundleMap T₀ f₀) (h₁ : IsBundleMap T₁ f₁) : EquivariantHomotopic f₀ f₁ := by
  have := h.continuous_base
  have : T2Space Γ := hΓ.1
  have hs := hasLocalSection_of_isFiniteDimRealLieGroup hΓ
  have hE (x : C) : Module.finrank ℂ (E.Fiber x) = n := by
    obtain ⟨L, -⟩ := h₀.linearEquivAt x
    rw [L.finrank_eq, h.finrank_unitaryBundle]
  obtain ⟨m⟩ := hn.exists_invariantInnerProduct hs
  have hB : h.unitaryBundle.IsNumerable := hu.isNumerable.vectorBundle _ _
  obtain ⟨m'⟩ := hB.exists_invariantInnerProduct hs
  have hP := OrthonormalFrame.isTwistedBundle (m := m) hΓ hn hE
  have hQ := OrthonormalFrame.isTwistedBundle (m := m') hΓ hB h.finrank_unitaryBundle
  obtain ⟨ψ⟩ := hu.nonempty_bundleMap hQ
    (OrthonormalFrame.isNumerable hΓ hB h.finrank_unitaryBundle)
  obtain ⟨j, hj⟩ := h.exists_toFrames m'
  let ψ' : EquivariantMap Γ B B := ⟨ψ.base, ψ.map_base⟩
  -- `ψ` covers a map which is homotopic to the identity
  have h2 : EquivariantHomotopic ψ' (EquivariantMap.id Γ B) := by
    have h3 := (hu.homotopic h (ψ.comp j) (.id p)).base
    refine (congrArg (fun g => EquivariantHomotopic g (EquivariantMap.id Γ B)) ?_).mp h3
    refine DFunLike.ext _ _ fun b => ?_
    change ψ.base (j.base b) = ψ.base b
    rw [hj]
    rfl
  have key {f : EquivariantMap Γ C B} {T : E.Total → h.unitaryBundle.Total}
      (hT : IsBundleMap T f) : ∃ φ : TwistedBundleMap Γ (unitaryGroup (Fin n) ℂ)
        (OrthonormalFrame.base (m := m) (n := n)) p, φ.base = ψ.base.comp f.toContinuousMap := by
    obtain ⟨φ, hφ⟩ := hT.exists_frameMap m m' n
    exact ⟨ψ.comp φ, congrArg ψ.base.comp hφ⟩
  obtain ⟨φ₀, hφ₀⟩ := key h₀
  obtain ⟨φ₁, hφ₁⟩ := key h₁
  have h3 : EquivariantHomotopic (ψ'.comp f₀) (ψ'.comp f₁) := by
    have h4 := (hu.homotopic hP φ₀ φ₁).base
    refine (congrArg₂ EquivariantHomotopic ?_ ?_).mp h4
    · exact DFunLike.ext _ _ fun c => DFunLike.congr_fun hφ₀ c
    · exact DFunLike.ext _ _ fun c => DFunLike.congr_fun hφ₁ c
  exact ((h2.comp_right f₀).symm.trans h3).trans (h2.comp_right f₁)

end IsTwistedBundle

end TopComb
