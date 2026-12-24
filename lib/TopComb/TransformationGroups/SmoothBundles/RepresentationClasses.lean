/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.TransformationGroups.SmoothBundles.ClassifyingFixedPoints

/-!
# Subspaces of the fixed point set defined by classes of representations

Let `Λ` be a normal subgroup of `Γ`. For a representation `σ` of `Λ` and `γ ∈ Γ` the formula
`a ↦ σ(γ a γ⁻¹)` defines a representation `conjRep σ γ`. A `RepresentationClass Λ` is a class of
representations which is closed under isomorphism and under this action of `Γ`. It defines a
`Γ`-subspace `classSubspace E 𝒞` of the base `B` of a `Γ`-vector bundle `E`: the points of `B^Λ`
whose fibre belongs to `𝒞`.

* `conjugateClass τ`: the representations isomorphic to a `conjRep τ γ`. For the universal bundle
  `E` the subspaces `classSubspace E (conjugateClass τ)` are the subspaces `X_j` of T. tom Dieck,
  *Transformation Groups* (de Gruyter, 1987), p. 70;
* `IsTwistedBundle.IsUniversal.isClopen_classSubspace`: for the universal bundle, `classSubspace E
  𝒞` is open and closed in `B^Λ`;
* `IsTwistedBundle.IsUniversal.exists_isBundleMap_classSubspace`: bundles with fibres in `𝒞` have
  classifying maps to `classSubspace E 𝒞`;
* `IsTwistedBundle.IsUniversal.homotopic_classSubspace`: `Γ`-maps to `classSubspace E 𝒞` which are
  covered by bundle maps to `E` are `Γ`-homotopic in `classSubspace E 𝒞`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Bundle Matrix

namespace TopComb

open LinearBundle TwistedBundle EquivariantVectorBundle

universe u v w t

/-! ### Classes of representations -/

section Classes

variable {Γ : Type t} [Group Γ] {Λ : Subgroup Γ} [Λ.Normal] {V W : Type*} [AddCommGroup V]
  [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The representation `a ↦ σ(γ a γ⁻¹)` of the normal subgroup `Λ` (tom Dieck, *Transformation
Groups*, p. 70). -/
def conjRep (σ : Representation ℂ Λ V) (γ : Γ) : Representation ℂ Λ V :=
  σ.comp (MulAut.conjNormal γ).toMonoidHom

theorem conjRep_apply (σ : Representation ℂ Λ V) (γ : Γ) (a : Λ) :
    conjRep σ γ a = σ (MulAut.conjNormal γ a) :=
  rfl

theorem conjRep_conjRep (σ : Representation ℂ Λ V) (γ δ : Γ) :
    conjRep (conjRep σ γ) δ = conjRep σ (γ * δ) := by
  refine MonoidHom.ext fun a => ?_
  rw [conjRep_apply, conjRep_apply, conjRep_apply, map_mul]
  rfl

theorem conjRep_one (σ : Representation ℂ Λ V) : conjRep σ 1 = σ := by
  refine MonoidHom.ext fun a => ?_
  rw [conjRep_apply, map_one]
  rfl

/-- Isomorphic representations have isomorphic conjugates. -/
theorem nonempty_conjRep_equiv {σ : Representation ℂ Λ V} {σ' : Representation ℂ Λ W}
    (h : Nonempty (σ.Equiv σ')) (γ : Γ) : Nonempty ((conjRep σ γ).Equiv (conjRep σ' γ)) := by
  obtain ⟨e⟩ := h
  exact ⟨.mk e.toLinearEquiv fun a => e.isIntertwining' _⟩

theorem invariants_conjRep (σ : Representation ℂ Λ V) (γ : Γ) :
    (conjRep σ γ).invariants = σ.invariants := by
  ext v
  rw [Representation.mem_invariants, Representation.mem_invariants]
  exact (MulAut.conjNormal γ : Λ ≃* Λ).surjective.forall (p := fun a => σ a v = v) |>.symm

variable (Λ) in
/-- A class of complex representations of `Λ` which is closed under isomorphism and under
conjugation with the elements of `Γ`. -/
structure RepresentationClass where
  /-- The representations of the class. -/
  Mem : ∀ {V : Type v} [AddCommGroup V] [Module ℂ V], Representation ℂ Λ V → Prop
  of_equiv : ∀ {V W : Type v} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ Λ V} {σ' : Representation ℂ Λ W}, Nonempty (σ.Equiv σ') → Mem σ → Mem σ'
  conj : ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ Λ V} (γ : Γ),
    Mem σ → Mem (conjRep σ γ)

/-- The representations isomorphic to a conjugate of `τ`. -/
def conjugateClass (τ : Representation ℂ Λ V) : RepresentationClass.{v} Λ where
  Mem σ := ∃ γ : Γ, Nonempty (σ.Equiv (conjRep τ γ))
  of_equiv := by
    rintro V W _ _ _ _ σ σ' ⟨e⟩ ⟨γ, ⟨e'⟩⟩
    exact ⟨γ, ⟨e.symm.trans e'⟩⟩
  conj := by
    rintro V _ _ σ γ ⟨δ, h⟩
    refine ⟨δ * γ, ?_⟩
    rw [← conjRep_conjRep]
    exact nonempty_conjRep_equiv h γ

/-- If the classes of `τ` and `τ'` have a common element, then the class of `τ` is contained in the
class of `τ'`; hence two such classes are equal or disjoint. -/
theorem mem_conjugateClass_of_mem {τ : Representation ℂ Λ V} {τ' : Representation ℂ Λ W}
    {U U' : Type v} [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
    {σ : Representation ℂ Λ U} {σ' : Representation ℂ Λ U'} (h : (conjugateClass τ).Mem σ)
    (h' : (conjugateClass τ').Mem σ) (hσ' : (conjugateClass τ).Mem σ') :
    (conjugateClass τ').Mem σ' := by
  obtain ⟨γ, ⟨e⟩⟩ := h
  obtain ⟨γ', ⟨e'⟩⟩ := h'
  obtain ⟨δ, ⟨i⟩⟩ := hσ'
  obtain ⟨j⟩ := nonempty_conjRep_equiv ⟨e.symm.trans e'⟩ (γ⁻¹ * δ)
  rw [conjRep_conjRep, conjRep_conjRep, mul_inv_cancel_left] at j
  exact ⟨_, ⟨i.trans j⟩⟩

variable (Λ) in
/-- The class of the trivial representations. -/
def trivialClass : RepresentationClass.{v} Λ where
  Mem σ := ∀ a, σ a = 1
  of_equiv := by
    rintro V W _ _ _ _ σ σ' ⟨e⟩ h a
    refine LinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := e.toLinearEquiv.surjective w
    refine (LinearMap.congr_fun (e.isIntertwining' a) v).symm.trans ?_
    change e.toLinearEquiv (σ a v) = _
    rw [h]
    rfl
  conj γ h a := h _

/-- For a representation `τ` of `Λ`, the class of the representations `σ` without fixed vectors
such that `ℂᵏ ⊕ σ`, `ℂᵏ` with the trivial action, belongs to the class of `τ`. -/
def complementClass (k : ℕ) (τ : Representation ℂ Λ V) : RepresentationClass.{v} Λ where
  Mem σ := σ.invariants = ⊥ ∧
    ∃ γ : Γ, Nonempty (((1 : Representation ℂ Λ (Fin k → ℂ)).prod σ).Equiv (conjRep τ γ))
  of_equiv := by
    rintro V W _ _ _ _ σ σ' ⟨e⟩ ⟨h, γ, ⟨e'⟩⟩
    have he (a) (v : V) : e.toLinearEquiv (σ a v) = σ' a (e.toLinearEquiv v) :=
      LinearMap.congr_fun (e.isIntertwining' a) v
    constructor
    · refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
      obtain ⟨v, rfl⟩ := e.toLinearEquiv.surjective w
      have hv : v ∈ σ.invariants := (Representation.mem_invariants _ _).2 fun a =>
        e.toLinearEquiv.injective ((he a v).trans ((Representation.mem_invariants _ _).1 hw a))
      rw [h] at hv
      rw [(Submodule.mem_bot ℂ).1 hv, map_zero]
    · let i : ((1 : Representation ℂ Λ (Fin k → ℂ)).prod σ).Equiv
          ((1 : Representation ℂ Λ (Fin k → ℂ)).prod σ') :=
        .mk ((LinearEquiv.refl ℂ (Fin k → ℂ)).prodCongr e.toLinearEquiv) fun a =>
          LinearMap.ext fun v => Prod.ext rfl (he a v.2)
      exact ⟨γ, ⟨i.symm.trans e'⟩⟩
  conj := by
    rintro V _ _ σ γ ⟨h, δ, h'⟩
    refine ⟨by rw [invariants_conjRep, h], δ * γ, ?_⟩
    rw [← conjRep_conjRep]
    exact nonempty_conjRep_equiv h' γ

end Classes

/-! ### The subspace of a class -/

section Subspace

variable {Γ : Type t} [Group Γ] [TopologicalSpace Γ] {Λ : Subgroup Γ} {X : Type u}
  [TopologicalSpace X] [MulAction Γ X] {Y : Type*} [TopologicalSpace Y] [MulAction Γ Y]

/-- Bundle maps are isomorphisms of the representations of `Λ` on the fibres. -/
theorem IsBundleMap.nonempty_fiberRep_equiv {F : EquivariantVectorBundle.{_, v, 0, t} ℂ Γ Y}
    {E : EquivariantVectorBundle.{u, w, 0, t} ℂ Γ X} {T : F.Total → E.Total}
    {f : EquivariantMap Γ Y X} (hT : IsBundleMap T f) {y : Y}
    (hy : ∀ a : Λ, Λ.subtype a • y = y) (hfy : ∀ a : Λ, Λ.subtype a • f y = f y) :
    Nonempty ((F.fiberRep Λ.subtype y hy).Equiv (E.fiberRep Λ.subtype (f y) hfy)) := by
  obtain ⟨L, hL⟩ := hT.linearEquivAt y
  refine ⟨.mk L fun a => LinearMap.ext fun v => TotalSpace.mk_injective (F := Unit) (f y) ?_⟩
  change (⟨f y, L (F.fiberRep Λ.subtype y hy a v)⟩ : E.Total) =
    ⟨f y, E.fiberRep Λ.subtype (f y) hfy a (L v)⟩
  rw [mk_fiberRep, ← hL, ← hL, mk_fiberRep, hT.map_smul]

variable [Λ.Normal] (E : EquivariantVectorBundle.{u, v, 0, t} ℂ Γ X)
  (𝒞 : RepresentationClass.{v} Λ)

omit [TopologicalSpace Γ] [TopologicalSpace X] in
theorem subtype_smul_smul {x : X} (hx : ∀ a : Λ, Λ.subtype a • x = x) (γ : Γ) (a : Λ) :
    Λ.subtype a • (γ • x) = γ • x :=
  (normalFixedSubspace Λ X).smul_mem γ (show x ∈ normalFixedSubspace Λ X from
    fun a ha => hx ⟨a, ha⟩) a a.2

/-- **The subspace of a class of representations**: the points of the fixed point set of `Λ` over
which the fibre of `E` belongs to the class `𝒞`. -/
def classSubspace : SubMulAction Γ X where
  carrier := {x | ∃ hx : ∀ a : Λ, Λ.subtype a • x = x, 𝒞.Mem (E.fiberRep Λ.subtype x hx)}
  smul_mem' := by
    rintro γ x ⟨hx, h⟩
    refine ⟨subtype_smul_smul hx γ, 𝒞.of_equiv ?_ (𝒞.conj γ⁻¹ h)⟩
    obtain ⟨L, hL⟩ := E.linearEquivAt_smul γ x
    refine ⟨.mk L fun a => LinearMap.ext fun v => TotalSpace.mk_injective (F := Unit) (γ • x) ?_⟩
    change (⟨γ • x, L (E.fiberRep Λ.subtype x hx (MulAut.conjNormal γ⁻¹ a) v)⟩ : E.Total) =
      ⟨γ • x, E.fiberRep Λ.subtype (γ • x) (subtype_smul_smul hx γ) a (L v)⟩
    rw [mk_fiberRep, ← hL, ← hL, mk_fiberRep]
    beta_reduce
    rw [smul_smul, smul_smul]
    congr 1
    change γ * ((MulAut.conjNormal γ⁻¹ a : Λ) : Γ) = a * γ
    rw [MulAut.conjNormal_apply]
    group

variable {E 𝒞}

theorem mem_classSubspace {x : X} : x ∈ classSubspace E 𝒞 ↔
    ∃ hx : ∀ a : Λ, Λ.subtype a • x = x, 𝒞.Mem (E.fiberRep Λ.subtype x hx) :=
  Iff.rfl

theorem subtype_smul_classSubspace (a : Λ) (x : classSubspace E 𝒞) : Λ.subtype a • x = x :=
  Subtype.ext (x.2.choose a)

theorem mem_classSubspace_of_equiv {x y : X} (hx : x ∈ classSubspace E 𝒞)
    (hy : ∀ a : Λ, Λ.subtype a • y = y) (h : Nonempty ((E.fiberRep Λ.subtype x hx.choose).Equiv
      (E.fiberRep Λ.subtype y hy))) : y ∈ classSubspace E 𝒞 :=
  ⟨hy, 𝒞.of_equiv h hx.choose_spec⟩

/-- If a bundle over a space with trivial action of `Λ` has fibres in the class `𝒞`, then its bundle
maps to `E` lie over maps to the subspace of `𝒞`. -/
theorem IsBundleMap.exists_lift_classSubspace {Y : Type w} [TopologicalSpace Y] [MulAction Γ Y]
    {F : EquivariantVectorBundle.{w, v, 0, t} ℂ Γ Y} {T : F.Total → E.Total}
    {f : EquivariantMap Γ Y X} (hT : IsBundleMap T f) (hY : ∀ (a : Λ) (y : Y), Λ.subtype a • y = y)
    (hF : ∀ y, 𝒞.Mem (F.fiberRep Λ.subtype y (hY · y))) :
    ∃ f' : EquivariantMap Γ Y (classSubspace E 𝒞), ∀ y, (f' y : X) = f y := by
  have hf (y : Y) (a : Λ) : Λ.subtype a • f y = f y := by rw [← f.map_smul, hY]
  exact ⟨⟨⟨fun y => ⟨f y, hf y, 𝒞.of_equiv (hT.nonempty_fiberRep_equiv (hY · y) (hf y)) (hF y)⟩,
    f.continuous.subtype_mk _⟩, fun γ y => Subtype.ext (f.map_smul γ y)⟩, fun _ => rfl⟩

end Subspace

/-! ### The universal bundle -/

namespace IsTwistedBundle.IsUniversal

variable {Γ : Type t} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  {Λ : Subgroup Γ} [Λ.Normal] {n : ℕ} {X B : Type t} [TopologicalSpace X]
  [MulAction (unitaryGroup (Fin n) ℂ) X] [MulAction Γ X] [TopologicalSpace B] [MulAction Γ B]
  [ContinuousSMul Γ B] {p : X → B}
  {h : IsTwistedBundle (1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ)) p}
  {𝒞 : RepresentationClass.{t} Λ}

omit [ContinuousSMul Γ B] in
/-- **Existence of classifying maps to the subspace of a class.** Let `Λ` act trivially on `C`. A
numerable `Γ`-vector bundle over `C` whose fibres belong to `𝒞` has a bundle map to the universal
bundle over a `Γ`-map to the subspace of `𝒞`. -/
theorem exists_isBundleMap_classSubspace (hu : h.IsUniversal)
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) {C : Type u} [TopologicalSpace C]
    [MulAction Γ C] [ContinuousSMul Γ C] (hC : ∀ (a : Λ) (c : C), Λ.subtype a • c = c)
    {F : EquivariantVectorBundle.{u, t, 0, t} ℂ Γ C} (hn : F.IsNumerable)
    (hF : ∀ c, Module.finrank ℂ (F.Fiber c) = n)
    (hF' : ∀ c, 𝒞.Mem (F.fiberRep Λ.subtype c (hC · c))) :
    ∃ (f : EquivariantMap Γ C (classSubspace h.unitaryBundle 𝒞))
      (T : F.Total → h.unitaryBundle.Total), IsBundleMap T ((subspaceInclusion _).comp f) := by
  obtain ⟨f, T, hT⟩ := hu.exists_isBundleMap hΓ hn hF
  obtain ⟨f', hf'⟩ := hT.exists_lift_classSubspace hC hF'
  refine ⟨f', T, ?_⟩
  convert hT using 1
  exact DFunLike.ext _ _ hf'

omit [ContinuousSMul Γ B] in
/-- **Uniqueness of classifying maps to the subspace of a class.** -/
theorem homotopic_classSubspace (hu : h.IsUniversal)
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) (hΛ : IsClosed (Λ : Set Γ)) {C : Type u}
    [TopologicalSpace C] [MulAction Γ C] [ContinuousSMul Γ C]
    (hC : ∀ (a : Λ) (c : C), Λ.subtype a • c = c)
    {F : EquivariantVectorBundle.{u, v, 0, t} ℂ Γ C} (hn : F.IsNumerable)
    {f₀ f₁ : EquivariantMap Γ C (classSubspace h.unitaryBundle 𝒞)}
    {T₀ T₁ : F.Total → h.unitaryBundle.Total}
    (h₀ : IsBundleMap T₀ ((subspaceInclusion _).comp f₀))
    (h₁ : IsBundleMap T₁ ((subspaceInclusion _).comp f₁)) : EquivariantHomotopic f₀ f₁ := by
  obtain ⟨H⟩ := hu.homotopic_of_isBundleMap hΓ hn h₀ h₁
  have hH (t : unitInterval) (γ : Γ) (c : C) :
      H.toHomotopy (t, γ • c) = γ • H.toHomotopy (t, c) := H.prop' t γ c
  have hfix (z : unitInterval × C) (a : Λ) : a • H.toHomotopy z = H.toHomotopy z := by
    change Λ.subtype a • H.toHomotopy (z.1, z.2) = _
    rw [← hH, hC]
  have h0 (c : C) : H.toHomotopy (0, c) = f₀ c := H.toHomotopy.apply_zero c
  have hmem (z : unitInterval × C) : H.toHomotopy z ∈ classSubspace h.unitaryBundle 𝒞 := by
    obtain ⟨t, c⟩ := z
    have h2 : Joined (⟨f₀ c, (f₀ c).2.choose⟩ : {b : B // ∀ a : Λ, a • b = b})
        ⟨H.toHomotopy (t, c), hfix (t, c)⟩ := by
      refine ⟨⟨⟨fun s => ⟨H.toHomotopy (s * t, c), hfix (s * t, c)⟩, ?_⟩, ?_, ?_⟩⟩
      · exact (H.toHomotopy.continuous.comp ((continuous_id.mul continuous_const).prodMk
          continuous_const)).subtype_mk _
      · exact Subtype.ext ((congrArg (fun s => H.toHomotopy (s, c)) (zero_mul t)).trans (h0 c))
      · exact Subtype.ext (congrArg (fun s => H.toHomotopy (s, c)) (one_mul t))
    exact mem_classSubspace_of_equiv (f₀ c).2 (hfix (t, c))
      ((hu.joined_iff_fiberRep hΓ hΛ _ _).1 h2)
  refine ⟨⟨⟨⟨fun z => ⟨H.toHomotopy z, hmem z⟩, H.toHomotopy.continuous.subtype_mk _⟩,
    fun c => Subtype.ext (h0 c), fun c => Subtype.ext (H.toHomotopy.apply_one c)⟩,
      fun t γ c => Subtype.ext (hH t γ c)⟩⟩

omit [ContinuousSMul Γ B] in
/-- The subspace of a class is open and closed in the fixed point set of `Λ`. -/
theorem isClopen_classSubspace (hu : h.IsUniversal)
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) (hΛ : IsClosed (Λ : Set Γ)) :
    IsClopen {b : {b : B // ∀ a : Λ, a • b = b} | b.1 ∈ classSubspace h.unitaryBundle 𝒞} := by
  have : T2Space Γ := hΓ.1
  have : CompactSpace Λ := isCompact_iff_compactSpace.1 hΛ.isCompact
  have h' : IsTwistedBundle (1 : Λ →* MulAut (unitaryGroup (Fin n) ℂ)) p := h.restrictActing Λ
  have hu' : h'.IsUniversal := hu.restrictActing hΓ hΛ
  obtain ⟨f, hf, hfx⟩ := hu'.isNumerable.exists_isLocallyConstant
  have key (b c : {b : B // ∀ a : Λ, a • b = b}) (hbc : f b = f c)
      (hb : b.1 ∈ classSubspace h.unitaryBundle 𝒞) : c.1 ∈ classSubspace h.unitaryBundle 𝒞 := by
    refine mem_classSubspace_of_equiv hb c.2 ?_
    obtain ⟨b, hb'⟩ := b
    obtain ⟨c, hc'⟩ := c
    obtain ⟨x, rfl⟩ := h.principal.surjective b
    obtain ⟨y, rfl⟩ := h.principal.surjective c
    obtain ⟨ρ, hρ⟩ := h'.exists_homomorphism hb'
    obtain ⟨σ, hσ⟩ := h'.exists_homomorphism hc'
    rw [hfx x hb' ρ hρ, hfx y hc' σ hσ] at hbc
    obtain ⟨i⟩ := nonempty_unitaryHomRep_equiv_iff.2 (Quotient.exact
      (s := conjugateHomSetoid Λ (unitaryGroup (Fin n) ℂ)) hbc)
    obtain ⟨e⟩ := h.nonempty_unitaryHomRep_equiv_fiberRep hρ hb'
    obtain ⟨e'⟩ := h.nonempty_unitaryHomRep_equiv_fiberRep hσ hc'
    exact ⟨(e.symm.trans i).trans e'⟩
  have h1 : {b : {b : B // ∀ a : Λ, a • b = b} | b.1 ∈ classSubspace h.unitaryBundle 𝒞} =
      f ⁻¹' (f '' {b | b.1 ∈ classSubspace h.unitaryBundle 𝒞}) := by
    refine subset_antisymm (subset_preimage_image f _) ?_
    rintro c ⟨b, hb, hbc⟩
    exact key b c hbc hb
  rw [h1]
  exact ⟨⟨hf (f '' {b | b.1 ∈ classSubspace h.unitaryBundle 𝒞})ᶜ⟩, hf _⟩

end IsTwistedBundle.IsUniversal

end TopComb
