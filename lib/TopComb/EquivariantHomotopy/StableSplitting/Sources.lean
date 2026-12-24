module

public import TopComb.EquivariantHomotopy.StableSplitting.HalfSmash
public import TopComb.EquivariantHomotopy.Suspension.RepresentationComplex

/-!
# The sources of the splitting theorem

The splitting theorem concerns the groups `ω_nᴳ(Y) = ω₀ᴳ(Sⁿ ∧ S⁰; Y)`, `n ≥ 0`. This file collects
the properties of the sources `Sⁿ ∧ S⁰` which are used in the proof.

* `TopComb.SourceModel`: a pointed `W`-space `T'`, `W = NH/H`, which is a model of the fixed point
  space `T^H` together with an `N`-equivariant retraction `T → T'`; examples are the spheres with
  trivial action of `G` and of `W` (`TopComb.SourceModel.zeroSphere`, `TopComb.SourceModel.sphere`).
* `TopComb.IsRealStablyComplex`: `S^V ∧ T` is a pointed `G`-complex for each real representation
  `V` of `G`. This holds for `S⁰` and is inherited by `Sⁿ ∧ T`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint

namespace TopComb

universe u

/-! ### Models of the fixed points with a retraction -/

section Model

variable {G : Type*} [Group G] {H : Subgroup G}

local notation "𝒩" => Subgroup.normalizer (H : Set G)

variable (H) in
/-- A model `T'` of the fixed point space `T^H` with an `N`-equivariant retraction `T → T'`. -/
structure SourceModel {T T' : Type*} [TopologicalSpace T] [MulAction G T] [TopologicalSpace T']
    [MulAction (NormalizerQuotient H) T'] (t₀' : T') (t₀ : T) where
  /-- The model of the fixed point space. -/
  model : FixedModel (weylProj H) t₀' t₀
  /-- The retraction. -/
  proj : PointedEquivariantMap 𝒩 T (Inflated (weylProj H) T') t₀ (Inflated.of (weylProj H) t₀')
  proj_toMap : ∀ t, proj.1 (model.toMap t) = Inflated.of (weylProj H) t

/-- The pointed space `S⁰ = pt⁺` with trivial action. -/
abbrev ZeroSphere : Type u := AddBasepoint PUnit.{u + 1}

/-- The base point of `S⁰` is fixed. -/
theorem ZeroSphere.fix (G : Type*) (g : G) :
    g • (Sum.inr () : ZeroSphere.{u}) = Sum.inr () := rfl

theorem ZeroSphere.smul_eq {G : Type*} (g : G) (t : ZeroSphere.{u}) : g • t = t := by
  rcases t with ⟨⟩ | ⟨⟩ <;> rfl

namespace SourceModel

variable (H) in
/-- The space `S⁰` with trivial action. -/
def zeroSphere : SourceModel H (Sum.inr () : ZeroSphere.{u}) (Sum.inr () : ZeroSphere.{u}) where
  model := FixedModel.addBasepoint (.id _) .id (fun _ _ ↦ rfl) fun e _ ↦ ⟨e, rfl⟩
  proj := ⟨⟨ContinuousMap.id _, fun k t ↦ (ZeroSphere.smul_eq k t).trans
    (ZeroSphere.smul_eq (weylProj H k) t).symm⟩, rfl⟩
  proj_toMap t := by rcases t with ⟨⟩ | ⟨⟩ <;> rfl

variable {T T' : Type*} [TopologicalSpace T] [MulAction G T] [TopologicalSpace T']
  [MulAction (NormalizerQuotient H) T'] {t₀' : T'} {t₀ : T}

/-- Suspension with the spheres `Sⁿ` with trivial action. -/
def sphere (s : SourceModel H t₀' t₀) (n : ℕ) (ht₀' : ∀ w : NormalizerQuotient H, w • t₀' = t₀')
    (ht₀ : ∀ g : G, g • t₀ = t₀) :
    SourceModel H (Smash.base : RepSuspension _ (TrivialRep (NormalizerQuotient H) n) ht₀')
      (Smash.base : RepSuspension G (TrivialRep G n) ht₀) where
  model := (FixedModel.sphere (weylProj H) n).smashRes s.model onePoint_smul_infty
    onePoint_smul_infty ht₀' ht₀
  proj := ⟨⟨(smashFun (hs₀ := onePoint_smul_infty) (hs₀' := onePoint_smul_infty) ht₀ ht₀'
      (ContinuousMap.id (OnePoint (Fin n → ℝ)) : C(OnePoint (TrivialRep G n),
        OnePoint (TrivialRep (NormalizerQuotient H) n)))
      (s.proj.1.toContinuousMap : C(T, T')) rfl s.proj.2 :
        C(RepSuspension G (TrivialRep G n) ht₀,
          RepSuspension _ (TrivialRep (NormalizerQuotient H) n) ht₀')), fun k z ↦ by
    induction z using Smash.mk_induction with
    | h x t =>
      have h1 : k • x = x := by cases x <;> rfl
      have h2 (y : OnePoint (TrivialRep (NormalizerQuotient H) n)) : weylProj H k • y = y := by
        cases y <;> rfl
      exact congrArg₂ (fun (x : OnePoint (TrivialRep (NormalizerQuotient H) n)) (t : T') ↦
        (Smash.mk x t : RepSuspension _ (TrivialRep (NormalizerQuotient H) n) ht₀'))
          (h1.trans (h2 x).symm) (s.proj.1.map_smul k t)⟩, rfl⟩
  proj_toMap z := by
    induction z using Smash.mk_induction with
    | h x t =>
      exact congrArg (fun t : T' ↦
        (Smash.mk x t : RepSuspension _ (TrivialRep (NormalizerQuotient H) n) ht₀'))
          (s.proj_toMap t)

end SourceModel

end Model

/-! ### Cell structures -/

section Complex

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The space `S^V ∧ T` is a pointed `G`-complex for each real representation `V` of `G`. -/
def IsRealStablyComplex {T : Type u} [TopologicalSpace T] [MulAction G T] {t₀ : T}
    (ht₀ : ∀ g : G, g • t₀ = t₀) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction G V] [SMulCommClass G ℝ V],
      Nonempty (RelGCWComplex G (univ : Set (RepSuspension G V ht₀)) {Smash.base})

variable {T : Type u} [TopologicalSpace T] [MulAction G T] {t₀ : T} {ht₀ : ∀ g : G, g • t₀ = t₀}

theorem IsRealStablyComplex.isStablyComplex (h : IsRealStablyComplex ht₀) :
    IsStablyComplex ht₀ := fun V ↦
  have : SMulCommClass G ℝ V.Space := ⟨fun g r v ↦ by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_comm]⟩
  h V.Space

/-- If `S^V ∧ T` is a pointed `G`-complex for all `V`, then so is `S^V ∧ (Sⁿ ∧ T)`. -/
theorem IsRealStablyComplex.sphere (h : IsRealStablyComplex ht₀) (n : ℕ) :
    IsRealStablyComplex (suspBase (TrivialRep G n) ht₀) := fun V _ _ _ _ _ ↦ by
  obtain ⟨K⟩ := h (V × TrivialRep G n)
  let e := sphereSumHomeomorph ht₀ (LinearEquiv.refl ℝ (V × TrivialRep G n))
  have he := sphereSumHomeomorph_smul ht₀ (LinearEquiv.refl ℝ (V × TrivialRep G n))
    fun _ _ ↦ rfl
  exact ⟨(K.preimageHomeomorph e he).copy preimage_univ.symm (Set.ext fun z ↦
    ((congrArg (e z = ·) (sphereSumHomeomorph_base ht₀ _).symm).to_iff.trans
      e.injective.eq_iff).symm)⟩

section ZeroSphere

variable (G : Type*) [Group G] (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [DistribMulAction G V]

/-- The bijection `S^V → S^V ∧ S⁰`. -/
def smashZeroSphereEquiv : OnePoint V ≃ RepSuspension G V (ZeroSphere.fix.{u} G) where
  toFun v := Smash.mk v (Sum.inl PUnit.unit)
  invFun := (Smash.desc onePoint_smul_infty (ZeroSphere.fix.{u} G) (b₀ := (∞ : OnePoint V))
    onePoint_smul_infty (fun v t ↦ Sum.elim (fun _ ↦ v) (fun _ ↦ ∞) t)
      ((Homeomorph.prodSumDistrib (X := OnePoint V) (Y := PUnit.{u + 1})
        (Z := Unit)).symm.isQuotientMap.continuous_iff.2
          (continuous_sum_dom.2 ⟨continuous_fst, continuous_const⟩))
      (fun g v t ↦ by rcases t with ⟨⟩ | ⟨⟩ <;> rfl) (fun t ↦ by rcases t with ⟨⟩ | ⟨⟩ <;> rfl)
      fun _ ↦ rfl).1
  left_inv _ := rfl
  right_inv z := by
    induction z using Smash.mk_induction with
    | h v t =>
      rcases t with ⟨⟩ | ⟨⟩
      · rfl
      · exact (Smash.mk_left _).trans (Smash.mk_right v).symm

/-- The sphere `S^V` is the smash product `S^V ∧ S⁰`. -/
def smashZeroSphere : OnePoint V ≃ₜ RepSuspension G V (ZeroSphere.fix.{u} G) :=
  have : T2Space (RepSuspension G V (ZeroSphere.fix.{u} G)) := Smash.t2Space _ _
  Continuous.homeoOfEquivCompactToT2 (f := smashZeroSphereEquiv.{u} G V)
    (Collapse.continuous_mk.comp (continuous_id.prodMk continuous_const))

theorem smashZeroSphere_apply (v : OnePoint V) :
    smashZeroSphere.{u} G V v = Smash.mk v (Sum.inl PUnit.unit) := rfl

end ZeroSphere

variable (G) in
/-- The spaces `S^V ∧ S⁰` are pointed `G`-complexes, for a finite discrete group `G`. -/
theorem isRealStablyComplex_zeroSphere [Finite G] [DiscreteTopology G] :
    IsRealStablyComplex (ZeroSphere.fix.{u} G) := fun V _ _ _ _ _ ↦ by
  have : FiniteDimensional ℝ (ULift.{u} V) := Module.Finite.equiv ULift.moduleEquiv.symm
  have : SMulCommClass G ℝ (ULift.{u} V) :=
    ⟨fun g r v ↦ congrArg ULift.up (smul_comm g r v.down)⟩
  have : ContinuousConstSMul G (ULift.{u} V) :=
    ⟨fun g ↦ (DistribSMul.toLinearMap ℝ (ULift.{u} V) g).continuous_of_finiteDimensional⟩
  obtain ⟨K, -⟩ := RepSphere.exists_pointedGCWComplex_onePoint G (ULift.{u} V)
  let l : ULift.{u} V ≃ₜ V := Homeomorph.ulift
  let e : RepSuspension G V (ZeroSphere.fix.{u} G) ≃ₜ OnePoint (ULift.{u} V) :=
    (smashZeroSphere.{u} G V).symm.trans l.symm.onePointCongr
  have he : ∀ (g : G) z, e (g • z) = g • e z := fun g z ↦ by
    obtain ⟨v, rfl⟩ := (smashZeroSphere.{u} G V).surjective z
    have h1 : g • smashZeroSphere.{u} G V v = smashZeroSphere.{u} G V (g • v) := rfl
    rw [h1]
    refine (congrArg l.symm.onePointCongr ((smashZeroSphere.{u} G V).symm_apply_apply _)).trans ?_
    refine Eq.trans ?_ (congrArg (fun v ↦ g • l.symm.onePointCongr v)
      ((smashZeroSphere.{u} G V).symm_apply_apply v)).symm
    cases v <;> rfl
  refine ⟨(K.preimageHomeomorph e he).copy preimage_univ.symm (Set.ext fun z ↦ ?_)⟩
  have h2 : e Smash.base = ∞ := by
    have h3 : (Smash.base : RepSuspension G V (ZeroSphere.fix.{u} G)) =
      smashZeroSphere.{u} G V ∞ := (Smash.mk_left _).symm
    rw [h3]
    exact (congrArg l.symm.onePointCongr
      ((smashZeroSphere.{u} G V).symm_apply_apply (∞ : OnePoint V))).trans rfl
  exact ((congrArg (e z = ·) h2.symm).to_iff.trans e.injective.eq_iff).symm

end Complex

end TopComb
