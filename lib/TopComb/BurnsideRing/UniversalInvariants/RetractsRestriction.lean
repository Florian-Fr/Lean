module

public import TopComb.AdditiveInvariant.Over.Restriction
public import TopComb.AdditiveInvariant.RetractsOver.TrivialFactors
public import TopComb.BurnsideRing.UniversalInvariants.PointedRetracts

/-!
# Restriction and internal products for `U(G; X)`, for compact Lie groups

T. tom Dieck, *Transformation Groups*, IV(1.22) and IV(1.24). Let `φ : Γ → G` be a continuous
homomorphism of compact Lie groups. A finite `G`-complex, considered as a `Γ`-space, is a compact
`Γ`-ENR; so it has a class in the group `U(Γ; X)`, which is the group of compact `Γ`-ENRs over `X`
as well as the group of finite `Γ`-complexes over `X`.

* `GSpaceCat.IsGCofibration.resHom`, `GSpaceCat.isPushout_resHom`: restriction along `φ` preserves
  cofibrations and pushouts along cofibrations of compact spaces.
* `CompactGENROver.res φ`: the restriction of a compact `G`-ENR over `X`.
* `UniversalAdditiveGroupOver.restrictLie φ : U(G; X) → U(Γ; X)`, `[f] ↦ [f]`. If the image of `φ`
  has finite index, this is the homomorphism `UniversalAdditiveGroupOver.restrict`
  (`restrictLie_eq_restrict`).
* `UniversalAdditiveGroupOver.diagMulLie : U(G; X) × U(G; Y) → U(G; X × Y)`,
  `([f], [g]) ↦ [f × g]`, the restriction of the external product along the diagonal. If `X` and `Y`
  are points, it is the product of the ring `U(G)` (`pointEquiv_diagMulLie`).
-/

@[expose] public section

noncomputable section

attribute [-instance] PUnit.instMulAction PUnit.instSMul_mathlib

open Set Topology CategoryTheory MulAction

universe u

namespace TopComb

local notation "I" => unitInterval

variable {Γ G : Type u} [Group Γ] [TopologicalSpace Γ] [Group G] [TopologicalSpace G]

/-! ### Restriction of cofibrations and pushouts -/

namespace GSpaceCat

section Cofibration

attribute [local instance] homotopyAction

/-- **Restriction preserves cofibrations**: an injective `G`-cofibration of a compact space into a
Hausdorff space is a `Γ`-cofibration, for `φ : Γ → G`. -/
theorem IsGCofibration.resHom (φ : Γ →ₜ* G) {A X : GSpaceCat.{u} G} [CompactSpace A] [T2Space X]
    {k : A ⟶ X} (hk : IsGCofibration k) (hinj : Function.Injective k.toFun) :
    IsGCofibration (GSpaceCat.resHom φ k) := by
  classical
  -- the universal example `T = X × {0} ∪ A × I`
  have : ContinuousSMul G (X × I) := continuousSMul_homotopyAction
  have hrk : ∀ (g : G) x, x ∈ range k.toFun → g • x ∈ range k.toFun := by
    rintro g _ ⟨a, rfl⟩
    exact ⟨g • a, k.map_smul g a⟩
  let S : SubMulAction G (X × I) :=
    ⟨{p | p.2 = 0 ∨ p.1 ∈ range k.toFun}, fun g p hp => hp.imp id (hrk g p.1)⟩
  let T : GSpaceCat.{u} G := ⟨S⟩
  let i : X ⟶ T := ⟨⟨fun x => ⟨(x, 0), .inl rfl⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩, fun _ _ => rfl⟩
  obtain ⟨R, hR0, hRG, hRk⟩ := hk T i
    ⟨fun p => ⟨(k.toFun p.2, p.1), .inr ⟨p.2, rfl⟩⟩,
      ((k.toFun.continuous.comp continuous_snd).prodMk continuous_fst).subtype_mk _⟩
    (fun a => rfl) fun t g a => Subtype.ext (Prod.ext (k.map_smul g a) rfl)
  let e : A ≃ₜ range k.toFun :=
    (k.toFun.continuous.isClosedEmbedding hinj).isEmbedding.toHomeomorph
  have he : ∀ a (h : k.toFun a ∈ range k.toFun), e.symm ⟨k.toFun a, h⟩ = a := fun a h =>
    e.symm_apply_apply a
  have hcl : IsClosed (range k.toFun) := (isCompact_range k.toFun.continuous).isClosed
  intro Z f h h0 hG
  let q : S → Z := fun p => if hp : p.1.1 ∈ range k.toFun then h (p.1.2, e.symm ⟨p.1.1, hp⟩)
    else f.toFun p.1.1
  have hq1 : ∀ (a : A) (t : I) (hp : (k.toFun a, t) ∈ S), q ⟨(k.toFun a, t), hp⟩ = h (t, a) :=
    fun a t hp => (dite_eq_left (c := k.toFun a ∈ range k.toFun) ⟨a, rfl⟩).trans
      (congrArg (fun a => h (t, a)) (he a _))
  have hq0 : ∀ (x : X) (hp : (x, (0 : I)) ∈ S), q ⟨(x, 0), hp⟩ = f.toFun x := fun x hp => by
    by_cases hx : x ∈ range k.toFun
    · obtain ⟨a, rfl⟩ := hx
      exact (hq1 a 0 hp).trans (h0 a)
    · exact dite_eq_right hx
  have hqc : Continuous q := by
    have hC₁ : IsClosed {p : S | p.1.1 ∈ range k.toFun} :=
      hcl.preimage (continuous_fst.comp continuous_subtype_val)
    have hC₂ : IsClosed {p : S | p.1.2 = 0} :=
      isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
    have h₁ : ContinuousOn q {p : S | p.1.1 ∈ range k.toFun} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : {p : S | p.1.1 ∈ range k.toFun}.domRestrict q =
          fun p => h (p.1.1.2, e.symm ⟨p.1.1.1, p.2⟩) := funext fun p => dite_eq_left p.2
      rw [this]
      fun_prop
    have h₂ : ContinuousOn q {p : S | p.1.2 = 0} := by
      have hx : Continuous fun p : S => p.1.1 := continuous_fst.comp continuous_subtype_val
      have hf : Continuous fun p : S => f.toFun p.1.1 := f.toFun.continuous.comp hx
      refine hf.continuousOn.congr ?_
      rintro ⟨⟨x, t⟩, hp⟩ (rfl : t = 0)
      exact hq0 x hp
    rw [← continuousOn_univ]
    refine (h₁.union_of_isClosed h₂ hC₁ hC₂).mono fun p _ => ?_
    exact p.2.elim .inr .inl
  have hqG : ∀ (γ : Γ) (p : S), q (φ γ • p) = γ • q p := by
    rintro γ ⟨⟨x, t⟩, hp⟩
    by_cases hx : x ∈ range k.toFun
    · obtain ⟨a, rfl⟩ := hx
      refine Eq.trans ?_ ((hG t γ a).trans (congrArg (γ • ·) (hq1 a t hp).symm))
      have : φ γ • (⟨(k.toFun a, t), hp⟩ : S) =
          ⟨(k.toFun (φ γ • a), t), .inr ⟨_, rfl⟩⟩ :=
        Subtype.ext (Prod.ext (k.map_smul _ a).symm rfl)
      rw [this]
      exact hq1 (φ γ • a) t _
    · obtain rfl : t = 0 := hp.resolve_right hx
      rw [hq0 x hp]
      exact (hq0 (φ γ • x) _).trans (f.map_smul γ x)
  refine ⟨⟨fun p => q (R p), hqc.comp R.continuous⟩, fun x => ?_, fun t γ x => ?_, fun t a => ?_⟩
  · exact (congrArg q (hR0 x)).trans (hq0 x _)
  · exact (congrArg q (hRG t (φ γ) x)).trans (hqG γ _)
  · exact (congrArg q (hRk t a)).trans (hq1 a t _)

end Cofibration

/-- **Restriction preserves pushouts** of compact Hausdorff spaces along cofibrations. -/
theorem isPushout_resHom (φ : Γ →ₜ* G) [LocallyCompactSpace G] {Z₀ Z₁ Z₂ P : GSpaceCat.{u} G}
    [CompactSpace Z₁] [CompactSpace Z₂] [T2Space P] {k : Z₀ ⟶ Z₁} {l : Z₀ ⟶ Z₂} {j₁ : Z₁ ⟶ P}
    {j₂ : Z₂ ⟶ P} (hk : IsGCofibration k) (hP : IsPushout k l j₁ j₂) :
    IsPushout (resHom φ k) (resHom φ l) (resHom φ j₁) (resHom φ j₂) := by
  obtain ⟨-, hjinj, hcov, hmeet, hinj⟩ := points_of_isPushout hk hP
  have hw : ∀ a, j₁.toFun (k.toFun a) = j₂.toFun (l.toFun a) := fun a =>
    congrArg (fun f : Z₀ ⟶ P => f.toFun a) hP.w
  refine isPushout_of_isClosedMap (hom_ext_apply hw) j₁.toFun.continuous.isClosedMap
    j₂.toFun.continuous.isClosedMap hcov hjinj (fun x y h => ?_) fun x x' h => ?_
  · obtain ⟨a, rfl⟩ := hmeet x y h
    exact ⟨a, rfl, hjinj ((hw a).symm.trans h)⟩
  · by_cases hx : x ∈ range k.toFun
    · by_cases hx' : x' ∈ range k.toFun
      · obtain ⟨a, ha⟩ := hx
        obtain ⟨a', ha'⟩ := hx'
        exact .inr ⟨a, a', ha, ha'⟩
      · exact .inl (hinj x' x hx' h.symm).symm
    · exact .inl (hinj x x' hx h)

/-- The restriction of a `G`-ENR along `φ : Γ → G` is a `Γ`-ENR. -/
theorem isGENR_res (φ : Γ →ₜ* G) {Z : GSpaceCat.{u} G} (hZ : IsGENR G Z) :
    IsGENR Γ (GSpaceCat.res φ Z) :=
  let _ : MulAction Γ Z := MulAction.compHom Z φ.toMonoidHom
  have h : IsGENR Γ Z := hZ.of_monoidHom φ.toMonoidHom φ.continuous_toFun fun _ _ => rfl
  h

end GSpaceCat

open GSpaceCat

/-! ### Restriction of retracts and complexes -/

/-- **The restriction** of a compact `G`-ENR over `X` along a continuous homomorphism `φ : Γ → G`: a
compact `Γ`-ENR over `X`. -/
def CompactGENROver.res (φ : Γ →ₜ* G) {X : GSpaceCat.{u} G} (Z : CompactGENROver X) :
    CompactGENROver (GSpaceCat.res φ X) where
  space := GSpaceCat.res φ Z.space
  map := resHom φ Z.map
  compact := inferInstanceAs (CompactSpace Z.space)
  isGENR := GSpaceCat.isGENR_res φ Z.isGENR

namespace UniversalAdditiveGroupOver

variable [IsTopologicalGroup Γ] [CompactSpace Γ]
  [hΓ : Fact (TopologicalGroup.IsFiniteDimRealLieGroup Γ)] [IsTopologicalGroup G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (φ : Γ →ₜ* G) {X Y : GSpaceCat.{u} G}

/-- **The class of the restriction** of a finite `G`-complex over `X`, in the group of compact
`Γ`-ENRs over `X`. -/
def resClass {Z : FiniteGComplex G} (f : Z.space ⟶ X) :
    RetractClassGroupOver (GSpaceCat.res φ X) :=
  .of ((CompactGENROver.ofComplex hG f).res φ)

theorem eulerHom_resClass {Z : FiniteGComplex G} (f : Z.space ⟶ X)
    (α : OrbitComponent Γ (GSpaceCat.res φ X)) :
    RetractClassGroupOver.eulerHom α (resClass hG φ f) = fiberEulerChar α (resHom φ f) := rfl

/-- The class of the restriction is an additive invariant of finite `G`-complexes over `X`. -/
def restrictInvariant :
    FiniteAdditiveInvariantOver X (RetractClassGroupOver (GSpaceCat.res φ X)) where
  toFun _ f := resClass hG φ f
  congr' {Z₀ Z₁ f₀ f₁} σ hσ h := RetractClassGroupOver.ext_eulerHom fun α => by
    have : CompactSpace (GSpaceCat.res φ Z₀.space) := Z₀.compactSpace
    have : CompactSpace (GSpaceCat.res φ Z₁.space) := Z₁.compactSpace
    rw [eulerHom_resClass, eulerHom_resClass]
    exact (isGENR_res φ (Z₀.isGENR hG)).fiberEulerChar_eq_of_isGHomotopyEquiv hΓ.out
      (isGENR_res φ (Z₁.isGENR hG)) α (hσ.resHom φ) (h.resHom φ)
  pushout' {Z₀ Z₁ Z₂ Z k l j₁ j₂} hk hP f := RetractClassGroupOver.ext_eulerHom fun α => by
    have := Z₀.compactSpace
    have := Z₁.compactSpace
    have := Z₂.compactSpace
    have := Z₁.t2Space
    have := Z.t2Space
    have : CompactSpace (GSpaceCat.res φ Z₀.space) := Z₀.compactSpace
    have : CompactSpace (GSpaceCat.res φ Z₁.space) := Z₁.compactSpace
    have : CompactSpace (GSpaceCat.res φ Z₂.space) := Z₂.compactSpace
    have : CompactSpace (GSpaceCat.res φ Z.space) := Z.compactSpace
    rw [map_add, map_add, eulerHom_resClass, eulerHom_resClass, eulerHom_resClass,
      eulerHom_resClass]
    exact (isGENR_res φ (Z₀.isGENR hG)).fiberEulerChar_isPushout hΓ.out
      (isGENR_res φ (Z₁.isGENR hG)) (isGENR_res φ (Z₂.isGENR hG)) (isGENR_res φ (Z.isGENR hG))
      (hk.resHom φ (points_of_isPushout hk hP).1) (isPushout_resHom φ hk hP) (resHom φ f) α
  empty' Z f h := RetractClassGroupOver.ext_eulerHom fun α => by
    rw [map_zero, eulerHom_resClass]
    exact RetractClassGroupOver.fiberEulerChar_of_isEmpty (Z := GSpaceCat.res φ Z.space) h
      (resHom φ f) α

/-! ### The homomorphism `U(φ)` -/

section Restrict

variable [T2Space Γ] [FiniteFixedOrbits Γ] [T2Space G] [FiniteFixedOrbits G]

/-- **The homomorphism `U(φ) : U(G; X) → U(Γ; X)`** induced by a continuous homomorphism
`φ : Γ → G` of compact Lie groups (tom Dieck IV(1.22)): the class of a finite `G`-complex
`f : Z → X` is mapped to the class of the compact `Γ`-ENR `f : Z → X`. -/
def restrictLie : UniversalAdditiveGroupOver X →+ UniversalAdditiveGroupOver (GSpaceCat.res φ X) :=
  (RetractClassGroupOver.universalEquiv (GSpaceCat.res φ X)).symm.toAddMonoidHom.comp
    (lift (restrictInvariant hG φ))

/-- The value of `U(φ)` on `[f]`, in the group of compact `Γ`-ENRs over `X`. -/
theorem universalEquiv_restrictLie {Z : FiniteGComplex G} (f : Z.space ⟶ X) :
    RetractClassGroupOver.universalEquiv (GSpaceCat.res φ X) (restrictLie hG φ (mk f)) =
      .of ((CompactGENROver.ofComplex hG f).res φ) := by
  refine (AddEquiv.apply_symm_apply _ _).trans ?_
  exact lift_mk (restrictInvariant hG φ) f

/-- **`U(φ) [f] = [f]`**: if a finite `Γ`-complex `h : W → X` is `Γ`-homotopy equivalent over `X` to
the restriction of a finite `G`-complex `f : Z → X`, then `U(φ) [f] = [h]`. -/
theorem restrictLie_mk {Z : FiniteGComplex G} (f : Z.space ⟶ X) {W : FiniteGComplex Γ}
    (h : W.space ⟶ GSpaceCat.res φ X) (σ : W.space ⟶ GSpaceCat.res φ Z.space)
    (hσ : IsGHomotopyEquiv σ) (hh : GHomotopic (σ ≫ resHom φ f) h) :
    restrictLie hG φ (mk f) = mk h := by
  refine (RetractClassGroupOver.universalEquiv (GSpaceCat.res φ X)).injective ?_
  rw [universalEquiv_restrictLie, RetractClassGroupOver.universalEquiv_mk]
  refine (RetractClassGroupOver.of_eq_of_iff.2 fun α => ?_).symm
  have := W.compactSpace
  have : CompactSpace (GSpaceCat.res φ Z.space) := Z.compactSpace
  exact (W.isGENR hΓ.out).fiberEulerChar_eq_of_isGHomotopyEquiv hΓ.out
    (isGENR_res φ (Z.isGENR hG)) α hσ hh

/-- `U(φ)` is the only homomorphism with these values. -/
theorem eq_restrictLie
    (U : UniversalAdditiveGroupOver X →+ UniversalAdditiveGroupOver (GSpaceCat.res φ X))
    (h : ∀ (Z : FiniteGComplex G) (f : Z.space ⟶ X),
      RetractClassGroupOver.universalEquiv (GSpaceCat.res φ X) (U (mk f)) =
        .of ((CompactGENROver.ofComplex hG f).res φ)) : U = restrictLie hG φ :=
  hom_ext fun Z f => (RetractClassGroupOver.universalEquiv (GSpaceCat.res φ X)).injective
    ((h Z f).trans (universalEquiv_restrictLie hG φ f).symm)

/-- If the image of `φ` has finite index in `G`, then `U(φ)` is the homomorphism `restrict φ`
defined by finite `Γ`-complexes. -/
theorem restrictLie_eq_restrict (hφ : φ.toMonoidHom.range.FiniteIndex) :
    restrictLie hG φ (X := X) = restrict φ hφ :=
  hom_ext fun Z f => by
    rw [restrict_mk]
    exact restrictLie_mk hG φ f (W := Z.res φ hφ) (resHom φ f) (𝟙 _)
      (isGHomotopyEquiv_of_homeomorph (𝟙 _) (.refl _) fun _ => rfl) (gHomotopic_refl _)

end Restrict

end UniversalAdditiveGroupOver

/-! ### The internal product -/

section Diagonal

/-- **The product of two compact `G`-ENRs** `f : Z → X` and `g : W → Y` with the diagonal action:
the compact `G`-ENR `f × g : Z × W → X × Y`. -/
def CompactGENROver.diagProd [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {X Y : GSpaceCat.{u} G} (Z : CompactGENROver X) (W : CompactGENROver Y) :
    CompactGENROver (X.diagProd Y) where
  space := Z.space.diagProd W.space
  map := resHom (diagHom G) (extProdHom Z.map W.map)
  compact := inferInstanceAs (CompactSpace (Z.space × W.space))
  isGENR :=
    have h : IsGENR G (Z.space × W.space) := Z.isGENR.prod hG W.isGENR
    h

namespace UniversalAdditiveGroupOver

variable [IsTopologicalGroup G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] [T2Space G] [FiniteFixedOrbits G]
  [FiniteFixedOrbits (G × G)] {X Y : GSpaceCat.{u} G}

/-- **The bilinear map `U(G; X) × U(G; Y) → U(G; X × Y)`** for a compact Lie group: the restriction
of the external product along the diagonal `G → G × G` (tom Dieck IV(1.24)). -/
def diagMulLie : UniversalAdditiveGroupOver X →+ UniversalAdditiveGroupOver Y →+
    UniversalAdditiveGroupOver (X.diagProd Y) :=
  (AddMonoidHom.compHom (restrictLie (isFiniteDimRealLieGroup_prod hG.out hG.out)
    (diagHom G))).comp extMul

/-- The pairing is the external product followed by restriction along the diagonal. -/
theorem diagMulLie_apply (x : UniversalAdditiveGroupOver X) (y : UniversalAdditiveGroupOver Y) :
    diagMulLie x y = restrictLie (isFiniteDimRealLieGroup_prod hG.out hG.out) (diagHom G)
      (extMul x y) := rfl

/-- **`[f] [g] = [f × g]`**, in the group of compact `G`-ENRs over `X × Y`. -/
theorem universalEquiv_diagMulLie {Z W : FiniteGComplex G} (f : Z.space ⟶ X) (g : W.space ⟶ Y) :
    RetractClassGroupOver.universalEquiv (X.diagProd Y) (diagMulLie (mk f) (mk g)) =
      .of ((CompactGENROver.ofComplex hG.out f).diagProd hG.out (.ofComplex hG.out g)) := by
  rw [diagMulLie_apply, extMul_mk]
  exact universalEquiv_restrictLie _ (diagHom G) (Z := Z.extProd W) (extProdHom f g)

/-- The pairing is determined by its values on classes `[f]`, `[g]`. -/
theorem eq_diagMulLie (μ : UniversalAdditiveGroupOver X →+ UniversalAdditiveGroupOver Y →+
      UniversalAdditiveGroupOver (X.diagProd Y))
    (h : ∀ (Z W : FiniteGComplex G) (f : Z.space ⟶ X) (g : W.space ⟶ Y),
      RetractClassGroupOver.universalEquiv (X.diagProd Y) (μ (mk f) (mk g)) =
        .of ((CompactGENROver.ofComplex hG.out f).diagProd hG.out (.ofComplex hG.out g))) :
    μ = diagMulLie :=
  hom_ext fun Z f => hom_ext fun W g =>
    (RetractClassGroupOver.universalEquiv (X.diagProd Y)).injective
      ((h Z W f g).trans (universalEquiv_diagMulLie f g).symm)

section Point

omit [FiniteFixedOrbits (G × G)] in
/-- For a point `X` the isomorphisms of `U(G; X)` with `U(G)` defined by finite `G`-complexes and by
compact `G`-ENRs agree. -/
theorem pointEquiv_eq [Unique X] (x : UniversalAdditiveGroupOver X) :
    pointEquiv X x = EulerClassGroup.universalEquiv G
      (RetractClassGroupOver.pointEquiv X (RetractClassGroupOver.universalEquiv X x)) := by
  obtain ⟨Z, f, rfl⟩ := mk_surjective x
  rw [pointEquiv_mk, RetractClassGroupOver.universalEquiv_mk, RetractClassGroupOver.pointEquiv_of]
  exact (EulerClassGroup.universalEquiv_ofComplex Z).symm

attribute [local instance] UniversalAdditiveGroup.lieCommRing

/-- The product of two points is a point. -/
instance uniqueDiagProd [Unique X] [Unique Y] : Unique (X.diagProd Y) :=
  ⟨⟨resPt (diagHom G) (extPt default default)⟩, fun _ =>
    Prod.ext (Unique.eq_default _) (Unique.eq_default _)⟩

/-- **The product for points is the product of the ring `U(G)`** (tom Dieck IV(1.24)), for a compact
Lie group `G`: under the isomorphisms `U(G; pt) ≅ U(G)` the pairing becomes the multiplication. -/
theorem pointEquiv_diagMulLie [Unique X] [Unique Y] (x : UniversalAdditiveGroupOver X)
    (y : UniversalAdditiveGroupOver Y) :
    pointEquiv (X.diagProd Y) (diagMulLie x y) = pointEquiv X x * pointEquiv Y y := by
  obtain ⟨Z, f, rfl⟩ := mk_surjective x
  obtain ⟨W, g, rfl⟩ := mk_surjective y
  rw [pointEquiv_eq, pointEquiv_eq, pointEquiv_eq, universalEquiv_diagMulLie,
    RetractClassGroupOver.universalEquiv_mk, RetractClassGroupOver.universalEquiv_mk,
    ← UniversalAdditiveGroup.retractRingEquiv_apply,
    ← UniversalAdditiveGroup.retractRingEquiv_apply,
    ← UniversalAdditiveGroup.retractRingEquiv_apply, ← map_mul]
  rfl

end Point

end UniversalAdditiveGroupOver

end Diagonal

end TopComb
