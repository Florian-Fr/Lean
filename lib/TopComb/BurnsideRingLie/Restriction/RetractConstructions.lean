module

public import TopComb.BurnsideRingLie.Restriction.TwistedFibres
public import TopComb.BurnsideRing.UniversalInvariants.RetractsRestriction

/-!
# Induction, restriction and products on the classes of compact `G`-ENRs over a space

T. tom Dieck, *Transformation Groups*, IV(1.34), Exercise 4. For compact Lie groups let `U(G; X)` be
the group of classes of compact `G`-ENRs `f : Z → X` over the `G`-space `X`
(`RetractClassGroupOver X`). The following constructions on representatives preserve the equivariant
ENR property and are well defined on classes.

* **Restriction** (IV(1.22)): `f ↦ f`, considered as a `Γ`-map, for a homomorphism `φ : Γ → G`
  (`RetractClassGroupOver.of_res_congr`, `RetractClassGroupOver.restrict`).
* **Products** (IV(1.23)): `(f, g) ↦ f × g` (`RetractClassGroupOver.of_extProd_congr`,
  `RetractClassGroupOver.extMul`), and the internal product
  (`RetractClassGroupOver.of_diagProd_congr`).
* **Induction** (IV(1.21)): `f ↦ G ×_H f`, for a closed subgroup `H` of `G`. The induced map
  `U(H; X) → U(G; G ×_H X)` is an isomorphism (`RetractClassGroupOver.induceEquiv`).

The first two statements follow from the formula for the Euler characteristics of twisted fibres.
For induction the numbers `χ_c(Z(β)/H)` of `f` and of `G ×_H f` are compared.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction

universe u

namespace TopComb

/-- Two orbit spaces are homeomorphic if there is a homeomorphism which identifies the orbits; the
Euler characteristics agree. -/
theorem eulerChar_orbitSpace_congr {L M A B : Type u} [Group L] [Group M] [TopologicalSpace A]
    [TopologicalSpace B] [MulAction L A] [MulAction M B] (e : A ≃ₜ B)
    (he : ∀ a a' : A, (∃ l : L, l • a' = a) ↔ ∃ m : M, m • e a' = e a) :
    Cech.eulerChar (orbitRel.Quotient L A) ∅ = Cech.eulerChar (orbitRel.Quotient M B) ∅ := by
  obtain ⟨E, -⟩ := exists_homeomorph_of_isQuotientMap
    (isQuotientMap_quotient_mk' (s := orbitRel L A))
    ((isQuotientMap_quotient_mk' (s := orbitRel M B)).comp e.isQuotientMap) fun a a' => by
      constructor
      · exact fun h => Quotient.sound ((he a a').1 (Quotient.exact h))
      · exact fun h => Quotient.sound ((he a a').2 (Quotient.exact h))
  exact Cech.eulerChar_eq_of_homeomorph E rfl

/-! ### Restriction -/

section Restriction

variable {Γ G : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [hΓ : Fact (TopologicalGroup.IsFiniteDimRealLieGroup Γ)] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]
  [T2Space G] (φ : Γ →ₜ* G) {X : GSpaceCat.{u} G}

namespace RetractClassGroupOver

variable [FiniteFixedOrbits G]

/-- **The class of the restriction is well defined** (tom Dieck IV(1.34), Exercise 4, for (1.22)):
if two compact `G`-ENRs over `X` have the same class in `U(G; X)`, then their restrictions along a
continuous homomorphism `φ : Γ → G` have the same class in `U(Γ; X)`. -/
theorem of_res_congr {Z W : CompactGENROver X} (h : of Z = of W) :
    of (Z.res φ) = of (W.res φ) := by
  refine of_eq_of_iff.2 fun α => ?_
  obtain ⟨x, hx⟩ := α.component_nonempty
  -- if all fibres are empty, there is nothing to prove
  by_cases hne : IsClosed (α.stabilizer : Set Γ)
  swap
  · have hemp : ∀ Z : CompactGENROver X, fiberEulerChar α (Z.res φ).map = 0 := fun Z => by
      have hV : IsEmpty (α.fiber (Z.res φ).map) := by
        by_contra hV
        exact hne (isClosed_stabilizer_of_nonempty_fiber (Z.res φ).isGENR _ (not_isEmpty_iff.1 hV))
      have : IsEmpty (FiberOrbit α (Z.res φ).map) :=
        ⟨fun q => hV.false (FiberOrbit.mk_surjective q).choose⟩
      exact Cech.eulerChar_of_isEmpty _ _
    rw [hemp, hemp]
  have : CompactSpace α.stabilizer := isCompact_iff_compactSpace.1 hne.isCompact
  have hL := isFiniteDimRealLieGroup_subgroup_of_isClosed hΓ.out _ hne
  -- the object `β` of `π₀(G, X)`
  let K : Subgroup G := α.sub.map φ.toMonoidHom
  have hK : IsClosed (K : Set G) := (α.isClosed_sub.isCompact.image φ.continuous_toFun).isClosed
  have hfix : ∀ (Y : GSpaceCat.{u} G) (y : Y), y ∈ fixedSet K Y ↔
      GSpaceCat.resPt φ y ∈ fixedSet α.sub (GSpaceCat.res φ Y) := fun Y y =>
    ⟨fun hy k hk => hy _ ⟨k, hk, rfl⟩, by
      rintro hy _ ⟨k, hk, rfl⟩
      exact hy k hk⟩
  have hxK : (show X from x) ∈ fixedSet K X := (hfix X x).2 (α.component_subset hx)
  let β : OrbitComponent G X := .ofPoint K hK hxK
  have hcomp : ∀ y : X, y ∈ β.component ↔ GSpaceCat.resPt φ y ∈ α.component := fun y => by
    rw [OrbitComponent.component_ofPoint, OrbitComponent.mem_component_iff_joinedIn hx]
    exact ⟨fun ⟨γ, hγ⟩ => ⟨γ, fun t => (hfix X _).1 (hγ t)⟩,
      fun ⟨γ, hγ⟩ => ⟨γ, fun t => (hfix X _).2 (hγ t)⟩⟩
  let θ : α.stabilizer →* β.stabilizer :=
    (φ.toMonoidHom.comp α.stabilizer.subtype).codRestrict _ fun n => by
      refine ⟨Subgroup.mem_normalizer_iff.2 fun g => ?_, fun y hy => (hcomp _).2 ?_⟩
      · constructor
        · rintro ⟨k, hk, rfl⟩
          exact ⟨n * k * (n : Γ)⁻¹, (Subgroup.mem_normalizer_iff.1 n.2.1 k).1 hk, by simp⟩
        · rintro ⟨k, hk, hkg⟩
          refine ⟨(n : Γ)⁻¹ * k * n, (Subgroup.mem_normalizer_iff''.1 n.2.1 k).1 hk, ?_⟩
          have hkg' : φ.toMonoidHom k = φ.toMonoidHom n * g * (φ.toMonoidHom n)⁻¹ := hkg
          rw [map_mul, map_mul, map_inv, hkg']
          group
      · exact n.2.2 _ ((hcomp y).1 hy)
  have hθ : Continuous θ := (φ.continuous_toFun.comp continuous_subtype_val).subtype_mk _
  let _ : MulAction α.stabilizer PUnit.{u + 1} :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have : ContinuousSMul α.stabilizer PUnit.{u + 1} := ⟨continuous_const⟩
  have hE : IsGENR α.stabilizer PUnit.{u + 1} := isGENR_of_finite_t2Space hL _
  have key : ∀ Z : CompactGENROver X, fiberEulerChar α (Z.res φ).map =
      Cech.eulerChar (TwistedOrbit θ PUnit.{u + 1} Z.map) ∅ := fun Z => by
    have hmem : ∀ z : Z.space, GSpaceCat.resPt φ z ∈ α.fiber (Z.res φ).map ↔ z ∈ β.fiber Z.map :=
      fun z => and_congr (hfix Z.space z).symm (hcomp _).symm
    let e : α.fiber (Z.res φ).map ≃ₜ PUnit.{u + 1} × PulledFiber θ Z.map :=
      { toFun := fun z => (PUnit.unit, ⟨z.1, (hmem z.1).1 z.2⟩)
        invFun := fun p => ⟨p.2.1, (hmem p.2.1).2 p.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_const.prodMk (continuous_subtype_val.subtype_mk _)
        continuous_invFun := (continuous_subtype_val.comp continuous_snd).subtype_mk _ }
    refine eulerChar_orbitSpace_congr e fun a a' => exists_congr fun l => ?_
    exact e.injective.eq_iff.symm
  rw [key, key]
  exact eulerChar_twistedOrbit_congr hL hθ hE h

variable [T2Space Γ] [FiniteFixedOrbits Γ]

variable (X) in
/-- **Restriction on classes of compact ENRs**: the homomorphism `U(φ) : U(G; X) → U(Γ; X)`,
`[f] ↦ [f]`, for all compact `G`-ENRs over `X`, see `restrict_of`. -/
def restrict : RetractClassGroupOver X →+ RetractClassGroupOver (GSpaceCat.res φ X) :=
  ((universalEquiv (GSpaceCat.res φ X)).toAddMonoidHom.comp
    (UniversalAdditiveGroupOver.restrictLie hG.out φ)).comp (universalEquiv X).symm.toAddMonoidHom

/-- `U(φ) [f] = [f]` for every compact `G`-ENR `f : Z → X` over `X`. -/
theorem restrict_of (Z : CompactGENROver X) : restrict φ X (of Z) = of (Z.res φ) := by
  obtain ⟨Y, f, hf⟩ := exists_finiteGComplex (of Z)
  rw [← of_res_congr φ hf, ← hf]
  change universalEquiv _ (UniversalAdditiveGroupOver.restrictLie hG.out φ
    ((universalEquiv X).symm (of (.ofComplex hG.out f)))) = _
  rw [← universalEquiv_mk, AddEquiv.symm_apply_apply]
  exact UniversalAdditiveGroupOver.universalEquiv_restrictLie hG.out φ f

end RetractClassGroupOver

end Restriction

/-! ### Products -/

section Product

variable {G₁ G₂ : Type u} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
  {X : GSpaceCat.{u} G₁} {Y : GSpaceCat.{u} G₂}

/-- **The external product** `f × g : Z × W → X × Y` of a compact `G₁`-ENR over `X` and a compact
`G₂`-ENR over `Y`, a compact `(G₁ × G₂)`-ENR over `X × Y`. -/
def CompactGENROver.extProd [CompactSpace G₁] [CompactSpace G₂]
    (hG₁ : TopologicalGroup.IsFiniteDimRealLieGroup G₁)
    (hG₂ : TopologicalGroup.IsFiniteDimRealLieGroup G₂) (Z : CompactGENROver X)
    (W : CompactGENROver Y) : CompactGENROver (X.extProd Y) where
  space := Z.space.extProd W.space
  map := GSpaceCat.extProdHom Z.map W.map
  compact := inferInstanceAs (CompactSpace (Z.space × W.space))
  isGENR :=
    let _ : MulAction (G₁ × G₂) Z.space := MulAction.compHom _ (MonoidHom.fst G₁ G₂)
    let _ : MulAction (G₁ × G₂) W.space := MulAction.compHom _ (MonoidHom.snd G₁ G₂)
    have h₁ : IsGENR (G₁ × G₂) Z.space :=
      Z.isGENR.of_monoidHom (MonoidHom.fst G₁ G₂) continuous_fst fun _ _ => rfl
    have h₂ : IsGENR (G₁ × G₂) W.space :=
      W.isGENR.of_monoidHom (MonoidHom.snd G₁ G₂) continuous_snd fun _ _ => rfl
    have h : IsGENR (G₁ × G₂) (Z.space × W.space) :=
      h₁.prod (isFiniteDimRealLieGroup_prod hG₁ hG₂) h₂
    h

variable [IsTopologicalGroup G₁] [CompactSpace G₁]
  [hG₁ : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G₁)] [T2Space G₁] [FiniteFixedOrbits G₁]
  [IsTopologicalGroup G₂] [CompactSpace G₂]
  [hG₂ : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G₂)] [T2Space G₂] [FiniteFixedOrbits G₂]

namespace RetractClassGroupOver

/-- **The class of the external product is well defined** (tom Dieck IV(1.34), Exercise 4, for
(1.23)): the class of `f × g` in `U(G₁ × G₂; X × Y)` depends only on the classes of `f` and `g`, for
compact ENRs `f : Z → X` and `g : W → Y`. -/
theorem of_extProd_congr {Z Z' : CompactGENROver X} {W W' : CompactGENROver Y} (h : of Z = of Z')
    (h' : of W = of W') :
    of (Z.extProd hG₁.out hG₂.out W) = of (Z'.extProd hG₁.out hG₂.out W') := by
  have hG := isFiniteDimRealLieGroup_prod hG₁.out hG₂.out
  refine of_eq_of_iff.2 fun α => ?_
  obtain ⟨p, hp⟩ := α.component_nonempty
  by_cases hne : IsClosed (α.stabilizer : Set (G₁ × G₂))
  swap
  · have hemp : ∀ (Z : CompactGENROver X) (W : CompactGENROver Y),
        fiberEulerChar α (Z.extProd hG₁.out hG₂.out W).map = 0 := fun Z W => by
      have hV : IsEmpty (α.fiber (Z.extProd hG₁.out hG₂.out W).map) := by
        by_contra hV
        exact hne (isClosed_stabilizer_of_nonempty_fiber (Z.extProd hG₁.out hG₂.out W).isGENR _
          (not_isEmpty_iff.1 hV))
      have : IsEmpty (FiberOrbit α (Z.extProd hG₁.out hG₂.out W).map) :=
        ⟨fun q => hV.false (FiberOrbit.mk_surjective q).choose⟩
      exact Cech.eulerChar_of_isEmpty _ _
    rw [hemp, hemp]
  have : CompactSpace α.stabilizer := isCompact_iff_compactSpace.1 hne.isCompact
  have hL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hne
  -- the objects `β₁`, `β₂`
  let K₁ : Subgroup G₁ := α.sub.map (MonoidHom.fst G₁ G₂)
  let K₂ : Subgroup G₂ := α.sub.map (MonoidHom.snd G₁ G₂)
  have hK₁ : IsClosed (K₁ : Set G₁) := (α.isClosed_sub.isCompact.image continuous_fst).isClosed
  have hK₂ : IsClosed (K₂ : Set G₂) := (α.isClosed_sub.isCompact.image continuous_snd).isClosed
  have hfix : ∀ (A : GSpaceCat.{u} G₁) (B : GSpaceCat.{u} G₂) (a : A) (b : B),
      GSpaceCat.extPt a b ∈ fixedSet α.sub (A.extProd B) ↔
        a ∈ fixedSet K₁ A ∧ b ∈ fixedSet K₂ B := by
    intro A B a b
    constructor
    · refine fun h => ⟨?_, ?_⟩
      · rintro _ ⟨k, hk, rfl⟩
        exact congrArg Prod.fst (h k hk)
      · rintro _ ⟨k, hk, rfl⟩
        exact congrArg Prod.snd (h k hk)
    · exact fun h k hk => Prod.ext (h.1 _ ⟨k, hk, rfl⟩) (h.2 _ ⟨k, hk, rfl⟩)
  have hpK : p.1 ∈ fixedSet K₁ X ∧ p.2 ∈ fixedSet K₂ Y :=
    (hfix X Y p.1 p.2).1 (α.component_subset hp)
  let β₁ : OrbitComponent G₁ X := .ofPoint K₁ hK₁ hpK.1
  let β₂ : OrbitComponent G₂ Y := .ofPoint K₂ hK₂ hpK.2
  have hcomp : ∀ (x : X) (y : Y), GSpaceCat.extPt x y ∈ α.component ↔
      x ∈ β₁.component ∧ y ∈ β₂.component := fun x y => by
    rw [OrbitComponent.component_ofPoint, OrbitComponent.component_ofPoint,
      OrbitComponent.mem_component_iff_joinedIn hp]
    constructor
    · rintro ⟨γ, hγ⟩
      exact ⟨⟨γ.map (f := Prod.fst) continuous_fst, fun t => ((hfix X Y _ _).1 (hγ t)).1⟩,
        ⟨γ.map (f := Prod.snd) continuous_snd, fun t => ((hfix X Y _ _).1 (hγ t)).2⟩⟩
    · rintro ⟨⟨γ, hγ⟩, ⟨δ, hδ⟩⟩
      exact ⟨γ.prod δ, fun t => (hfix X Y _ _).2 ⟨hγ t, hδ t⟩⟩
  have hpc := (hcomp p.1 p.2).1 hp
  have hnorm : ∀ {M : Type u} [Group M] (ψ : G₁ × G₂ →* M) (n : α.stabilizer),
      ψ n ∈ Subgroup.normalizer ((α.sub.map ψ : Subgroup M) : Set M) := fun ψ n => by
    refine Subgroup.mem_normalizer_iff.2 fun g => ?_
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨n * k * (n : G₁ × G₂)⁻¹, (Subgroup.mem_normalizer_iff.1 n.2.1 k).1 hk, by
        rw [map_mul, map_mul, map_inv]⟩
    · rintro ⟨k, hk, hkg⟩
      refine ⟨(n : G₁ × G₂)⁻¹ * k * n, (Subgroup.mem_normalizer_iff''.1 n.2.1 k).1 hk, ?_⟩
      rw [map_mul, map_mul, map_inv, hkg]
      group
  let θ₁ : α.stabilizer →* β₁.stabilizer :=
    ((MonoidHom.fst G₁ G₂).comp α.stabilizer.subtype).codRestrict _ fun n =>
      OrbitComponent.mem_stabilizer_of_mem (α := β₁) (hnorm (MonoidHom.fst G₁ G₂) n) hpc.1
        ((hcomp _ _).1 (n.2.2 p hp)).1
  let θ₂ : α.stabilizer →* β₂.stabilizer :=
    ((MonoidHom.snd G₁ G₂).comp α.stabilizer.subtype).codRestrict _ fun n =>
      OrbitComponent.mem_stabilizer_of_mem (α := β₂) (hnorm (MonoidHom.snd G₁ G₂) n) hpc.2
        ((hcomp _ _).1 (n.2.2 p hp)).2
  have hθ₁ : Continuous θ₁ := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hθ₂ : Continuous θ₂ := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have hmem : ∀ (Z : CompactGENROver X) (W : CompactGENROver Y) (z : Z.space) (w : W.space),
      GSpaceCat.extPt z w ∈ α.fiber (Z.extProd hG₁.out hG₂.out W).map ↔
        z ∈ β₁.fiber Z.map ∧ w ∈ β₂.fiber W.map := fun Z W z w =>
    (and_congr (hfix Z.space W.space z w) (hcomp _ _)).trans and_and_and_comm
  have key₁ : ∀ (Z : CompactGENROver X) (W : CompactGENROver Y),
      fiberEulerChar α (Z.extProd hG₁.out hG₂.out W).map =
        Cech.eulerChar (TwistedOrbit θ₁ (PulledFiber θ₂ W.map) Z.map) ∅ := fun Z W => by
    have hc : Continuous fun q : α.fiber (Z.extProd hG₁.out hG₂.out W).map =>
        (show Z.space × W.space from q.1) := continuous_subtype_val
    have hc₁ := continuous_fst.comp hc
    have hc₂ := continuous_snd.comp hc
    let e : α.fiber (Z.extProd hG₁.out hG₂.out W).map ≃ₜ
        PulledFiber θ₂ W.map × PulledFiber θ₁ Z.map :=
      { toFun := fun q => (⟨q.1.2, ((hmem Z W q.1.1 q.1.2).1 q.2).2⟩,
          ⟨q.1.1, ((hmem Z W q.1.1 q.1.2).1 q.2).1⟩)
        invFun := fun q => ⟨(q.2.1, q.1.1), (hmem Z W q.2.1 q.1.1).2 ⟨q.2.2, q.1.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (hc₂.subtype_mk _).prodMk (hc₁.subtype_mk _)
        continuous_invFun := ((continuous_subtype_val.comp continuous_snd).prodMk
          (continuous_subtype_val.comp continuous_fst)).subtype_mk _ }
    refine eulerChar_orbitSpace_congr e fun a a' => exists_congr fun l => ?_
    exact e.injective.eq_iff.symm
  have key₂ : ∀ (Z : CompactGENROver X) (W : CompactGENROver Y),
      fiberEulerChar α (Z.extProd hG₁.out hG₂.out W).map =
        Cech.eulerChar (TwistedOrbit θ₂ (PulledFiber θ₁ Z.map) W.map) ∅ := fun Z W => by
    have hc : Continuous fun q : α.fiber (Z.extProd hG₁.out hG₂.out W).map =>
        (show Z.space × W.space from q.1) := continuous_subtype_val
    have hc₁ := continuous_fst.comp hc
    have hc₂ := continuous_snd.comp hc
    let e : α.fiber (Z.extProd hG₁.out hG₂.out W).map ≃ₜ
        PulledFiber θ₁ Z.map × PulledFiber θ₂ W.map :=
      { toFun := fun q => (⟨q.1.1, ((hmem Z W q.1.1 q.1.2).1 q.2).1⟩,
          ⟨q.1.2, ((hmem Z W q.1.1 q.1.2).1 q.2).2⟩)
        invFun := fun q => ⟨(q.1.1, q.2.1), (hmem Z W q.1.1 q.2.1).2 ⟨q.1.2, q.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (hc₁.subtype_mk _).prodMk (hc₂.subtype_mk _)
        continuous_invFun := ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
    refine eulerChar_orbitSpace_congr e fun a a' => exists_congr fun l => ?_
    exact e.injective.eq_iff.symm
  have := compactSpace_pulledFiber θ₂ W.map W.isGENR
  have := compactSpace_pulledFiber θ₁ Z'.map Z'.isGENR
  calc fiberEulerChar α (Z.extProd hG₁.out hG₂.out W).map
      = fiberEulerChar α (Z'.extProd hG₁.out hG₂.out W).map := by
        rw [key₁, key₁]
        exact eulerChar_twistedOrbit_congr hL hθ₁
          (W.isGENR.isGENR_pulledFiber θ₂ W.map hG₂.out hθ₂) h
    _ = fiberEulerChar α (Z'.extProd hG₁.out hG₂.out W').map := by
        rw [key₂, key₂]
        exact eulerChar_twistedOrbit_congr hL hθ₂
          (Z'.isGENR.isGENR_pulledFiber θ₁ Z'.map hG₁.out hθ₁) h'

variable [FiniteFixedOrbits (G₁ × G₂)]

local instance fact_prod : Fact (TopologicalGroup.IsFiniteDimRealLieGroup (G₁ × G₂)) :=
  ⟨isFiniteDimRealLieGroup_prod hG₁.out hG₂.out⟩

variable (X Y) in
/-- **The external product on classes of compact ENRs**: the bilinear map
`U(G₁; X) × U(G₂; Y) → U(G₁ × G₂; X × Y)`, `([f], [g]) ↦ [f × g]`, see `extMul_of`. -/
def extMul : RetractClassGroupOver X →+ RetractClassGroupOver Y →+
    RetractClassGroupOver (X.extProd Y) :=
  (AddMonoidHom.compHom (universalEquiv (X.extProd Y)).toAddMonoidHom).comp
    ((AddMonoidHom.compHom.flip (universalEquiv Y).symm.toAddMonoidHom).comp
      (UniversalAdditiveGroupOver.extMul.comp (universalEquiv X).symm.toAddMonoidHom))

/-- `[f] [g] = [f × g]` for all compact ENRs `f : Z → X` and `g : W → Y`. -/
theorem extMul_of (Z : CompactGENROver X) (W : CompactGENROver Y) :
    extMul X Y (of Z) (of W) = of (Z.extProd hG₁.out hG₂.out W) := by
  obtain ⟨A, f, hf⟩ := exists_finiteGComplex (of Z)
  obtain ⟨B, g, hg⟩ := exists_finiteGComplex (of W)
  rw [← of_extProd_congr hf hg, ← hf, ← hg]
  change universalEquiv _ (UniversalAdditiveGroupOver.extMul ((universalEquiv X).symm
    (of (.ofComplex hG₁.out f))) ((universalEquiv Y).symm (of (.ofComplex hG₂.out g)))) = _
  rw [← universalEquiv_mk, ← universalEquiv_mk, AddEquiv.symm_apply_apply,
    AddEquiv.symm_apply_apply, UniversalAdditiveGroupOver.extMul_mk]
  exact universalEquiv_mk _

end RetractClassGroupOver

end Product

section Diagonal

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] [T2Space G] [FiniteFixedOrbits G]
  [FiniteFixedOrbits (G × G)] {X Y : GSpaceCat.{u} G}

namespace RetractClassGroupOver

attribute [local instance] fact_prod

/-- **The class of the internal product is well defined** (tom Dieck IV(1.34), Exercise 4, for
(1.24)). -/
theorem of_diagProd_congr {Z Z' : CompactGENROver X} {W W' : CompactGENROver Y}
    (h : of Z = of Z') (h' : of W = of W') :
    of (Z.diagProd hG.out W) = of (Z'.diagProd hG.out W') :=
  of_res_congr (diagHom G) (of_extProd_congr h h')

/-- **The internal product on classes**: restriction of the external product along the diagonal. -/
theorem restrict_extMul_of (Z : CompactGENROver X) (W : CompactGENROver Y) :
    restrict (diagHom G) (X.extProd Y) (extMul X Y (of Z) (of W)) = of (Z.diagProd hG.out W) := by
  rw [extMul_of, restrict_of]
  rfl

end RetractClassGroupOver

end Diagonal

/-! ### Induction -/

section Induction

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
  {X Z : GSpaceCat.{u} H}

/-- The map `Z → G ×_H Z`, `z ↦ [1, z]`, induces a homeomorphism `Z/H ≅ (G ×_H Z)/G`. -/
def inducedOrbitHomeomorph (H : Subgroup G) (Z : GSpaceCat.{u} H) :
    orbitRel.Quotient H Z ≃ₜ orbitRel.Quotient G (GSpaceCat.induce H Z) where
  toFun := Quotient.map (fun z => (TwistedProduct.mk 1 z : TwistedProduct H Z)) (by
    rintro _ z ⟨h, rfl⟩
    exact ⟨(h : G), (TwistedProduct.mk_one_smul h z).symm⟩)
  invFun := Quotient.lift (TwistedProduct.lift (fun _ z => Quotient.mk (orbitRel H Z) z)
    fun _ h z => (Quotient.sound ⟨h, rfl⟩ : Quotient.mk (orbitRel H Z) (h • z) = _).symm) (by
      rintro _ y ⟨g, rfl⟩
      obtain ⟨g', z, rfl⟩ := TwistedProduct.mk_surjective y
      change TwistedProduct.lift _ _ (g • TwistedProduct.mk g' z) = _
      rw [TwistedProduct.smul_mk, TwistedProduct.lift_mk, TwistedProduct.lift_mk])
  left_inv q := by
    induction q using Quotient.inductionOn with | h z => ?_
    exact TwistedProduct.lift_mk _ _ _ _
  right_inv q := by
    induction q using Quotient.inductionOn with | h y => ?_
    obtain ⟨g, z, rfl⟩ := TwistedProduct.mk_surjective y
    refine (congrArg (Quotient.map _ _) (TwistedProduct.lift_mk _ _ g z)).trans ?_
    exact Quotient.sound ⟨g⁻¹, by
      change g⁻¹ • TwistedProduct.mk g z = _
      rw [TwistedProduct.smul_mk, inv_mul_cancel]⟩
  continuous_toFun :=
    (continuous_quotient_mk'.comp TwistedProduct.continuous_mk_one).quotient_lift _
  continuous_invFun := (TwistedProduct.continuous_lift
    (continuous_quotient_mk'.comp continuous_snd)).quotient_lift _

/-- **The type of the point `[1, z]`** of `G ×_H f : G ×_H Z → G ×_H X` is induced by the type of
the point `z` of `f : Z → X`. -/
theorem pointComponentClass_induceHom [T2Space Z] [T2Space (GSpaceCat.induce H Z)]
    (hH : IsClosed (H : Set G)) (f : Z ⟶ X) (g : G) (z : Z) :
    pointComponentClass (GSpaceCat.induceHom f) (TwistedProduct.mk g z) =
      ComponentClass.induce hH (pointComponentClass f z) := by
  have h₁ : (TwistedProduct.mk g z : TwistedProduct H Z) = g • TwistedProduct.mk 1 z :=
    TwistedProduct.mk_eq_smul_mk_one g z
  rw [h₁, pointComponentClass_smul, pointComponentClass, pointComponentClass,
    ComponentClass.induce_ofPoint]
  refine ComponentClass.ofPoint_eq_of_smul 1 (fun k => ?_) ?_
  · rw [inv_one, one_mul, mul_one, TwistedProduct.stabilizer_mk_one]
  · rw [one_smul]
    exact GSpaceCat.induceHom_mk f 1 z

variable [CompactSpace G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]
  [CompactSpace H] [hHL : Fact (TopologicalGroup.IsFiniteDimRealLieGroup H)]

/-- **The space `G ×_H f : G ×_H Z → G ×_H X`** for a closed subgroup `H` of `G` and a compact
`H`-ENR `f : Z → X`: a compact `G`-ENR over `G ×_H X`. -/
def CompactGENROver.induce (hH : IsClosed (H : Set G)) (Z : CompactGENROver X) :
    CompactGENROver (GSpaceCat.induce H X) where
  space := GSpaceCat.induce H Z.space
  map := GSpaceCat.induceHom Z.map
  compact := inferInstanceAs (CompactSpace (TwistedProduct H Z.space))
  isGENR := IsGENR.twistedProduct hG.out hH Z.isGENR

/-- **The numbers `χ_c(Z(β)/H)` for induced spaces**: `χ_c((G ×_H Z)(G ×_H β)/G) = χ_c(Z(β)/H)`. -/
theorem componentEulerChar_induce (hH : IsClosed (H : Set G)) (Z : CompactGENROver X)
    (c : ComponentClass H X) :
    componentEulerChar (ComponentClass.induce hH c).out (Z.induce hH).map =
      componentEulerChar c.out Z.map := by
  have := hG.out.t2Space
  have := Z.isGENR.isENR.metrizableSpace
  have := (Z.induce hH).isGENR.isENR.metrizableSpace
  have : T2Space (Z.induce hH).space := inferInstance
  have : T2Space (GSpaceCat.induce H Z.space) := this
  rw [(Z.induce hH).isGENR.componentEulerChar_eq hG.out, Z.isGENR.componentEulerChar_eq hHL.out,
    ComponentClass.mk_out, ComponentClass.mk_out]
  let S := typeStratum Z.map c
  let T := typeStratum (Z.induce hH).map (ComponentClass.induce hH c)
  let E := inducedOrbitHomeomorph H Z.space
  have hST : ∀ q, q ∈ Quotient.mk (orbitRel H Z.space) '' (S : Set Z.space) ↔
      E q ∈ Quotient.mk (orbitRel G (Z.induce hH).space) '' (T : Set (Z.induce hH).space) := by
    intro q
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨TwistedProduct.mk 1 z, ?_, rfl⟩
      exact (pointComponentClass_induceHom hH Z.map 1 z).trans
        (congrArg (ComponentClass.induce hH) hz)
    · rintro ⟨y, hy, hyq⟩
      obtain ⟨z, rfl⟩ := Quotient.exists_rep q
      refine ⟨z, ?_, rfl⟩
      obtain ⟨g, z', rfl⟩ := TwistedProduct.mk_surjective y
      obtain ⟨k, hk⟩ : ∃ k : G, k • (TwistedProduct.mk 1 z : TwistedProduct H Z.space) =
        TwistedProduct.mk g z' := Quotient.exact hyq
      rw [← hk, TwistedProduct.smul_mk] at hy
      exact ComponentClass.induce_injective hG.out hH
        ((pointComponentClass_induceHom hH Z.map _ z).symm.trans hy)
  let e : orbitRel.Quotient G T ≃ₜ orbitRel.Quotient H S :=
    (orbitQuotientSubHomeomorph T).trans
      ((E.subtype hST).symm.trans (orbitQuotientSubHomeomorph S).symm)
  refine Cech.eulerChar_eq_of_homeomorph e.onePointCongr ?_
  ext q
  induction q using OnePoint.rec with
  | infty => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | coe q => exact ⟨fun h => absurd h (OnePoint.coe_ne_infty _),
      fun h => absurd h (OnePoint.coe_ne_infty _)⟩

namespace RetractClassGroupOver

variable [T2Space G] [FiniteFixedOrbits G] [FiniteFixedOrbits H]

variable (X) in
/-- **The isomorphism `U(H; X) ≅ U(G; G ×_H X)` on classes of compact ENRs**, `[f] ↦ [G ×_H f]`,
see `induceEquiv_of`. -/
def induceEquiv (hH : IsClosed (H : Set G)) :
    RetractClassGroupOver X ≃+ RetractClassGroupOver (GSpaceCat.induce H X) :=
  ((basis X).equiv (basis (GSpaceCat.induce H X))
    (Equiv.ofBijective _ (ComponentClass.induce_bijective hG.out hH))).toAddEquiv

/-- **The class of the induced space is well defined** (tom Dieck IV(1.34), Exercise 4, for
(1.21)): the isomorphism `U(H; X) ≅ U(G; G ×_H X)` maps `[f]` to `[G ×_H f]`, for every compact
`H`-ENR `f : Z → X`. -/
theorem induceEquiv_of (hH : IsClosed (H : Set G)) (Z : CompactGENROver X) :
    induceEquiv X hH (of Z) = of (Z.induce hH) := by
  let σ := Equiv.ofBijective _ (ComponentClass.induce_bijective (X := X) hG.out hH)
  refine (basis (GSpaceCat.induce H X)).repr.injective (Finsupp.ext fun d => ?_)
  obtain ⟨c, rfl⟩ := σ.surjective d
  have h₁ : (basis (GSpaceCat.induce H X)).repr (induceEquiv X hH (of Z)) (σ c) =
      (basis X).repr (of Z) c := by
    have h₂ : (basis (GSpaceCat.induce H X)).repr (induceEquiv X hH (of Z)) =
        Finsupp.domLCongr (R := ℤ) (M := ℤ) σ ((basis X).repr (of Z)) :=
      LinearEquiv.apply_symm_apply (basis (GSpaceCat.induce H X)).repr _
    rw [h₂, Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
      Equiv.symm_apply_apply]
  rw [h₁, basis_repr_of, basis_repr_of]
  exact (componentEulerChar_induce hH Z c).symm

/-- On classes of finite complexes the isomorphism is the one of IV(1.21). -/
theorem induceEquiv_universalEquiv (hH : IsClosed (H : Set G)) (x : UniversalAdditiveGroupOver X) :
    induceEquiv X hH (universalEquiv X x) =
      universalEquiv (GSpaceCat.induce H X)
        (UniversalAdditiveGroupOver.induceEquiv X hG.out hH x) := by
  obtain ⟨Z, f, rfl⟩ := UniversalAdditiveGroupOver.mk_surjective x
  rw [universalEquiv_mk, induceEquiv_of, UniversalAdditiveGroupOver.induceEquiv_mk]
  exact (universalEquiv_mk (Z := Z.induce hH) (GSpaceCat.induceHom f)).symm

end RetractClassGroupOver

end Induction

end TopComb
