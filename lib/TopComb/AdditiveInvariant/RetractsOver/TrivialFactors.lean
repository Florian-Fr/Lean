module

public import TopComb.AdditiveInvariant.RetractsOver.RetractGroup
public import TopComb.AdditiveInvariant.RetractsOver.TypeBundle
public import TopComb.EulerCharacteristicBundles.ProductFormula

@[expose] public section

/-!
# Products with spaces with trivial action, and the group `U(G; X)` for a point `X`

Let `G` be a compact Lie group.

* `CompactGENROver.prodTrivial`: the space `Z × A → Z → X` over `X`, for a compact `G`-ENR
  `f : Z → X` over `X` and a compact Euclidean neighbourhood retract `A` with trivial action;
  `RetractClassGroupOver.of_prodTrivial`: `[Z × A → Z → X] = χ(A) [f]`.
* `fiberEulerChar_eq_fixedOrbitEulerChar`: if `X` has only one point, then `Z(f, α)/Aut(α)` is
  `Z^H/NH`.
* `RetractClassGroupOver.pointEquiv`: if `X` is a point, then `U(G; X)` is the group `U'(G)` of
  compact `G`-ENRs (T. tom Dieck, *Transformation Groups*, IV, p. 232).
-/

noncomputable section

open Set Topology CategoryTheory MulAction

universe u

namespace TopComb

open Cech

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G] {X : GSpaceCat.{u} G}

omit [CompactSpace G] in
/-- Compact `G`-ENRs are Hausdorff spaces. -/
instance CompactGENROver.t2Space (Z : CompactGENROver X) : T2Space Z.space :=
  have := Z.isGENR.isENR.metrizableSpace
  inferInstance

/-- The space `Z × A → Z → X` over `X`, for a compact Euclidean neighbourhood retract `A` with
trivial action. -/
def CompactGENROver.prodTrivial (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (Z : CompactGENROver X) (A : Type u) [TopologicalSpace A] [CompactSpace A] (hA : IsENR A) :
    CompactGENROver X :=
  let P := CompactGENR.prod hG ⟨Z.space, Z.isGENR⟩ (CompactGENR.trivial hG A hA)
  have := P.isGENR.continuousSMul
  { space := ⟨P⟩
    map := ⟨⟨fun p : Z.space × A => Z.map.toFun p.1,
      Z.map.toFun.continuous.comp continuous_fst⟩, fun g p => Z.map.map_smul g p.1⟩
    compact := P.compact
    isGENR := P.isGENR }

variable [IsTopologicalGroup G]

/-- **Products with a compact Euclidean neighbourhood retract `A` with trivial action**: for a
`G`-space `P` with an equivariant homeomorphism `P ≅ Z × A`,
`χ(P(f pr, α)/Aut(α)) = χ(Z(f, α)/Aut(α)) χ(A)`. -/
theorem IsGENR.fiberEulerChar_prod (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {Z P : GSpaceCat.{u} G} [CompactSpace Z] {A : Type u} [TopologicalSpace A] [CompactSpace A]
    (hA : IsENR A) (hZ : IsGENR G Z) (e : P ≃ₜ Z × A)
    (he : ∀ (g : G) p, e (g • p) = (g • (e p).1, (e p).2)) (f : Z ⟶ X) (h : P ⟶ X)
    (hh : ∀ p, h.toFun p = f.toFun (e p).1) (α : OrbitComponent G X) :
    fiberEulerChar α h = fiberEulerChar α f * Cech.eulerChar A ∅ := by
  obtain ⟨h₁, _⟩ := hZ.isENR_fiberOrbit hG f α
  let _ : MulAction α.stabilizer A :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have hfst : ∀ p : P, p ∈ α.fiber h ↔ (e p).1 ∈ α.fiber f := fun p => by
    refine and_congr ⟨fun hp k hk => ?_, fun hp k hk => e.injective ?_⟩ (by rw [hh])
    · exact congrArg Prod.fst ((he k p).symm.trans (congrArg e (hp k hk)))
    · rw [he]
      exact Prod.ext (hp k hk) rfl
  let e' : α.fiber h ≃ₜ α.fiber f × A :=
    { toFun := fun p => (⟨(e p).1, (hfst p).1 p.2⟩, (e p).2)
      invFun := fun p => ⟨e.symm (p.1, p.2), (hfst _).2 (by
        rw [e.apply_symm_apply]
        exact p.1.2)⟩
      left_inv := fun p => Subtype.ext (e.symm_apply_apply p)
      right_inv := fun p => by
        refine Prod.ext (Subtype.ext ?_) ?_
        · change (e (e.symm (p.1, p.2))).1 = p.1
          rw [e.apply_symm_apply]
        · change (e (e.symm (p.1, p.2))).2 = p.2
          rw [e.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hsm : ∀ (n : α.stabilizer) (p : α.fiber h), e' (n • p) = n • e' p := fun n p =>
    Prod.ext (Subtype.ext (congrArg Prod.fst (he n p) :)) (congrArg Prod.snd (he n p) :)
  let ε := (orbitQuotientCongr e' hsm).trans (orbitProdHomeomorphOfTrivial fun _ _ => rfl)
  exact (Cech.eulerChar_eq_of_homeomorph ε (B := ∅) preimage_empty).trans
    (h₁.eulerChar_prod_univ hA)

/-- `χ((Z × A)(f pr, α)/Aut(α)) = χ(Z(f, α)/Aut(α)) χ(A)` for a compact Euclidean neighbourhood
retract `A` with trivial action. -/
theorem fiberEulerChar_prodTrivial (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (Z : CompactGENROver X) {A : Type u} [TopologicalSpace A] [CompactSpace A] (hA : IsENR A)
    (α : OrbitComponent G X) :
    fiberEulerChar α (Z.prodTrivial hG A hA).map =
      fiberEulerChar α Z.map * Cech.eulerChar A ∅ :=
  Z.isGENR.fiberEulerChar_prod hG hA (Homeomorph.refl (Z.space × A)) (fun _ _ => rfl) Z.map
    (Z.prodTrivial hG A hA).map (fun _ => rfl) α

omit [CompactSpace G] in
/-- **The spaces `Z(f, α)/Aut(α)` over a point**: if `X` has at most one point, then
`χ(Z(f, α)/Aut(α)) = χ(Z^H/NH)` for an object `α : G/H → X`. -/
theorem fiberEulerChar_eq_fixedOrbitEulerChar [Subsingleton X] (α : OrbitComponent G X)
    {Z : GSpaceCat.{u} G} (f : Z ⟶ X) : fiberEulerChar α f = fixedOrbitEulerChar α.sub Z := by
  obtain ⟨x, hx⟩ := α.component_nonempty
  have hc : ∀ y : X, y ∈ α.component := fun y => Subsingleton.elim x y ▸ hx
  let e : α.fiber f ≃ₜ fixedSubMulAction α.sub Z :=
    { toFun := fun z => ⟨z, z.2.1⟩
      invFun := fun z => ⟨z, z.2, hc _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h₂ : IsOpenQuotientMap (Quotient.mk (orbitRel (Subgroup.normalizer (α.sub : Set G))
      (fixedSubMulAction α.sub Z))) := MulAction.isOpenQuotientMap_quotientMk
  obtain ⟨E, -⟩ := exists_homeomorph_of_isQuotientMap
    (FiberOrbit.isOpenQuotientMap_mk (α := α) (f := f)).isQuotientMap
    (h₂.comp e.isOpenQuotientMap).isQuotientMap fun z w => by
      rw [FiberOrbit.mk_eq_mk_iff]
      constructor
      · rintro ⟨n, hn, h⟩
        exact Quotient.sound ⟨⟨n, hn⟩, Subtype.ext h⟩
      · intro h
        obtain ⟨n, hn⟩ : ∃ n : Subgroup.normalizer (α.sub : Set G), n • e w = e z :=
          Quotient.exact h
        exact ⟨n, n.2, congrArg Subtype.val hn⟩
  exact Cech.eulerChar_eq_of_homeomorph E (B := ∅) preimage_empty

namespace RetractClassGroupOver

variable [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **Products with spaces with trivial action**: `[Z × A → Z → X] = χ(A) [f]` for a compact
Euclidean neighbourhood retract `A` with trivial action. -/
theorem of_prodTrivial (Z : CompactGENROver X) {A : Type u} [TopologicalSpace A] [CompactSpace A]
    (hA : IsENR A) : of (Z.prodTrivial hG.out A hA) = Cech.eulerChar A ∅ • of Z :=
  ext_eulerHom fun α => by
    rw [map_zsmul, smul_eq_mul, mul_comm]
    exact fiberEulerChar_prodTrivial hG.out Z hA α

variable (X) in
/-- **`U(G; X)` for a point `X`** (tom Dieck, p. 232): the group of compact `G`-ENRs over a point is
the group `U'(G)` of compact `G`-ENRs, by `[Z → X] ↦ u'(Z)`. -/
def pointEquiv [Unique X] : RetractClassGroupOver X ≃+ EulerClassGroup G :=
  have key : ∀ Z W : CompactGENROver X, of Z = of W ↔
      EulerClassGroup.of ⟨Z.space, Z.isGENR⟩ = EulerClassGroup.of ⟨W.space, W.isGENR⟩ := by
    intro Z W
    rw [of_eq_of_iff, EulerClassGroup.of_eq_of_iff]
    constructor
    · intro h K hK
      have hx : (default : X) ∈ fixedSet K X := fun _ _ => Subsingleton.elim _ _
      have := h (.ofPoint K hK hx)
      rwa [fiberEulerChar_eq_fixedOrbitEulerChar, fiberEulerChar_eq_fixedOrbitEulerChar] at this
    · intro h α
      rw [fiberEulerChar_eq_fixedOrbitEulerChar, fiberEulerChar_eq_fixedOrbitEulerChar]
      exact h α.sub α.isClosed_sub
  let φ : RetractClassGroupOver X → EulerClassGroup G :=
    Quotient.lift (fun Z => EulerClassGroup.of ⟨Z.space, Z.isGENR⟩) fun Z W h =>
      (key Z W).1 (Quotient.sound h)
  AddEquiv.ofBijective (AddMonoidHom.mk' φ (by
    intro x y
    obtain ⟨Z, rfl⟩ := of_surjective x
    obtain ⟨W, rfl⟩ := of_surjective y
    rfl)) ⟨by
      intro x y h
      obtain ⟨Z, rfl⟩ := of_surjective x
      obtain ⟨W, rfl⟩ := of_surjective y
      exact (key Z W).2 h, by
      intro y
      obtain ⟨Y, rfl⟩ := EulerClassGroup.of_surjective y
      have := Y.isGENR.continuousSMul
      exact ⟨of ⟨⟨Y⟩, ⟨⟨fun _ => default, continuous_const⟩, fun _ _ => Subsingleton.elim _ _⟩,
        Y.isGENR⟩, rfl⟩⟩

/-- The value of `pointEquiv` on the class of a compact `G`-ENR. -/
theorem pointEquiv_of [Unique X] (Z : CompactGENROver X) :
    pointEquiv X (of Z) = EulerClassGroup.of ⟨Z.space, Z.isGENR⟩ := rfl

end RetractClassGroupOver

end TopComb
