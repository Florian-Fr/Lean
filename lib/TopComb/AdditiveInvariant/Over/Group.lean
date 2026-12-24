module

public import TopComb.AdditiveInvariant.Over.Counting
public import TopComb.AdditiveInvariant.Over.Additivity
public import TopComb.AdditiveInvariant.Over.FiniteType
public import TopComb.AdditiveInvariant.GComplex.SmashRing
public import Mathlib.Algebra.Group.TransferInstance

/-!
# The groups `U(G; X)`

Let `G` be a compact group such that `NH` has finitely many orbits on `(G/K)^H` for all closed
subgroups `H`, `K` (`FiniteFixedOrbits G`; for example a compact Lie group), and `X` a `G`-space.
Following T. tom Dieck, *Transformation Groups*, IV.1, pp. 232–234, two `G`-maps `f : Z → X`,
`f' : Z' → X` from finite `G`-complexes are equivalent if the Euler characteristics of
`Z(f, α)/Aut(α)` and `Z'(f', α)/Aut(α)` agree for all objects `α` of the component category
`π₀(G, X)`.

* `TopComb.UniversalAdditiveGroupOver X = U(G; X)`: the set of equivalence classes. Addition is
  induced by the disjoint union, the zero element is `[∅ → X]`, and `-[f]` is represented by
  `Z × A → Z → X` for a finite complex `A` with trivial action and `χ(A) = -1`.
* `UniversalAdditiveGroupOver.eulerHom α = χ_α : U(G; X) → ℤ`, `eulerPi_injective`.
* `UniversalAdditiveGroupOver.of`: `f ↦ [f]` is an additive invariant (IV(1.15), (1.19)).
* `UniversalAdditiveGroupOver.basis`: the classes `[α]`, for the isomorphism classes of objects
  `α`, form a basis (IV(1.16)); `of_eq_cellSumOver`, `basis_repr_of`: `[f] = ∑ n(α) [α]`, where
  `n(α)` is the alternating number of cells of type `α` (IV(1.18)).
* `UniversalAdditiveGroupOver.existsUnique_lift`: `U(G; X)` is universal (IV(1.20)).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Metric MulAction TauCeti

namespace TopComb

universe u v

attribute [-instance] PUnit.instMulAction PUnit.instSMul_mathlib

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : GSpaceCat.{u} G}

/-! ### Disjoint unions, the empty complex, and a complex with Euler characteristic `-1` -/

namespace FiniteGComplex

variable (G) in
/-- The empty `G`-complex. -/
def emptyComplex : FiniteGComplex G :=
  sub (X := orbit (⊤ : Subgroup G) isClosed_univ) (E := ∅)
    (.of_openCell (empty_subset _) isClosed_empty (empty_inter _) (fun _ _ h ↦ h)
      fun _ ⟨_, _, h⟩ ↦ h.elim)

instance : IsEmpty (emptyComplex G).space :=
  ⟨fun z ↦ z.2.elim⟩

variable (X) in
/-- The map `∅ → X`. -/
def emptyHom : (emptyComplex G).space ⟶ X where
  toFun := ⟨fun z ↦ isEmptyElim z, continuous_of_const fun z ↦ isEmptyElim z⟩
  map_smul _ z := isEmptyElim z

variable [CompactSpace G]

/-- The map `Z ⊔ W → X` defined by `Z → X` and `W → X`. -/
def sumDesc {Z W : FiniteGComplex G} (f : Z.space ⟶ X) (g : W.space ⟶ X) :
    (Z.sum W).space ⟶ X where
  toFun := ⟨Sum.elim f.toFun g.toFun, f.toFun.continuous.sumElim g.toFun.continuous⟩
  map_smul a := by
    rintro (z | w)
    exacts [f.map_smul a z, g.map_smul a w]

/-- The inclusion `Z → Z ⊔ W`. -/
def sumInl (Z W : FiniteGComplex G) : Z.space ⟶ (Z.sum W).space where
  toFun := ⟨Sum.inl, continuous_inl⟩
  map_smul _ _ := rfl

/-- The inclusion `W → Z ⊔ W`. -/
def sumInr (Z W : FiniteGComplex G) : W.space ⟶ (Z.sum W).space where
  toFun := ⟨Sum.inr, continuous_inr⟩
  map_smul _ _ := rfl

end FiniteGComplex

open FiniteGComplex

variable [CompactSpace G]

/-- **Additivity for disjoint unions**: `a[Z ⊔ W → X] = a[Z → X] + a[W → X]`. -/
theorem FiniteAdditiveInvariantOver.apply_sum {M : Type v} [AddCommGroup M]
    (a : FiniteAdditiveInvariantOver X M) {Z W : FiniteGComplex G} (f : Z.space ⟶ X)
    (g : W.space ⟶ X) : a (Z.sum W) (sumDesc f g) = a Z f + a W g := by
  have hk : GSpaceCat.IsGCofibration (emptyHom Z.space) := fun T h k _ _ ↦
    ⟨h.toFun.comp ⟨Prod.snd, continuous_snd⟩, fun _ ↦ rfl, fun _ g x ↦ h.map_smul g x,
      fun _ x ↦ isEmptyElim x⟩
  have hP : IsPushout (emptyHom Z.space) (emptyHom W.space) (sumInl Z W) (sumInr Z W) := by
    refine GSpaceCat.isPushout_of_isClosedMap (GSpaceCat.hom_ext_apply fun x ↦ isEmptyElim x)
      IsClosedEmbedding.inl.isClosedMap IsClosedEmbedding.inr.isClosedMap ?_ Sum.inr_injective ?_
      fun x y h ↦ .inl (Sum.inl_injective h)
    · rintro (z | w)
      exacts [.inl ⟨z, rfl⟩, .inr ⟨w, rfl⟩]
    · intro x y h
      exact (Sum.inl_ne_inr h).elim
  have h := a.pushout' hk hP (sumDesc f g)
  rw [a.empty' (emptyComplex G) _ inferInstance, add_zero] at h
  exact h

theorem exists_circle : ∃ S : PointedFiniteGComplex PUnit.{u + 1},
    S.HasSingleCell 1 (OrbitType.mk ⊤) :=
  PointedFiniteGComplex.exists_hasSingleCell (isClosed_discrete _) 1

/-- A finite complex `A` with trivial action and `χ(A) = -1`: the wedge of two circles. -/
def negComplex : FiniteGComplex PUnit.{u + 1} :=
  .sub (exists_circle.choose.isSubcomplex_wedge exists_circle.choose)

/-- `b(A) = -b(pt)` for all additive invariants `b`; that is, `χ(A) = -1`. -/
theorem apply_negComplex {M : Type v} [AddCommGroup M]
    (b : FiniteAdditiveInvariant PUnit.{u + 1} M) :
    b negComplex = -b (.orbit (⊤ : Subgroup PUnit.{u + 1}) isClosed_univ) := by
  let S : PointedFiniteGComplex PUnit.{u + 1} := exists_circle.choose
  have hS : S.HasSingleCell 1 (OrbitType.mk ⊤) := exists_circle.choose_spec
  change b (.sub (S.isSubcomplex_wedge S)) = _
  have h0 : b S.forget = 0 := by
    rw [b.eq_cellSum, S.cellSum_forget, hS.cellSum_eq, pow_one, neg_one_smul, add_neg_cancel]
  have hA := isSubcomplex_setProd S.forget.isSubcomplex_univ S.isSubcomplex_pt
  have hB := isSubcomplex_setProd S.isSubcomplex_pt S.forget.isSubcomplex_univ
  have h := b.union' hA hB
  have h1 : b (.sub hA) = b S.forget := by
    refine (b.congr' (X := S.forget) (Y := .sub hA) ⟨⟨fun x ↦ ⟨(x, S.pt), trivial, rfl⟩, by
      fun_prop⟩, fun g x ↦ Subtype.ext (Prod.ext rfl (S.smul_pt g).symm)⟩ ?_).symm
    refine GSpaceCat.isGHomotopyEquiv_of_homeomorph _ ⟨⟨fun x ↦ ⟨(x, S.pt), trivial, rfl⟩,
      fun p ↦ p.1.1, fun x ↦ rfl, fun p ↦ Subtype.ext (Prod.ext rfl p.2.2.symm)⟩, by fun_prop,
      by fun_prop⟩ fun _ ↦ rfl
  have h2 : b (.sub hB) = b S.forget := by
    refine (b.congr' (X := S.forget) (Y := .sub hB) ⟨⟨fun x ↦ ⟨(S.pt, x), rfl, trivial⟩, by
      fun_prop⟩, fun g x ↦ Subtype.ext (Prod.ext (S.smul_pt g).symm rfl)⟩ ?_).symm
    refine GSpaceCat.isGHomotopyEquiv_of_homeomorph _ ⟨⟨fun x ↦ ⟨(S.pt, x), rfl, trivial⟩,
      fun p ↦ p.1.2, fun x ↦ rfl, fun p ↦ Subtype.ext (Prod.ext p.2.1.symm rfl)⟩, by fun_prop,
      by fun_prop⟩ fun _ ↦ rfl
  have h3 : b (.sub (hA.inter hB)) = b (.orbit (⊤ : Subgroup PUnit.{u + 1}) isClosed_univ) := by
    let q : PUnit.{u + 1} ⧸ (⊤ : Subgroup PUnit.{u + 1}) := ((1 : PUnit.{u + 1}) : _ ⧸ _)
    have hq : ∀ p, p = q := fun p ↦
      (QuotientGroup.subsingleton_quotient_top (G := PUnit.{u + 1})).elim _ _
    refine b.congr' ⟨⟨fun _ ↦ q, continuous_const⟩, fun g x ↦ (hq _).symm⟩ ?_
    refine GSpaceCat.isGHomotopyEquiv_of_homeomorph _ ⟨⟨fun _ ↦ q,
      fun _ ↦ ⟨(S.pt, S.pt), ⟨trivial, rfl⟩, ⟨rfl, trivial⟩⟩,
      fun p ↦ Subtype.ext (Prod.ext p.2.2.1.symm p.2.1.2.symm), fun p ↦ (hq p).symm⟩,
      continuous_const, continuous_const⟩ fun _ ↦ rfl
  rw [h1, h2, h0, h3, add_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- The map `Z × A → Z → X`, whose class is `-[f]`. -/
def negHom {Z : FiniteGComplex G} (f : Z.space ⟶ X) : (Z.prodTrivial negComplex).space ⟶ X :=
  Z.prodTrivialFst negComplex ≫ f

/-- `a[Z × A → Z → X] = -a[Z → X]`. -/
theorem FiniteAdditiveInvariantOver.apply_neg {M : Type v} [AddCommGroup M]
    (a : FiniteAdditiveInvariantOver X M) {Z : FiniteGComplex G} (f : Z.space ⟶ X) :
    a (Z.prodTrivial negComplex) (negHom f) = -a Z f :=
  (apply_negComplex (a.alongProd f)).trans (by rw [a.alongProd_point])

/-! ### The order of the component category -/

namespace ComponentClass

/-- A representative of an isomorphism class of objects of `π₀(G, X)`. -/
def out (c : ComponentClass G X) : OrbitComponent G X := c.exists_mk_eq.choose

omit [IsTopologicalGroup G] [CompactSpace G] in
@[simp]
theorem mk_out (c : ComponentClass G X) : mk c.out = c := c.exists_mk_eq.choose_spec

instance : Preorder (ComponentClass G X) where
  le c d := Nonempty (c.out ⟶ d.out)
  le_refl c := ⟨𝟙 _⟩
  le_trans _ _ _ := fun ⟨f⟩ ⟨g⟩ ↦ ⟨f ≫ g⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem le_iff {c d : ComponentClass G X} : c ≤ d ↔ Nonempty (c.out ⟶ d.out) := Iff.rfl

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem mk_le_mk_iff {α β : OrbitComponent G X} : mk α ≤ mk β ↔ Nonempty (α ⟶ β) := by
  obtain ⟨e⟩ := mk_eq_mk_iff.1 (mk_out (mk α))
  obtain ⟨e'⟩ := mk_eq_mk_iff.1 (mk_out (mk β))
  exact ⟨fun ⟨f⟩ ↦ ⟨e.inv ≫ f ≫ e'.hom⟩, fun ⟨f⟩ ↦ ⟨e.hom ≫ f ≫ e'.inv⟩⟩

end ComponentClass

/-- In a compact group, objects of `π₀(G, X)` with morphisms in both directions are isomorphic. -/
theorem OrbitComponent.nonempty_iso_of_hom {α β : OrbitComponent G X} (f : Nonempty (α ⟶ β))
    (f' : Nonempty (β ⟶ α)) : Nonempty (α ≅ β) := by
  obtain ⟨a, ha, y, hy, hay⟩ := nonempty_hom_iff.1 f
  obtain ⟨b, hb, -⟩ := nonempty_hom_iff.1 f'
  have hN : (a * b)⁻¹ ∈ Subgroup.normalizer (α.sub : Set G) :=
    (mem_normalizer_iff_forall_conj_mem α.isClosed_sub).2 fun h hh ↦ by
      simpa [mul_assoc] using hb _ (ha h hh)
  refine nonempty_iso_iff.2 ⟨a, fun h ↦ ⟨ha h, fun hh ↦ ?_⟩, y, hy, hay⟩
  refine (Subgroup.mem_normalizer_iff.1 hN h).2 ?_
  simpa [mul_assoc] using hb _ hh

theorem ComponentClass.le_antisymm' {c d : ComponentClass G X} (h : c ≤ d) (h' : d ≤ c) :
    c = d := by
  rw [← mk_out c, ← mk_out d]
  exact mk_eq_mk_iff.2 (OrbitComponent.nonempty_iso_of_hom h h')

/-! ### The Euler characteristics -/

variable [T2Space G] [FiniteFixedOrbits G]

/-- The Euler characteristic `χ(Z(f, α)/Aut(α))` (tom Dieck, p. 232). -/
def fiberEuler (α : OrbitComponent G X) {Z : FiniteGComplex G} (f : Z.space ⟶ X) : ℤ :=
  have := Z.finiteCWType_fiberOrbit α f
  eulerChar (FiberOrbit α f)

theorem fiberEuler_eq (α : OrbitComponent G X) {Z : FiniteGComplex G} (f : Z.space ⟶ X)
    [FiniteCWType (FiberOrbit α f)] : fiberEuler α f = eulerChar (FiberOrbit α f) := rfl

theorem fiberEuler_eq_zero (α : OrbitComponent G X) {Z : FiniteGComplex G} (f : Z.space ⟶ X)
    (h : IsEmpty (α.fiber f)) : fiberEuler α f = 0 := by
  have := Z.finiteCWType_fiberOrbit α f
  have : IsEmpty (FiberOrbit α f) := ⟨fun q ↦ h.false (FiberOrbit.mk_surjective q).choose⟩
  rw [fiberEuler_eq, eulerChar_of_discreteTopology, Nat.card_of_isEmpty, Nat.cast_zero]

omit [CompactSpace G] [T2Space G] [FiniteFixedOrbits G] in
/-- Translation by `g` defines a map `Z(f, β)/Aut(β) → Z(f, α)/Aut(α)`, if `g` is an isomorphism
`α → β`. -/
theorem FiberOrbit.exists_translation {α β : OrbitComponent G X} {Z : GSpaceCat.{u} G} (f : Z ⟶ X)
    {g : G} (hg : ∀ h, h ∈ α.sub ↔ g⁻¹ * h * g ∈ β.sub) {y : X} (hy : y ∈ β.component)
    (hgy : g • y ∈ α.component) : ∃ hz : ∀ z ∈ β.fiber f, g • z ∈ α.fiber f,
      ∃ τ : C(FiberOrbit β f, FiberOrbit α f), ∀ z : β.fiber f,
        τ (.mk z) = .mk ⟨g • (z : Z), hz z z.2⟩ := by
  have hz : ∀ z ∈ β.fiber f, g • z ∈ α.fiber f := fun z hz ↦ by
    refine ⟨smul_mem_fixedSet (fun k hk ↦ (hg k).1 hk) hz.1, ?_⟩
    rw [f.map_smul]
    exact (OrbitComponent.mem_component_iff_joinedIn hgy).2
      (((OrbitComponent.mem_component_iff_joinedIn hy).1 hz.2).smul_fixedSet fun k hk ↦ (hg k).1 hk)
  let F : β.fiber f → FiberOrbit α f := fun z ↦ .mk ⟨g • (z : Z), hz z z.2⟩
  have hF : Continuous F := FiberOrbit.continuous_mk.comp
    ((continuous_subtype_val.const_smul g).subtype_mk _)
  have hrel : ∀ z w : β.fiber f, orbitRel β.stabilizer (β.fiber f) z w → F z = F w := by
    intro z w h
    obtain ⟨n, hn, h⟩ := FiberOrbit.mk_eq_mk_iff.1 (Quotient.sound h : FiberOrbit.mk z = .mk w)
    refine FiberOrbit.mk_eq_mk_iff.2 ⟨g * n * g⁻¹, Subgroup.mem_normalizer_iff.2 fun k ↦ ?_, ?_⟩
    · rw [hg, hg]
      refine (Subgroup.mem_normalizer_iff.1 hn _).trans (iff_of_eq (congrArg (· ∈ β.sub) ?_))
      group
    · change (g * n * g⁻¹) • g • (w : Z) = g • (z : Z)
      rw [smul_smul, inv_mul_cancel_right, mul_smul, h]
  exact ⟨hz, ⟨Quotient.lift F hrel, hF.quotient_lift _⟩, fun _ ↦ rfl⟩

/-- `χ_α` depends only on the isomorphism class of `α`. -/
theorem fiberEuler_eq_of_iso {α β : OrbitComponent G X} (h : Nonempty (α ≅ β))
    {Z : FiniteGComplex G} (f : Z.space ⟶ X) : fiberEuler α f = fiberEuler β f := by
  have := Z.finiteCWType_fiberOrbit α f
  have := Z.finiteCWType_fiberOrbit β f
  obtain ⟨g, hg, y, hy, hgy⟩ := OrbitComponent.nonempty_iso_iff.1 h
  obtain ⟨hz, τ, hτ⟩ := FiberOrbit.exists_translation f hg hy hgy
  obtain ⟨hz', τ', hτ'⟩ := FiberOrbit.exists_translation (α := β) (β := α) f (g := g⁻¹)
    (fun k ↦ by rw [hg]; simp [mul_assoc]) hgy (by rwa [inv_smul_smul])
  let e : FiberOrbit β f ≃ₜ FiberOrbit α f := ⟨⟨τ, τ', fun q ↦ by
    obtain ⟨z, rfl⟩ := FiberOrbit.mk_surjective q
    rw [hτ, hτ']
    exact congrArg _ (Subtype.ext (inv_smul_smul g (z : Z.space))), fun q ↦ by
    obtain ⟨z, rfl⟩ := FiberOrbit.mk_surjective q
    rw [hτ', hτ]
    exact congrArg _ (Subtype.ext (smul_inv_smul g (z : Z.space)))⟩, τ.continuous, τ'.continuous⟩
  exact e.symm.eulerChar_eq

/-- **The additive invariant `χ_α`** (tom Dieck IV(1.15)). -/
def fiberEulerInvariant (α : OrbitComponent G X) : FiniteAdditiveInvariantOver X ℤ where
  toFun _ f := fiberEuler α f
  congr' {Z₀ Z₁ f₀ f₁} σ hσ h := by
    have := Z₀.finiteCWType_fiberOrbit α f₀
    have := Z₁.finiteCWType_fiberOrbit α f₁
    exact FiberOrbit.eulerChar_eq_of_isGHomotopyEquiv α hσ h
  pushout' {Z₀ Z₁ Z₂ Z k l j₁ j₂} hk hP f := by
    have := Z.finiteCWType_fiberOrbit α f
    have := Z₀.finiteCWType_fiberOrbit α (k ≫ j₁ ≫ f)
    have := Z₁.finiteCWType_fiberOrbit α (j₁ ≫ f)
    have := Z₂.finiteCWType_fiberOrbit α (j₂ ≫ f)
    exact FiberOrbit.eulerChar_isPushout α hk hP f
  empty' Z f h := fiberEuler_eq_zero α f ⟨fun z ↦ h.false z.1⟩

@[simp]
theorem fiberEulerInvariant_apply (α : OrbitComponent G X) {Z : FiniteGComplex G}
    (f : Z.space ⟶ X) : fiberEulerInvariant α Z f = fiberEuler α f := rfl

/-- `Z(f, α) ≠ ∅` for the object `f = β` only if there is a morphism `α → β`. -/
theorem nonempty_hom_of_fiberEuler_ne_zero {α β : OrbitComponent G X} {x : X}
    (hx : x ∈ β.component)
    (h : fiberEuler α (orbitHom β.isClosed_sub (β.component_subset hx)) ≠ 0) :
    Nonempty (α ⟶ β) := by
  by_contra h'
  refine h (fiberEuler_eq_zero α _ ⟨fun ⟨q, hq, hqx⟩ ↦ h' ?_⟩)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  refine OrbitComponent.nonempty_hom_iff.2 ⟨g, fun k hk ↦ ?_, x, hx, hqx⟩
  have h1 : ((k * g : G) : G ⧸ β.sub) = (g : G ⧸ β.sub) := hq k hk
  simpa [mul_assoc] using QuotientGroup.eq.1 h1.symm

/-- `χ_α([α]) = 1`: the space `Z(f, α)/Aut(α)` is a point for `f = α`. -/
theorem fiberEuler_self {α : OrbitComponent G X} {x : X} (hx : x ∈ α.component) :
    fiberEuler α (orbitHom α.isClosed_sub (α.component_subset hx)) = 1 := by
  set f := orbitHom α.isClosed_sub (α.component_subset hx)
  have := (FiniteGComplex.orbit α.sub α.isClosed_sub).finiteCWType_fiberOrbit α f
  let z₀ : α.fiber f := ⟨((1 : G) : G ⧸ α.sub), fun k hk ↦ by
    change ((k * 1 : G) : G ⧸ α.sub) = _
    exact (QuotientGroup.eq.2 (by simpa using hk)).symm, by
    change (1 : G) • x ∈ α.component
    rwa [one_smul]⟩
  have h : ∀ q : FiberOrbit α f, q = FiberOrbit.mk z₀ := fun q ↦ by
    obtain ⟨⟨q, hq, hqx⟩, rfl⟩ := FiberOrbit.mk_surjective q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hg : g⁻¹ ∈ Subgroup.normalizer (α.sub : Set G) :=
      (mem_normalizer_iff_forall_conj_mem α.isClosed_sub).2 fun k hk ↦ by
        have h1 : ((k * g : G) : G ⧸ α.sub) = (g : G ⧸ α.sub) := hq k hk
        simpa [mul_assoc] using QuotientGroup.eq.1 h1.symm
    refine FiberOrbit.mk_eq_mk_iff.2 ⟨g, by simpa using inv_mem hg, ?_⟩
    change ((g * 1 : G) : G ⧸ α.sub) = _
    rw [mul_one]
  have : Unique (FiberOrbit α f) := ⟨⟨FiberOrbit.mk z₀⟩, h⟩
  rw [fiberEuler_eq, eulerChar_of_discreteTopology, Nat.card_unique, Nat.cast_one]

namespace FiniteAdditiveInvariantOver

omit [CompactSpace G] [T2Space G] [FiniteFixedOrbits G] in
/-- The value on an object of `π₀(G, X)`. -/
theorem orbitValue_mk {M : Type v} [AddCommGroup M] (a : FiniteAdditiveInvariantOver X M)
    {α : OrbitComponent G X} {x : X} (hx : x ∈ α.component) :
    a.orbitValue (.mk α) =
      a (.orbit α.sub α.isClosed_sub) (orbitHom α.isClosed_sub (α.component_subset hx)) := by
  rw [show ComponentClass.mk α = .ofPoint α.sub α.isClosed_sub (α.component_subset hx) from
    congrArg _ (OrbitComponent.eq_ofPoint hx), a.orbitValue_ofPoint]

end FiniteAdditiveInvariantOver

/-- A finite combination of the numbers `χ_α([β])` which vanishes for all `α` is trivial: consider a
class which is maximal among those with a nonzero coefficient. -/
theorem eq_zero_of_sum_fiberEuler (c : ComponentClass G X →₀ ℤ)
    (h : ∀ p : ComponentClass G X,
      c.sum (fun d n ↦ n * (fiberEulerInvariant p.out).orbitValue d) = 0) : c = 0 := by
  by_contra hc
  obtain ⟨p, hp⟩ := Finset.exists_maximalFor (fun d : ComponentClass G X ↦ d) c.support
    (Finsupp.support_nonempty_iff.2 hc)
  have h1 := h p
  have hv : ∀ d : ComponentClass G X, ∃ (x : X) (hx : x ∈ d.out.component),
      (fiberEulerInvariant p.out).orbitValue d =
        fiberEuler p.out (orbitHom d.out.isClosed_sub (d.out.component_subset hx)) := fun d ↦ by
    obtain ⟨x, hx⟩ := d.out.component_nonempty
    exact ⟨x, hx, by
      rw [← fiberEulerInvariant_apply, ← FiniteAdditiveInvariantOver.orbitValue_mk _ hx,
        ComponentClass.mk_out]⟩
  rw [Finsupp.sum, Finset.sum_eq_single p] at h1
  · obtain ⟨x, hx, h2⟩ := hv p
    rw [h2, fiberEuler_self hx, mul_one] at h1
    exact Finsupp.mem_support_iff.1 hp.1 h1
  · intro d hd hdp
    obtain ⟨x, hx, h2⟩ := hv d
    rw [h2]
    by_contra h3
    have hle : p ≤ d := nonempty_hom_of_fiberEuler_ne_zero hx (right_ne_zero_of_mul h3)
    exact hdp (ComponentClass.le_antisymm' (hp.2 hd hle) hle)
  · exact fun hp' ↦ (hp' hp.1).elim

/-! ### The group `U(G; X)` -/

variable (X) in
/-- Two finite `G`-complexes over `X` are equivalent if the Euler characteristics of
`Z(f, α)/Aut(α)` agree for all objects `α` of `π₀(G, X)` (tom Dieck, p. 232). -/
def fiberEulerSetoid : Setoid (Σ Z : FiniteGComplex G, (Z.space ⟶ X)) where
  r p q := ∀ α : OrbitComponent G X, fiberEuler α p.2 = fiberEuler α q.2
  iseqv := ⟨fun _ _ ↦ rfl, fun h α ↦ (h α).symm, fun h h' α ↦ (h α).trans (h' α)⟩

variable (X) in
/-- **The group `U(G; X)`** of tom Dieck, p. 232: equivalence classes of `G`-maps `f : Z → X` from
finite `G`-complexes. -/
def UniversalAdditiveGroupOver : Type (u + 1) := Quotient (fiberEulerSetoid X)

namespace UniversalAdditiveGroupOver

/-- The class `[f]`. -/
def mk {Z : FiniteGComplex G} (f : Z.space ⟶ X) : UniversalAdditiveGroupOver X :=
  Quotient.mk (fiberEulerSetoid X) ⟨Z, f⟩

theorem mk_eq_mk_iff {Z W : FiniteGComplex G} {f : Z.space ⟶ X} {g : W.space ⟶ X} :
    mk f = mk g ↔ ∀ α : OrbitComponent G X, fiberEuler α f = fiberEuler α g :=
  Quotient.eq (r := fiberEulerSetoid X)

theorem mk_surjective (x : UniversalAdditiveGroupOver X) :
    ∃ (Z : FiniteGComplex G) (f : Z.space ⟶ X), mk f = x := by
  obtain ⟨⟨Z, f⟩, h⟩ := Quotient.exists_rep x
  exact ⟨Z, f, h⟩

theorem fiberEuler_sumDesc (α : OrbitComponent G X) {Z W : FiniteGComplex G} (f : Z.space ⟶ X)
    (g : W.space ⟶ X) : fiberEuler α (sumDesc f g) = fiberEuler α f + fiberEuler α g :=
  (fiberEulerInvariant α).apply_sum f g

theorem fiberEuler_negHom (α : OrbitComponent G X) {Z : FiniteGComplex G} (f : Z.space ⟶ X) :
    fiberEuler α (negHom f) = -fiberEuler α f :=
  (fiberEulerInvariant α).apply_neg f

instance : Zero (UniversalAdditiveGroupOver X) := ⟨mk (emptyHom X)⟩

/-- Addition is induced by the disjoint union. -/
instance : Add (UniversalAdditiveGroupOver X) :=
  ⟨Quotient.map₂ (fun p q ↦ ⟨p.1.sum q.1, sumDesc p.2 q.2⟩) fun _ _ h _ _ h' α ↦ by
    rw [fiberEuler_sumDesc, fiberEuler_sumDesc, h α, h' α]⟩

/-- `-[f]` is the class of `Z × A → Z → X`, `χ(A) = -1`. -/
instance : Neg (UniversalAdditiveGroupOver X) :=
  ⟨Quotient.map (fun p ↦ ⟨p.1.prodTrivial negComplex, negHom p.2⟩) fun _ _ h α ↦ by
    rw [fiberEuler_negHom, fiberEuler_negHom, h α]⟩

theorem mk_add_mk {Z W : FiniteGComplex G} (f : Z.space ⟶ X) (g : W.space ⟶ X) :
    mk f + mk g = mk (sumDesc f g) := rfl

theorem neg_mk {Z : FiniteGComplex G} (f : Z.space ⟶ X) : -mk f = mk (negHom f) := rfl

theorem zero_eq : (0 : UniversalAdditiveGroupOver X) = mk (emptyHom X) := rfl

/-- The numbers `χ_α([f])`, as a function of `α`. -/
def eulerFun (x : UniversalAdditiveGroupOver X) : OrbitComponent G X → ℤ :=
  Quotient.lift (fun p α ↦ fiberEuler α p.2) (fun _ _ h ↦ funext h) x

theorem eulerFun_mk {Z : FiniteGComplex G} (f : Z.space ⟶ X) (α : OrbitComponent G X) :
    eulerFun (mk f) α = fiberEuler α f := rfl

theorem eulerFun_injective :
    Function.Injective (eulerFun : UniversalAdditiveGroupOver X → _) := fun x y h ↦ by
  obtain ⟨Z, f, rfl⟩ := mk_surjective x
  obtain ⟨W, g, rfl⟩ := mk_surjective y
  exact mk_eq_mk_iff.2 (congrFun h)

theorem eulerFun_add (x y : UniversalAdditiveGroupOver X) :
    eulerFun (x + y) = eulerFun x + eulerFun y := by
  obtain ⟨Z, f, rfl⟩ := mk_surjective x
  obtain ⟨W, g, rfl⟩ := mk_surjective y
  exact funext fun α ↦ fiberEuler_sumDesc α f g

theorem eulerFun_neg (x : UniversalAdditiveGroupOver X) : eulerFun (-x) = -eulerFun x := by
  obtain ⟨Z, f, rfl⟩ := mk_surjective x
  exact funext fun α ↦ fiberEuler_negHom α f

theorem eulerFun_zero : eulerFun (0 : UniversalAdditiveGroupOver X) = 0 :=
  funext fun α ↦ fiberEuler_eq_zero α _ ⟨fun z ↦ isEmptyElim z.1⟩

/-- **`U(G; X)` is an abelian group** (tom Dieck, p. 232). -/
instance : AddCommGroup (UniversalAdditiveGroupOver X) where
  add_assoc x y z := eulerFun_injective (by simp only [eulerFun_add, add_assoc])
  zero_add x := eulerFun_injective (by rw [eulerFun_add, eulerFun_zero, zero_add])
  add_zero x := eulerFun_injective (by rw [eulerFun_add, eulerFun_zero, add_zero])
  add_comm x y := eulerFun_injective (by rw [eulerFun_add, eulerFun_add, add_comm])
  neg_add_cancel x := eulerFun_injective (by
    rw [eulerFun_add, eulerFun_neg, eulerFun_zero, neg_add_cancel])
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- **The homomorphism `χ_α : U(G; X) → ℤ`** (tom Dieck, p. 232). -/
def eulerHom (α : OrbitComponent G X) : UniversalAdditiveGroupOver X →+ ℤ where
  toFun x := eulerFun x α
  map_zero' := congrFun eulerFun_zero α
  map_add' x y := congrFun (eulerFun_add x y) α

theorem eulerHom_mk (α : OrbitComponent G X) {Z : FiniteGComplex G} (f : Z.space ⟶ X) :
    eulerHom α (mk f) = fiberEuler α f := rfl

variable (X) in
/-- The class `f ↦ [f]` as an additive invariant over `X` (tom Dieck IV(1.15)). -/
def of : FiniteAdditiveInvariantOver X (UniversalAdditiveGroupOver X) where
  toFun _ f := mk f
  congr' σ hσ h := mk_eq_mk_iff.2 fun α ↦ (fiberEulerInvariant α).congr' σ hσ h
  pushout' hk hP f := eulerFun_injective (by
    rw [eulerFun_add, eulerFun_add]
    exact funext fun α ↦ (fiberEulerInvariant α).pushout' hk hP f)
  empty' Z f h := eulerFun_injective (by
    rw [eulerFun_zero]
    exact funext fun α ↦ (fiberEulerInvariant α).empty' Z f h)

@[simp]
theorem of_apply {Z : FiniteGComplex G} (f : Z.space ⟶ X) : of X Z f = mk f := rfl

/-- The element `[α] ∈ U(G; X)` for an isomorphism class of objects `α : G/H → X` of `π₀(G, X)`
(tom Dieck, p. 233). -/
def orbitClass (c : ComponentClass G X) : UniversalAdditiveGroupOver X := (of X).orbitValue c

theorem orbitClass_ofPoint {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X}
    (hx : x ∈ fixedSet H X) : orbitClass (.ofPoint H hH hx) = mk (orbitHom hH hx) :=
  (of X).orbitValue_ofPoint hH hx

theorem eulerHom_orbitClass (α : OrbitComponent G X) (c : ComponentClass G X) :
    eulerHom α (orbitClass c) = (fiberEulerInvariant α).orbitValue c := rfl

/-- **`[f] = ∑ (-1)ⁿ [α]`**, the sum over the cells of `Z`, `α` the type of the cell
(tom Dieck IV(1.18)). -/
theorem mk_eq_cellSumOver {Z : FiniteGComplex G} (f : Z.space ⟶ X) :
    mk f = cellSumOver f orbitClass := (of X).eq_cellSumOver f

theorem eulerHom_linearCombination (α : OrbitComponent G X) (c : ComponentClass G X →₀ ℤ) :
    eulerHom α (Finsupp.linearCombination ℤ orbitClass c) =
      c.sum fun d n ↦ n * (fiberEulerInvariant α).orbitValue d := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finsupp.sum]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [map_zsmul, eulerHom_orbitClass, smul_eq_mul]

variable (X) in
theorem linearIndependent_orbitClass :
    LinearIndependent ℤ (orbitClass : ComponentClass G X → UniversalAdditiveGroupOver X) := by
  rw [linearIndependent_iff]
  intro c hc
  refine eq_zero_of_sum_fiberEuler c fun p ↦ ?_
  rw [← eulerHom_linearCombination, hc, map_zero]

variable (X) in
theorem span_orbitClass : Submodule.span ℤ
    (range (orbitClass : ComponentClass G X → UniversalAdditiveGroupOver X)) = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨Z, f, rfl⟩ := mk_surjective x
  have : Fintype Z.complex.Cells := Fintype.ofFinite _
  rw [mk_eq_cellSumOver, cellSumOver_eq_sum]
  exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

variable (X) in
/-- **`U(G; X)` is a free abelian group on the elements `[α]`**, where `α` runs through the
isomorphism classes of objects of `π₀(G, X)` (tom Dieck IV(1.16)). -/
def basis : Module.Basis (ComponentClass G X) ℤ (UniversalAdditiveGroupOver X) :=
  .mk (linearIndependent_orbitClass X) (span_orbitClass X).ge

@[simp]
theorem basis_apply (c : ComponentClass G X) : basis X c = orbitClass c := by
  rw [basis, Module.Basis.mk_apply]

variable (X) in
/-- The homomorphism `(χ_α) : U(G; X) → ∏ ℤ`, the product over the isomorphism classes of objects
of `π₀(G, X)` (tom Dieck, p. 232). -/
def eulerPi : UniversalAdditiveGroupOver X →+ ComponentClass G X → ℤ :=
  AddMonoidHom.pi fun p ↦ eulerHom p.out

variable (X) in
/-- The homomorphisms `χ_α`, one for each isomorphism class, detect the elements of `U(G; X)`
(tom Dieck, p. 232). -/
theorem eulerPi_injective : Function.Injective (eulerPi X) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [← (basis X).linearCombination_repr x] at hx ⊢
  rw [show ⇑(basis X) = orbitClass from funext basis_apply] at hx ⊢
  rw [eq_zero_of_sum_fiberEuler ((basis X).repr x) fun p ↦ by
    rw [← eulerHom_linearCombination]
    exact congrFun hx p, map_zero]

/-! ### Universality -/

variable {M : Type v} [AddCommGroup M]

/-- The homomorphism `U(G; X) → M` defined by an additive invariant. -/
def lift (a : FiniteAdditiveInvariantOver X M) : UniversalAdditiveGroupOver X →+ M :=
  ((basis X).constr ℤ a.orbitValue).toAddMonoidHom

theorem lift_orbitClass (a : FiniteAdditiveInvariantOver X M) (c : ComponentClass G X) :
    lift a (orbitClass c) = a.orbitValue c := by
  rw [← basis_apply]
  exact (basis X).constr_basis ℤ _ c

theorem lift_mk (a : FiniteAdditiveInvariantOver X M) {Z : FiniteGComplex G} (f : Z.space ⟶ X) :
    lift a (mk f) = a Z f := by
  rw [mk_eq_cellSumOver, map_cellSumOver, a.eq_cellSumOver]
  exact congrArg _ (funext fun c ↦ lift_orbitClass a c)

theorem hom_ext {φ ψ : UniversalAdditiveGroupOver X →+ M}
    (h : ∀ (Z : FiniteGComplex G) (f : Z.space ⟶ X), φ (mk f) = ψ (mk f)) : φ = ψ :=
  AddMonoidHom.ext fun x ↦ by
    obtain ⟨Z, f, rfl⟩ := mk_surjective x
    exact h Z f

/-- **`U(G; X)` is universal** (tom Dieck IV(1.20)): every additive invariant `a` over `X` is
`φ[f]` for exactly one homomorphism `φ : U(G; X) → M`. -/
theorem existsUnique_lift (a : FiniteAdditiveInvariantOver X M) :
    ∃! φ : UniversalAdditiveGroupOver X →+ M,
      ∀ (Z : FiniteGComplex G) (f : Z.space ⟶ X), a Z f = φ (mk f) :=
  ⟨lift a, fun _ f ↦ (lift_mk a f).symm, fun φ h ↦ hom_ext fun Z f ↦ by rw [← h, lift_mk]⟩

/-- Homomorphisms on `U(G; X)` are determined by the elements `[α]`. -/
theorem hom_ext_orbitClass {φ ψ : UniversalAdditiveGroupOver X →+ M}
    (h : ∀ c, φ (orbitClass c) = ψ (orbitClass c)) : φ = ψ :=
  hom_ext fun Z f ↦ by
    rw [mk_eq_cellSumOver, map_cellSumOver, map_cellSumOver]
    exact congrArg _ (funext h)

end UniversalAdditiveGroupOver

end TopComb
