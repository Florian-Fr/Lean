module

public import TopComb.AdditiveInvariant.Over.Induction
public import TopComb.AdditiveInvariant.Over.Restriction
public import TopComb.AdditiveInvariant.Over.TrivialFactor
public import TopComb.TransformationGroups.HomogeneousRetract

/-!
# Chapter IV, Section 1: the groups `U(G; X)`

T. tom Dieck, *Transformation Groups*, IV (1.15)–(1.24), pp. 232–235.

* `U(G; X)` is `TopComb.UniversalAdditiveGroupOver X` for a `G`-space `X : GSpaceCat G`: the
  classes `[f] = UniversalAdditiveGroupOver.mk f` of `G`-maps `f : Z → X` of finite `G`-complexes
  `Z` (`TopComb.FiniteGComplex G`); `f`, `f'` are equivalent if `χ(Z(f, α)/Aut(α))` and
  `χ(Z'(f', α)/Aut(α))` agree for all objects `α` of the component category. The book starts with
  compact `G`-ENRs `Z` and uses finite `G`-complexes from (1.18) on; here finite `G`-complexes are
  used throughout.
* The component category `π₀(G, X)` of I(10.3) is `TopComb.OrbitComponent G X`. For an object
  `α : G/H → X`, `α.sub` is `H`, `α.component` is the path component `X^H_α` of `X^H`,
  `α.stabilizer` is `N_α H`, `α.fiber f` is `Z(f, α)` and `TopComb.FiberOrbit α f` is
  `Z(f, α)/Aut(α)`. The set `Is π₀(G, X)` is `TopComb.ComponentClass G X`; `.ofPoint H hH hx` is
  the class of the map `G/H → X`, `gH ↦ g x`, for `x ∈ X^H`.
* The group. As in (1.6)–(1.9), `G` is a compact Hausdorff group with
  `TopComb.FiniteFixedOrbits G`, for example a compact Lie group (`finiteFixedOrbits_IV_1_21`).
  For the isomorphism of (1.21) `G` is a compact Lie group. The homomorphism (1.22) is constructed
  for homomorphisms `φ : Γ → G` whose image has finite index, the pairing (1.24) for finite groups.
-/

@[expose] public section

open Set Topology CategoryTheory TopComb TauCeti

namespace TomDieck

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-! ### The definition -/

/-- **IV, p. 232**: the automorphisms of an object `α : G/H → X` of `π₀(G, X)` are the maps
`g H ↦ g n⁻¹ H` for `n` in the isotropy group `N_α H ⊆ NH` of the component `X^H_α`. -/
theorem display_IV_1_15_aut {X : GSpaceCat.{u} G} (α : OrbitComponent G X) :
    (∀ n : G, n ∈ α.stabilizer ↔ n ∈ Subgroup.normalizer (α.sub : Set G) ∧
      ∀ x ∈ α.component, n • x ∈ α.component) ∧
    (∀ e : α ≅ α, ∃ n ∈ α.stabilizer, ∃ hn : ∀ h ∈ α.sub, n * h * n⁻¹ ∈ α.sub,
      e.hom.1 = homogeneousMap α.sub α.sub n hn) ∧
    ∀ n ∈ α.stabilizer, ∃ (hn : ∀ h ∈ α.sub, n * h * n⁻¹ ∈ α.sub) (e : α ≅ α),
      e.hom.1 = homogeneousMap α.sub α.sub n hn :=
  ⟨fun _ ↦ Iff.rfl, α.exists_iso_homogeneousMap⟩

omit [CompactSpace G] in
/-- **IV, p. 232**: `z ∈ Z(f, α)` when `z ∈ Z^H` and `f(z) ∈ X^H_α`. -/
theorem definition_IV_1_15_fiber {X : GSpaceCat.{u} G} (α : OrbitComponent G X)
    {Z : FiniteGComplex G} (f : Z.space ⟶ X) (z : Z.space) :
    z ∈ α.fiber f ↔ (∀ h ∈ α.sub, h • z = z) ∧ f.toFun z ∈ α.component := Iff.rfl

variable [T2Space G] [FiniteFixedOrbits G] {X Y : GSpaceCat.{u} G}

/-- **IV, p. 232**, the definition of `U(G; X)`: `[f] = [f']` if and only if the Euler
characteristics of `Z(f, α)/Aut(α)` and `Z'(f', α)/Aut(α)` agree for all `α`. These orbit spaces
are finite CW complexes up to homotopy equivalence, so that `χ` is defined. -/
theorem definition_IV_1_15 {Z Z' : FiniteGComplex G} (f : Z.space ⟶ X) (f' : Z'.space ⟶ X) :
    (UniversalAdditiveGroupOver.mk f = UniversalAdditiveGroupOver.mk f' ↔
      ∀ α : OrbitComponent G X, fiberEuler α f = fiberEuler α f') ∧
    ∀ α : OrbitComponent G X, ∃ _ : FiniteCWType (FiberOrbit α f),
      fiberEuler α f = eulerChar (FiberOrbit α f) :=
  ⟨UniversalAdditiveGroupOver.mk_eq_mk_iff, fun α ↦ ⟨Z.finiteCWType_fiberOrbit α f, rfl⟩⟩

/-- **IV, p. 232**, the group structure of `U(G; X)`: the sum is the disjoint union, zero is
`∅ → X`, and `f ∘ pr : Z × A → Z → X` represents `-[f]` when `A` is a finite complex with trivial
action and `χ(A) = -1`; such an `A` exists. -/
theorem definition_IV_1_15_group {Z Z' : FiniteGComplex G} (f : Z.space ⟶ X)
    (f' : Z'.space ⟶ X) :
    UniversalAdditiveGroupOver.mk f + UniversalAdditiveGroupOver.mk f' =
      UniversalAdditiveGroupOver.mk (FiniteGComplex.sumDesc f f') ∧
    (0 : UniversalAdditiveGroupOver X) =
      UniversalAdditiveGroupOver.mk (FiniteGComplex.emptyHom X) ∧
    (∀ (A : FiniteGComplex PUnit.{u + 1}) [FiniteCWType A.space], eulerChar A.space = -1 →
      UniversalAdditiveGroupOver.mk (Z := Z.prodTrivial A) (Z.prodTrivialFst A ≫ f) =
        -UniversalAdditiveGroupOver.mk f) ∧
    ∃ (A : FiniteGComplex PUnit.{u + 1}) (_ : FiniteCWType A.space), eulerChar A.space = -1 :=
  ⟨rfl, rfl, fun A _ hA ↦ UniversalAdditiveGroupOver.mk_prodTrivial_eq_neg f A hA,
    negComplex, negComplex.finiteCWType_and_eulerChar.choose,
    @eulerChar_negComplex negComplex.finiteCWType_and_eulerChar.choose⟩

/-- **IV, p. 232**: every `α` defines a homomorphism `χ_α : U(G; X) → ℤ`,
`[f] ↦ χ(Z(f, α)/Aut(α))`. -/
theorem display_IV_1_15_euler (α : OrbitComponent G X) :
    ∃! χ : UniversalAdditiveGroupOver X →+ ℤ, ∀ (Z : FiniteGComplex G) (f : Z.space ⟶ X),
      χ (UniversalAdditiveGroupOver.mk f) = fiberEuler α f :=
  ⟨UniversalAdditiveGroupOver.eulerHom α, fun _ _ ↦ rfl, fun _ h ↦
    UniversalAdditiveGroupOver.hom_ext fun Z f ↦ h Z f⟩

/-- **IV, p. 232**: the homomorphism `(χ_α) : U(G; X) → ∏ ℤ`, `α` running through representatives
of `Is π₀(G, X)`, is injective. The value `χ_α` depends only on the isomorphism class of `α`. -/
theorem display_IV_1_15_injective (X : GSpaceCat.{u} G) :
    Function.Injective (UniversalAdditiveGroupOver.eulerPi X) ∧
    ∀ (α : OrbitComponent G X) (Z : FiniteGComplex G) (f : Z.space ⟶ X),
      UniversalAdditiveGroupOver.eulerPi X (UniversalAdditiveGroupOver.mk f) (.mk α) =
        fiberEuler α f :=
  ⟨UniversalAdditiveGroupOver.eulerPi_injective X, fun _ _ f ↦
    fiberEuler_eq_of_iso (ComponentClass.mk_eq_mk_iff.1 (ComponentClass.mk_out _)) f⟩

/-- **IV, p. 232**: if `X` is a point, then `U(G; X) = U(G)`, by `[Z → X] ↦ u(Z⁺)`. -/
theorem display_IV_1_15_point (X : GSpaceCat.{u} G) [Unique X] :
    ∃ e : UniversalAdditiveGroupOver X ≃+ UniversalAdditiveGroup G,
      ∀ (Z : FiniteGComplex G) (f : Z.space ⟶ X),
        e (UniversalAdditiveGroupOver.mk f) = UniversalAdditiveGroup.of G Z.plus :=
  ⟨UniversalAdditiveGroupOver.pointEquiv X, fun _ f ↦
    UniversalAdditiveGroupOver.pointEquiv_mk f⟩

/-! ### (1.15)–(1.20) -/

/-- **IV(1.15)(i), Proposition** (p. 232): if `σ : Z₀ → Z₁` is a `G`-homotopy equivalence with
`f₁ σ ≃_G f₀`, then `[f₀] = [f₁]`. -/
theorem proposition_IV_1_15_i {Z₀ Z₁ : FiniteGComplex G} {f₀ : Z₀.space ⟶ X} {f₁ : Z₁.space ⟶ X}
    (σ : Z₀.space ⟶ Z₁.space) (hσ : GSpaceCat.IsGHomotopyEquiv σ)
    (h : GSpaceCat.GHomotopic (σ ≫ f₁) f₀) :
    UniversalAdditiveGroupOver.mk f₀ = UniversalAdditiveGroupOver.mk f₁ :=
  (UniversalAdditiveGroupOver.of X).congr' σ hσ h

/-- **IV(1.15)(ii), Proposition** (pp. 232–233): for a pushout `Z` of `Z₂ ← Z₀ → Z₁`, one of the
maps being a `G`-cofibration, and `f : Z → X` with restrictions `fᵢ : Zᵢ → X`,
`[f] + [f₀] = [f₁] + [f₂]`, in the arrangement of (1.19)(ii). -/
theorem proposition_IV_1_15_ii {Z₀ Z₁ Z₂ Z : FiniteGComplex G} {i : Z₀.space ⟶ Z₂.space}
    {l : Z₀.space ⟶ Z₁.space} {j₂ : Z₂.space ⟶ Z.space} {j₁ : Z₁.space ⟶ Z.space}
    (hi : GSpaceCat.IsGCofibration i) (hP : IsPushout i l j₂ j₁) (f : Z.space ⟶ X) :
    UniversalAdditiveGroupOver.mk f + UniversalAdditiveGroupOver.mk (i ≫ j₂ ≫ f) =
      UniversalAdditiveGroupOver.mk (j₁ ≫ f) + UniversalAdditiveGroupOver.mk (j₂ ≫ f) :=
  ((UniversalAdditiveGroupOver.of X).pushout' hi hP f).trans (add_comm _ _)

/-- **IV(1.15), Proposition**, the last statement (p. 233): the element `[α] ∈ U(G; X)` of an
object `α : G/H → X`, `gH ↦ g x`, depends only on the isomorphism class of `α`; and every
isomorphism class has such a representative. -/
theorem proposition_IV_1_15_object :
    (∀ {H K : Subgroup G} (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) {x y : X}
      (hx : x ∈ fixedSet H X) (hy : y ∈ fixedSet K X),
        Nonempty (OrbitComponent.ofPoint H hH hx ≅ OrbitComponent.ofPoint K hK hy) →
          UniversalAdditiveGroupOver.mk (orbitHom hH hx) =
            UniversalAdditiveGroupOver.mk (orbitHom hK hy)) ∧
    ∀ c : ComponentClass G X, ∃ (H : Subgroup G) (hH : IsClosed (H : Set G)) (x : X)
      (hx : x ∈ fixedSet H X), c = .ofPoint H hH hx ∧
        UniversalAdditiveGroupOver.orbitClass c =
          UniversalAdditiveGroupOver.mk (orbitHom hH hx) := by
  refine ⟨fun hH hK _ _ hx hy h ↦ ?_, fun c ↦ ?_⟩
  · rw [← UniversalAdditiveGroupOver.orbitClass_ofPoint,
      ← UniversalAdditiveGroupOver.orbitClass_ofPoint]
    exact congrArg _ (ComponentClass.mk_eq_mk_iff.2 h)
  · obtain ⟨H, hH, x, hx, rfl⟩ := c.exists_eq_ofPoint
    exact ⟨H, hH, x, hx, rfl, UniversalAdditiveGroupOver.orbitClass_ofPoint hH hx⟩

/-- **IV(1.16), Proposition**, the first statement (p. 233): `U(G; X)` is the free abelian group on
the elements `[α]`, `α ∈ Is π₀(G, X)`. -/
theorem proposition_IV_1_16_free (X : GSpaceCat.{u} G) :
    ∃ b : Module.Basis (ComponentClass G X) ℤ (UniversalAdditiveGroupOver X),
      ∀ (H : Subgroup G) (hH : IsClosed (H : Set G)) (x : X) (hx : x ∈ fixedSet H X),
        b (.ofPoint H hH hx) = UniversalAdditiveGroupOver.mk (orbitHom hH hx) :=
  ⟨UniversalAdditiveGroupOver.basis X, fun _ hH _ hx ↦
    (UniversalAdditiveGroupOver.basis_apply _).trans
      (UniversalAdditiveGroupOver.orbitClass_ofPoint hH hx)⟩

/-- **IV(1.16), Proposition**, the formula (p. 233): `[f] = ∑ χ_c(Z(β)/G) [β]`. Here
`Z(β)`, the union of the orbits `C` such that `f | C` defines `β`, is the difference
`Z_{≥ β} ∖ Z_{> β}` of two subcomplexes, and `χ_c(Z(β)/G)` is expressed as
`χ(Z_{≥ β}/G) - χ(Z_{> β}/G)`. -/
theorem proposition_IV_1_16 {Z : FiniteGComplex G} (f : Z.space ⟶ X) :
    ∃ n : ComponentClass G X → ℤ,
      UniversalAdditiveGroupOver.mk f =
        ∑ᶠ β, n β • UniversalAdditiveGroupOver.orbitClass β ∧
      ∀ β, ∃ (A B : Set Z.space) (hA : Z.complex.IsSubcomplex A ∅)
        (hB : Z.complex.IsSubcomplex B ∅), B ⊆ A ∧
        A \ B = {z | FiniteGComplex.pointClass f z = β} ∧
        ∃ (_ : FiniteCWType (MulAction.orbitRel.Quotient G (FiniteGComplex.sub hA).space))
          (_ : FiniteCWType (MulAction.orbitRel.Quotient G (FiniteGComplex.sub hB).space)),
          n β = eulerChar (MulAction.orbitRel.Quotient G (FiniteGComplex.sub hA).space) -
            eulerChar (MulAction.orbitRel.Quotient G (FiniteGComplex.sub hB).space) := by
  refine ⟨FiniteGComplex.cellEulerOver f, UniversalAdditiveGroupOver.mk_eq_finsum f, fun β ↦
    ⟨_, _, FiniteGComplex.isSubcomplex_typeGe f β, FiniteGComplex.isSubcomplex_typeGt f β,
      fun _ h ↦ (show β < _ from h).le, (FiniteGComplex.typeSet_eq_diff f β).symm, ?_⟩⟩
  have h1 := (FiniteGComplex.sub
    (FiniteGComplex.isSubcomplex_typeGe f β)).finiteCWType_orbitSpace_and_eulerChar.choose
  have h2 := (FiniteGComplex.sub
    (FiniteGComplex.isSubcomplex_typeGt f β)).finiteCWType_orbitSpace_and_eulerChar.choose
  exact ⟨h1, h2, FiniteGComplex.cellEulerOver_eq_eulerChar_sub f β⟩

/-- **IV(1.18), Proposition** (p. 234): `[f] = ∑ n(α) [α]`, `n(α) = ∑ (-1)ⁱ n(α, i)`, where
`n(α, i)` is the number of `i`-cells of `Z` of type `α`. The type of a cell is the class of the
restriction of `f` to any orbit in the open cell. -/
theorem proposition_IV_1_18 {Z : FiniteGComplex G} (f : Z.space ⟶ X) :
    UniversalAdditiveGroupOver.mk f = ∑ᶠ α : ComponentClass G X,
      (∑ᶠ i : ℕ, (-1 : ℤ) ^ i *
        Nat.card {j : Z.complex.cell i // FiniteGComplex.cellClass f ⟨i, j⟩ = α}) •
          UniversalAdditiveGroupOver.orbitClass α ∧
    ∀ (p : Z.complex.Cells) (z : Z.space), z ∈ p.openCell →
      FiniteGComplex.pointClass f z = FiniteGComplex.cellClass f p :=
  ⟨UniversalAdditiveGroupOver.mk_eq_finsum f, fun _ _ hz ↦
    FiniteGComplex.pointClass_eq_cellClass f hz⟩

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [FiniteFixedOrbits G] in
/-- **IV(1.19)** (p. 234), the axioms of an additive invariant for finite `G`-complexes over
`X`. -/
theorem definition_IV_1_19 {M : Type v} [AddCommGroup M] (a : FiniteAdditiveInvariantOver X M) :
    (∀ {Z₀ Z₁ : FiniteGComplex G} (f₀ : Z₀.space ⟶ X) (f₁ : Z₁.space ⟶ X)
      (σ : Z₀.space ⟶ Z₁.space), GSpaceCat.IsGHomotopyEquiv σ →
        GSpaceCat.GHomotopic (σ ≫ f₁) f₀ → a Z₀ f₀ = a Z₁ f₁) ∧
    (∀ {Z₀ Z₁ Z₂ Z : FiniteGComplex G} {j : Z₀.space ⟶ Z₂.space} {l : Z₀.space ⟶ Z₁.space}
      {j₂ : Z₂.space ⟶ Z.space} {j₁ : Z₁.space ⟶ Z.space}, GSpaceCat.IsGCofibration j →
        IsPushout j l j₂ j₁ → ∀ f : Z.space ⟶ X,
          a Z f + a Z₀ (j ≫ j₂ ≫ f) = a Z₁ (j₁ ≫ f) + a Z₂ (j₂ ≫ f)) ∧
    ∀ (Z : FiniteGComplex G) (f : Z.space ⟶ X), IsEmpty Z.space → a Z f = 0 :=
  ⟨fun _ _ σ hσ h ↦ a.congr' σ hσ h,
    fun hj hP f ↦ (a.pushout' hj hP f).trans (add_comm _ _), a.empty'⟩

/-- **IV(1.20), Proposition** (p. 235): `U(G; X)` with `f ↦ [f]` is a universal additive invariant
for finite `G`-complexes over `X`. -/
theorem proposition_IV_1_20 (X : GSpaceCat.{u} G) :
    (∀ (Z : FiniteGComplex G) (f : Z.space ⟶ X),
      UniversalAdditiveGroupOver.of X Z f = UniversalAdditiveGroupOver.mk f) ∧
    ∀ {M : Type v} [AddCommGroup M] (b : FiniteAdditiveInvariantOver X M),
      ∃! φ : UniversalAdditiveGroupOver X →+ M, ∀ (Z : FiniteGComplex G) (f : Z.space ⟶ X),
        b Z f = φ (UniversalAdditiveGroupOver.mk f) :=
  ⟨fun _ _ ↦ rfl, UniversalAdditiveGroupOver.existsUnique_lift⟩

/-! ### (1.21)–(1.24) -/

omit [IsTopologicalGroup G] [T2Space G] [FiniteFixedOrbits G] in
/-- A compact Lie group, its closed subgroups and the products of two compact Lie groups satisfy
the hypothesis `FiniteFixedOrbits`. -/
theorem finiteFixedOrbits_IV_1_21 (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    FiniteFixedOrbits G ∧ (∀ H : Subgroup G, IsClosed (H : Set G) → FiniteFixedOrbits H) ∧
    ∀ {G' : Type u} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G'],
      TopologicalGroup.IsFiniteDimRealLieGroup G' → FiniteFixedOrbits (G × G') :=
  ⟨.of_isFiniteDimRealLieGroup hG, fun H hH ↦
    have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
    .of_isFiniteDimRealLieGroup (isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hH),
    fun hG' ↦ .of_isFiniteDimRealLieGroup (isFiniteDimRealLieGroup_prod hG hG')⟩

section Induction

variable {H : Subgroup G} [CompactSpace H] [FiniteFixedOrbits H]

/-- **IV(1.21), Proposition** (p. 235): let `H` be a closed subgroup of the compact Lie group `G`
and `X` an `H`-space. Then `[f : Z → X] ↦ [G ×_H f : G ×_H Z → G ×_H X]` defines an isomorphism
`U(H; X) → U(G; G ×_H X)`. -/
theorem proposition_IV_1_21 (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (X : GSpaceCat.{u} H) :
    ∃ e : UniversalAdditiveGroupOver X ≃+ UniversalAdditiveGroupOver (GSpaceCat.induce H X),
      ∀ (Z : FiniteGComplex H) (f : Z.space ⟶ X), e (UniversalAdditiveGroupOver.mk f) =
        UniversalAdditiveGroupOver.mk (Z := Z.induce hH) (GSpaceCat.induceHom f) :=
  ⟨UniversalAdditiveGroupOver.induceEquiv X hG hH, fun _ f ↦
    UniversalAdditiveGroupOver.induceEquiv_mk X hG hH f⟩

/-- **IV(1.21), Proposition**: the isomorphism is natural in the `H`-space `X`. -/
theorem proposition_IV_1_21_natural (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) {X Y : GSpaceCat.{u} H} (ψ : X ⟶ Y)
    (x : UniversalAdditiveGroupOver X) :
    UniversalAdditiveGroupOver.induceEquiv Y hG hH (UniversalAdditiveGroupOver.map ψ x) =
      UniversalAdditiveGroupOver.map (GSpaceCat.induceHom ψ)
        (UniversalAdditiveGroupOver.induceEquiv X hG hH x) := by
  rw [UniversalAdditiveGroupOver.induceEquiv_apply, UniversalAdditiveGroupOver.induceEquiv_apply]
  exact UniversalAdditiveGroupOver.induce_map hH ψ x

/-- **IV(1.21)**, the inverse isomorphism (p. 235): it is obtained by restricting
`F : Z → G ×_H X` to `H ×_H X ≅ X`. The preimage of `H ×_H X` is given as the image of a finite
`H`-complex `W` under an injective `H`-map `j : W → Z`, and `f : W → X` is the restriction. -/
theorem proposition_IV_1_21_inverse (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) {X : GSpaceCat.{u} H} {Z : FiniteGComplex G}
    (F : Z.space ⟶ GSpaceCat.induce H X) {W : FiniteGComplex H} (f : W.space ⟶ X)
    (j : C(W.space, Z.space)) (hj : ∀ (h : H) w, j (h • w) = (h : G) • j w)
    (hinj : Function.Injective j) (hF : ∀ w, F.toFun (j w) = TwistedProduct.mk 1 (f.toFun w))
    (hr : ∀ z x, F.toFun z = TwistedProduct.mk 1 x → z ∈ range j) :
    (UniversalAdditiveGroupOver.induceEquiv X hG hH).symm (UniversalAdditiveGroupOver.mk F) =
      UniversalAdditiveGroupOver.mk f :=
  UniversalAdditiveGroupOver.induceEquiv_symm_mk X hG hH F f j hj hinj hF hr

end Induction

/-- **IV(1.22)** (p. 235): let `φ : Γ → G` be a homomorphism whose image has finite index in `G`
(any homomorphism if `G` is finite). Regarding `G`-spaces as `Γ`-spaces via `φ` induces a
homomorphism `U(φ) : U(G; X) → U(Γ; X)`. -/
theorem display_IV_1_22 {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [T2Space Γ] [FiniteFixedOrbits Γ] (φ : Γ →ₜ* G)
    (hφ : φ.toMonoidHom.range.FiniteIndex) (X : GSpaceCat.{u} G) :
    ∃! U : UniversalAdditiveGroupOver X →+ UniversalAdditiveGroupOver (GSpaceCat.res φ X),
      ∀ (Z : FiniteGComplex G) (f : Z.space ⟶ X), U (UniversalAdditiveGroupOver.mk f) =
        UniversalAdditiveGroupOver.mk (Z := Z.res φ hφ) (GSpaceCat.resHom φ f) :=
  ⟨UniversalAdditiveGroupOver.restrict φ hφ, fun _ f ↦
    UniversalAdditiveGroupOver.restrict_mk φ hφ f, fun _ h ↦
      UniversalAdditiveGroupOver.hom_ext fun Z f ↦
        (h Z f).trans (UniversalAdditiveGroupOver.restrict_mk φ hφ f).symm⟩

/-- **IV(1.23), Proposition** (p. 235): the cartesian product induces a bilinear map
`U(G; X) × U(G'; Y) → U(G × G'; X × Y)`, `([a], [b]) ↦ [a × b]`. -/
theorem proposition_IV_1_23 {G' : Type u} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    [CompactSpace G'] [T2Space G'] [FiniteFixedOrbits G'] [FiniteFixedOrbits (G × G')]
    (X : GSpaceCat.{u} G) (Y : GSpaceCat.{u} G') :
    ∃! μ : UniversalAdditiveGroupOver X →+ UniversalAdditiveGroupOver Y →+
        UniversalAdditiveGroupOver (GSpaceCat.extProd X Y),
      ∀ (A : FiniteGComplex G) (B : FiniteGComplex G') (a : A.space ⟶ X) (b : B.space ⟶ Y),
        μ (UniversalAdditiveGroupOver.mk a) (UniversalAdditiveGroupOver.mk b) =
          UniversalAdditiveGroupOver.mk (Z := A.extProd B) (GSpaceCat.extProdHom a b) :=
  ⟨UniversalAdditiveGroupOver.extMul, fun _ _ a b ↦ UniversalAdditiveGroupOver.extMul_mk a b,
    fun μ h ↦ UniversalAdditiveGroupOver.eq_extMul μ h⟩

section Finite

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G]
  [Finite G]

/-- **IV(1.24)** (p. 235), for a finite group `G`: the bilinear pairing
`U(G; X) × U(G; Y) → U(G; X × Y)`, `([a], [b]) ↦ [a × b]`, obtained from (1.23) by restriction
(1.22) along the diagonal `G → G × G`. -/
theorem display_IV_1_24 {X Y : GSpaceCat.{u} G} :
    (∀ (x : UniversalAdditiveGroupOver X) (y : UniversalAdditiveGroupOver Y),
      UniversalAdditiveGroupOver.diagMul x y = UniversalAdditiveGroupOver.restrict (diagHom G)
        inferInstance (UniversalAdditiveGroupOver.extMul x y)) ∧
    ∀ (A B : FiniteGComplex G) (a : A.space ⟶ X) (b : B.space ⟶ Y),
      UniversalAdditiveGroupOver.diagMul (UniversalAdditiveGroupOver.mk a)
        (UniversalAdditiveGroupOver.mk b) =
          UniversalAdditiveGroupOver.mk (FiniteGComplex.prodHom a b) :=
  ⟨fun _ _ ↦ rfl, fun _ _ a b ↦ UniversalAdditiveGroupOver.diagMul_mk a b⟩

/-- **IV(1.24)**, the last statement (p. 235), for a finite group `G`: if `X` and `Y` are points,
the pairing induces the ring structure of `U(G)`, under the isomorphisms
`U(G; pt) ≅ U(G)`. -/
theorem display_IV_1_24_ring {X Y : GSpaceCat.{u} G} [Unique X] [Unique Y]
    (x : UniversalAdditiveGroupOver X) (y : UniversalAdditiveGroupOver Y) :
    UniversalAdditiveGroupOver.pointEquiv (X.diagProd Y) (UniversalAdditiveGroupOver.diagMul x y) =
      UniversalAdditiveGroupOver.pointEquiv X x * UniversalAdditiveGroupOver.pointEquiv Y y :=
  UniversalAdditiveGroupOver.pointEquiv_diagMul x y

end Finite

end TomDieck
