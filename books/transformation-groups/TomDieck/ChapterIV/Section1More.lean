module

public import TopComb.AdditiveInvariant.RetractsOver.TrivialFactors
public import TopComb.BurnsideRing.UniversalInvariants.ComponentGroup
public import TopComb.BurnsideRing.UniversalInvariants.PreimageComplexes
public import TopComb.BurnsideRing.UniversalInvariants.RetractsRestriction
public import TopComb.BurnsideRingLie.UniversalRing

/-!
# Chapter IV, Section 1: finite `π(X)`-complexes, and products for compact Lie groups

T. tom Dieck, *Transformation Groups*, IV, Section 1: the statements (1.10), (1.13), (1.21), (1.22)
and (1.24) for compact Lie groups `G`, and (1.27), pp. 236–237, with Exercise (1.34) 5.

## The products and restrictions

* If `X` and `Y` are finite pointed `G`-complexes, then `X ∧ Y` is a pointed compact `G`-ENR,
  `TopComb.PointedCompactGENR.smash`. Pointed compact `G`-ENRs `X` have classes `u(X)` in `U(G)`,
  `TopComb.UniversalAdditiveGroup.retractClass X`, which extend the classes of finite pointed
  `G`-complexes, are homotopy invariant and additive (`retractClass_IV_1_10`). The ring structure
  `TopComb.UniversalAdditiveGroup.lieCommRing G` of `U(G)` is given by `u(X) u(Y) = u(X ∧ Y)`.
* In the same way a finite `G`-complex over `X`, restricted along `φ : Γ → G`, is a compact `Γ`-ENR
  over `X`. The group `U(Γ; X)` of finite `Γ`-complexes over `X` is identified with the group of
  compact `Γ`-ENRs over `X` (p. 232) by `TopComb.RetractClassGroupOver.universalEquiv`.

## (1.27)

* A finite pointed `π(X)`-complex is a `TopComb.PointedComponentComplex X`: a `π(X)`-space `Z` with
  the structure of a finite `G`-complex relative to the base point. The cells are cells of `Z` as a
  `G`-space; that they are attached by `π(X)`-maps `((G/H, α) × S^{n-1})⁺ → Z` is a theorem,
  `definition_IV_1_27_complex`.
* `TopComb.ComponentSpace.HomotopyEquivalent` is homotopy equivalence of `π(X)`-spaces: the
  homotopies are pointed `G`-homotopies which map the subspaces `Z_α` into the corresponding spaces.
* `U(G; π(X))` is `TopComb.ComponentAdditiveGroup X`. The cofibration sequences are the sequences
  `A → Z → Z/A` for pointed subcomplexes `A` of `Z`.
* For a `G`-map `f : Z → X` of a finite `G`-complex, `TopComb.FiniteGComplex.plusOver f` is `Z⁺`
  with the subspaces `Z(f, α)⁺`. For `α : G/H → X`, `gH ↦ g x`, which is `TopComb.orbitHom hH hx`,
  this is `(G/H⁺, α)`.
-/

@[expose] public section

open Set Topology CategoryTheory MulAction TopComb

namespace TomDieck

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] {X : GSpaceCat.{u} G}

/-! ### (1.10) and (1.13) -/

section Ring

variable [T2Space G] [FiniteFixedOrbits G]

/-- **The classes `u(X) ∈ U(G)` of pointed compact `G`-ENRs**: they extend the classes of finite
pointed `G`-complexes; `G`-homotopy equivalent spaces have the same class; and
`u(X) = u(A) + u(X/A)` for a closed `G`-ENR `A ⊆ X` which contains the base point. -/
theorem retractClass_IV_1_10 :
    (∀ X : PointedFiniteGComplex G, UniversalAdditiveGroup.retractClass (.ofComplex hG.out X) =
      UniversalAdditiveGroup.of G X) ∧
    (∀ (X Y : PointedCompactGENR G) (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x),
      GSpaceCat.IsGHomotopyEquiv (X := ⟨X⟩) (Y := ⟨Y⟩) ⟨f, hf⟩ →
        UniversalAdditiveGroup.retractClass X = UniversalAdditiveGroup.retractClass Y) ∧
    ∀ (X : PointedCompactGENR G) (A : SubMulAction G X) (hA : IsClosed (A : Set X))
      (hAG : IsGENR G A) (hpt : X.pt ∈ A), UniversalAdditiveGroup.retractClass X =
        UniversalAdditiveGroup.retractClass (X.ofSub A hA hAG hpt) +
          UniversalAdditiveGroup.retractClass (.collapse hG.out X.toCompactGENR A hA hAG) :=
  ⟨UniversalAdditiveGroup.retractClass_ofComplex,
    fun _ _ f hf h => UniversalAdditiveGroup.retractClass_congr f hf h,
    UniversalAdditiveGroup.retractClass_eq_add⟩

attribute [local instance] UniversalAdditiveGroup.lieCommRing

/-- **IV(1.10), Proposition** (p. 229), for a compact Lie group `G`: `(X, Y) ↦ X ∧ Y` induces a
product on `U(G)` which makes `U(G)` a commutative ring with unit. One has `u(X) u(Y) = u(X ∧ Y)`,
the unit is the class of `S⁰ = (G/G)⁺`, and the product is the only biadditive map with the first
property. -/
theorem proposition_IV_1_10_lie :
    (∀ X Y : PointedFiniteGComplex G,
      UniversalAdditiveGroup.of G X * UniversalAdditiveGroup.of G Y =
        UniversalAdditiveGroup.retractClass ((PointedCompactGENR.ofComplex hG.out X).smash hG.out
          (.ofComplex hG.out Y))) ∧
    (1 : UniversalAdditiveGroup G) = UniversalAdditiveGroup.of G
      (FiniteGComplex.orbit (⊤ : Subgroup G) isClosed_univ).plus ∧
    ∀ μ : UniversalAdditiveGroup G →+ UniversalAdditiveGroup G →+ UniversalAdditiveGroup G,
      (∀ X Y : PointedFiniteGComplex G, μ (UniversalAdditiveGroup.of G X)
        (UniversalAdditiveGroup.of G Y) = UniversalAdditiveGroup.retractClass
          ((PointedCompactGENR.ofComplex hG.out X).smash hG.out (.ofComplex hG.out Y))) →
      ∀ x y, μ x y = x * y :=
  ⟨UniversalAdditiveGroup.of_mul_of_smash, UniversalAdditiveGroup.lie_one_eq,
    UniversalAdditiveGroup.eq_mul_of_smash⟩

/-- **IV(1.10)**: if a finite pointed `G`-complex `W` is `G`-homotopy equivalent to `X ∧ Y`, for
example if it is `X ∧ Y` with the structure of a finite `G`-complex, then `u(X) u(Y) = u(W)`. -/
theorem proposition_IV_1_10_lie_complex (X Y W : PointedFiniteGComplex G)
    (f : C(PointedCompactGENR.ofComplex hG.out W,
      (PointedCompactGENR.ofComplex hG.out X).smash hG.out (.ofComplex hG.out Y)))
    (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (h : GSpaceCat.IsGHomotopyEquiv (X := ⟨PointedCompactGENR.ofComplex hG.out W⟩)
      (Y := ⟨(PointedCompactGENR.ofComplex hG.out X).smash hG.out (.ofComplex hG.out Y)⟩)
        ⟨f, hf⟩) :
    UniversalAdditiveGroup.of G X * UniversalAdditiveGroup.of G Y =
      UniversalAdditiveGroup.of G W :=
  UniversalAdditiveGroup.of_mul_of_eq X Y W f hf h

/-- **IV(1.13), Proposition** (p. 231), for a compact Lie group `G`: `ι : U'(G) → U(G)` with
`ι(u''(Y)) = u(Y⁺)` for finite `G`-complexes `Y` is an isomorphism of rings. -/
theorem proposition_IV_1_13_iota_lie :
    ∃ ι : EulerClassGroup G ≃+* UniversalAdditiveGroup G, ∀ Y : FiniteGComplex G,
      ι (EulerClassGroup.ofComplex Y) = UniversalAdditiveGroup.of G Y.plus :=
  ⟨UniversalAdditiveGroup.retractRingEquiv G, UniversalAdditiveGroup.retractRingEquiv_ofComplex⟩

end Ring

/-- **IV(1.10)**: for a finite group the ring structure of `U(G)` in `proposition_IV_1_10_lie` is
the one in `proposition_IV_1_10`, where `X ∧ Y` is considered as a finite pointed `G`-complex. -/
theorem proposition_IV_1_10_lie_finite {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Finite G] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] :
    UniversalAdditiveGroup.lieCommRing G =
      (inferInstance : CommRing (UniversalAdditiveGroup G)) :=
  UniversalAdditiveGroup.lieCommRing_eq

section Marks

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] [FiniteFixedOrbits G]

attribute [local instance] UniversalAdditiveGroup.lieCommRing

/-- **IV(2.3)** (p. 241) and **IV(2.4)** on the ring `U(G)` of a compact Lie group: there is exactly
one homomorphism of rings `ν : U(G) → A(G)` with `u(Y⁺) ↦ [Y]` for finite `G`-complexes `Y`. It is
surjective, and its kernel is the nilradical of `U(G)`. -/
theorem display_IV_2_3_lie_ring :
    ∃! ν : UniversalAdditiveGroup G →+* LieBurnsideRing G,
      (∀ Y : FiniteGComplex G, ν (UniversalAdditiveGroup.of G Y.plus) =
        LieBurnsideRing.ofGENR (.ofFiniteGComplex hG.out Y)) ∧
      Function.Surjective ν ∧ RingHom.ker ν = nilradical (UniversalAdditiveGroup G) := by
  let e := UniversalAdditiveGroup.retractRingEquiv G
  have key : ∀ {R S : Type 1} [CommRing R] [CommRing S] (e : R ≃+* S) (x : S),
      IsNilpotent (e.symm x) ↔ IsNilpotent x := fun e _ => IsNilpotent.map_iff e.symm.injective
  refine ⟨(EulerClassGroup.toBurnsideRingHom G).comp e.symm.toRingHom, ⟨fun Y => ?_, ?_, ?_⟩, ?_⟩
  · rw [← UniversalAdditiveGroup.retractRingEquiv_ofComplex]
    change EulerClassGroup.toBurnsideRingHom G (e.symm (e (EulerClassGroup.ofComplex Y))) = _
    rw [e.symm_apply_apply]
    exact EulerClassGroup.toBurnsideRingHom_of _
  · exact EulerClassGroup.toBurnsideRingHom_surjective.comp e.symm.surjective
  · ext x
    change e.symm x ∈ RingHom.ker (EulerClassGroup.toBurnsideRingHom G) ↔ _
    rw [EulerClassGroup.ker_toBurnsideRingHom, mem_nilradical, mem_nilradical]
    exact key e x
  · rintro ν ⟨h, -⟩
    refine RingHom.ext fun x => ?_
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨Y, rfl⟩ := EulerClassGroup.exists_finiteGComplex x
    change ν (e _) = EulerClassGroup.toBurnsideRingHom G (e.symm (e _))
    rw [e.symm_apply_apply]
    exact (congrArg ν (UniversalAdditiveGroup.retractRingEquiv_ofComplex Y)).trans
      ((h Y).trans (EulerClassGroup.toBurnsideRingHom_of _).symm)

end Marks

/-! ### (1.21) -/

/-- **IV(1.21)**, the inverse isomorphism (p. 235): let `H` be a closed subgroup of the compact Lie
group `G`, `X` an `H`-space and `F : Z → G ×_H X` a finite `G`-complex over `G ×_H X`. The preimage
of `H ×_H X` has the structure of a finite `H`-complex `W`, with inclusion `j : W → Z`; the map `F`
restricts to an `H`-map `f : W → H ×_H X ≅ X`; and the inverse of the isomorphism
`U(H; X) ≅ U(G; G ×_H X)` maps `[F]` to `[f]`. -/
theorem proposition_IV_1_21_preimage [T2Space G] [FiniteFixedOrbits G] {H : Subgroup G}
    [CompactSpace H] [FiniteFixedOrbits H] (hH : IsClosed (H : Set G)) {X : GSpaceCat.{u} H}
    {Z : FiniteGComplex G} (F : Z.space ⟶ GSpaceCat.induce H X) :
    ∃ (W : FiniteGComplex H) (j : C(W.space, Z.space)) (f : W.space ⟶ X),
      IsClosedEmbedding j ∧ (∀ (h : H) w, j (h • w) = (h : G) • j w) ∧
      (∀ z, z ∈ range j ↔ ∃ x : X, F.toFun z = TwistedProduct.mk 1 x) ∧
      (∀ w, F.toFun (j w) = TwistedProduct.mk 1 (f.toFun w)) ∧
      (UniversalAdditiveGroupOver.induceEquiv X hG.out hH).symm (UniversalAdditiveGroupOver.mk F) =
        UniversalAdditiveGroupOver.mk f := by
  have := Z.t2Space
  have := (UniversalAdditiveGroupOver.preimageComplex hG.out hH F).compactSpace
  exact ⟨UniversalAdditiveGroupOver.preimageComplex hG.out hH F,
    UniversalAdditiveGroupOver.preimageInclusion hG.out hH F,
    UniversalAdditiveGroupOver.restriction hG.out hH F,
    (ContinuousMap.continuous _).isClosedEmbedding
      (UniversalAdditiveGroupOver.preimageInclusion_injective hG.out hH F),
    UniversalAdditiveGroupOver.preimageInclusion_smul hG.out hH F,
    UniversalAdditiveGroupOver.mem_range_preimageInclusion hG.out hH F,
    UniversalAdditiveGroupOver.restriction_spec hG.out hH F,
    UniversalAdditiveGroupOver.induceEquiv_symm_mk_restriction hG.out hH F⟩

/-! ### (1.22) and (1.24) -/

section Restriction

variable [T2Space G] [FiniteFixedOrbits G]

/-- **IV(1.22)** (p. 235): let `φ : Γ → G` be a homomorphism between compact Lie groups. Regarding
`G`-spaces as `Γ`-spaces via `φ` induces a homomorphism `U(φ) : U(G; X) → U(Γ; X)`, `[f] ↦ [f]`: the
class of a finite `G`-complex `f : Z → X` is mapped to the class of the compact `Γ`-ENR
`f : Z → X`. In particular it is mapped to `[h]` for every finite `Γ`-complex `h : W → X` which is
`Γ`-homotopy equivalent to `f` over `X`. -/
theorem display_IV_1_22_lie {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [T2Space Γ] [FiniteFixedOrbits Γ]
    [Fact (TopologicalGroup.IsFiniteDimRealLieGroup Γ)] (φ : Γ →ₜ* G) (X : GSpaceCat.{u} G) :
    ∃! U : UniversalAdditiveGroupOver X →+ UniversalAdditiveGroupOver (GSpaceCat.res φ X),
      (∀ (Z : FiniteGComplex G) (f : Z.space ⟶ X),
        RetractClassGroupOver.universalEquiv (GSpaceCat.res φ X)
          (U (UniversalAdditiveGroupOver.mk f)) =
            .of ((CompactGENROver.ofComplex hG.out f).res φ)) ∧
      ∀ (Z : FiniteGComplex G) (f : Z.space ⟶ X) (W : FiniteGComplex Γ)
        (h : W.space ⟶ GSpaceCat.res φ X) (σ : W.space ⟶ GSpaceCat.res φ Z.space),
        GSpaceCat.IsGHomotopyEquiv σ → GSpaceCat.GHomotopic (σ ≫ GSpaceCat.resHom φ f) h →
          U (UniversalAdditiveGroupOver.mk f) = UniversalAdditiveGroupOver.mk h :=
  ⟨UniversalAdditiveGroupOver.restrictLie hG.out φ,
    ⟨fun _ f => UniversalAdditiveGroupOver.universalEquiv_restrictLie hG.out φ f,
      fun _ f _ h σ hσ hh => UniversalAdditiveGroupOver.restrictLie_mk hG.out φ f h σ hσ hh⟩,
    fun U hU => UniversalAdditiveGroupOver.eq_restrictLie hG.out φ U hU.1⟩

/-- **IV(1.24)** (p. 235), for a compact Lie group `G`: the bilinear pairing
`U(G; X) × U(G; Y) → U(G; X × Y)`, `([a], [b]) ↦ [a × b]`, obtained from (1.23) by restriction
(1.22) along the diagonal `G → G × G`; here `a × b : A × B → X × Y` is a compact `G`-ENR over
`X × Y`. -/
theorem display_IV_1_24_lie [FiniteFixedOrbits (G × G)] {X Y : GSpaceCat.{u} G} :
    (∀ (x : UniversalAdditiveGroupOver X) (y : UniversalAdditiveGroupOver Y),
      UniversalAdditiveGroupOver.diagMulLie x y =
        UniversalAdditiveGroupOver.restrictLie (isFiniteDimRealLieGroup_prod hG.out hG.out)
          (diagHom G) (UniversalAdditiveGroupOver.extMul x y)) ∧
    ∀ (A B : FiniteGComplex G) (a : A.space ⟶ X) (b : B.space ⟶ Y),
      RetractClassGroupOver.universalEquiv (X.diagProd Y) (UniversalAdditiveGroupOver.diagMulLie
        (UniversalAdditiveGroupOver.mk a) (UniversalAdditiveGroupOver.mk b)) =
          .of ((CompactGENROver.ofComplex hG.out a).diagProd hG.out (.ofComplex hG.out b)) :=
  ⟨fun _ _ => rfl, fun _ _ a b => UniversalAdditiveGroupOver.universalEquiv_diagMulLie a b⟩

attribute [local instance] UniversalAdditiveGroup.lieCommRing

/-- **IV(1.24)**, the last statement (p. 235), for a compact Lie group `G`: if `X` and `Y` are
points, the pairing induces the ring structure of `U(G)`, under the isomorphisms
`U(G; pt) ≅ U(G)`. -/
theorem display_IV_1_24_lie_ring [FiniteFixedOrbits (G × G)] {X Y : GSpaceCat.{u} G} [Unique X]
    [Unique Y] (x : UniversalAdditiveGroupOver X) (y : UniversalAdditiveGroupOver Y) :
    UniversalAdditiveGroupOver.pointEquiv (X.diagProd Y)
      (UniversalAdditiveGroupOver.diagMulLie x y) =
        UniversalAdditiveGroupOver.pointEquiv X x * UniversalAdditiveGroupOver.pointEquiv Y y :=
  UniversalAdditiveGroupOver.pointEquiv_diagMulLie x y

end Restriction

/-! ### (1.27) -/

/-- **IV, p. 236**, `π(X)`-complexes: let `Φ : Dⁿ → Z` be the characteristic map of a cell of a
finite pointed `π(X)`-complex. There is an object `α : G/H → X`, `gH ↦ g x`, such that `H` is the
isotropy group of the cell and `((G/H, α) × Dⁿ)⁺ → Z`, `(gH, y) ↦ g Φ(y)`, is a `π(X)`-map. So the
cells are attached as in (1.26). -/
theorem definition_IV_1_27_complex (Z : PointedComponentComplex X) (p : Z.complex.Cells) :
    ∃ (H : Subgroup G) (hH : IsClosed (H : Set G)) (x : X) (hx : x ∈ fixedSet H X)
      (Φ : (ComponentSpace.cell hG.out hH hx (ULift.{u} (CubeDisk p.1))).space ⟶ Z.space),
      ComponentSpace.IsMap Φ ∧ H = Z.complex.isotropy p.1 p.2 ∧
        ∀ (g : G) (y : CubeDisk p.1),
          Φ.toFun (Sum.inl (((g : G) : G ⧸ H), ⟨y⟩)) = g • Z.complex.charMap p.1 p.2 y := by
  obtain ⟨x, hx, Φ, hΦ, -, h⟩ := Z.exists_characteristicMap p
  exact ⟨_, (Z.cellObject p).isClosed_sub, x, hx, Φ, hΦ,
    Z.cellObject_sub p, h⟩

omit hG in
/-- **IV(1.27)(i), (ii)** (p. 236): the defining relations of `U(G; π(X))`. (i) If `Z` and `Z'` are
homotopy equivalent `π(X)`-complexes, then `[Z] = [Z']`. (ii) `[A] - [Z] + [Z/A] = 0` for a pointed
subcomplex `A` of a `π(X)`-complex `Z`. -/
theorem display_IV_1_27_relations :
    (∀ Z Z' : PointedComponentComplex X,
      ComponentSpace.HomotopyEquivalent Z.toComponentSpace Z'.toComponentSpace →
        ComponentAdditiveGroup.of X Z = ComponentAdditiveGroup.of X Z') ∧
    ∀ (Z : PointedComponentComplex X) (A : Set Z.space) (hA : Z.complex.IsSubcomplex A {Z.pt}),
      ComponentAdditiveGroup.of X (.subcomplex hA) - ComponentAdditiveGroup.of X Z +
        ComponentAdditiveGroup.of X (.quot hA) = 0 :=
  ⟨fun _ _ h => (ComponentAdditiveGroup.of X).congr' h,
    fun _ _ hA => (ComponentAdditiveGroup.of X).additive' hA⟩

omit hG in
/-- **IV, p. 236**: `U(G; π(X))` is the universal group for finite `π(X)`-complexes: every map `b`
to an abelian group `M` satisfying the relations (1.27)(i), (ii) is `Z ↦ φ([Z])` for exactly one
homomorphism `φ : U(G; π(X)) → M`. -/
theorem display_IV_1_27_universal {M : Type v} [AddCommGroup M] (b : PointedComponentComplex X → M)
    (h₁ : ∀ Z Z' : PointedComponentComplex X,
      ComponentSpace.HomotopyEquivalent Z.toComponentSpace Z'.toComponentSpace → b Z = b Z')
    (h₂ : ∀ (Z : PointedComponentComplex X) (A : Set Z.space)
      (hA : Z.complex.IsSubcomplex A {Z.pt}), b (.subcomplex hA) - b Z + b (.quot hA) = 0) :
    ∃! φ : ComponentAdditiveGroup X →+ M, ∀ Z, b Z = φ (ComponentAdditiveGroup.of X Z) :=
  ComponentAdditiveGroup.existsUnique_lift ⟨b, fun h => h₁ _ _ h, fun hA => h₂ _ _ hA⟩

/-- **IV, p. 237**: `(G/H⁺, α)_β = Hom_G(β, α)⁺`, where `σ : β → α` is considered as the point
`σ(K)` of `G/H`, for `β : G/K → X`. -/
theorem display_IV_1_27_orbit {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X}
    (hx : x ∈ fixedSet H X) (β : OrbitComponent G X) :
    (∀ q : (FiniteGComplex.orbit H hH).space,
      Collapse.mk (FiniteGComplex.orbit H hH).complex.isSubcomplex_base.toSubMulAction q ∈
        (FiniteGComplex.plusOver (orbitHom hH hx)).sub β ↔ q ∈ β.fiber (orbitHom hH hx)) ∧
    ∃ e : (β ⟶ OrbitComponent.ofPoint H hH hx) ≃ β.fiber (cosetHom hx),
      ∀ σ, (e σ : G ⧸ H) = σ.1 ((1 : G) : G ⧸ β.sub) :=
  ⟨fun _ => FiniteGComplex.mk_mem_plusOver_sub_iff _,
    ComponentSpace.bijective_hom_apply_one β hH hx⟩

variable [T2Space G] [FiniteFixedOrbits G]

/-- **IV, pp. 236–237**: `U(G; π(X)) ≅ U(G; X)`, for the group `U(G; X)` of finite `G`-complexes
over `X`. The basis element `α : G/H → X`, `gH ↦ g x`, corresponds to `(G/H⁺, α)`; more generally
the class of `f : Z → X` corresponds to `Z⁺` with the subspaces `Z(f, α)⁺`. -/
theorem display_IV_1_27 (X : GSpaceCat.{u} G) :
    ∃ e : ComponentAdditiveGroup X ≃+ UniversalAdditiveGroupOver X,
      (∀ (H : Subgroup G) (hH : IsClosed (H : Set G)) (x : X) (hx : x ∈ fixedSet H X),
        e (ComponentAdditiveGroup.of X (FiniteGComplex.plusOver (orbitHom hH hx))) =
          UniversalAdditiveGroupOver.basis X (.ofPoint H hH hx)) ∧
      ∀ (Z : FiniteGComplex G) (f : Z.space ⟶ X),
        e (ComponentAdditiveGroup.of X (FiniteGComplex.plusOver f)) =
          UniversalAdditiveGroupOver.mk f := by
  refine ⟨ComponentAdditiveGroup.equivOver X, fun H hH x hx => ?_,
    fun Z f => ComponentAdditiveGroup.equivOver_plusOver f⟩
  rw [← ComponentAdditiveGroup.orbitClass_ofPoint, ComponentAdditiveGroup.equivOver_orbitClass,
    UniversalAdditiveGroupOver.basis_apply]

/-- **IV(1.34), Exercise 5** (p. 239): the isomorphism `U(G; X) ≅ U(G; π(X))`, for the group
`U(G; X)` of compact `G`-ENRs over `X`. It maps `[α]` to `[(G/H⁺, α)]`, for `α : G/H → X`,
`gH ↦ g x`, and the class of `f : Z → X` to the class of `Z⁺` for every finite `G`-complex `Z`. -/
theorem exercise_IV_1_34_5 (X : GSpaceCat.{u} G) :
    ∃ e : RetractClassGroupOver X ≃+ ComponentAdditiveGroup X,
      (∀ (H : Subgroup G) (hH : IsClosed (H : Set G)) (x : X) (hx : x ∈ fixedSet H X),
        e (RetractClassGroupOver.of (.orbit hG.out hH hx)) =
          ComponentAdditiveGroup.of X (FiniteGComplex.plusOver (orbitHom hH hx))) ∧
      ∀ (Z : FiniteGComplex G) (f : Z.space ⟶ X),
        e (RetractClassGroupOver.of (.ofComplex hG.out f)) =
          ComponentAdditiveGroup.of X (FiniteGComplex.plusOver f) := by
  have key : ∀ (Z : FiniteGComplex G) (f : Z.space ⟶ X),
      ((RetractClassGroupOver.universalEquiv X).symm.trans
        (ComponentAdditiveGroup.equivOver X).symm)
          (RetractClassGroupOver.of (.ofComplex hG.out f)) =
          ComponentAdditiveGroup.of X (FiniteGComplex.plusOver f) := fun Z f => by
    rw [← RetractClassGroupOver.universalEquiv_mk, ← ComponentAdditiveGroup.equivOver_plusOver]
    simp
  exact ⟨_, fun H hH x hx => key _ (orbitHom hH hx), key⟩

end TomDieck
