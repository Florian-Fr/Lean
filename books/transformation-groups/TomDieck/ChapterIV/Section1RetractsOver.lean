module

public import TopComb.AdditiveInvariant.RetractsOver.TrivialFactors
public import TopComb.AdditiveInvariant.RetractsOver.ComponentSpace

/-!
# Chapter IV, Section 1: the groups `U(G; X)` of compact `G`-ENRs over `X`

T. tom Dieck, *Transformation Groups*, IV (1.15)–(1.17) and the comparison with finite
`G`-complexes, pp. 232–234, and the `π(X)`-spaces of (1.25) and (1.26), pp. 235–236, for a compact
Lie group `G`.

* `U(G; X)` is `TopComb.RetractClassGroupOver X`: the classes `[f] = RetractClassGroupOver.of Z` of
  `G`-maps `f = Z.map : Z.space → X` from compact `G`-ENRs, `Z : TopComb.CompactGENROver X`. The
  group of finite `G`-complexes over `X` is `TopComb.UniversalAdditiveGroupOver X`.
* The component category `π₀(G, X)` is `TopComb.OrbitComponent G X`. For an object `α : G/H → X`,
  `α.sub` is `H`, `α.component` is `X^H_α`, `α.stabilizer` is `N_α H`, `α.fiber f` is
  `Z(f, α)` and `TopComb.FiberOrbit α f` is `Z(f, α)/Aut(α)`. The set `Is π₀(G, X)` is
  `TopComb.ComponentClass G X`.
* `TopComb.fiberEulerChar α f` is `χ(Z(f, α)/Aut(α))`, formed with Čech cohomology.
* `TopComb.typeStratum f (.mk β)` is `Z(β)`. The Euler characteristic with compact support
  `χ_c(U)` is `Cech.eulerChar (OnePoint U) {∞}`.
* For `x ∈ X^H_β` the object `β` is the map `TopComb.cosetHom _ : G/H → X`, `gH ↦ g x`; so
  `α.fiber (cosetHom _)` is `G/H_β^K ∩ β⁻¹(X^K_α)`, and `TopComb.cosetFiber α hx` is its orbit space
  under `Aut(α)`.
* The `π(X)`-spaces of (1.25) are `TopComb.ComponentSpace X`, with the subspaces `Z.sub α`, and
  `π(X)`-maps are described by `TopComb.ComponentSpace.IsMap`. For the object `α : G/H → X`,
  `gH ↦ g x`, the `π(X)`-space `((G/H, α) × S)⁺` is `TopComb.ComponentSpace.cell`.
-/

@[expose] public section

open Set Topology CategoryTheory MulAction TopComb

namespace TomDieck

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] {X : GSpaceCat.{u} G}

/-! ### The definition -/

/-- **IV, p. 232**, the definition of `U(G; X)`: `[f] = [f']` if and only if the Euler
characteristics of `Z(f, α)/Aut(α)` and `Z'(f', α)/Aut(α)` agree for all `α`. These orbit spaces are
compact ENRs, so that their Euler characteristics are defined. -/
theorem definition_IV_1_15_retracts (Z Z' : CompactGENROver X) :
    (RetractClassGroupOver.of Z = RetractClassGroupOver.of Z' ↔
      ∀ α : OrbitComponent G X, fiberEulerChar α Z.map = fiberEulerChar α Z'.map) ∧
    ∀ α : OrbitComponent G X, IsENR (FiberOrbit α Z.map) ∧ CompactSpace (FiberOrbit α Z.map) ∧
      fiberEulerChar α Z.map = Cech.eulerChar (FiberOrbit α Z.map) ∅ :=
  ⟨RetractClassGroupOver.of_eq_of_iff, fun α =>
      have h := Z.isGENR.isENR_fiberOrbit hG.out Z.map α
    ⟨h.1, h.2, rfl⟩⟩

/-- **IV, p. 232**, the group structure of `U(G; X)`: the sum is the disjoint union, zero is
`∅ → X`, and `f ∘ pr : Z × A → Z → X` represents `-[f]` when `A` is a compact ENR with trivial
action and `χ(A) = -1`; such an `A` exists. -/
theorem definition_IV_1_15_retracts_group (Z Z' : CompactGENROver X) :
    RetractClassGroupOver.of Z + RetractClassGroupOver.of Z' =
      RetractClassGroupOver.of (Z.sum hG.out Z') ∧
    (0 : RetractClassGroupOver X) = RetractClassGroupOver.of (.empty X) ∧
    (∀ (A : Type u) [TopologicalSpace A] [CompactSpace A] (hA : IsENR A),
      Cech.eulerChar A ∅ = -1 →
        RetractClassGroupOver.of (Z.prodTrivial hG.out A hA) = -RetractClassGroupOver.of Z) ∧
    ∃ (A : Type u) (_ : TopologicalSpace A) (_ : CompactSpace A), IsENR A ∧
      Cech.eulerChar A ∅ = -1 := by
  refine ⟨rfl, rfl, fun A _ _ hA h => ?_, negComplex.{u}.space, inferInstance,
    isENR_negComplex.2, isENR_negComplex.1, ?_⟩
  · rw [RetractClassGroupOver.of_prodTrivial, h, neg_one_smul]
  · have := isENR_negComplex.{u}.2
    have hP : IsENR PUnit.{u + 1} := (isGENR_of_finite_t2Space (G := PUnit.{u + 1})
      isFiniteDimRealLieGroup_punit PUnit.{u + 1}).isENR
    have h := eulerChar_prod_negComplex hP
    rw [(Cech.eulerChar_of_finite PUnit.{u + 1}).2, Nat.card_unique,
      Cech.eulerChar_eq_of_homeomorph (Homeomorph.punitProd negComplex.{u}.space).symm
        (B := ∅) preimage_empty] at *
    exact h

/-- **IV, p. 232**: every `α` defines a homomorphism `χ_α : U(G; X) → ℤ`,
`[f] ↦ χ(Z(f, α)/Aut(α))`. -/
theorem display_IV_1_15_retracts_euler (α : OrbitComponent G X) :
    ∃! χ : RetractClassGroupOver X →+ ℤ, ∀ Z : CompactGENROver X,
      χ (RetractClassGroupOver.of Z) = fiberEulerChar α Z.map := by
  refine ⟨RetractClassGroupOver.eulerHom α, fun _ => rfl, fun χ h => AddMonoidHom.ext fun x => ?_⟩
  obtain ⟨Z, rfl⟩ := RetractClassGroupOver.of_surjective x
  exact h Z

/-- **IV, p. 232**: if `X` is a point, then `U(G; X)` is the group `U'(G)` of compact `G`-ENRs, by
`[Z → X] ↦ u'(Z)`. -/
theorem display_IV_1_15_retracts_point (X : GSpaceCat.{u} G) [Unique X] :
    ∃ e : RetractClassGroupOver X ≃+ EulerClassGroup G, ∀ Z : CompactGENROver X,
      e (RetractClassGroupOver.of Z) = EulerClassGroup.of ⟨Z.space, Z.isGENR⟩ :=
  ⟨RetractClassGroupOver.pointEquiv X, fun _ => rfl⟩

/-! ### (1.15) -/

/-- **IV(1.15)(i), Proposition** (p. 232): if `σ : Z₀ → Z₁` is a `G`-homotopy equivalence of compact
`G`-ENRs with `f₁ σ ≃_G f₀`, then `[f₀] = [f₁]`. -/
theorem proposition_IV_1_15_retracts_i {Z₀ Z₁ : CompactGENROver X} (σ : Z₀.space ⟶ Z₁.space)
    (hσ : GSpaceCat.IsGHomotopyEquiv σ) (h : GSpaceCat.GHomotopic (σ ≫ Z₁.map) Z₀.map) :
    RetractClassGroupOver.of Z₀ = RetractClassGroupOver.of Z₁ :=
  RetractClassGroupOver.of_eq_of_iff.2 fun α =>
    Z₀.isGENR.fiberEulerChar_eq_of_isGHomotopyEquiv hG.out Z₁.isGENR α hσ h

/-- **IV(1.15)(ii), Proposition** (pp. 232–233): for a pushout `Z` of `Z₂ ← Z₀ → Z₁`, one of the
maps being a `G`-cofibration, all spaces compact `G`-ENRs, and `f : Z → X` with restrictions
`fᵢ : Zᵢ → X`, one has `[f] + [f₀] = [f₁] + [f₂]`. -/
theorem proposition_IV_1_15_retracts_ii {Z₀ Z₁ Z₂ Z : CompactGENROver X}
    {i : Z₀.space ⟶ Z₂.space} {l : Z₀.space ⟶ Z₁.space} {j₂ : Z₂.space ⟶ Z.space}
    {j₁ : Z₁.space ⟶ Z.space} (hi : GSpaceCat.IsGCofibration i) (hP : IsPushout i l j₂ j₁)
    (h₁ : j₁ ≫ Z.map = Z₁.map) (h₂ : j₂ ≫ Z.map = Z₂.map) (h₀ : i ≫ Z₂.map = Z₀.map) :
    RetractClassGroupOver.of Z + RetractClassGroupOver.of Z₀ =
      RetractClassGroupOver.of Z₁ + RetractClassGroupOver.of Z₂ := by
  refine RetractClassGroupOver.ext_eulerHom fun α => ?_
  have h := Z₀.isGENR.fiberEulerChar_isPushout hG.out Z₂.isGENR Z₁.isGENR Z.isGENR hi hP Z.map α
  rw [h₂, h₁, h₀] at h
  rw [map_add, map_add]
  exact h.trans (add_comm _ _)

variable [T2Space G] [FiniteFixedOrbits G]

/-- **IV(1.15), Proposition**, the last statement (p. 233): the element `[α] ∈ U(G; X)` of an
object `α : G/H → X`, `gH ↦ g x`, depends only on the isomorphism class of `α`; and every
isomorphism class has such a representative. -/
theorem proposition_IV_1_15_retracts_object :
    (∀ {H K : Subgroup G} (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) {x y : X}
      (hx : x ∈ fixedSet H X) (hy : y ∈ fixedSet K X),
        Nonempty (OrbitComponent.ofPoint H hH hx ≅ OrbitComponent.ofPoint K hK hy) →
          RetractClassGroupOver.of (.orbit hG.out hH hx) =
            RetractClassGroupOver.of (.orbit hG.out hK hy)) ∧
    ∀ c : ComponentClass G X, ∃ (H : Subgroup G) (hH : IsClosed (H : Set G)) (x : X)
      (hx : x ∈ fixedSet H X), c = .ofPoint H hH hx := by
  refine ⟨fun hH hK _ _ hx hy h => ?_, fun c => c.exists_eq_ofPoint⟩
  rw [RetractClassGroupOver.of_orbit, RetractClassGroupOver.of_orbit]
  exact congrArg _ (ComponentClass.mk_eq_mk_iff.2 h)

/-! ### (1.16) -/

/-- **IV(1.16), Proposition**, the first statement (p. 233): `U(G; X)` is the free abelian group on
the elements `[α]`, `α ∈ Is π₀(G, X)`. -/
theorem proposition_IV_1_16_retracts_free (X : GSpaceCat.{u} G) :
    ∃ b : Module.Basis (ComponentClass G X) ℤ (RetractClassGroupOver X),
      ∀ (H : Subgroup G) (hH : IsClosed (H : Set G)) (x : X) (hx : x ∈ fixedSet H X),
        b (.ofPoint H hH hx) = RetractClassGroupOver.of (.orbit hG.out hH hx) :=
  ⟨RetractClassGroupOver.basis X, fun _ hH _ hx =>
    (RetractClassGroupOver.basis_apply _).trans (RetractClassGroupOver.of_orbit hH hx).symm⟩

/-- **IV, p. 232**: the homomorphism `(χ_α) : U(G; X) → ∏ ℤ`, `α` running through representatives
of `Is π₀(G, X)`, is injective. -/
theorem display_IV_1_15_retracts_injective (X : GSpaceCat.{u} G) :
    Function.Injective fun (x : RetractClassGroupOver X) (c : ComponentClass G X) =>
      RetractClassGroupOver.eulerHom c.out x :=
  RetractClassGroupOver.injective_eulerHom_out X

/-- **IV(1.16), Proposition**, the formula (p. 233): `[f] = ∑_β χ_c(Z(β)/G) [β]` for a compact
`G`-ENR `f : Z → X` over `X`. Here `Z(β)` is the set of the points `z` such that `f` restricted to
the orbit of `z` defines `β`, and only finitely many of the numbers `χ_c(Z(β)/G)` are different
from zero. -/
theorem proposition_IV_1_16_retracts (Z : CompactGENROver X) :
    ∃ n : ComponentClass G X → ℤ, (Function.support n).Finite ∧
      (∀ β, n β = Cech.eulerChar (OnePoint (orbitRel.Quotient G (typeStratum Z.map β)))
        {OnePoint.infty}) ∧
      RetractClassGroupOver.of Z = ∑ᶠ β, n β • RetractClassGroupOver.basis X β := by
  obtain ⟨h₁, h₂⟩ := RetractClassGroupOver.of_eq_finsum Z
  refine ⟨_, h₁, fun β => ?_, h₂.trans (finsum_congr fun β => by
    rw [RetractClassGroupOver.basis_apply])⟩
  have h := Z.isGENR.componentEulerChar_eq hG.out Z.map β.out
  rwa [ComponentClass.mk_out] at h

/-! ### (1.17) -/

omit [T2Space G] [FiniteFixedOrbits G] in
/-- **IV(1.17)(i), Proposition** (p. 233): `Z(β) → Z(β)/G` is a fibre bundle with fibre `G/H`, for
`β : G/H → X`; the local trivializations are `G`-maps. -/
theorem proposition_IV_1_17_i (Z : CompactGENROver X) (β : OrbitComponent G X) :
    ∀ q : orbitRel.Quotient G (typeStratum Z.map (.mk β)),
      ∃ (A : Set (orbitRel.Quotient G (typeStratum Z.map (.mk β))))
        (φ : (G ⧸ β.sub) × A ≃ₜ
          ↥(Quotient.mk (orbitRel G (typeStratum Z.map (.mk β))) ⁻¹' A)),
        IsOpen A ∧ q ∈ A ∧
        (∀ p, Quotient.mk (orbitRel G _) (φ p : typeStratum Z.map (.mk β)) = p.2) ∧
        ∀ (g : G) (p : (G ⧸ β.sub) × A),
          (φ (g • p.1, p.2) : typeStratum Z.map (.mk β)) =
            g • (φ p : typeStratum Z.map (.mk β)) := by
  intro q
  obtain ⟨A, φ, h₁, h₂, h₃, h₄, -⟩ := Z.isGENR.exists_trivialization_typeStratum hG.out q
  exact ⟨A, φ, h₁, h₂, h₃, h₄⟩

omit [T2Space G] [FiniteFixedOrbits G] in
/-- **IV(1.17)(ii), (iii), Proposition** (pp. 233–234): let `α : G/K → X` and `β : G/H → X` be
objects. (ii) `Z(β)^K ∩ f⁻¹(X^K_α) → Z(β)/G` is a fibre bundle with fibre
`G/H_β^K ∩ β⁻¹(X^K_α)`. (iii) `Aut(α)` acts as a group of automorphisms of this bundle, with
local trivializations `ψ` compatible with the action, and passing to the orbit spaces of `Aut(α)`
gives a fibre bundle with fibre `(G/H_β^K ∩ β⁻¹(X^K_α))/Aut(α)`, with the induced local
trivializations `ψ'`. -/
theorem proposition_IV_1_17_ii_iii (Z : CompactGENROver X) (α : OrbitComponent G X)
    {β : OrbitComponent G X} {x : X} (hx : x ∈ β.component) :
    ∀ q : orbitRel.Quotient G (typeStratum Z.map (.mk β)),
      ∃ (A : Set (orbitRel.Quotient G (typeStratum Z.map (.mk β))))
        (ψ : α.fiber (cosetHom (β.component_subset hx)) × A ≃ₜ
          ↥(typeStratumProj α Z.map (.mk β) ⁻¹' A))
        (ψ' : cosetFiber α hx × A ≃ₜ ↥(typeStratumOrbitProj α Z.map (.mk β) ⁻¹' A)),
        IsOpen A ∧ q ∈ A ∧ (∀ p, typeStratumProj α Z.map (.mk β) (ψ p) = p.2) ∧
        (∀ (n : α.stabilizer) (p : α.fiber (cosetHom (β.component_subset hx)) × A),
          (ψ (n • p.1, p.2) :
            α.fiber (GSpaceCat.subIncl (typeStratum Z.map (.mk β)) ≫ Z.map)) =
            n • (ψ p : α.fiber (GSpaceCat.subIncl (typeStratum Z.map (.mk β)) ≫ Z.map))) ∧
        (∀ p, typeStratumOrbitProj α Z.map (.mk β) (ψ' p) = p.2) ∧
        ∀ p : α.fiber (cosetHom (β.component_subset hx)) × A,
          (ψ' (FiberOrbit.mk p.1, p.2) : FiberOrbit α _) = FiberOrbit.mk (ψ p).1 := by
  exact fun q => Z.isGENR.exists_trivialization_fiber hx hG.out α q

/-- **IV, p. 234**, the display after (1.17):
`χ_c(Z(β)^K ∩ f⁻¹(X^K_α)/Aut(α)) = χ_c(Z(β)/G) · χ(G/H_β^K ∩ β⁻¹(X^K_α)/Aut(α))`; the last factor
is the Euler characteristic of a finite discrete space. -/
theorem display_IV_1_17 (Z : CompactGENROver X) (α : OrbitComponent G X) {β : OrbitComponent G X}
    {x : X} (hx : x ∈ β.component) :
    Finite (cosetFiber α hx) ∧ T2Space (cosetFiber α hx) ∧
    Cech.eulerChar (OnePoint (FiberOrbit α
        (GSpaceCat.subIncl (typeStratum Z.map (.mk β)) ≫ Z.map))) {OnePoint.infty} =
      Cech.eulerChar (OnePoint (orbitRel.Quotient G (typeStratum Z.map (.mk β))))
        {OnePoint.infty} * Cech.eulerChar (cosetFiber α hx) ∅ := by
  obtain ⟨h₁, h₂, -⟩ := finite_t2Space_cosetFiber hx hG.out α
  refine ⟨h₁, h₂, ?_⟩
  have h := Z.isGENR.componentEulerChar_eq hG.out Z.map (ComponentClass.mk β).out
  rw [ComponentClass.mk_out] at h
  rw [Z.isGENR.eulerChar_onePoint_fiberOrbit hG.out Z.map α (.mk β), h,
    (Cech.eulerChar_of_finite (cosetFiber α hx)).2, cosetFiberNumber,
    RetractClassGroupOver.card_cosetFiber, RetractClassGroupOver.card_cosetFiber,
    ComponentClass.mk_out]

/-! ### Finite `G`-complexes -/

/-- **IV, p. 234**: `G`-maps from finite `G`-complexes to `X` lead to a group isomorphic to
`U(G; X)`. The isomorphism maps the class of `f : Z → X` to the class of `f`, with `Z` considered as
a compact `G`-ENR, and `χ_α` corresponds to `χ_α`. -/
theorem display_IV_1_18_comparison (X : GSpaceCat.{u} G) :
    ∃ e : UniversalAdditiveGroupOver X ≃+ RetractClassGroupOver X,
      (∀ (Z : FiniteGComplex G) (f : Z.space ⟶ X),
        e (UniversalAdditiveGroupOver.mk f) =
          RetractClassGroupOver.of (.ofComplex hG.out f)) ∧
      ∀ (Z : FiniteGComplex G) (f : Z.space ⟶ X) (α : OrbitComponent G X),
        fiberEulerChar α f = fiberEuler α f :=
  ⟨RetractClassGroupOver.universalEquiv X, fun _ f => RetractClassGroupOver.universalEquiv_mk f,
    fun _ f α => RetractClassGroupOver.fiberEulerChar_eq_fiberEuler f α⟩

/-! ### (1.25) and (1.26) -/

omit [CompactSpace G] hG [T2Space G] [FiniteFixedOrbits G] in
/-- **IV(1.25)** (pp. 235–236): for a `π(X)`-space `Z`, `Z^H` is the wedge of the pointed subspaces
`Z_α` with `α : G/H → X`, and for a morphism `σ : α → β`, `σ(H) = g K`, the map `σ* : z ↦ g z` maps
`Z_β` into `Z_α`. The assignment `α ↦ Z_α` is a contravariant functor to pointed spaces. -/
theorem definition_IV_1_25 (Z : ComponentSpace X) :
    (∀ H : Subgroup G, IsClosed (H : Set G) →
      (∀ z, z ∈ fixedSet H Z.space ↔
        z = Z.pt ∨ ∃ α : OrbitComponent G X, α.sub = H ∧ z ∈ Z.sub α) ∧
      ∀ C : Set Z.space, IsClosed (Subtype.val ⁻¹' C : Set (fixedSet H Z.space)) ↔
        ∀ α : OrbitComponent G X, α.sub = H → IsClosed (Subtype.val ⁻¹' C : Set (Z.sub α))) ∧
    (∀ α β : OrbitComponent G X, α.sub = β.sub → α ≠ β → Z.sub α ∩ Z.sub β = {Z.pt}) ∧
    (∀ {α β : OrbitComponent G X} (σ : α ⟶ β) (g : G),
      σ.1 ((1 : G) : G ⧸ α.sub) = ((g : G) : G ⧸ β.sub) → ∀ z ∈ Z.sub β, g • z ∈ Z.sub α) ∧
    ∃ F : (OrbitComponent G X)ᵒᵖ ⥤ Under (TopCat.of PUnit.{u + 1}),
      ∀ α, (F.obj α).right = TopCat.of (Z.sub α.unop) := by
  refine ⟨fun H hH => ⟨fun z => ⟨Z.exists_mem H hH z, ?_⟩,
    fun C => ⟨?_, Z.isClosed_of_forall H hH C⟩⟩,
    fun α β h hne => ?_, fun {α β} σ g hg z hz => ?_, Z.functor, fun _ => rfl⟩
  · rintro (rfl | ⟨α, rfl, hz⟩)
    exacts [fun h _ => Z.smul_pt h, Z.sub_subset α hz]
  · rintro hC α rfl
    exact hC.preimage (continuous_subtype_val.subtype_mk fun z : Z.sub α => Z.sub_subset α z.2)
  · refine Subset.antisymm (fun z hz => Z.eq_pt α β h hne z hz.1 hz.2) ?_
    rintro _ rfl
    exact ⟨Z.pt_mem α, Z.pt_mem β⟩
  · rw [← Z.restrict_apply σ hg ⟨z, hz⟩]
    exact (Z.restrict σ ⟨z, hz⟩).2

omit [T2Space G] [FiniteFixedOrbits G] in
/-- **IV, p. 236**: for `α : G/H → X` and a space `S` with trivial action, `(G/H × S)⁺` is a
`π(X)`-space with `(G/H × S)⁺_β = (Hom(β, α) × S)⁺`. Here `Hom(β, α)` is considered as a subspace of
`G/H` by `σ ↦ σ(K)`, for `β : G/K → X`. -/
theorem display_IV_1_25_cell {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X}
    (hx : x ∈ fixedSet H X) (S : Type u) [TopologicalSpace S] (β : OrbitComponent G X) :
    (ComponentSpace.cell hG.out hH hx S).sub β =
      Sum.inl '' {p : (G ⧸ H) × S | p.1 ∈ β.fiber (cosetHom hx)} ∪ {Sum.inr PUnit.unit} ∧
    ∃ e : (β ⟶ OrbitComponent.ofPoint H hH hx) ≃ β.fiber (cosetHom hx),
      ∀ σ, (e σ : G ⧸ H) = σ.1 ((1 : G) : G ⧸ β.sub) := by
  refine ⟨?_, ComponentSpace.bijective_hom_apply_one β hH hx⟩
  refine congrArg (fun A : Set ((G ⧸ H) × S) => Sum.inl '' A ∪ {Sum.inr PUnit.unit})
    (Set.ext fun p => and_congr ⟨fun hp k hk => congrArg Prod.fst (hp k hk),
      fun hp k hk => Prod.ext (hp k hk) rfl⟩ Iff.rfl)

omit [T2Space G] [FiniteFixedOrbits G] in
/-- **IV(1.26)** (p. 236): let `Z` be a compact Hausdorff `π(X)`-space and `Z'` the pushout of
`((G/H, α) × Dⁿ)⁺ ⊇ ((G/H, α) × S^{n-1})⁺ → Z`, for a `π(X)`-map to `Z`. If `Z'` is Hausdorff, then
it is a `π(X)`-space such that the maps of the pushout diagram are `π(X)`-maps. -/
theorem display_IV_1_26 {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X}
    (hx : x ∈ fixedSet H X) (n : ℕ) (Z : ComponentSpace X) [CompactSpace Z.space] [T2Space Z.space]
    (i : C(ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)))
    (hi : ∀ v, ((i v).down : EuclideanSpace ℝ (Fin n)) = v.down)
    (l : (ComponentSpace.cell hG.out hH hx _).space ⟶ Z.space) (hl : ComponentSpace.IsMap l)
    {P : GSpaceCat.{u} G} [T2Space P] {j₁ : (ComponentSpace.cell hG.out hH hx _).space ⟶ P}
    {j₂ : Z.space ⟶ P} (hP : IsPushout (ComponentSpace.cellMap hG.out hH hx i) l j₁ j₂) :
    ∃ (Z' : ComponentSpace X) (e : P ≅ Z'.space),
      ComponentSpace.IsMap (j₁ ≫ e.hom) ∧ ComponentSpace.IsMap (j₂ ≫ e.hom) ∧
      ∀ α, Z'.sub α = (j₁ ≫ e.hom).toFun '' (ComponentSpace.cell hG.out hH hx _).sub α ∪
        (j₂ ≫ e.hom).toFun '' Z.sub α := by
  have := hG.out.t2Space
  have : IsClosed (H : Set G) := hH
  have hD : CompactSpace ((G ⧸ H) × ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ⊕
    PUnit.{u + 1}) := inferInstance
  have hT : T2Space ((G ⧸ H) × ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ⊕
    PUnit.{u + 1}) := inferInstance
  have : CompactSpace (ComponentSpace.cell hG.out hH hx
    (ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))).space := hD
  have : T2Space (ComponentSpace.cell hG.out hH hx
    (ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))).space := hT
  have hk := ComponentSpace.isGCofibration_cellMap hG.out hH hx i fun Y _ F h h0 => by
    obtain ⟨E, hE₀, hE⟩ := (TauCeti.hasHomotopyExtensionProperty_sphere_closedBall
      (E := EuclideanSpace ℝ (Fin n))).exists_extension_of_isClosed
      (Metric.isClosed_sphere.preimage continuous_subtype_val)
      (F.comp ⟨ULift.up, continuous_uliftUp⟩)
      (h.comp ⟨fun q => (q.1, ULift.up ⟨q.2.1.1, q.2.2⟩), by fun_prop⟩) fun v =>
        (h0 _).trans (congrArg F (ULift.down_injective (Subtype.ext (hi _))))
    refine ⟨E.comp ⟨fun q => (q.1, q.2.down), by fun_prop⟩, fun v => hE₀ v.down, fun t v => ?_⟩
    have hv : ((i v).down : EuclideanSpace ℝ (Fin n)) ∈ Metric.sphere 0 1 := hi v ▸ v.down.2
    exact (hE t ⟨(i v).down, hv⟩).trans (congrArg (fun w => h (t, w))
      (ULift.down_injective (Subtype.ext (hi v))))
  have hm := ComponentSpace.isMap_cellMap hG.out hH hx i
  refine ⟨ComponentSpace.pushout hk hP hm.1 hl hm.2 j₁.toFun.continuous.isClosedMap
    j₂.toFun.continuous.isClosedMap, Iso.refl P, ⟨?_, fun α y hy => Or.inl ⟨y, hy, rfl⟩⟩,
    ⟨rfl, fun α y hy => Or.inr ⟨y, hy, rfl⟩⟩, fun _ => rfl⟩
  exact (congrArg (fun f : (ComponentSpace.cell hG.out hH hx _).space ⟶ P =>
    f.toFun (Sum.inr PUnit.unit)) hP.w).trans (congrArg j₂.toFun hl.map_pt)

end TomDieck
