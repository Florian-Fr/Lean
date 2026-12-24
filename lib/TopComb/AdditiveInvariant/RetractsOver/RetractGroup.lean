module

public import TopComb.AdditiveInvariant.RetractsOver.Additivity
public import TopComb.AdditiveInvariant.Over.Induction
public import TopComb.EulerCharacteristic.RetractGroup

@[expose] public section

/-!
# The group `U(G; X)` of compact `G`-ENRs over `X`

Let `G` be a compact Lie group and `X` a `G`-space. Two `G`-maps `f : Z → X`, `f' : Z' → X` from
compact `G`-ENRs are equivalent if `χ(Z(f, α)/Aut(α)) = χ(Z'(f', α)/Aut(α))` for all objects `α` of
the component category `π₀(G, X)` (T. tom Dieck, *Transformation Groups*, IV, p. 232).

* `RetractClassGroupOver X`: the set of equivalence classes, an abelian group under disjoint union;
  `RetractClassGroupOver.of f` is the class `[f]`, `RetractClassGroupOver.eulerHom α` the
  homomorphism `[f] ↦ χ(Z(f, α)/Aut(α))`.
* `RetractClassGroupOver.basis X`: the group is free abelian on the classes `[α]`, one for each
  isomorphism class of objects of `π₀(G, X)` (IV(1.16)).
* `RetractClassGroupOver.of_eq_finsum`: `[f] = ∑_β χ_c(Z(β)/G) [β]` (IV(1.16)).
* `RetractClassGroupOver.universalEquiv X`: finite `G`-complexes over `X` give an isomorphic group
  (p. 234).
* `fiberEulerChar_eq_fiberEuler`: for finite `G`-complexes the Euler characteristics formed with
  Čech cohomology and with cells agree.
-/

noncomputable section

attribute [-instance] PUnit.instMulAction PUnit.instSMul_mathlib

open Set Topology CategoryTheory MulAction

universe u

namespace TopComb

/-- A **compact `G`-ENR over `X`**: a compact `G`-ENR `Z` with a `G`-map `Z → X`. -/
structure CompactGENROver {G : Type u} [Group G] [TopologicalSpace G] (X : GSpaceCat.{u} G) where
  /-- The `G`-space `Z`. -/
  space : GSpaceCat.{u} G
  /-- The map `f : Z → X`. -/
  map : space ⟶ X
  [compact : CompactSpace space]
  isGENR : IsGENR G space

attribute [instance] CompactGENROver.compact

variable {G : Type u} [Group G] [TopologicalSpace G] {X : GSpaceCat.{u} G}

namespace CompactGENROver

variable [CompactSpace G]

variable (X) in
/-- The empty space over `X`. -/
def empty : CompactGENROver X :=
  have := (CompactGENR.empty : CompactGENR G).isGENR.continuousSMul
  have : IsEmpty (CompactGENR.empty : CompactGENR G) := inferInstanceAs (IsEmpty PEmpty)
  { space := ⟨(CompactGENR.empty : CompactGENR G)⟩
    map := ⟨⟨fun x => isEmptyElim (α := (CompactGENR.empty : CompactGENR G)) x,
      continuous_of_const fun x => isEmptyElim (α := (CompactGENR.empty : CompactGENR G)) x⟩,
      fun _ x => isEmptyElim (α := (CompactGENR.empty : CompactGENR G)) x⟩
    compact := (CompactGENR.empty : CompactGENR G).compact
    isGENR := (CompactGENR.empty : CompactGENR G).isGENR }

variable (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

/-- The disjoint union of two compact `G`-ENRs over `X`. -/
def sum (Z W : CompactGENROver X) : CompactGENROver X where
  space := Z.space.sum W.space
  map := GSpaceCat.sumDesc Z.map W.map
  isGENR := Z.isGENR.sum hG W.isGENR

/-- The space `Z × A → Z → X` for the wedge `A` of two circles with trivial action. -/
def neg (Z : CompactGENROver X) : CompactGENROver X :=
  let P := CompactGENR.neg hG ⟨Z.space, Z.isGENR⟩
  have := P.isGENR.continuousSMul
  { space := ⟨P⟩
    map := ⟨⟨fun p : Z.space × negComplex.{u}.space => Z.map.toFun p.1,
      Z.map.toFun.continuous.comp continuous_fst⟩, fun g p => Z.map.map_smul g p.1⟩
    compact := P.compact
    isGENR := P.isGENR }

variable [IsTopologicalGroup G]

/-- The orbit `G/H → X`, `gH ↦ g x`, of a closed subgroup `H` and a point `x ∈ X^H`. -/
def orbit {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X} (hx : x ∈ fixedSet H X) :
    CompactGENROver X where
  space := cosetSpace H
  map := cosetHom hx
  isGENR := (CompactGENR.orbit hG H hH).isGENR

/-- A finite `G`-complex over `X` as a compact `G`-ENR over `X`. -/
def ofComplex {Z : FiniteGComplex G} (f : Z.space ⟶ X) : CompactGENROver X where
  space := Z.space
  map := f
  compact := Z.compactSpace
  isGENR := Z.isGENR hG

end CompactGENROver

variable [IsTopologicalGroup G]

variable (X) in
/-- **The equivalence relation on compact `G`-ENRs over `X`** (tom Dieck, p. 232): `f ∼ f'` if and
only if `χ(Z(f, α)/Aut(α)) = χ(Z'(f', α)/Aut(α))` for all objects `α` of `π₀(G, X)`. -/
@[implicit_reducible]
def retractClassSetoid : Setoid (CompactGENROver X) where
  r Z W := ∀ α : OrbitComponent G X, fiberEulerChar α Z.map = fiberEulerChar α W.map
  iseqv := ⟨fun _ _ => rfl, fun h α => (h α).symm, fun h h' α => (h α).trans (h' α)⟩

variable (X) in
/-- **The set `U(G; X)`** of equivalence classes of compact `G`-ENRs over `X`. -/
def RetractClassGroupOver : Type (u + 1) := Quotient (retractClassSetoid X)

namespace RetractClassGroupOver

/-- The class `[f]` of a compact `G`-ENR `f : Z → X` over `X`. -/
def of (Z : CompactGENROver X) : RetractClassGroupOver X := Quotient.mk (retractClassSetoid X) Z

/-- `[f] = [f']` if and only if `χ(Z(f, α)/Aut(α)) = χ(Z'(f', α)/Aut(α))` for all `α`. -/
theorem of_eq_of_iff {Z W : CompactGENROver X} : of Z = of W ↔
    ∀ α : OrbitComponent G X, fiberEulerChar α Z.map = fiberEulerChar α W.map :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Every element is a class `[f]`. -/
theorem of_surjective : Function.Surjective (of : CompactGENROver X → RetractClassGroupOver X) :=
  Quotient.exists_rep

/-- The function `[f] ↦ χ(Z(f, α)/Aut(α))`. -/
def eulerValue (α : OrbitComponent G X) : RetractClassGroupOver X → ℤ :=
  Quotient.lift (fun Z => fiberEulerChar α Z.map) fun _ _ h => h α

/-- The numbers `χ(Z(f, α)/Aut(α))` detect the elements of `U(G; X)`. -/
theorem ext_eulerValue {x y : RetractClassGroupOver X}
    (h : ∀ α, eulerValue α x = eulerValue α y) : x = y := by
  obtain ⟨Z, rfl⟩ := of_surjective x
  obtain ⟨W, rfl⟩ := of_surjective y
  exact of_eq_of_iff.2 h

variable [CompactSpace G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- `χ(Z(f, α)/Aut(α))` for a disjoint union. -/
theorem fiberEulerChar_sum (Z W : CompactGENROver X) (α : OrbitComponent G X) :
    fiberEulerChar α (Z.sum hG.out W).map = fiberEulerChar α Z.map + fiberEulerChar α W.map :=
  Z.isGENR.fiberEulerChar_sum hG.out W.isGENR Z.map W.map α

/-- `χ(Z(f, α)/Aut(α))` for the product with the wedge of two circles. -/
theorem fiberEulerChar_neg (Z : CompactGENROver X) (α : OrbitComponent G X) :
    fiberEulerChar α (Z.neg hG.out).map = -fiberEulerChar α Z.map :=
  Z.isGENR.fiberEulerChar_prod_negComplex hG.out
    (Homeomorph.refl (Z.space × negComplex.{u}.space)) (fun _ _ => rfl) Z.map
    (Z.neg hG.out).map (fun _ => rfl) α

omit hG [CompactSpace G] in
/-- `χ(Z(f, α)/Aut(α)) = 0` for an empty space over `X`. -/
theorem fiberEulerChar_of_isEmpty {Z : GSpaceCat.{u} G} (hZ : IsEmpty Z) (f : Z ⟶ X)
    (α : OrbitComponent G X) : fiberEulerChar α f = 0 :=
  have : IsEmpty (FiberOrbit α f) := ⟨fun q => hZ.false (FiberOrbit.mk_surjective q).choose⟩
  Cech.eulerChar_of_isEmpty _ _

instance : Zero (RetractClassGroupOver X) := ⟨of (.empty X)⟩

instance : Add (RetractClassGroupOver X) :=
  ⟨Quotient.map₂ (fun Z W => Z.sum hG.out W) fun Z Z' h W W' h' α => by
    rw [fiberEulerChar_sum, fiberEulerChar_sum]
    exact congrArg₂ _ (h α) (h' α)⟩

instance : Neg (RetractClassGroupOver X) :=
  ⟨Quotient.map (fun Z => Z.neg hG.out) fun Z Z' h α => by
    rw [fiberEulerChar_neg, fiberEulerChar_neg]
    exact congrArg _ (h α)⟩

/-- **Addition in `U(G; X)` is given by disjoint unions.** -/
theorem of_add_of (Z W : CompactGENROver X) : of Z + of W = of (Z.sum hG.out W) := rfl

/-- The additive inverse is given by the product with the wedge of two circles. -/
theorem neg_of (Z : CompactGENROver X) : -of Z = of (Z.neg hG.out) := rfl

omit hG [CompactSpace G] in
/-- `χ_α` vanishes on the class of the empty space. -/
theorem eulerValue_zero (α : OrbitComponent G X) : eulerValue α (0 : RetractClassGroupOver X) = 0 :=
  fiberEulerChar_of_isEmpty (inferInstanceAs (IsEmpty PEmpty)) _ α

/-- `χ_α` is additive. -/
theorem eulerValue_add (α : OrbitComponent G X) (x y : RetractClassGroupOver X) :
    eulerValue α (x + y) = eulerValue α x + eulerValue α y := by
  obtain ⟨Z, rfl⟩ := of_surjective x
  obtain ⟨W, rfl⟩ := of_surjective y
  exact fiberEulerChar_sum Z W α

/-- `χ_α(-x) = -χ_α(x)`. -/
theorem eulerValue_neg (α : OrbitComponent G X) (x : RetractClassGroupOver X) :
    eulerValue α (-x) = -eulerValue α x := by
  obtain ⟨Z, rfl⟩ := of_surjective x
  exact fiberEulerChar_neg Z α

/-- **`U(G; X)` is an abelian group** under disjoint union (tom Dieck, IV, p. 232). -/
instance : AddCommGroup (RetractClassGroupOver X) where
  add_assoc x y z := ext_eulerValue fun α => by simp only [eulerValue_add, add_assoc]
  zero_add x := ext_eulerValue fun α => by rw [eulerValue_add, eulerValue_zero, zero_add]
  add_zero x := ext_eulerValue fun α => by rw [eulerValue_add, eulerValue_zero, add_zero]
  add_comm x y := ext_eulerValue fun α => by rw [eulerValue_add, eulerValue_add, add_comm]
  neg_add_cancel x := ext_eulerValue fun α => by
    rw [eulerValue_add, eulerValue_neg, eulerValue_zero, neg_add_cancel]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The homomorphism `χ_α : U(G; X) → ℤ`, `[f] ↦ χ(Z(f, α)/Aut(α))`. -/
def eulerHom (α : OrbitComponent G X) : RetractClassGroupOver X →+ ℤ where
  toFun := eulerValue α
  map_zero' := eulerValue_zero α
  map_add' := eulerValue_add α

@[simp] theorem eulerHom_of (α : OrbitComponent G X) (Z : CompactGENROver X) :
    eulerHom α (of Z) = fiberEulerChar α Z.map := rfl

/-- The homomorphisms `χ_α` detect the elements of `U(G; X)`. -/
theorem ext_eulerHom {x y : RetractClassGroupOver X} (h : ∀ α, eulerHom α x = eulerHom α y) :
    x = y := ext_eulerValue h

/-! ### Orbits -/

variable [T2Space G] [FiniteFixedOrbits G]

omit [T2Space G] [FiniteFixedOrbits G] in
/-- The number `χ_α([β])` is the number of elements of `G/H_β^K ∩ β⁻¹(X^K_α)/Aut(α)`. -/
theorem fiberEulerChar_cosetHom (α : OrbitComponent G X) {β : OrbitComponent G X} {x : X}
    (hx : x ∈ β.component) :
    fiberEulerChar α (cosetHom (β.component_subset hx)) = Nat.card (cosetFiber α hx) := by
  obtain ⟨_, _, _⟩ := finite_t2Space_cosetFiber hx hG.out α
  exact (Cech.eulerChar_of_finite (cosetFiber α hx)).2

/-- The number of elements of `G/H_β^K ∩ β⁻¹(X^K_α)/Aut(α)` depends only on the class of `β`. -/
theorem card_cosetFiber (α : OrbitComponent G X) {β : OrbitComponent G X} {x : X}
    (hx : x ∈ β.component) :
    (Nat.card (cosetFiber α hx) : ℤ) = (fiberEulerInvariant α).orbitValue (.mk β) := by
  obtain ⟨h₁, h₂, -⟩ := finite_t2Space_cosetFiber hx hG.out α
  have h₃ : DiscreteTopology (cosetFiber α hx) := Finite.instDiscreteTopology
  rw [FiniteAdditiveInvariantOver.orbitValue_mk _ hx]
  have := (FiniteGComplex.orbit β.sub β.isClosed_sub).finiteCWType_fiberOrbit α
    (orbitHom β.isClosed_sub (β.component_subset hx))
  have : DiscreteTopology (FiberOrbit α (orbitHom β.isClosed_sub (β.component_subset hx))) :=
    h₃
  have : Finite (FiberOrbit α (orbitHom β.isClosed_sub (β.component_subset hx))) := h₁
  have h₄ : TauCeti.eulerChar (FiberOrbit α (orbitHom β.isClosed_sub (β.component_subset hx))) =
    Nat.card (FiberOrbit α (orbitHom β.isClosed_sub (β.component_subset hx))) :=
    TauCeti.eulerChar_of_discreteTopology
  exact h₄.symm

variable (X) in
/-- The class `[β]` for an isomorphism class of objects `β : G/H → X` of `π₀(G, X)`. -/
def orbitClass (c : ComponentClass G X) : RetractClassGroupOver X :=
  of (.orbit hG.out c.out.isClosed_sub (c.out.component_subset c.basePoint_mem))

/-- The value of `χ_α` on `[β]`. -/
theorem eulerHom_orbitClass (α : OrbitComponent G X) (c : ComponentClass G X) :
    eulerHom α (orbitClass X c) = (fiberEulerInvariant α).orbitValue c :=
  (fiberEulerChar_cosetHom α c.basePoint_mem).trans
    ((card_cosetFiber α c.basePoint_mem).trans (by rw [ComponentClass.mk_out]))

/-- **The class `[G/H → X]` depends only on the isomorphism class** of the object of `π₀(G, X)`. -/
theorem of_orbit {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X} (hx : x ∈ fixedSet H X) :
    of (.orbit hG.out hH hx) = orbitClass X (.ofPoint H hH hx) :=
  ext_eulerHom fun α => (fiberEulerChar_cosetHom α
    (OrbitComponent.mem_component_ofPoint hH hx)).trans ((card_cosetFiber α _).trans
      (eulerHom_orbitClass α _).symm)

omit [T2Space G] [FiniteFixedOrbits G] hG in
/-- `χ_c(Z(β)/G) = 0` if `β` is not the type of a point of `Z`. -/
theorem componentEulerChar_eq_zero {Z : GSpaceCat.{u} G} (f : Z ⟶ X) {c : ComponentClass G X}
    [T2Space Z] (hc : c ∉ range (pointComponentClass f)) : componentEulerChar c.out f = 0 := by
  have h : (strictFiber c.out f : Set (c.out.fiber f)) = univ := eq_univ_of_forall fun z hz =>
    hc ⟨z, ((pointComponentClass_eq_mk_iff z.2).2 hz).trans c.mk_out⟩
  rw [componentEulerChar, h, image_univ_of_surjective Quotient.mk_surjective,
    Cech.eulerChar_univ]

/-- **The expansion of `[f]`** (tom Dieck IV(1.16)): for a compact `G`-ENR `f : Z → X` over `X`,
`[f] = ∑_β χ_c(Z(β)/G) [β]`. The sum over the isomorphism classes of objects of `π₀(G, X)` has only
finitely many terms different from zero. -/
theorem of_eq_finsum (Z : CompactGENROver X) :
    (Function.support fun c : ComponentClass G X => componentEulerChar c.out Z.map).Finite ∧
      of Z = ∑ᶠ c : ComponentClass G X, componentEulerChar c.out Z.map • orbitClass X c := by
  have := Z.isGENR.isENR.metrizableSpace
  have hfin := Z.isGENR.finite_range_pointComponentClass hG.out Z.map
  have hS : (Function.support fun c : ComponentClass G X => componentEulerChar c.out Z.map) ⊆
      hfin.toFinset := fun c hc => by
    by_contra h
    exact hc (componentEulerChar_eq_zero Z.map fun h' => h (hfin.mem_toFinset.2 h'))
  refine ⟨hfin.toFinset.finite_toSet.subset hS, ext_eulerHom fun α => ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ ((fun c hc => hS fun h => hc (by
    change componentEulerChar c.out Z.map • orbitClass X c = 0
    rw [show componentEulerChar c.out Z.map = 0 from h, zero_smul]))), map_sum, eulerHom_of,
    fiberEulerChar, Z.isGENR.eulerChar_fiberOrbit hG.out Z.map α]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_zsmul, eulerHom_orbitClass, smul_eq_mul, cosetFiberNumber,
    card_cosetFiber α c.basePoint_mem, ComponentClass.mk_out]

variable (X) in
/-- The classes `[β]` are linearly independent. -/
theorem linearIndependent_orbitClass : LinearIndependent ℤ (orbitClass X) := by
  rw [linearIndependent_iff]
  intro c hc
  refine eq_zero_of_sum_fiberEuler c fun p => ?_
  have h := congrArg (eulerHom p.out) hc
  rw [map_zero, Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at h
  rw [← h, Finsupp.sum]
  exact Finset.sum_congr rfl fun o _ => by rw [map_zsmul, eulerHom_orbitClass, smul_eq_mul]

variable (X) in
/-- The classes `[β]` generate `U(G; X)`. -/
theorem span_orbitClass : Submodule.span ℤ (range (orbitClass X)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨Z, rfl⟩ := of_surjective x
  rw [(of_eq_finsum Z).2]
  exact finsum_induction (· ∈ Submodule.span ℤ (range (orbitClass X))) (Submodule.zero_mem _)
    (fun _ _ => Submodule.add_mem _) fun c =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self c))

variable (X) in
/-- **`U(G; X)` is the free abelian group on the classes `[α]`**, one for each isomorphism class of
objects of `π₀(G, X)` (tom Dieck IV(1.16)). -/
def basis : Module.Basis (ComponentClass G X) ℤ (RetractClassGroupOver X) :=
  .mk (linearIndependent_orbitClass X) (span_orbitClass X).ge

@[simp] theorem basis_apply (c : ComponentClass G X) : basis X c = orbitClass X c := by
  rw [basis, Module.Basis.mk_apply]

variable (X) in
/-- The homomorphisms `χ_α`, one for each isomorphism class of objects, detect the elements of
`U(G; X)` (tom Dieck, p. 232). -/
theorem injective_eulerHom_out :
    Function.Injective fun (x : RetractClassGroupOver X) (c : ComponentClass G X) =>
      eulerHom c.out x := by
  intro x y hxy
  rw [← sub_eq_zero, ← (basis X).linearCombination_repr (x - y)]
  rw [eq_zero_of_sum_fiberEuler ((basis X).repr (x - y)) fun p => ?_, map_zero]
  have h : eulerHom p.out (x - y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrFun hxy p
  rw [← h]
  conv_rhs => rw [← (basis X).linearCombination_repr (x - y)]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun o _ => by
    rw [map_zsmul, basis_apply, eulerHom_orbitClass, smul_eq_mul]

/-! ### Finite `G`-complexes over `X` -/

variable (X) in
/-- **The class of a finite `G`-complex over `X` as an additive invariant** with values in the group
of compact `G`-ENRs over `X`. -/
def complexInvariant : FiniteAdditiveInvariantOver X (RetractClassGroupOver X) where
  toFun _ f := of (.ofComplex hG.out f)
  congr' {Z₀ Z₁ f₀ f₁} σ hσ h := ext_eulerHom fun α =>
    have := Z₀.compactSpace
    have := Z₁.compactSpace
    (Z₀.isGENR hG.out).fiberEulerChar_eq_of_isGHomotopyEquiv hG.out (Z₁.isGENR hG.out) α hσ h
  pushout' {Z₀ Z₁ Z₂ Z k l j₁ j₂} hk hP f := ext_eulerHom fun α => by
    have := Z₀.compactSpace
    have := Z₁.compactSpace
    have := Z₂.compactSpace
    have := Z.compactSpace
    rw [map_add, map_add]
    exact (Z₀.isGENR hG.out).fiberEulerChar_isPushout hG.out (Z₁.isGENR hG.out)
      (Z₂.isGENR hG.out) (Z.isGENR hG.out) hk hP f α
  empty' Z f h := ext_eulerHom fun α => by
    rw [map_zero]
    exact fiberEulerChar_of_isEmpty h f α

omit [T2Space G] [FiniteFixedOrbits G] in
/-- The value of `complexInvariant` on a finite `G`-complex over `X`. -/
theorem complexInvariant_apply {Z : FiniteGComplex G} (f : Z.space ⟶ X) :
    complexInvariant X Z f = of (.ofComplex hG.out f) := rfl

omit [T2Space G] [FiniteFixedOrbits G] in
/-- The value of `complexInvariant` on an isomorphism class of objects of `π₀(G, X)` is `[β]`. -/
theorem complexInvariant_orbitValue (c : ComponentClass G X) :
    (complexInvariant X).orbitValue c = orbitClass X c := by
  conv_lhs => rw [← c.mk_out]
  exact FiniteAdditiveInvariantOver.orbitValue_mk _ c.basePoint_mem

variable (X) in
/-- **The comparison isomorphism** (tom Dieck, p. 234): the group of finite `G`-complexes over `X`
is isomorphic to the group of compact `G`-ENRs over `X`; the class of a finite `G`-complex
`f : Z → X` corresponds to the class of the compact `G`-ENR `Z` over `X`. -/
def universalEquiv : UniversalAdditiveGroupOver X ≃+ RetractClassGroupOver X :=
  ((UniversalAdditiveGroupOver.basis X).equiv (basis X) (Equiv.refl _)).toAddEquiv

/-- The comparison isomorphism maps `[β]` to `[β]`. -/
theorem universalEquiv_orbitClass (c : ComponentClass G X) :
    universalEquiv X (UniversalAdditiveGroupOver.orbitClass c) = orbitClass X c := by
  rw [← basis_apply, ← UniversalAdditiveGroupOver.basis_apply]
  exact (UniversalAdditiveGroupOver.basis X).equiv_apply c (basis X) (Equiv.refl _)

/-- The comparison isomorphism on the class of a finite `G`-complex over `X`. -/
theorem universalEquiv_mk {Z : FiniteGComplex G} (f : Z.space ⟶ X) :
    universalEquiv X (.mk f) = of (.ofComplex hG.out f) := by
  have h : (universalEquiv X : UniversalAdditiveGroupOver X →+ RetractClassGroupOver X) =
      UniversalAdditiveGroupOver.lift (complexInvariant X) :=
    UniversalAdditiveGroupOver.hom_ext_orbitClass fun c => by
      rw [UniversalAdditiveGroupOver.lift_orbitClass, complexInvariant_orbitValue]
      exact universalEquiv_orbitClass c
  exact (DFunLike.congr_fun h _).trans (UniversalAdditiveGroupOver.lift_mk _ f)

/-- **Every compact `G`-ENR over `X` is equivalent to a finite `G`-complex over `X`.** -/
theorem exists_finiteGComplex (x : RetractClassGroupOver X) :
    ∃ (Z : FiniteGComplex G) (f : Z.space ⟶ X), of (.ofComplex hG.out f) = x := by
  obtain ⟨y, rfl⟩ := (universalEquiv X).surjective x
  obtain ⟨Z, f, rfl⟩ := UniversalAdditiveGroupOver.mk_surjective y
  exact ⟨Z, f, (universalEquiv_mk f).symm⟩

/-- **For finite `G`-complexes `Z` over `X`** the Euler characteristic of `Z(f, α)/Aut(α)` in Čech
cohomology is the one of this space as a finite complex up to homotopy equivalence. -/
theorem fiberEulerChar_eq_fiberEuler {Z : FiniteGComplex G} (f : Z.space ⟶ X)
    (α : OrbitComponent G X) : fiberEulerChar α f = fiberEuler α f := by
  have h : (eulerHom α).comp (universalEquiv X : UniversalAdditiveGroupOver X →+ _) =
      UniversalAdditiveGroupOver.eulerHom α :=
    UniversalAdditiveGroupOver.hom_ext_orbitClass fun c => by
      rw [UniversalAdditiveGroupOver.eulerHom_orbitClass, ← eulerHom_orbitClass]
      exact congrArg _ (universalEquiv_orbitClass c)
  have h' := DFunLike.congr_fun h (.mk f)
  rw [UniversalAdditiveGroupOver.eulerHom_mk] at h'
  exact (congrArg (eulerHom α) (universalEquiv_mk f)).symm.trans h'

end RetractClassGroupOver

end TopComb
