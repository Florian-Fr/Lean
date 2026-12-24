module

public import TopComb.BurnsideRingLie.Restriction.RetractConstructions
public import TopComb.BurnsideRingLie.Functoriality

/-!
# Composition with a `G`-map on the classes of compact `G`-ENRs over a space

T. tom Dieck, *Transformation Groups*, IV(1.34), Exercise 6. Let `G` be a compact Lie group and
`φ : X → Y` a `G`-map. Composition with `φ` induces a homomorphism `φ_* : U(G; X) → U(G; Y)`,
`[f] ↦ [φ f]`, for all compact `G`-ENRs `f : Z → X` over `X`.

* `fiberEulerChar_comp`: the number `χ_α(φ f)` of an object `α : G/K → Y` is the sum of the numbers
  `χ_γ(f)` over the isomorphism classes of the objects `γ : G/K → X` with `φ γ ≃ α`.
* `RetractClassGroupOver.map`, `RetractClassGroupOver.map_of`: the homomorphism `φ_*`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction

universe u

namespace TopComb

open Cech

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] {X Y : GSpaceCat.{u} G}

/-- **Composition** of a compact `G`-ENR `f : Z → X` over `X` with a `G`-map `φ : X → Y`. -/
def CompactGENROver.comp {G : Type u} [Group G] [TopologicalSpace G] {X Y : GSpaceCat.{u} G}
    (Z : CompactGENROver X) (φ : X ⟶ Y) : CompactGENROver Y where
  space := Z.space
  map := Z.map ≫ φ
  isGENR := Z.isGENR

/-- The classes of the objects `γ : G/K → X` whose composition with `φ : X → Y` is the object
`α : G/K → Y`, up to conjugation of `K`. -/
def componentsOver (φ : X ⟶ Y) (α : OrbitComponent G Y) : Set (ComponentClass G X) :=
  {c | ∃ (x : X) (hx : x ∈ fixedSet α.sub X), φ.toFun x ∈ α.component ∧
    ComponentClass.ofPoint α.sub α.isClosed_sub hx = c}

/-- An object `γ : G/K → X` over `α`, for a class of `componentsOver φ α`. -/
def componentsOver.out {φ : X ⟶ Y} {α : OrbitComponent G Y} (c : componentsOver φ α) :
    OrbitComponent G X :=
  .ofPoint α.sub α.isClosed_sub c.2.choose_spec.choose

/-- **The orbit spaces of the fibres of `φ f`**: the orbits in the fibre of `φ f` over `α` of the
points which lie over the component `γ` of `X^K` form the orbit space of the fibre of `f` over `γ`,
and `χ_α(φ f) = ∑ χ_γ(f)`. -/
theorem fiberEulerChar_comp (Z : CompactGENROver X) (φ : X ⟶ Y) (α : OrbitComponent G Y) :
    fiberEulerChar α (Z.comp φ).map =
      ∑ᶠ c : componentsOver φ α, fiberEulerChar (componentsOver.out c) Z.map := by
  classical
  have := Z.isGENR.isENR.metrizableSpace
  have := hG.out.t2Space
  let K := α.sub
  have hK := α.isClosed_sub
  obtain ⟨hE, hC⟩ := (Z.comp φ).isGENR.isENR_fiberOrbit hG.out (Z.comp φ).map α
  have := hE.metrizableSpace
  -- the class of the component of `X^K` which contains `f(z)`
  let τ : α.fiber (Z.comp φ).map → ComponentClass G X := fun z =>
    .mk (fixedPointComponent Z.map hK ⟨z.1, z.2.1⟩)
  have hτ : IsLocallyConstant τ :=
    ((isLocallyConstant_fixedPointComponent Z.isGENR Z.map hK).comp
      ComponentClass.mk).comp_continuous
        (f := fun z : α.fiber (Z.comp φ).map => (⟨z.1, z.2.1⟩ : fixedSubMulAction α.sub Z.space))
        (continuous_subtype_val.subtype_mk _)
  have hτL : ∀ (n : α.stabilizer) (z : α.fiber (Z.comp φ).map), τ (n • z) = τ z := fun n z =>
    ComponentClass.ofPoint_eq_of_smul (n : G)
      (fun h => by simpa using Subgroup.mem_normalizer_iff.1 (inv_mem n.2.1) h)
      (Z.map.map_smul (n : G) z.1)
  let q : FiberOrbit α (Z.comp φ).map → ComponentClass G X :=
    Quotient.lift τ (by
      rintro _ z ⟨n, rfl⟩
      exact hτL n z)
  have hqmem : ∀ e, q e ∈ componentsOver φ α := fun e => by
    obtain ⟨z, rfl⟩ := FiberOrbit.mk_surjective e
    exact ⟨_, Z.map.map_mem_fixedSet z.2.1, z.2.2, rfl⟩
  have hq : IsLocallyConstant q := fun s =>
    FiberOrbit.isOpenQuotientMap_mk.isQuotientMap.isOpen_preimage.1 (hτ s)
  -- the orbits over one component
  have key : ∀ c : componentsOver φ α, fiberEulerChar (componentsOver.out c) Z.map =
      eulerChar ↥(q ⁻¹' {(c : ComponentClass G X)}) ∅ := by
    intro c
    let γ := componentsOver.out c
    obtain ⟨hxα, hxc⟩ := c.2.choose_spec.choose_spec
    set x := c.2.choose
    have hx : x ∈ fixedSet α.sub X := c.2.choose_spec.choose
    have hγ : ∀ y : X, y ∈ γ.component ↔ JoinedIn (fixedSet α.sub X) x y := fun y =>
      OrbitComponent.mem_component_iff_joinedIn (OrbitComponent.mem_component_ofPoint hK hx)
    have hmem : ∀ z ∈ γ.fiber Z.map, z ∈ α.fiber (Z.comp φ).map := fun z hz => by
      refine ⟨hz.1, (OrbitComponent.mem_component_iff_joinedIn hxα).2 ?_⟩
      obtain ⟨p, hp⟩ := (hγ _).1 hz.2
      exact ⟨p.map φ.toFun.continuous, fun t => φ.map_mem_fixedSet (hp t)⟩
    have hτc : ∀ z : γ.fiber Z.map, τ ⟨z.1, hmem z.1 z.2⟩ = c := fun z => by
      refine Eq.trans ?_ hxc
      refine ComponentClass.ofPoint_eq_ofPoint_iff.2 ⟨1, fun h => by simp, ?_⟩
      rw [one_smul]
      exact ((hγ _).1 z.2.2).symm
    let b : γ.fiber Z.map → ↥(q ⁻¹' {(c : ComponentClass G X)}) := fun z =>
      ⟨FiberOrbit.mk ⟨z.1, hmem z.1 z.2⟩, hτc z⟩
    have := compactSpace_fiber Z.isGENR Z.map γ
    have hb : Continuous b := (FiberOrbit.isOpenQuotientMap_mk.continuous.comp
      (continuous_subtype_val.subtype_mk _)).subtype_mk _
    have hbs : Function.Surjective b := by
      rintro ⟨e, he⟩
      obtain ⟨z, rfl⟩ := FiberOrbit.mk_surjective e
      obtain ⟨g, hg, hj⟩ := ComponentClass.ofPoint_eq_ofPoint_iff.1 (hxc.trans he.symm)
      have hgN : g ∈ Subgroup.normalizer (α.sub : Set G) := inv_mem_iff.1
        (Subgroup.mem_normalizer_iff.2 fun h => by simpa using hg h)
      refine ⟨⟨g • z.1, ?_, (hγ _).2 ?_⟩, Subtype.ext ?_⟩
      · exact smul_mem_fixedSet_of_mem_normalizer hgN z.2.1
      · exact (congrArg (JoinedIn (fixedSet α.sub X) x) (Z.map.map_smul g z.1)).mpr hj
      · exact FiberOrbit.mk_eq_mk_iff.2 ⟨g, hgN, rfl⟩
    obtain ⟨e, -⟩ := exists_homeomorph_of_isQuotientMap
      (FiberOrbit.isOpenQuotientMap_mk (α := γ) (f := Z.map)).isQuotientMap
      (hb.isClosedMap.isQuotientMap hb hbs) fun z z' => by
        rw [Subtype.ext_iff, FiberOrbit.mk_eq_mk_iff, FiberOrbit.mk_eq_mk_iff]
        rfl
    exact eulerChar_eq_of_homeomorph e rfl
  -- the sum over the finitely many components
  let _ : TopologicalSpace (range q) := ⊥
  have : DiscreteTopology (range q) := ⟨rfl⟩
  have : Finite (range q) := hq.range_finite
  have h := hE.eulerChar_eq_finsum_fiber (π := rangeFactorization q) (IsLocallyConstant.continuous
    fun s => by
      have : rangeFactorization q ⁻¹' s = q ⁻¹' (Subtype.val '' s) := by
        ext e
        exact ⟨fun he => ⟨_, he, rfl⟩, fun ⟨y, hy, hye⟩ => by
          rwa [show y = rangeFactorization q e from Subtype.ext hye] at hy⟩
      rw [this]
      exact hq _)
  refine h.trans ?_
  let i : range q → componentsOver φ α := fun e => ⟨e.1, by
    obtain ⟨_, e, rfl⟩ := e
    exact hqmem e⟩
  have hi : Function.Injective i := fun a b hab => Subtype.ext (congrArg (fun c => c.1) hab)
  have h₁ : ∀ e : range q, eulerChar ↥(rangeFactorization q ⁻¹' {e}) ∅ =
      fiberEulerChar (componentsOver.out (i e)) Z.map := fun e => by
    rw [key]
    have h₂ : rangeFactorization q ⁻¹' {e} = q ⁻¹' {e.1} := by
      ext a
      exact Subtype.ext_iff
    rw [h₂]
  rw [finsum_congr h₁, ← finsum_mem_range (f := fun c =>
    fiberEulerChar (componentsOver.out c) Z.map) hi]
  refine finsum_congr fun c => ?_
  by_cases hc : c ∈ range i
  · rw [finsum_eq_if, ite_eq_left hc]
  · rw [finsum_eq_if, ite_eq_right hc, key]
    have : IsEmpty ↥(q ⁻¹' {(c : ComponentClass G X)}) :=
      ⟨fun a => hc ⟨⟨q a.1, a.1, rfl⟩, Subtype.ext a.2⟩⟩
    exact (eulerChar_of_isEmpty _ _).symm

namespace RetractClassGroupOver

/-- **The class of the composition is well defined**: for compact `G`-ENRs `f`, `f'` over `X` with
the same class in `U(G; X)`, the classes of `φ f` and `φ f'` in `U(G; Y)` agree. -/
theorem of_comp_congr (φ : X ⟶ Y) {Z W : CompactGENROver X} (h : of Z = of W) :
    of (Z.comp φ) = of (W.comp φ) := by
  refine of_eq_of_iff.2 fun α => ?_
  rw [fiberEulerChar_comp, fiberEulerChar_comp]
  exact finsum_congr fun c => of_eq_of_iff.1 h _

variable [T2Space G] [FiniteFixedOrbits G]

/-- **The homomorphism `φ_* : U(G; X) → U(G; Y)`** of a `G`-map `φ : X → Y` (tom Dieck IV(1.34),
Exercise 6), `[f] ↦ [φ f]`, see `map_of`. -/
def map (φ : X ⟶ Y) : RetractClassGroupOver X →+ RetractClassGroupOver Y :=
  ((universalEquiv Y).toAddMonoidHom.comp (UniversalAdditiveGroupOver.map φ)).comp
    (universalEquiv X).symm.toAddMonoidHom

/-- `φ_* [f] = [φ f]` for every compact `G`-ENR `f : Z → X` over `X`. -/
theorem map_of (φ : X ⟶ Y) (Z : CompactGENROver X) : map φ (of Z) = of (Z.comp φ) := by
  obtain ⟨A, f, hf⟩ := exists_finiteGComplex (of Z)
  rw [← of_comp_congr φ hf, ← hf]
  change universalEquiv Y (UniversalAdditiveGroupOver.map φ
    ((universalEquiv X).symm (of (.ofComplex hG.out f)))) = _
  rw [← universalEquiv_mk, AddEquiv.symm_apply_apply, UniversalAdditiveGroupOver.map_mk]
  exact universalEquiv_mk _

end RetractClassGroupOver

end TopComb
