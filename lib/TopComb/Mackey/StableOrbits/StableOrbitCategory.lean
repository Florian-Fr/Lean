module

public import TopComb.Mackey.StableOrbits.SpanHom

/-!
# The category of finite `G`-sets and stable maps

Let `G` be a finite group. `TopComb.StableGSet G` is the category with the finite `G`-sets as
objects and with the groups `ω₀ᴳ(S⁺; T⁺)` of stable equivariant homotopy classes of maps as groups
of morphisms; its composition is the composition of stable maps, which is biadditive. The functor

`TopComb.StableGSet.ofBurnside G : Ω(G) ⥤ StableGSet G`

from the induction category `Ω(G)` (`TopComb.BurnsideCat G`) is the identity on objects and sends
the span `S ←α Z →β T` to `β₊ ∘ α^!`. **It is an isomorphism of categories**: it is additive,
bijective on objects and bijective on the groups of morphisms
(`TopComb.StableGSet.bijective_ofBurnside_map`, `TopComb.StableGSet.ofBurnside_comp_toBurnside`).

On the objects `G/H` (`TopComb.StableOrbits`, `TopComb.bijective_orbitSpansToStable_map`) this
answers T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.(8.14), Exercise 3, p. 278, for
finite groups. -/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.StableClasses TopComb.BurnsideOver

namespace TopComb

universe u w

/-- **The category of finite `G`-sets and stable maps** (T. tom Dieck, *Transformation Groups*,
IV.(8.14), Exercise 3, p. 278): the objects are the finite `G`-sets and the morphisms `S → T` are
the elements of `ω₀ᴳ(S⁺; T⁺)`. -/
structure StableGSet (G : Type u) [Group G] : Type (max u (w + 1)) where
  /-- The underlying finite `G`-set. -/
  obj : Action FintypeCat.{w} G

namespace StableGSet

attribute [local instance] FintypeCat.fintype

variable {G : Type u} [Group G]

/-- A finite `G`-set with the discrete topology. -/
@[implicit_reducible]
def discreteTopology (S : Action FintypeCat.{w} G) : TopologicalSpace S.V := ⊥

attribute [local instance] discreteTopology

theorem isDiscrete (S : Action FintypeCat.{w} G) : DiscreteTopology S.V := ⟨rfl⟩

attribute [local instance] isDiscrete

/-- The group `ω₀ᴳ(S⁺; T⁺)` of stable maps between finite `G`-sets. -/
abbrev StableMaps (S T : Action FintypeCat.{w} G) : Type _ :=
  StableClasses (AddBasepoint.smul_base (G := G) (Z := S.V))
    (AddBasepoint.smul_base (G := G) (Z := T.V))

instance : Category (StableGSet.{u, w} G) where
  Hom S T := StableMaps S.obj T.obj
  id _ := classOfMap _ _ (.id G _)
  comp a b := compose b a
  id_comp a := compose_id a
  comp_id a := id_compose a
  assoc a b c := (compose_assoc c b a).symm

/-- Composition is the composition of stable maps. -/
theorem comp_def {S T U : StableGSet.{u, w} G} (a : S ⟶ T) (b : T ⟶ U) :
    a ≫ b = (compose b a : StableMaps S.obj U.obj) := rfl

instance : Preadditive (StableGSet.{u, w} G) where
  homGroup S T := (inferInstance : AddCommGroup (StableMaps S.obj T.obj))
  add_comp _ _ _ f f' g := compose_add g f f'
  comp_add _ _ _ f g g' := add_compose g g' f

variable [Finite G]

variable (G) in
/-- **The functor** `Ω(G) ⥤ StableGSet G` **from the induction category to the category of stable
maps**: the span `S ←α Z →β T` is sent to `β₊ ∘ α^!`. -/
def ofBurnside : BurnsideCat.{u, w} G ⥤ StableGSet.{u, w} G where
  obj S := ⟨S.obj⟩
  map {S T} a :=
    let : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    (spanHom S.obj.V T.obj.V a : StableMaps S.obj T.obj)
  map_id S :=
    let : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    spanHom_spanId (A := S.obj.V)
  map_comp a b :=
    let : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    spanHom_spanComp a b

instance : (ofBurnside.{u, w} G).Additive where
  map_add {S T a b} :=
    let : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    map_add (spanHom S.obj.V T.obj.V) a b

/-- The functor is bijective on objects. -/
theorem bijective_ofBurnside_obj : Function.Bijective (ofBurnside.{u, w} G).obj :=
  ⟨fun ⟨_⟩ ⟨_⟩ h ↦ congrArg (fun S ↦ BurnsideCat.mk (StableGSet.obj S)) h, fun ⟨S⟩ ↦ ⟨⟨S⟩, rfl⟩⟩

/-- **The value of the functor on a span** `S ←α Z →β T` is `β₊ ∘ α^!`. -/
theorem ofBurnside_map_classOver {S T : Action FintypeCat.{w} G} {Z : Type*} [MulAction G Z]
    [Finite Z] [TopologicalSpace Z] [DiscreteTopology Z] (α : Z →[G] S.V) (β : Z →[G] T.V) :
    (ofBurnside.{u, w} G).map (X := ⟨S⟩) (Y := ⟨T⟩) (classOver Z (pairHom α β)) =
      (spanClass (ofHom α) (ofHom β) : StableMaps S T) :=
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  spanHom_classOver_pairHom α β

/-- The ordinary morphism of a `G`-map `f` is sent to the class of `f⁺ : S⁺ → T⁺`. -/
theorem ofBurnside_map_ordinary {S T : Action FintypeCat.{w} G} (f : S ⟶ T) :
    (ofBurnside.{u, w} G).map (BurnsideCat.ordinary f) =
      (classOfMap _ _ (AddBasepoint.map (ofHom (BurnsideCat.toHom f))) : StableMaps S T) := by
  refine (ofBurnside_map_classOver (MulActionHom.id G) (BurnsideCat.toHom f)).trans ?_
  exact (congrArg (compose _) transferOf_id).trans (compose_id _)

/-- The transfer morphism of a `G`-map `f` is sent to the stable transfer `f^!`. -/
theorem ofBurnside_map_transfer {S T : Action FintypeCat.{w} G} (f : S ⟶ T) :
    (ofBurnside.{u, w} G).map (BurnsideCat.transfer f) =
      (transferOf (ofHom (BurnsideCat.toHom f)) : StableMaps T S) := by
  refine (ofBurnside_map_classOver (BurnsideCat.toHom f) (MulActionHom.id G)).trans ?_
  refine Eq.trans (congrArg (fun F ↦ compose (classOfMap _ _ F) _)
    (Subtype.ext (EquivariantMap.ext fun x ↦ ?_))) (id_compose _)
  rcases x with x | x <;> rfl

section Bijective

variable {G : Type} [Group G] [Finite G]

/-- **The functor is bijective on the groups of morphisms**:
`A(G; S × T) ≅ ω₀ᴳ(S⁺; T⁺)` for finite `G`-sets `S` and `T`. -/
theorem bijective_ofBurnside_map (S T : BurnsideCat.{0, w} G) :
    Function.Bijective ((ofBurnside.{0, w} G).map : (S ⟶ T) → _) :=
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  bijective_spanHom (A := S.obj.V) (B := T.obj.V)

instance : (ofBurnside.{0, w} G).Full where
  map_surjective := (bijective_ofBurnside_map _ _).surjective

instance : (ofBurnside.{0, w} G).Faithful where
  map_injective h := (bijective_ofBurnside_map _ _).injective h

/-- The isomorphism `A(G; S × T) ≅ ω₀ᴳ(S⁺; T⁺)` of groups of morphisms. -/
def homEquiv (S T : BurnsideCat.{0, w} G) :
    (S ⟶ T) ≃+ ((ofBurnside.{0, w} G).obj S ⟶ (ofBurnside.{0, w} G).obj T) :=
  AddEquiv.ofBijective (ofBurnside.{0, w} G).mapAddHom (bijective_ofBurnside_map S T)

variable (G) in
/-- **The inverse functor** `StableGSet G ⥤ Ω(G)`, for a finite group `G`. -/
def toBurnside : StableGSet.{0, w} G ⥤ BurnsideCat.{0, w} G where
  obj S := ⟨S.obj⟩
  map {S T} a := (homEquiv ⟨S.obj⟩ ⟨T.obj⟩).symm a
  map_id S := (homEquiv ⟨S.obj⟩ ⟨S.obj⟩).symm_apply_eq.2 ((ofBurnside G).map_id ⟨S.obj⟩).symm
  map_comp {S T U} a b := (homEquiv ⟨S.obj⟩ ⟨U.obj⟩).symm_apply_eq.2 (by
    refine Eq.trans ?_ ((ofBurnside G).map_comp _ _).symm
    exact congrArg₂ (fun a b ↦ a ≫ b) ((homEquiv ⟨S.obj⟩ ⟨T.obj⟩).apply_symm_apply a).symm
      ((homEquiv ⟨T.obj⟩ ⟨U.obj⟩).apply_symm_apply b).symm)

/-- **The induction category of a finite group is isomorphic to the category of stable maps** of
finite `G`-sets: the functors `ofBurnside G` and `toBurnside G` are inverse to each other. -/
theorem ofBurnside_comp_toBurnside :
    ofBurnside.{0, w} G ⋙ toBurnside G = 𝟭 (BurnsideCat.{0, w} G) ∧
      toBurnside.{w} G ⋙ ofBurnside G = 𝟭 (StableGSet.{0, w} G) := by
  refine ⟨CategoryTheory.Functor.ext (fun _ ↦ rfl) fun S T a ↦ ?_,
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun S T a ↦ ?_⟩
  · exact ((homEquiv S T).symm_apply_apply a).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact ((homEquiv ⟨S.obj⟩ ⟨T.obj⟩).apply_symm_apply a).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

end Bijective

end StableGSet

/-! ### The categories with the objects `G/H` -/

section Orbits

attribute [local instance] StableGSet.discreteTopology StableGSet.isDiscrete

variable (G : Type) [Group G] [Finite G]

/-- The orbit `G/H` as a finite `G`-set. -/
def orbitAction (H : Subgroup G) : Action FintypeCat.{0} G :=
  have := Fintype.ofFinite (G ⧸ H)
  Action.FintypeCat.ofMulAction G (FintypeCat.of (G ⧸ H))

/-- **The induction category** `Ω(G)` with the objects `G/H`, `H ≤ G` (T. tom Dieck, *Transformation
Groups*, IV §8): the full subcategory of the category of finite `G`-sets and spans. -/
abbrev OrbitSpans : Type :=
  InducedCategory (BurnsideCat.{0, 0} G) fun H : Subgroup G ↦ ⟨orbitAction G H⟩

/-- **The category of orbits and stable maps** (T. tom Dieck, *Transformation Groups*, IV.(8.14),
Exercise 3, p. 278): the objects are the orbits `G/H`, and the morphisms `G/H → G/K` are the
elements of `ω₀ᴳ((G/H)⁺; (G/K)⁺)`. -/
abbrev StableOrbits : Type :=
  InducedCategory (StableGSet.{0, 0} G) fun H : Subgroup G ↦ ⟨orbitAction G H⟩

/-- The functor from the induction category to the category of orbits and stable maps, on the
objects `G/H`. -/
def orbitSpansToStable : OrbitSpans G ⥤ StableOrbits G where
  obj H := H
  map f := InducedCategory.homMk ((StableGSet.ofBurnside G).map f.hom)
  map_id H := InducedCategory.hom_ext ((StableGSet.ofBurnside G).map_id ⟨orbitAction G H⟩)
  map_comp f g := InducedCategory.hom_ext ((StableGSet.ofBurnside G).map_comp f.hom g.hom)

variable {G}

/-- **The functor from the induction category to the category of orbits and stable maps is bijective
on morphisms**; it is the identity on objects. -/
theorem bijective_orbitSpansToStable_map (H K : OrbitSpans G) :
    Function.Bijective ((orbitSpansToStable G).map : (H ⟶ K) → _) := by
  have h := StableGSet.bijective_ofBurnside_map ⟨orbitAction G H⟩ ⟨orbitAction G K⟩
  refine ⟨fun f f' hf ↦ InducedCategory.hom_ext (h.injective (congrArg (fun a ↦ a.hom) hf)),
    fun a ↦ ?_⟩
  obtain ⟨f, hf⟩ := h.surjective a.hom
  exact ⟨InducedCategory.homMk f, InducedCategory.hom_ext hf⟩

end Orbits

end TopComb
