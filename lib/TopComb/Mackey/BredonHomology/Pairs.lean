module

public import TauCeti.Topology.Category.TopPair
public import TopComb.Mackey.SpanAction
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.UnitInterval

/-!
# Pairs of `G`-spaces

The category of pairs `(X, A)` of `G`-spaces, for a discrete group `G`, with the constructions
used for equivariant homology theories (T. tom Dieck, *Transformation Groups*, de Gruyter 1987,
Section II.9):

* `GSpacePair G`: spaces `X` with a continuous `G`-action and an invariant subset `A`; morphisms
  are the `G`-maps of pairs;
* `GSpacePair.absSub`, `GSpacePair.absSpace`: the functors `(X, A) ↦ (A, ∅)` and
  `(X, A) ↦ (X, ∅)`;
* `GSpacePair.cylinder P`: the pair `(X × [0, 1], A × [0, 1])`, and `GSpacePair.GHomotopic`;
* `GSpacePair.setProd`: the functor `(X, A) ↦ (S × X, S × A)` for a finite `G`-set `S`;
* `GSpacePair.fixedPair`: the contravariant functor `S ↦ (Hom_G(S, X), Hom_G(S, A))` from finite
  `G`-sets to pairs of spaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite

namespace TopComb

universe u

/-- **A pair of `G`-spaces** `(X, A)`: a space `X` with a continuous action of the discrete group
`G`, and an invariant subset `A`. -/
structure GSpacePair (G : Type u) [Group G] : Type (u + 1) where
  /-- The underlying type of `X`. -/
  carrier : Type u
  [topology : TopologicalSpace carrier]
  [action : MulAction G carrier]
  [continuousAction : ContinuousConstSMul G carrier]
  /-- The subset `A`. -/
  sub : Set carrier
  smul_mem (g : G) {x : carrier} (hx : x ∈ sub) : g • x ∈ sub

namespace GSpacePair

variable {G : Type u} [Group G]

attribute [instance] topology action continuousAction

instance (P : GSpacePair G) : MulAction G P.sub where
  smul g x := ⟨g • x.1, P.smul_mem g x.2⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)

@[simp]
theorem coe_smul_sub (P : GSpacePair G) (g : G) (x : P.sub) :
    ((g • x : P.sub) : P.carrier) = g • (x : P.carrier) :=
  rfl

instance (P : GSpacePair G) : ContinuousConstSMul G P.sub where
  continuous_const_smul g :=
    ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _

/-- A `G`-map of pairs of `G`-spaces. -/
@[ext]
structure Hom (P Q : GSpacePair G) : Type u where
  /-- The underlying continuous map. -/
  toMap : C(P.carrier, Q.carrier)
  map_smul (g : G) (x : P.carrier) : toMap (g • x) = g • toMap x
  mapsTo {x : P.carrier} (hx : x ∈ P.sub) : toMap x ∈ Q.sub

instance : Category (GSpacePair G) where
  Hom := Hom
  id P := ⟨ContinuousMap.id _, fun _ _ => rfl, fun hx => hx⟩
  comp f h := ⟨h.toMap.comp f.toMap,
    fun g x => (congrArg h.toMap (f.map_smul g x)).trans (h.map_smul g _),
    fun hx => h.mapsTo (f.mapsTo hx)⟩

@[ext]
theorem hom_ext {P Q : GSpacePair G} {f h : P ⟶ Q} (H : ∀ x, f.toMap x = h.toMap x) : f = h :=
  Hom.ext (ContinuousMap.ext H)

@[simp]
theorem id_toMap_apply (P : GSpacePair G) (x : P.carrier) : (𝟙 P : P ⟶ P).toMap x = x :=
  rfl

@[simp]
theorem comp_toMap_apply {P Q R : GSpacePair G} (f : P ⟶ Q) (h : Q ⟶ R) (x : P.carrier) :
    (f ≫ h).toMap x = h.toMap (f.toMap x) :=
  rfl

variable (G) in
/-- The functor `(X, A) ↦ (A, ∅)`. -/
def absSub : GSpacePair G ⥤ GSpacePair G where
  obj P := { carrier := P.sub, sub := ∅, smul_mem := fun _ _ h => h.elim }
  map f := ⟨⟨fun x => ⟨f.toMap x.1, f.mapsTo x.2⟩, by fun_prop⟩,
    fun g x => Subtype.ext (f.map_smul g x.1), fun h => h.elim⟩

variable (G) in
/-- The functor `(X, A) ↦ (X, ∅)`. -/
def absSpace : GSpacePair G ⥤ GSpacePair G where
  obj P := { carrier := P.carrier, sub := ∅, smul_mem := fun _ _ h => h.elim }
  map f := ⟨f.toMap, f.map_smul, fun h => h.elim⟩

variable (G) in
/-- The inclusions `(A, ∅) → (X, ∅)`. -/
def subToSpace : absSub G ⟶ absSpace G where
  app P := ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ => rfl, fun h => h.elim⟩

variable (G) in
/-- The maps `(X, ∅) → (X, A)`. -/
def spaceToPair : absSpace G ⟶ 𝟭 (GSpacePair G) where
  app P := ⟨ContinuousMap.id _, fun _ _ => rfl, fun h => h.elim⟩

/-- The action on `X × [0, 1]`, trivial on `[0, 1]`. -/
abbrev cylinderAction (P : GSpacePair G) : MulAction G (P.carrier × unitInterval) where
  smul g x := (g • x.1, x.2)
  one_smul x := Prod.ext (one_smul G x.1) rfl
  mul_smul g h x := Prod.ext (mul_smul g h x.1) rfl

/-- The pair `(X × [0, 1], A × [0, 1])`, with the trivial action on `[0, 1]`. -/
def cylinder (P : GSpacePair G) : GSpacePair G :=
  letI := P.cylinderAction
  { carrier := P.carrier × unitInterval
    continuousAction :=
      ⟨fun g => ((continuous_const_smul g).comp continuous_fst).prodMk continuous_snd⟩
    sub := {x | x.1 ∈ P.sub}
    smul_mem := fun g _ hx => P.smul_mem g hx }

/-- The inclusion `x ↦ (x, t)` of `(X, A)` into its cylinder. -/
def cylinderIncl (P : GSpacePair G) (t : unitInterval) : P ⟶ P.cylinder :=
  ⟨⟨fun x => (x, t), by fun_prop⟩, fun _ _ => rfl, fun h => h⟩

/-- The projection of the cylinder. -/
def cylinderProj (P : GSpacePair G) : P.cylinder ⟶ P :=
  ⟨⟨Prod.fst, continuous_fst⟩, fun _ _ => rfl, fun h => h⟩

@[reassoc (attr := simp)]
theorem cylinderIncl_proj (P : GSpacePair G) (t : unitInterval) :
    P.cylinderIncl t ≫ P.cylinderProj = 𝟙 P :=
  rfl

/-- Two `G`-maps of pairs are `G`-homotopic, by a homotopy through `G`-maps of pairs. -/
def GHomotopic {P Q : GSpacePair G} (f₀ f₁ : P ⟶ Q) : Prop :=
  ∃ F : P.cylinder ⟶ Q, P.cylinderIncl 0 ≫ F = f₀ ∧ P.cylinderIncl 1 ≫ F = f₁

/-! ### Excision data -/

section Excision

variable (P : GSpacePair G) (A : Set P.carrier) (hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A)

include hA in
/-- The action on the complement of an invariant subset. -/
abbrev exciseAction : MulAction G {x : P.carrier // x ∉ A} where
  smul g x := ⟨g • x.1, fun h => x.2 (by simpa using hA g⁻¹ _ h)⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)

/-- The pair `(X ∖ A, U ∖ A)` for a pair `(X, U)` and an invariant subset `A`. -/
def excise : GSpacePair G :=
  letI := P.exciseAction A hA
  { carrier := {x : P.carrier // x ∉ A}
    continuousAction :=
      ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
    sub := {x | x.1 ∈ P.sub}
    smul_mem := fun g _ hx => P.smul_mem g hx }

/-- The inclusion `(X ∖ A, U ∖ A) → (X, U)`. -/
def exciseIncl : P.excise A hA ⟶ P :=
  ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ => rfl, fun h => h⟩

end Excision

/-! ### Products with finite `G`-sets -/

section Prod

/-- The pair `(S × X, S × A)` for a finite (discrete) `G`-set `S`. -/
def prodObj (S : Action FintypeCat.{u} G) (P : GSpacePair G) : GSpacePair G :=
  letI : TopologicalSpace S.V := ⊥
  haveI : ContinuousConstSMul G S.V := ⟨fun _ => continuous_bot⟩
  { carrier := S.V × P.carrier
    sub := {x | x.2 ∈ P.sub}
    smul_mem := fun g _ hx => P.smul_mem g hx }

theorem continuous_prodObj_iff {S : Action FintypeCat.{u} G} {P : GSpacePair G} {Z : Type*}
    [TopologicalSpace Z] {φ : Z → (prodObj S P).carrier} :
    Continuous φ ↔ @Continuous Z S.V _ ⊥ (fun z => (φ z).1) ∧ Continuous fun z => (φ z).2 :=
  @continuous_prodMk Z S.V P.carrier _ ⊥ _ (fun z => (φ z).1) fun z => (φ z).2

theorem continuous_prodObj_fst (S : Action FintypeCat.{u} G) (P : GSpacePair G) :
    @Continuous (prodObj S P).carrier S.V _ ⊥ fun x => x.1 :=
  (continuous_prodObj_iff.1 continuous_id).1

theorem continuous_prodObj_snd (S : Action FintypeCat.{u} G) (P : GSpacePair G) :
    Continuous fun x : (prodObj S P).carrier => x.2 :=
  (continuous_prodObj_iff.1 continuous_id).2

/-- The `G`-map `(S × X, S × A) → (T × Y, T × B)` of `G`-maps `S → T` and `(X, A) → (Y, B)`. -/
def prodMap {S T : Action FintypeCat.{u} G} (f : S ⟶ T) {P Q : GSpacePair G} (h : P ⟶ Q) :
    prodObj S P ⟶ prodObj T Q :=
  letI : TopologicalSpace S.V := ⊥
  letI : TopologicalSpace T.V := ⊥
  haveI : DiscreteTopology S.V := ⟨rfl⟩
  ⟨⟨fun x => (BurnsideCat.toHom f x.1, h.toMap x.2),
      (continuous_of_discreteTopology.comp continuous_fst).prodMk
        (h.toMap.continuous.comp continuous_snd)⟩,
    fun g x => Prod.ext (map_smul (BurnsideCat.toHom f) g x.1) (h.map_smul g x.2),
    fun hx => h.mapsTo hx⟩

/-- **The product with finite `G`-sets**, `(S, (X, A)) ↦ (S × X, S × A)`, as a functor of `S`
into functors on pairs. -/
def setProd : Action FintypeCat.{u} G ⥤ GSpacePair G ⥤ GSpacePair G where
  obj S :=
    { obj := prodObj S
      map := fun h => prodMap (𝟙 S) h
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map f :=
    { app := fun P => prodMap f (𝟙 P)
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

end Prod

/-! ### The system of fixed point pairs -/

/-- The topology of pointwise convergence on `Hom_G(S, X)`. -/
instance homTopology (S : Action FintypeCat.{u} G) (P : GSpacePair G) :
    TopologicalSpace (S.V →[G] P.carrier) :=
  TopologicalSpace.induced (fun f s => f s) inferInstance

theorem continuous_hom_iff {S : Action FintypeCat.{u} G} {P : GSpacePair G} {Z : Type*}
    [TopologicalSpace Z] {φ : Z → (S.V →[G] P.carrier)} :
    Continuous φ ↔ ∀ s, Continuous fun z => φ z s :=
  continuous_induced_rng.trans continuous_pi_iff

theorem continuous_eval_hom {S : Action FintypeCat.{u} G} {P : GSpacePair G} (s : S.V) :
    Continuous fun f : S.V →[G] P.carrier => f s :=
  continuous_hom_iff.1 continuous_id s

/-- The subspace `Hom_G(S, A)` of `Hom_G(S, X)`. -/
def homSub (S : Action FintypeCat.{u} G) (P : GSpacePair G) : Set (S.V →[G] P.carrier) :=
  {f | ∀ s, f s ∈ P.sub}

/-- The composite `S → T → X → Y`, for `G`-maps `f : S → T` and `h : X → Y`. -/
def homMap {S T : Action FintypeCat.{u} G} (f : S ⟶ T) {P Q : GSpacePair G} (h : P ⟶ Q) :
    TopCat.of (T.V →[G] P.carrier) ⟶ TopCat.of (S.V →[G] Q.carrier) :=
  TopCat.ofHom ⟨fun α => ⟨fun s => h.toMap (α (BurnsideCat.toHom f s)), fun g s => by
      rw [map_smul, map_smul, h.map_smul]; rfl⟩,
    continuous_hom_iff.2 fun s => h.toMap.continuous.comp (continuous_eval_hom _)⟩

@[simp]
theorem homMap_apply {S T : Action FintypeCat.{u} G} (f : S ⟶ T) {P Q : GSpacePair G}
    (h : P ⟶ Q) (α : T.V →[G] P.carrier) (s : S.V) :
    (homMap f h α : S.V →[G] Q.carrier) s = h.toMap (α (BurnsideCat.toHom f s)) :=
  rfl

theorem homMap_comp {S T V : Action FintypeCat.{u} G} (f : S ⟶ T) (f' : T ⟶ V)
    {P Q R : GSpacePair G} (h : P ⟶ Q) (h' : Q ⟶ R) :
    homMap f' h ≫ homMap f h' = homMap (f ≫ f') (h ≫ h') :=
  rfl

/-- **The pair of spaces `(Hom_G(S, X), Hom_G(S, A))`**. -/
abbrev fixedPairObj (S : Action FintypeCat.{u} G) (P : GSpacePair G) : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of (S.V →[G] P.carrier)) (homSub S P)

/-- The map of pairs `(Hom_G(T, X), Hom_G(T, A)) → (Hom_G(S, Y), Hom_G(S, B))` induced by
`G`-maps `S → T` and `(X, A) → (Y, B)`. -/
def fixedPairMap {S T : Action FintypeCat.{u} G} (f : S ⟶ T) {P Q : GSpacePair G} (h : P ⟶ Q) :
    fixedPairObj T P ⟶ fixedPairObj S Q :=
  TopPair.ofSubsetMap (homMap f h) fun _ hα _ => h.mapsTo (hα _)

@[simp]
theorem fixedPairMap_fst {S T : Action FintypeCat.{u} G} (f : S ⟶ T) {P Q : GSpacePair G}
    (h : P ⟶ Q) : TopPair.Hom.fst (fixedPairMap f h) = homMap f h :=
  TopPair.ofSubsetMap_fst _ _

@[simp]
theorem fixedPairMap_id (S : Action FintypeCat.{u} G) (P : GSpacePair G) :
    fixedPairMap (𝟙 S) (𝟙 P) = 𝟙 _ :=
  TopPair.ofSubsetMap_id _

theorem fixedPairMap_comp {S T V : Action FintypeCat.{u} G} (f : S ⟶ T) (f' : T ⟶ V)
    {P Q R : GSpacePair G} (h : P ⟶ Q) (h' : Q ⟶ R) :
    fixedPairMap f' h ≫ fixedPairMap f h' = fixedPairMap (f ≫ f') (h ≫ h') :=
  TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (homMap_comp f f' h h')

/-- **The system of fixed point pairs** `S ↦ (Hom_G(S, X), Hom_G(S, A))` of a pair of `G`-spaces,
a contravariant functor on finite `G`-sets, functorial in the pair. -/
def fixedPair : GSpacePair G ⥤ (Action FintypeCat.{u} G)ᵒᵖ ⥤ TopPair.{u} where
  obj P :=
    { obj := fun S => fixedPairObj S.unop P
      map := fun f => fixedPairMap f.unop (𝟙 P)
      map_id := fun _ => fixedPairMap_id _ _
      map_comp := fun f f' => (fixedPairMap_comp f'.unop f.unop (𝟙 P) (𝟙 P)).symm }
  map h :=
    { app := fun S => fixedPairMap (𝟙 S.unop) h
      naturality := fun S T f => by
        dsimp only
        rw [fixedPairMap_comp, fixedPairMap_comp, Category.id_comp, Category.comp_id,
          Category.id_comp, Category.comp_id] }
  map_id P := NatTrans.ext (funext fun S => fixedPairMap_id _ _)
  map_comp h h' := NatTrans.ext (funext fun S =>
    ((fixedPairMap_comp (𝟙 S.unop) (𝟙 S.unop) h h').trans (by rw [Category.id_comp])).symm)

end GSpacePair

end TopComb
