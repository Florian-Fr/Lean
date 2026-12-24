module

public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.Topology.Algebra.MulAction

/-!
# Pairs of `G`-spaces for a topological group

The category on which the equivariant homology theories of T. tom Dieck, *Transformation Groups*
(de Gruyter, 1987), Section II.7 are defined, for an arbitrary topological group `G`.

* `GTopPair G`: pairs `(X, A)` of a space `X` with a continuous action of `G` and a `G`-subspace
  `A`; the morphisms are the `G`-maps of pairs;
* `GTopPair.absSub`, `GTopPair.absSpace`: the functors `(X, A) ↦ (A, ∅)` and `(X, A) ↦ (X, ∅)`;
* `GTopPair.GHomotopic`: homotopy through `G`-maps of pairs;
* `GTopPair.within S B`: the pair `(S, S ∩ B)` for two `G`-subspaces of a `G`-space, with the maps
  `GTopPair.withinMap` induced by a `G`-map of the ambient spaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set unitInterval

namespace TopComb

universe u

/-- A **pair of `G`-spaces** `(X, A)`: a space `X` with a continuous action of the topological
group `G`, and a `G`-subspace `A`. -/
structure GTopPair (G : Type u) [Group G] [TopologicalSpace G] : Type (u + 1) where
  /-- The space `X`. -/
  carrier : Type u
  [topology : TopologicalSpace carrier]
  [action : MulAction G carrier]
  [continuousAction : ContinuousSMul G carrier]
  /-- The `G`-subspace `A`. -/
  sub : SubMulAction G carrier

namespace GTopPair

variable {G : Type u} [Group G] [TopologicalSpace G]

attribute [instance] topology action continuousAction

/-- The action on a `G`-subspace is continuous. -/
instance continuousSMul_subMulAction {X : Type*} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] (S : SubMulAction G X) : ContinuousSMul G S where
  continuous_smul :=
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- A `G`-map of pairs of `G`-spaces. -/
@[ext]
structure Hom (P Q : GTopPair G) : Type u where
  /-- The underlying `G`-map. -/
  toMap : EquivariantMap G P.carrier Q.carrier
  mapsTo : ∀ x ∈ P.sub, toMap x ∈ Q.sub

instance : Category (GTopPair G) where
  Hom := Hom
  id P := ⟨EquivariantMap.id G _, fun _ hx => hx⟩
  comp f h := ⟨h.toMap.comp f.toMap, fun x hx => h.mapsTo _ (f.mapsTo x hx)⟩

@[ext]
theorem hom_ext {P Q : GTopPair G} {f h : P ⟶ Q} (H : ∀ x, f.toMap x = h.toMap x) : f = h :=
  Hom.ext (EquivariantMap.ext H)

@[simp]
theorem id_toMap_apply (P : GTopPair G) (x : P.carrier) : (𝟙 P : P ⟶ P).toMap x = x :=
  rfl

@[simp]
theorem comp_toMap_apply {P Q R : GTopPair G} (f : P ⟶ Q) (h : Q ⟶ R) (x : P.carrier) :
    (f ≫ h).toMap x = h.toMap (f.toMap x) :=
  rfl

/-- A `G`-space `X` as the pair `(X, ∅)`. -/
abbrev ofSpace (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    GTopPair G where
  carrier := X
  sub := ⊥

/-- A `G`-map as a map of pairs with empty subspaces. -/
abbrev ofMap {X Y : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] (f : EquivariantMap G X Y) :
    (ofSpace X : GTopPair G) ⟶ ofSpace Y :=
  ⟨f, fun _ h => h.elim⟩

/-- The restriction of a `G`-map of pairs to the subspaces. -/
abbrev subMap {P Q : GTopPair G} (f : P ⟶ Q) : EquivariantMap G P.sub Q.sub where
  toFun x := ⟨f.toMap x.1, f.mapsTo x.1 x.2⟩
  continuous_toFun := (f.toMap.continuous.comp continuous_subtype_val).subtype_mk _
  map_smul' g x := Subtype.ext (f.toMap.map_smul g x.1)

variable (G) in
/-- The functor `(X, A) ↦ (A, ∅)`. -/
def absSub : GTopPair G ⥤ GTopPair G where
  obj P := ofSpace P.sub
  map f := ofMap (subMap f)

variable (G) in
/-- The functor `(X, A) ↦ (X, ∅)`. -/
def absSpace : GTopPair G ⥤ GTopPair G where
  obj P := ofSpace P.carrier
  map f := ofMap f.toMap

/-- The inclusion of a `G`-subspace. -/
abbrev inclMap {X : Type*} [TopologicalSpace X] [MulAction G X] (S : SubMulAction G X) :
    EquivariantMap G S X where
  toFun := Subtype.val
  continuous_toFun := continuous_subtype_val
  map_smul' _ _ := rfl

/-- The preimage of a `G`-subspace under a `G`-map. -/
def preimageSub {X Y : Type*} [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y]
    [MulAction G Y] (f : EquivariantMap G X Y) (S : SubMulAction G Y) : SubMulAction G X where
  carrier := f ⁻¹' S
  smul_mem' g x hx := by
    change f (g • x) ∈ S
    rw [f.map_smul]
    exact S.smul_mem g hx

omit [TopologicalSpace G] in
@[simp]
theorem mem_preimageSub {X Y : Type*} [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y]
    [MulAction G Y] {f : EquivariantMap G X Y} {S : SubMulAction G Y} {x : X} :
    x ∈ preimageSub f S ↔ f x ∈ S :=
  Iff.rfl

/-- The inclusion `(A, ∅) → (X, ∅)`. -/
abbrev fromSub (P : GTopPair G) : (ofSpace P.sub : GTopPair G) ⟶ ofSpace P.carrier :=
  ofMap (inclMap P.sub)

/-- The map `(X, ∅) → (X, A)`. -/
abbrev toPair (P : GTopPair G) : (ofSpace P.carrier : GTopPair G) ⟶ P where
  toMap := EquivariantMap.id G _
  mapsTo _ h := h.elim

variable (G) in
/-- The inclusions `(A, ∅) → (X, ∅)`, as a natural transformation. -/
def subToSpace : absSub G ⟶ absSpace G where
  app P := fromSub P

variable (G) in
/-- The maps `(X, ∅) → (X, A)`, as a natural transformation. -/
def spaceToPair : absSpace G ⟶ 𝟭 (GTopPair G) where
  app P := toPair P

/-- Two `G`-maps of pairs are **`G`-homotopic** if they are joined by a homotopy through `G`-maps
of pairs. -/
def GHomotopic {P Q : GTopPair G} (f₀ f₁ : P ⟶ Q) : Prop :=
  ∃ F : C(I × P.carrier, Q.carrier), (∀ x, F (0, x) = f₀.toMap x) ∧ (∀ x, F (1, x) = f₁.toMap x) ∧
    (∀ t (g : G) x, F (t, g • x) = g • F (t, x)) ∧ ∀ t, ∀ x ∈ P.sub, F (t, x) ∈ Q.sub

theorem GHomotopic.refl {P Q : GTopPair G} (f : P ⟶ Q) : GHomotopic f f :=
  ⟨⟨fun p => f.toMap p.2, f.toMap.continuous.comp continuous_snd⟩, fun _ => rfl, fun _ => rfl,
    fun _ g x => f.toMap.map_smul g x, fun _ x hx => f.mapsTo x hx⟩

theorem GHomotopic.symm {P Q : GTopPair G} {f₀ f₁ : P ⟶ Q} (h : GHomotopic f₀ f₁) :
    GHomotopic f₁ f₀ := by
  obtain ⟨F, h0, h1, hG, hs⟩ := h
  exact ⟨F.comp ⟨fun p => (σ p.1, p.2), by fun_prop⟩, fun x => by simpa using h1 x,
    fun x => by simpa using h0 x, fun t g x => hG _ g x, fun t x hx => hs _ x hx⟩

/-- For pairs with empty subspaces, `G`-homotopic maps are homotopic as maps of pairs. -/
theorem GHomotopic.ofMap {X Y : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {f₀ f₁ : EquivariantMap G X Y}
    (h : EquivariantHomotopic f₀ f₁) :
    GHomotopic (GTopPair.ofMap f₀) (GTopPair.ofMap f₁) :=
  let ⟨F⟩ := h
  ⟨⟨F, F.continuous⟩, F.apply_zero, F.apply_one, F.map_smul, fun _ _ h => h.elim⟩

/-! ### Pairs inside a `G`-space -/

section Within

variable {Z Z' Z'' : Type u} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  [TopologicalSpace Z'] [MulAction G Z'] [ContinuousSMul G Z']
  [TopologicalSpace Z''] [MulAction G Z''] [ContinuousSMul G Z'']

/-- The pair `(S, S ∩ B)` for `G`-subspaces `S`, `B` of a `G`-space. -/
abbrev within (S B : SubMulAction G Z) : GTopPair G where
  carrier := S
  sub := preimageSub (inclMap S) B

/-- The map `(S, S ∩ B) → (S', S' ∩ B')` induced by a `G`-map `f` of the ambient spaces with
`f(S) ⊆ S'` and `f(S ∩ B) ⊆ B'`. -/
abbrev withinMap (f : EquivariantMap G Z Z') {S B : SubMulAction G Z} {S' B' : SubMulAction G Z'}
    (hS : ∀ z ∈ S, f z ∈ S') (hB : ∀ z ∈ S, z ∈ B → f z ∈ B') : within S B ⟶ within S' B' where
  toMap :=
    { toFun := fun z => ⟨f z.1, hS z.1 z.2⟩
      continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
      map_smul' := fun g z => Subtype.ext (f.map_smul g z.1) }
  mapsTo z hz := hB z.1 z.2 hz

/-- The inclusion `(S, S ∩ B) → (Z, B)`. -/
abbrev withinToPair (S B : SubMulAction G Z) : within S B ⟶ (⟨Z, B⟩ : GTopPair G) where
  toMap := inclMap S
  mapsTo _ hz := hz

/-- The inclusion `(S, S ∩ B) → (S', S' ∩ B')` for `S ⊆ S'` and `S ∩ B ⊆ B'`. -/
abbrev withinIncl {S B S' B' : SubMulAction G Z} (hS : S ≤ S') (hB : ∀ z ∈ S, z ∈ B → z ∈ B') :
    within S B ⟶ within S' B' :=
  withinMap (EquivariantMap.id G Z) hS hB

/-- A homotopy of the ambient spaces through `G`-maps which respects the subspaces induces a
homotopy of maps of pairs. -/
theorem gHomotopic_withinMap {f₀ f₁ : EquivariantMap G Z Z'} (F : EquivariantHomotopy f₀ f₁)
    {S B : SubMulAction G Z} {S' B' : SubMulAction G Z'} (hS : ∀ t, ∀ z ∈ S, F (t, z) ∈ S')
    (hB : ∀ t, ∀ z ∈ S, z ∈ B → F (t, z) ∈ B') (hS₀ hB₀ hS₁ hB₁) :
    GHomotopic (withinMap f₀ (S := S) (B := B) (S' := S') (B' := B') hS₀ hB₀)
      (withinMap f₁ hS₁ hB₁) := by
  refine ⟨⟨fun p => ⟨F (p.1, p.2.1), hS _ _ p.2.2⟩, ?_⟩, fun x => Subtype.ext (F.apply_zero x.1),
    fun x => Subtype.ext (F.apply_one x.1), fun t g x => Subtype.ext (F.map_smul t g x.1),
    fun t x hx => hB t x.1 x.2 hx⟩
  exact (F.continuous.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

end Within

end GTopPair

end TopComb
