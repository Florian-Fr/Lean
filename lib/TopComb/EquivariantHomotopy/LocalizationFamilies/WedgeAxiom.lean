module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.RelSmash

/-!
# Wedges of pointed `G`-spaces and additive stable homology theories

* `PointedGSpace.wedge X`: the wedge `⋁ X_j` of a family of pointed `G`-spaces.
* `StableHomologyTheory.IsAdditive`: a stable equivariant homology theory is **additive** if it
  takes wedges to direct sums. For the spaces `X_j⁺` this is the statement that the theory takes
  disjoint unions to direct sums (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 194).
* `IsFamilyStable C`: the conditions on a class `C` of pointed `G`-spaces under which homology with
  families is defined on `C`: `C` is closed under suspensions, mapping cones, wedges and the
  products `X ↦ E ∧ X` with pairs of `G`-spaces `E = (E₁, E₂)` for which `E₂ ⊆ E₁` is a closed
  `G`-cofibration. All pointed `G`-spaces form such a class.
* `StableHomologyTheory.exists_sum_of_sigma`: for a disjoint union `F = ⨆ F_j` each element of
  `h_a(F⁺ ∧ X)` is a finite sum of elements which come from the groups `h_a(F_j⁺ ∧ X)`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti

universe u v w

namespace TopComb

/-! ### Wedges -/

namespace PointedGSpace

variable {G : Type v} [Group G] {J : Type u} (X : J → PointedGSpace.{u} G)

/-- The subspace of the base points in the disjoint union of the `X_j`. -/
def wedgePoints : SubMulAction G (Σ j, X j) where
  carrier := {p | p.2 = (X p.1).pt}
  smul_mem' g := by
    rintro ⟨j, x⟩ h
    obtain rfl : x = (X j).pt := h
    exact (X j).smul_pt g

/-- **The wedge `⋁ X_j`** of a family of pointed `G`-spaces. -/
def wedge : PointedGSpace.{u} G := ⟨Collapse (wedgePoints X), Collapse.pt _, Collapse.smul_pt⟩

/-- The inclusion `X_j → ⋁ X_j`. -/
def wedgeIncl (j : J) : X j ⟶ wedge X :=
  ⟨⟨⟨fun x ↦ Collapse.mk (wedgePoints X) ⟨j, x⟩,
    Collapse.continuous_mk.comp continuous_sigmaMk⟩, fun _ _ ↦ rfl⟩,
    Collapse.mk_of_mem (E := wedgePoints X) (x := ⟨j, (X j).pt⟩) rfl⟩

variable {X}

/-- The pointed `G`-map `⋁ X_j → B` given by pointed `G`-maps `X_j → B`. -/
def wedgeDesc {B : PointedGSpace.{u} G} (f : ∀ j, X j ⟶ B) : wedge X ⟶ B :=
  ⟨Collapse.descendEquivariant (E := wedgePoints X) (y₀ := B.pt)
    ⟨⟨fun p ↦ (map (f p.1)).1 p.2, continuous_sigma fun j ↦ (map (f j)).1.continuous⟩,
      fun g p ↦ (map (f p.1)).1.map_smul g p.2⟩ B.smul_pt (by
      rintro ⟨j, x⟩ h
      obtain rfl : x = (X j).pt := h
      exact (map (f j)).2), rfl⟩

theorem wedgeIncl_comp_wedgeDesc {B : PointedGSpace.{u} G} (f : ∀ j, X j ⟶ B) (j : J) :
    wedgeIncl X j ≫ wedgeDesc f = f j :=
  hom_ext_apply fun _ ↦ rfl

end PointedGSpace

open PointedGSpace

/-! ### Conditions on the class of spaces -/

/-- **Classes of pointed `G`-spaces on which homology with families is defined.** The class `C` is
closed under the suspensions with complex representations and with the line, under mapping cones and
wedges, and under the products `X ↦ E ∧ X` with pairs `E = (E₁, E₂)` such that `E₂ ⊆ E₁` is a closed
`G`-cofibration; and it contains the one-point spaces. -/
structure IsFamilyStable {G : Type u} [Group G] [TopologicalSpace G]
    (C : ObjectProperty (PointedGSpace.{u} G)) : Prop where
  suspension : IsSuspensionStable C
  line : ∀ X, C X → C ((PointedGSpace.suspension (TrivialRep G 1)).obj X)
  cone : ∀ {X Y : PointedGSpace.{u} G} (f : X ⟶ Y), C X → C Y → C (PointedGSpace.cone f)
  wedge : ∀ {J : Type u} (X : J → PointedGSpace.{u} G), (∀ j, C (X j)) → C (PointedGSpace.wedge X)
  relSmash : ∀ (E : GTopPair G) (X : PointedGSpace.{u} G),
    IsGCofibration G (E.sub : Set E.carrier) → C X → C (PointedGSpace.relSmash E X)
  point : ContainsPoints C

/-- The class of all pointed `G`-spaces satisfies the conditions. -/
theorem isFamilyStable_top {G : Type u} [Group G] [TopologicalSpace G] :
    IsFamilyStable (⊤ : ObjectProperty (PointedGSpace.{u} G)) :=
  ⟨isSuspensionStable_top, fun _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ ↦ trivial,
    fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- The empty subspace is a closed `G`-cofibration. -/
theorem isGCofibration_bot (G : Type u) [Group G] [TopologicalSpace G] {X : Type u}
    [TopologicalSpace X] [MulAction G X] : IsGCofibration G ((⊥ : SubMulAction G X) : Set X) := by
  refine ⟨isClosed_empty, fun _ _ h ↦ h.elim, fun Z _ _ _ f φ hf _ _ _ ↦
    ⟨⟨fun p ↦ f p.2, f.continuous.comp continuous_snd⟩, fun g t x ↦ hf g x, fun _ ↦ rfl,
      fun _ _ h ↦ h.elim⟩⟩

namespace IsFamilyStable

variable {G : Type u} [Group G] [TopologicalSpace G] {C : ObjectProperty (PointedGSpace.{u} G)}
  (hC : IsFamilyStable C)

/-- The object `E ∧ X` of `C`. -/
abbrev smashObj (E : GTopPair G) (hE : IsGCofibration G (E.sub : Set E.carrier))
    (X : C.FullSubcategory) : C.FullSubcategory :=
  ⟨PointedGSpace.relSmash E X.obj, hC.relSmash E X.obj hE X.property⟩

/-- The object `F⁺ ∧ X = (F, ∅) ∧ X` of `C`. -/
abbrev halfObj (F : Type u) [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    (X : C.FullSubcategory) : C.FullSubcategory :=
  hC.smashObj (GTopPair.ofSpace F) (isGCofibration_bot G) X

/-- The object `S¹ ∧ X` of `C`. -/
abbrev lineObj (X : C.FullSubcategory) : C.FullSubcategory := ⟨_, hC.line X.obj X.property⟩

/-- The mapping cone of a morphism of `C`. -/
abbrev coneObj {X Y : C.FullSubcategory} (f : X ⟶ Y) : C.FullSubcategory :=
  ⟨_, hC.cone f.hom X.property Y.property⟩

end IsFamilyStable

/-! ### Additive theories -/

namespace StableHomologyTheory

section Functor

variable {G : Type v} [Group G] [Finite G] {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type*} [AddCommGroup A] {T : StableHomologyTheory.{u, v, w} C A}

theorem map_id_apply (a : A) (X : C.FullSubcategory) (x : (T.h a).obj X) :
    (T.h a).map (𝟙 X) x = x := by
  rw [(T.h a).map_id]
  rfl

theorem map_comp_apply (a : A) {X Y Z : C.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : (T.h a).obj X) : (T.h a).map (f ≫ g) x = (T.h a).map g ((T.h a).map f x) := by
  rw [(T.h a).map_comp]
  rfl

end Functor

variable {G : Type u} [Group G] [Finite G] {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type*} [AddCommGroup A] (T : StableHomologyTheory.{u, u, w} C A)

open scoped Classical in
/-- A stable equivariant homology theory is **additive** if for each family `(X_j)` of pointed
`G`-spaces of `C` whose wedge belongs to `C` the inclusions induce isomorphisms
`⨁ h_a(X_j) ≅ h_a(⋁ X_j)`. -/
def IsAdditive : Prop :=
  ∀ (a : A) (J : Type u) (X : J → C.FullSubcategory) (hX : C (wedge fun j ↦ (X j).obj)),
    Function.Bijective (DirectSum.toAddMonoid (β := fun j ↦ (T.h a).obj (X j)) fun j ↦
      ((T.h a).map (ObjectProperty.homMk (wedgeIncl (fun j ↦ (X j).obj) j) :
        X j ⟶ ⟨_, hX⟩)).hom)

variable {T} [TopologicalSpace G]

section Sigma

variable {J : Type u} (F : J → Type u) [∀ j, TopologicalSpace (F j)] [∀ j, MulAction G (F j)]
  [∀ j, ContinuousSMul G (F j)]

/-- The map `(⨆ F_j)⁺ ∧ X → ⋁ (F_j⁺ ∧ X)`. -/
def sigmaToWedge (X : PointedGSpace.{u} G) :
    relSmash (GHomologyTheory.sigmaSpace F) X ⟶
      wedge fun j ↦ relSmash (GTopPair.ofSpace (F j)) X :=
  RelSmash.desc (E := GHomologyTheory.sigmaSpace F)
    (fun p x ↦ (PointedGSpace.map (wedgeIncl (fun j ↦ relSmash (GTopPair.ofSpace (F j)) X) p.1)).1
      (RelSmash.mk (GTopPair.ofSpace (F p.1)) X p.2 x))
    (by
      have h : Continuous fun q : Σ j, F j × X ↦ (PointedGSpace.map (wedgeIncl
          (fun j ↦ relSmash (GTopPair.ofSpace (F j)) X) q.1)).1
            (RelSmash.mk (GTopPair.ofSpace (F q.1)) X q.2.1 q.2.2) :=
        continuous_sigma fun j ↦ (PointedGSpace.map (wedgeIncl
          (fun j ↦ relSmash (GTopPair.ofSpace (F j)) X) j)).1.continuous.comp
            (RelSmash.continuous_mk (E := GTopPair.ofSpace (F j)) (X := X))
      exact h.comp Homeomorph.sigmaProdDistrib.continuous)
    (fun _ _ _ ↦ rfl) (fun _ h ↦ h.elim)
    fun p ↦ (congrArg _ (RelSmash.mk_pt _)).trans (PointedGSpace.map (wedgeIncl
      (fun j ↦ relSmash (GTopPair.ofSpace (F j)) X) p.1)).2

/-- The map `F_j⁺ ∧ X → (⨆ F_j)⁺ ∧ X`. -/
def sigmaPiece (X : PointedGSpace.{u} G) (j : J) :
    relSmash (GTopPair.ofSpace (F j)) X ⟶ relSmash (GHomologyTheory.sigmaSpace F) X :=
  RelSmash.map (GHomologyTheory.sigmaIncl F j) (𝟙 X)

omit [Finite G] in
theorem sigmaToWedge_comp_wedgeDesc (X : PointedGSpace.{u} G) :
    sigmaToWedge F X ≫ wedgeDesc (sigmaPiece F X) = 𝟙 _ :=
  RelSmash.hom_ext fun _ _ ↦ rfl

variable {F} (hC : IsFamilyStable C)

/-- The map `F_j⁺ ∧ X → (⨆ F_j)⁺ ∧ X` as a morphism of `C`. -/
abbrev sigmaPieceHom (F : J → Type u) [∀ j, TopologicalSpace (F j)] [∀ j, MulAction G (F j)]
    [∀ j, ContinuousSMul G (F j)] (X : C.FullSubcategory) (j : J) :
    hC.halfObj (F j) X ⟶ hC.halfObj (Σ j, F j) X :=
  ObjectProperty.homMk (sigmaPiece F X.obj j)

/-- **Additivity for disjoint unions**: a subgroup of `h_a((⨆ F_j)⁺ ∧ X)` which contains the images
of all groups `h_a(F_j⁺ ∧ X)` is the whole group. -/
theorem IsAdditive.sigma_induction (hT : T.IsAdditive) (X : C.FullSubcategory) (a : A)
    (P : AddSubgroup ((T.h a).obj (hC.halfObj (Σ j, F j) X)))
    (hP : ∀ j y, (T.h a).map (sigmaPieceHom hC F X j) y ∈ P) (z) : z ∈ P := by
  classical
  have hW : C (wedge fun j ↦ (hC.halfObj (F j) X).obj) :=
    hC.wedge _ fun j ↦ (hC.halfObj (F j) X).property
  let α : hC.halfObj (Σ j, F j) X ⟶ ⟨_, hW⟩ := ObjectProperty.homMk (sigmaToWedge F X.obj)
  let β : (⟨_, hW⟩ : C.FullSubcategory) ⟶ hC.halfObj (Σ j, F j) X :=
    ObjectProperty.homMk (wedgeDesc (sigmaPiece F X.obj))
  have hαβ : α ≫ β = 𝟙 _ := ObjectProperty.hom_ext _ (sigmaToWedge_comp_wedgeDesc F X.obj)
  have h1 : (T.h a).map β ((T.h a).map α z) = z := by
    rw [← map_comp_apply, hαβ, map_id_apply]
  rw [← h1]
  obtain ⟨y, hy⟩ := (hT a J (fun j ↦ hC.halfObj (F j) X) hW).2 ((T.h a).map α z)
  rw [← hy]
  clear hy
  induction y using DirectSum.induction_on with
  | zero =>
    rw [map_zero, map_zero ((T.h a).map β).hom]
    exact P.zero_mem
  | of j y =>
    rw [DirectSum.toAddMonoid_of]
    have h2 : (T.h a).map β ((T.h a).map (ObjectProperty.homMk (wedgeIncl
        (fun j ↦ (hC.halfObj (F j) X).obj) j) : hC.halfObj (F j) X ⟶ ⟨_, hW⟩) y) =
        (T.h a).map (sigmaPieceHom hC F X j) y := by
      rw [← map_comp_apply]
      exact congrArg (fun f ↦ (T.h a).map f y) (ObjectProperty.hom_ext _
        (wedgeIncl_comp_wedgeDesc (sigmaPiece F X.obj) j))
    exact h2 ▸ hP j y
  | add y y' h h' =>
    rw [map_add, map_add ((T.h a).map β).hom]
    exact P.add_mem h h'

end Sigma

end StableHomologyTheory

end TopComb
