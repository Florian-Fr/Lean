module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.ConeSequence

/-!
# The long exact sequence of a mapping cone in an unstable homology theory

Let `h` be an unstable equivariant homology theory on a class `C` of pointed `G`-spaces (T. tom
Dieck, *Transformation Groups*, de Gruyter, 1987, (6.7), p. 144) which contains the one-point spaces
and is closed under mapping cones and the suspension `X ↦ S¹ ∧ X`
(`TopComb.PointedGSpace.IsConeStable`). For a pointed `G`-map `f : X → Y` the boundary map
`∂ : h_{n+1}(C(f)) → h_n(X)` is the composite of the map induced by the collapse `C(f) → S¹ ∧ X` and
the inverse of the suspension isomorphism (`TopComb.UnstableHomologyTheory.boundary`). The sequence
`⋯ → h_{n+1}(C(f)) → h_n(X) → h_n(Y) → h_n(C(f)) → ⋯` is exact and natural.

A natural transformation of unstable theories (`TopComb.UnstableHomologyTheory.Transformation`)
commutes with the suspension isomorphisms, hence with the boundary maps
(`TopComb.UnstableHomologyTheory.Transformation.boundary_comm`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti

universe u v w w'

namespace TopComb

open PointedGSpace

variable {G : Type v} [Group G] {C : ObjectProperty (PointedGSpace.{u} G)}

/-- The class `C` of pointed `G`-spaces contains the one-point spaces and is closed under the
suspension `X ↦ S¹ ∧ X` and under mapping cones. -/
structure PointedGSpace.IsConeStable (C : ObjectProperty (PointedGSpace.{u} G)) : Prop where
  line : ∀ {X}, C X → C ((suspension (TrivialRep G 1)).obj X)
  cone : ∀ {X Y : PointedGSpace.{u} G} (f : X ⟶ Y), C X → C Y → C (PointedGSpace.cone f)
  point : ContainsPoints C

theorem PointedGSpace.isConeStable_top :
    IsConeStable (⊤ : ObjectProperty (PointedGSpace.{u} G)) :=
  ⟨fun _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩

namespace PointedGSpace.IsConeStable

variable (hC : IsConeStable C)

/-- The suspension `S¹ ∧ X` as an object of `C`. -/
abbrev lineObj (X : C.FullSubcategory) : C.FullSubcategory := ⟨_, hC.line X.property⟩

/-- The mapping cone as an object of `C`. -/
abbrev coneObj {X Y : C.FullSubcategory} (f : X ⟶ Y) : C.FullSubcategory :=
  ⟨_, hC.cone f.hom X.property Y.property⟩

/-- The map `S¹ ∧ f` as a morphism of `C`. -/
abbrev lineHom {X Y : C.FullSubcategory} (f : X ⟶ Y) : hC.lineObj X ⟶ hC.lineObj Y :=
  ObjectProperty.homMk ((suspension (TrivialRep G 1)).map f.hom)

/-- The map `Y → C(f)` as a morphism of `C`. -/
abbrev inclHom {X Y : C.FullSubcategory} (f : X ⟶ Y) : Y ⟶ hC.coneObj f :=
  ObjectProperty.homMk (coneIncl f.hom)

/-- The collapse `C(f) → S¹ ∧ X` as a morphism of `C`. -/
abbrev collapseHom {X Y : C.FullSubcategory} (f : X ⟶ Y) : hC.coneObj f ⟶ hC.lineObj X :=
  ObjectProperty.homMk (coneToLine f.hom)

end PointedGSpace.IsConeStable

namespace UnstableHomologyTheory

variable (T : UnstableHomologyTheory.{u, v, w} C)

/-- The homomorphism `h_n(X) → h_n(Y)` induced by a morphism. -/
def ind (n : ℤ) {X Y : C.FullSubcategory} (f : X ⟶ Y) : (T.h n).obj X →+ (T.h n).obj Y :=
  ((T.h n).map f).hom

theorem ind_id (n : ℤ) (X : C.FullSubcategory) (x : (T.h n).obj X) : T.ind n (𝟙 X) x = x := by
  change (T.h n).map (𝟙 X) x = x
  rw [(T.h n).map_id]
  rfl

theorem ind_comp (n : ℤ) {X Y Z : C.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z) (x : (T.h n).obj X) :
    T.ind n (f ≫ g) x = T.ind n g (T.ind n f x) := by
  change (T.h n).map (f ≫ g) x = _
  rw [(T.h n).map_comp]
  rfl

theorem ind_congr (n : ℤ) {X Y : C.FullSubcategory} {f g : X ⟶ Y} (h : Homotopic f.hom g.hom) :
    T.ind n f = T.ind n g := congrArg AddCommGrpCat.Hom.hom (T.homotopy_invariance n f g h)

/-- The isomorphism induced by a homotopy equivalence. -/
def indEquiv (n : ℤ) {X Y : C.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ X)
    (h : Homotopic (f ≫ g).hom (𝟙 X : X ⟶ X).hom) (h' : Homotopic (g ≫ f).hom (𝟙 Y : Y ⟶ Y).hom) :
    (T.h n).obj X ≃+ (T.h n).obj Y where
  __ := T.ind n f
  invFun := T.ind n g
  left_inv x := by
    refine (T.ind_comp n f g x).symm.trans ?_
    rw [T.ind_congr n h, ind_id]
  right_inv y := by
    refine (T.ind_comp n g f y).symm.trans ?_
    rw [T.ind_congr n h', ind_id]

/-- A morphism homotopic to a constant one induces the zero homomorphism. -/
theorem ind_eq_zero (hP : ContainsPoints C) (n : ℤ) {X Y : C.FullSubcategory} {f : X ⟶ Y}
    (hf : Homotopic f.hom (constHom X.obj Y.obj)) (x : (T.h n).obj X) : T.ind n f x = 0 := by
  let P : C.FullSubcategory := ⟨point G, hP _ inferInstance⟩
  have h1 : ∀ x : (T.h n).obj P, x = 0 := by
    have h : Subsingleton (cone (𝟙 P : P ⟶ P).hom) :=
      subsingleton_cone (X := point G) (Y := point G) _
    have hQ : C (cone (𝟙 P : P ⟶ P).hom) := hP _ h
    let i : P ⟶ ⟨_, hQ⟩ := ObjectProperty.homMk (coneIncl (𝟙 P : P ⟶ P).hom)
    let j : (⟨_, hQ⟩ : C.FullSubcategory) ⟶ P := ObjectProperty.homMk (constHom _ _)
    have hij : i ≫ j = 𝟙 P := ObjectProperty.hom_ext _
      (Subtype.ext (EquivariantMap.ext fun _ ↦ Subsingleton.elim (α := point.{u} G) _ _))
    intro x
    have h3 : T.ind n i x = 0 := (T.exact n (𝟙 P) hQ x).2 ⟨x, T.ind_id n P x⟩
    have h4 : T.ind n j (T.ind n i x) = x := by rw [← ind_comp, hij, ind_id]
    rw [← h4, h3, map_zero]
  let p : X ⟶ P := ObjectProperty.homMk (constHom _ _)
  let q : P ⟶ Y := ObjectProperty.homMk (constHom _ _)
  have h2 : T.ind n f = T.ind n (p ≫ q) := T.ind_congr n hf
  rw [h2, ind_comp, h1 (T.ind n p x), map_zero]

variable (hC : IsConeStable C)

/-- The suspension isomorphism `σ_n : h_n(X) ≅ h_{n+1}(S¹ ∧ X)`. -/
def lineEquiv (n : ℤ) (X : C.FullSubcategory) : (T.h n).obj X ≃+ (T.h (n + 1)).obj (hC.lineObj X) :=
  have := T.isIso_σ n X (hC.line X.property)
  (asIso (T.σ n X (hC.line X.property))).addCommGroupIsoToAddEquiv

theorem lineEquiv_apply (n : ℤ) (X : C.FullSubcategory) (x : (T.h n).obj X) :
    T.lineEquiv hC n X x = T.σ n X (hC.line X.property) x := rfl

theorem lineEquiv_ind (n : ℤ) {X Y : C.FullSubcategory} (f : X ⟶ Y) (x : (T.h n).obj X) :
    T.lineEquiv hC n Y (T.ind n f x) = T.ind (n + 1) (hC.lineHom f) (T.lineEquiv hC n X x) :=
  ConcreteCategory.congr_hom (T.σ_naturality n f (hC.line X.property) (hC.line Y.property)) x

variable {X Y : C.FullSubcategory} (f : X ⟶ Y)

/-- **The boundary map** `∂ : h_{n+1}(C(f)) → h_n(X)` of a pointed `G`-map `f : X → Y`. -/
def boundary (n : ℤ) : (T.h (n + 1)).obj (hC.coneObj f) →+ (T.h n).obj X :=
  (T.lineEquiv hC n X).symm.toAddMonoidHom.comp (T.ind (n + 1) (hC.collapseHom f))

theorem lineEquiv_boundary (n : ℤ) (z : (T.h (n + 1)).obj (hC.coneObj f)) :
    T.lineEquiv hC n X (T.boundary hC f n z) = T.ind (n + 1) (hC.collapseHom f) z :=
  (T.lineEquiv hC n X).apply_symm_apply _

/-- **Exactness of** `h_n(X) → h_n(Y) → h_n(C(f))`. -/
theorem exact_ind_incl (n : ℤ) : Function.Exact (T.ind n f) (T.ind n (hC.inclHom f)) :=
  T.exact n f (hC.cone f.hom X.property Y.property)

/-- **Exactness of** `h_{n+1}(Y) → h_{n+1}(C(f)) → h_n(X)`. -/
theorem exact_incl_boundary (n : ℤ) :
    Function.Exact (T.ind (n + 1) (hC.inclHom f)) (T.boundary hC f n) := by
  intro z
  rw [← (T.lineEquiv hC n X).map_eq_zero_iff, lineEquiv_boundary]
  constructor
  · intro hz
    refine (T.exact_ind_incl hC (hC.inclHom f) (n + 1) z).1 ?_
    let l : hC.lineObj X ⟶ hC.coneObj (hC.inclHom f) := ObjectProperty.homMk (lineToCone f.hom)
    have h : T.ind (n + 1) (hC.inclHom (hC.inclHom f)) =
        T.ind (n + 1) (hC.collapseHom f ≫ l) :=
      T.ind_congr _ (coneToLine_comp_lineToCone f.hom)
    rw [h, ind_comp, hz, map_zero]
  · rintro ⟨y, rfl⟩
    rw [← ind_comp]
    exact T.ind_eq_zero hC.point _ (.of_eq (coneIncl_comp_coneToLine f.hom)) y

/-- **Exactness of** `h_{n+1}(C(f)) → h_n(X) → h_n(Y)`. -/
theorem exact_boundary_ind (n : ℤ) : Function.Exact (T.boundary hC f n) (T.ind n f) := by
  have key : Function.Exact (T.ind (n + 1) (hC.collapseHom f)) (T.ind (n + 1) (hC.lineHom f)) := by
    intro z
    constructor
    · intro hz
      refine (T.exact_ind_incl hC (hC.collapseHom f) (n + 1) z).1 ?_
      let l : hC.lineObj Y ⟶ hC.coneObj (hC.collapseHom f) :=
        ObjectProperty.homMk (lineToCollapseCone f.hom)
      have h : T.ind (n + 1) (hC.inclHom (hC.collapseHom f)) = T.ind (n + 1) (hC.lineHom f ≫ l) :=
        T.ind_congr _ (suspension_comp_lineToCollapseCone f.hom)
      rw [h, ind_comp, hz, map_zero]
    · rintro ⟨y, rfl⟩
      rw [← ind_comp]
      refine T.ind_eq_zero hC.point _ (Homotopic.trans (.of_eq ?_) (homotopic_mk
        (f₀ := MappingCone.coneShift X.obj.smul_pt Y.obj.smul_pt (map f.hom) 0)
        (fun p ↦ (MappingCone.coneShift X.obj.smul_pt Y.obj.smul_pt (map f.hom) p.1).1 p.2)
        (MappingCone.continuous_coneShift _ _ _) (fun _ ↦ rfl)
        (fun z ↦ congrArg (fun k ↦ k.1 z)
          (MappingCone.coneShift_one X.obj.smul_pt Y.obj.smul_pt (map f.hom)))
        (fun t g z ↦ (MappingCone.coneShift _ _ _ t).1.map_smul g z)
        fun t ↦ (MappingCone.coneShift _ _ _ t).2)) y
      exact (MappingCone.coneShift_zero X.obj.smul_pt Y.obj.smul_pt (map f.hom)).symm
  intro x
  rw [← (T.lineEquiv hC n Y).map_eq_zero_iff, lineEquiv_ind]
  refine (key _).trans ⟨fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩⟩
  · exact (T.lineEquiv hC n X).injective ((T.lineEquiv_boundary hC f n y).trans hy)
  · rw [← hy, lineEquiv_boundary]

/-- The map of mapping cones as a morphism of `C`. -/
abbrev _root_.TopComb.PointedGSpace.IsConeStable.coneHom {X' Y' : C.FullSubcategory} (f' : X' ⟶ Y')
    (α : X ⟶ X') (β : Y ⟶ Y') (h : α.hom ≫ f'.hom = f.hom ≫ β.hom) : hC.coneObj f ⟶ hC.coneObj f' :=
  ObjectProperty.homMk (coneMap f.hom f'.hom α.hom β.hom h)

/-- **Naturality of the boundary map.** -/
theorem boundary_naturality {X' Y' : C.FullSubcategory} (f' : X' ⟶ Y') (α : X ⟶ X') (β : Y ⟶ Y')
    (h : α.hom ≫ f'.hom = f.hom ≫ β.hom) (n : ℤ) (z : (T.h (n + 1)).obj (hC.coneObj f)) :
    T.boundary hC f' n (T.ind (n + 1) (hC.coneHom f f' α β h) z) =
      T.ind n α (T.boundary hC f n z) := by
  refine (T.lineEquiv hC n X').injective ?_
  rw [lineEquiv_boundary, lineEquiv_ind, lineEquiv_boundary, ← ind_comp, ← ind_comp]
  exact congrArg (fun k ↦ T.ind (n + 1) k z)
    (ObjectProperty.hom_ext _ (coneMap_comp_coneToLine f.hom f'.hom α.hom β.hom h))

/-! ### Natural transformations -/

/-- **A natural transformation of unstable homology theories**: natural transformations
`t_n : h_n → k_n` which commute with the suspension maps `σ_n` (T. tom Dieck, *Transformation
Groups*, pp. 146, 150). -/
structure Transformation (S : UnstableHomologyTheory.{u, v, w} C)
    (T : UnstableHomologyTheory.{u, v, w'} C) where
  /-- The homomorphisms `t_n(X) : h_n(X) → k_n(X)`. -/
  t : ∀ (n : ℤ) (X : C.FullSubcategory), (S.h n).obj X →+ (T.h n).obj X
  naturality : ∀ (n : ℤ) {X Y : C.FullSubcategory} (f : X ⟶ Y) (x : (S.h n).obj X),
    t n Y (S.ind n f x) = T.ind n f (t n X x)
  σ_comm : ∀ (n : ℤ) (X : C.FullSubcategory) (hX) (x : (S.h n).obj X),
    t (n + 1) ⟨_, hX⟩ (S.σ n X hX x) = T.σ n X hX (t n X x)

/-- **A natural transformation of homology theories commutes with the boundary maps.** -/
theorem Transformation.boundary_comm {S : UnstableHomologyTheory.{u, v, w} C}
    {T : UnstableHomologyTheory.{u, v, w'} C} (t : Transformation S T) (n : ℤ)
    (z : (S.h (n + 1)).obj (hC.coneObj f)) :
    t.t n X (S.boundary hC f n z) = T.boundary hC f n (t.t (n + 1) _ z) := by
  refine (T.lineEquiv hC n X).injective ?_
  rw [lineEquiv_boundary, ← t.naturality, ← S.lineEquiv_boundary hC f n z]
  exact (t.σ_comm n X _ _).symm

end UnstableHomologyTheory

end TopComb
