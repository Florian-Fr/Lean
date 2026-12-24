module

public import TopComb.EquivariantHomotopy.StableTheories.StableExtension
public import TopComb.EquivariantHomotopy.StableTheoryLie.Additivity
public import TopComb.EquivariantHomotopy.StableTheoryLie.StemModules

/-!
# The action of stable maps on stable theories over a class of representations

Let `𝒜` be a class of complex representations of a group `G`, for example the continuous
representations of a compact Lie group, and let `F` be a functor on a class `C` of pointed
`G`-spaces. A `TopComb.StableExtensionOver` of `F` assigns to each pointed `G`-map
`f : S^V ∧ X → S^V ∧ Y`, `V ∈ 𝒜`, a morphism `F(X) → F(Y)`, which is functorial, homotopy
invariant, compatible with the suspension `f ↦ S^U ∧ f`, and which is `F(g)` for `f = S^V ∧ g`.

* `TopComb.StableHomologyTheoryOver.extension`: for the functor `h_a` of a stable homology theory
  the morphism is the composite `h_a(X) ≅ h_{a+V}(S^V ∧ X) → h_{a+V}(S^V ∧ Y) ≅ h_a(Y)`.
* `TopComb.StableCohomologyTheoryOver.extension`: the same for the functors `h^a` of a cohomology
  theory, as covariant functors into the opposite category.
* `TopComb.StableExtensionOver.onStable`: the resulting map `ω₀ᴳ(X; Y) → Hom(F(X), F(Y))` on the
  stable groups over `𝒜`.
* `TopComb.StableExtensionOver.onStable_comp`: it is compatible with the composition of stable maps.
* `TopComb.StableExtensionOver.onStable_add`: it is additive if `F` is half exact.

This is the construction "suspend by `S^V` and apply the morphism induced by `f`" of T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, II.(8.13), Exercise 9, p. 160.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

universe u v w

namespace TopComb

open PointedGSpace ComplexRep AdmissibleReps StableSystem AdditiveSystem StableClassesOver

section General

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)}

/-- A class of pointed `G`-spaces which is closed under suspension with the representations of the
class `𝒜`. -/
def IsSuspensionStableOver (𝒜 : AdmissibleReps G) (C : ObjectProperty (PointedGSpace.{u} G)) :
    Prop :=
  ∀ V ∈ 𝒜, ∀ X : PointedGSpace.{u} G, C X → C ((suspension V).obj X)

/-- The homeomorphism `S^U ∧ S^V ∧ X ≅ S^W ∧ X` of an isomorphism `U ⊕ V ≅ W` as a morphism. -/
def PointedGSpace.isoSumMap {U V W : ComplexRep G} (e : (U.prod V).Iso W)
    (X : PointedGSpace.{u} G) :
    (suspension U).obj ((suspension V).obj X) ⟶ (suspension W).obj X :=
  sphereSumMap X.smul_pt e.real e.map_smul

theorem PointedGSpace.suspensionProd_comp_congr {U V W : ComplexRep G} (e : (U.prod V).Iso W)
    (X : PointedGSpace.{u} G) :
    suspensionProd U V X ≫ suspensionCongr (U := U.prod V) e.toEquiv e.map_smul X = isoSumMap e X :=
  congrArg (fun f ↦ f.hom) (prodHom_comp_congrHom isSuspensionStable_top e.toEquiv e.map_smul
    ⟨X, trivial⟩)

/-! ### Extensions to stable maps -/

/-- **An extension of a functor to stable maps over a class of representations.** It assigns to
each morphism `f : S^V ∧ X → S^V ∧ Y`, `V ∈ 𝒜`, a morphism `F(X) → F(Y)`. The last axiom states that
the maps `f` and `S^U ∧ f`, considered as a map `S^W ∧ X → S^W ∧ Y` for an isomorphism `U ⊕ V ≅ W`,
have the same value. -/
structure StableExtensionOver (𝒜 : AdmissibleReps G) {𝒟 : Type*} [Category 𝒟]
    (F : C.FullSubcategory ⥤ 𝒟) where
  /-- The morphism `F(X) → F(Y)` of `f : S^V ∧ X → S^V ∧ Y`. -/
  act : ∀ (V : ComplexRep G) (_ : V ∈ 𝒜) {X Y : C.FullSubcategory},
    ((suspension V).obj X.obj ⟶ (suspension V).obj Y.obj) → (F.obj X ⟶ F.obj Y)
  act_comp : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) {X Y Z : C.FullSubcategory}
    (f : (suspension V).obj X.obj ⟶ (suspension V).obj Y.obj)
    (g : (suspension V).obj Y.obj ⟶ (suspension V).obj Z.obj),
      act V hV (f ≫ g) = act V hV f ≫ act V hV g
  act_suspension : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) {X Y : C.FullSubcategory} (f : X ⟶ Y),
    act V hV ((suspension V).map f.hom) = F.map f
  act_congr : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) {X Y : C.FullSubcategory}
    (f g : (suspension V).obj X.obj ⟶ (suspension V).obj Y.obj),
      Homotopic f g → act V hV f = act V hV g
  act_sum : ∀ {U V W : ComplexRep G} (_ : U ∈ 𝒜) (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (e : (U.prod V).Iso W)
    {X Y : C.FullSubcategory} (f : (suspension V).obj X.obj ⟶ (suspension V).obj Y.obj)
    (f' : (suspension W).obj X.obj ⟶ (suspension W).obj Y.obj),
      isoSumMap e X.obj ≫ f' = (suspension U).map f ≫ isoSumMap e Y.obj → act W hW f' = act V hV f

namespace StableExtensionOver

variable {𝒟 : Type*} [Category 𝒟] {F : C.FullSubcategory ⥤ 𝒟} (E : StableExtensionOver 𝒜 F)

/-- The value on classes of maps `S^V ∧ X → S^V ∧ Y`. -/
def onClasses (V : ComplexRep G) (hV : V ∈ 𝒜) {X Y : C.FullSubcategory} :
    RepClasses X.obj.smul_pt Y.obj.smul_pt V → (F.obj X ⟶ F.obj Y) :=
  Quotient.lift (fun f ↦ E.act V hV f) fun f g h ↦ E.act_congr V hV f g h

/-- The values on classes of maps are compatible with stabilization. -/
theorem onClasses_stab {U V W : ComplexRep G} (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (e : (U.prod V).Iso W)
    {X Y : C.FullSubcategory} (c : RepClasses X.obj.smul_pt Y.obj.smul_pt V) :
    E.onClasses W hW (stab e.toEquiv e.map_smul c) = E.onClasses V hV c := by
  induction c using Quotient.inductionOn with
  | h f =>
    refine E.act_sum (left_mem e hW) hV hW e _ _ (hom_ext_apply fun z ↦ ?_)
    let k : (suspension V).obj X.obj ⟶ (suspension V).obj Y.obj := f
    exact congrArg (fun z ↦ (PointedGSpace.map ((suspension U).map k ≫ isoSumMap e Y.obj)).1 z)
      ((sphereSumHomeomorph X.obj.smul_pt e.real).symm_apply_apply z)

/-- **The map `ω₀ᴳ(X; Y) → Hom(F(X), F(Y))`** of an extension of `F` to stable maps. -/
def onStable (X Y : C.FullSubcategory) (z : StableClassesOver 𝒜 X.obj.smul_pt Y.obj.smul_pt) :
    F.obj X ⟶ F.obj Y :=
  liftOver (T := (stableMapSystem X.obj.smul_pt Y.obj.smul_pt).toStableSystem)
    (fun V hV c ↦ E.onClasses V hV c) (fun hV hW e c ↦ E.onClasses_stab hV hW e c) z

/-- The value on a stable class which is represented by a map `S^V ∧ X → S^V ∧ Y`. -/
theorem onStable_stableClassOver {V : ComplexRep G} (hV : V ∈ 𝒜) {X Y : C.FullSubcategory}
    (c : RepClasses X.obj.smul_pt Y.obj.smul_pt V) :
    E.onStable X Y (stableClassOver hV c) = E.onClasses V hV c :=
  liftOver_clsOver (T := (stableMapSystem X.obj.smul_pt Y.obj.smul_pt).toStableSystem) _ _ hV c

/-- The value on the class of a map `f : S^V ∧ X → S^V ∧ Y`. -/
theorem onStable_mk {V : ComplexRep G} (hV : V ∈ 𝒜) {X Y : C.FullSubcategory}
    (f : (suspension V).obj X.obj ⟶ (suspension V).obj Y.obj) :
    E.onStable X Y (stableClassOver hV (.mk (map f))) = E.act V hV f :=
  E.onStable_stableClassOver hV _

/-- **Compatibility with the composition of stable maps.** -/
theorem onStable_comp {X Y Z : C.FullSubcategory}
    (z : StableClassesOver 𝒜 Y.obj.smul_pt Z.obj.smul_pt)
    (w : StableClassesOver 𝒜 X.obj.smul_pt Y.obj.smul_pt) :
    E.onStable X Z (z ⊚ₛ w) = E.onStable X Y w ≫ E.onStable Y Z z := by
  obtain ⟨V, hV, d, c, rfl, rfl⟩ := StableClassesOver.exists_common_rep z w
  rw [comp_stableClassOver, onStable_stableClassOver, onStable_stableClassOver,
    onStable_stableClassOver]
  induction c using Quotient.inductionOn with
  | h f =>
    induction d using Quotient.inductionOn with
    | h g => exact E.act_comp V hV f g

/-- The value on the class of a map `X → Y`. -/
theorem onStable_ofMap {X Y : C.FullSubcategory} (f : X ⟶ Y) :
    E.onStable X Y (ofMap 𝒜 X.obj.smul_pt Y.obj.smul_pt (map f.hom)) = F.map f := by
  rw [← stableClassOver_mk_repSmashMap line_mem]
  exact (E.onStable_mk line_mem ((suspension (line G)).map f.hom)).trans (E.act_suspension _ _ f)

/-- The map `ω₀ᴳ(X; Y) → Hom(F(X), F(Y))` is natural in `X` and `Y`. -/
theorem onStable_mapHom {X X' Y Y' : C.FullSubcategory} (f : X' ⟶ X) (g : Y ⟶ Y')
    (z : StableClassesOver 𝒜 X.obj.smul_pt Y.obj.smul_pt) :
    E.onStable X' Y' (StableClassesOver.mapHom (map f.hom) (map g.hom) z) =
      F.map f ≫ E.onStable X Y z ≫ F.map g := by
  rw [mapHom_eq_comp, onStable_comp, onStable_comp, onStable_ofMap, onStable_ofMap, Category.assoc]

end StableExtensionOver

end General

/-! ### Additivity -/

section Additive

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)}

/-- A type with two elements, the index set of the wedge `X ∨ X`. -/
abbrev TwoIndex : Type u := ULift.{u} Bool

/-- **Conditions on a class of pointed `G`-spaces**: it is closed under suspensions with the
representations of the class `𝒜`, under the wedges `X ∨ X` and under mapping cones, and it contains
the one-point spaces. -/
structure IsActionStable (𝒜 : AdmissibleReps G) (C : ObjectProperty (PointedGSpace.{u} G)) :
    Prop where
  suspension : IsSuspensionStableOver 𝒜 C
  wedge : ∀ X, C X → C (wedge fun _ : TwoIndex.{u} ↦ X)
  cone : ∀ {X Y : PointedGSpace.{u} G} (f : X ⟶ Y), C X → C Y → C (cone f)
  point : ContainsPoints C

/-- The class of all pointed `G`-spaces satisfies the conditions. -/
theorem isActionStable_top : IsActionStable 𝒜 (⊤ : ObjectProperty (PointedGSpace.{u} G)) :=
  ⟨fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩

variable {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] {F : C.FullSubcategory ⥤ 𝒟}

/-- The retraction of a wedge to one summand. -/
theorem PointedGSpace.finiteRetract_singleton {J : Type u} (X : J → PointedGSpace.{u} G) (j : J) :
    finiteRetract X {j} = wedgeProj X j ≫ wedgeIncl X j := by
  refine wedge_hom_ext fun k ↦ ?_
  rw [← Category.assoc]
  by_cases h : k = j
  · subst h
    rw [wedgeIncl_comp_finiteRetract_of_mem (Finset.mem_singleton_self k),
      wedgeIncl_comp_wedgeProj_self, Category.id_comp]
  · rw [wedgeIncl_comp_finiteRetract_of_notMem fun h' ↦ h (Finset.mem_singleton.1 h'),
      wedgeIncl_comp_wedgeProj_of_ne h, constHom_comp]

/-- The retraction for the set of all indices is the identity. -/
theorem PointedGSpace.finiteRetract_eq_id {J : Type u} (X : J → PointedGSpace.{u} G)
    {F : Finset J} (h : ∀ j, j ∈ F) : finiteRetract X F = 𝟙 _ :=
  wedge_hom_ext fun j ↦ (wedgeIncl_comp_finiteRetract_of_mem (h j)).trans (Category.comp_id _).symm

open scoped Classical in
/-- **The decomposition of the identity of `F(X₁ ∨ X₂)`** for a half exact homotopy functor `F`: it
is the sum of the two endomorphisms which are given by the projections to the summands. -/
theorem IsHalfExact.map_wedgeProj_add (hF : IsHalfExact F) {J : Type u} (X : J → C.FullSubcategory)
    (hW : C (wedge fun j ↦ (X j).obj)) {j k : J} (hjk : j ≠ k) (hJ : ∀ l, l = k ∨ l = j)
    (hcone : C (cone (wedgeIncl (fun j ↦ (X j).obj) k))) :
    F.map (ObjectProperty.homMk (wedgeProj (fun j ↦ (X j).obj) j ≫
        wedgeIncl (fun j ↦ (X j).obj) j) : (⟨_, hW⟩ : C.FullSubcategory) ⟶ ⟨_, hW⟩) +
      F.map (ObjectProperty.homMk (wedgeProj (fun j ↦ (X j).obj) k ≫
        wedgeIncl (fun j ↦ (X j).obj) k) : (⟨_, hW⟩ : C.FullSubcategory) ⟶ ⟨_, hW⟩) = 𝟙 _ := by
  have h3 := hF.map_eq_add (X := X k) (Y := ⟨_, hW⟩)
    (ObjectProperty.homMk (wedgeIncl (fun j ↦ (X j).obj) k))
    (ObjectProperty.homMk (wedgeProj (fun j ↦ (X j).obj) k)) hcone
    (ObjectProperty.hom_ext _ (wedgeIncl_comp_wedgeProj_self k))
    (ObjectProperty.homMk (finiteRetract (fun j ↦ (X j).obj) {j}))
    (ObjectProperty.homMk (finiteRetract (fun j ↦ (X j).obj) (insert k {j})))
    (.of_eq (finiteRetract_comp_wedgeProj fun h ↦ hjk (Finset.mem_singleton.1 h).symm))
    (ObjectProperty.hom_ext _ (finiteRetract_comp_wedgeProj_of_mem
      (Finset.mem_insert_self _ _)))
    (finiteRetract_insert_homotopic {j} k)
  have h2 : (ObjectProperty.homMk (finiteRetract (fun j ↦ (X j).obj) (insert k {j})) :
      (⟨_, hW⟩ : C.FullSubcategory) ⟶ ⟨_, hW⟩) = 𝟙 _ :=
    ObjectProperty.hom_ext _ (finiteRetract_eq_id _ fun l ↦
      Finset.mem_insert.2 ((hJ l).imp id Finset.mem_singleton.2))
  have h1 := finiteRetract_singleton (fun j ↦ (X j).obj) j
  rw [h2, F.map_id] at h3
  refine Eq.trans ?_ h3.symm
  exact congrArg (fun r ↦ F.map (ObjectProperty.homMk r :
    (⟨_, hW⟩ : C.FullSubcategory) ⟶ ⟨_, hW⟩) + _) h1.symm

namespace StableExtensionOver

variable (E : StableExtensionOver 𝒜 F)

/-- **The map `ω₀ᴳ(X; Y) → Hom(F(X), F(Y))` is additive** for each half exact homotopy functor
`F`. -/
theorem onStable_add (hC : IsActionStable 𝒜 C) (hF : IsHalfExact F) {X Y : C.FullSubcategory}
    (z w : StableClassesOver 𝒜 X.obj.smul_pt Y.obj.smul_pt) :
    E.onStable X Y (z + w) = E.onStable X Y z + E.onStable X Y w := by
  let YY : TwoIndex.{u} → PointedGSpace.{u} G := fun _ ↦ Y.obj
  have hW := hC.wedge Y.obj Y.property
  let Z : C.FullSubcategory := ⟨wedge YY, hW⟩
  let j : Bool → (Y ⟶ Z) := fun b ↦ ObjectProperty.homMk (wedgeIncl YY ⟨b⟩)
  let p : Bool → (Z ⟶ Y) := fun b ↦ ObjectProperty.homMk (wedgeProj YY ⟨b⟩)
  let k : Z ⟶ Y := ObjectProperty.homMk (wedgeDesc fun _ ↦ 𝟙 _)
  have hr : F.map (p true ≫ j true) + F.map (p false ≫ j false) = 𝟙 _ :=
    hF.map_wedgeProj_add (fun _ : TwoIndex.{u} ↦ Y) hW (j := ⟨true⟩) (k := ⟨false⟩)
      (fun h ↦ Bool.noConfusion (congrArg ULift.down h))
      (by rintro ⟨_ | _⟩; exacts [.inl rfl, .inr rfl]) (hC.cone _ Y.property hW)
  have hjk : ∀ b, j b ≫ k = 𝟙 Y := fun b ↦
    ObjectProperty.hom_ext _ (wedgeIncl_comp_wedgeDesc _ _)
  have h1 : ∀ b, j b ≫ p b = 𝟙 Y := fun b ↦
    ObjectProperty.hom_ext _ (wedgeIncl_comp_wedgeProj_self (X := YY) ⟨b⟩)
  have h0 : ∀ b b', b' ≠ b → (j b ≫ p b').hom = constHom _ _ := fun b b' h ↦
    wedgeIncl_comp_wedgeProj_of_ne (X := YY) fun h' ↦ h (congrArg ULift.down h').symm
  let i := PointedEquivariantMap.id G X.obj.pt
  let m : ∀ {Y₁ Y₂ : C.FullSubcategory} (_ : Y₁ ⟶ Y₂),
      StableClassesOver 𝒜 X.obj.smul_pt Y₁.obj.smul_pt →+
        StableClassesOver 𝒜 X.obj.smul_pt Y₂.obj.smul_pt := fun g ↦ StableClassesOver.mapHom i
            (map g.hom)
  -- composition with maps of the second space
  have hc : ∀ {Y₁ Y₂ : C.FullSubcategory} (g : Y₁ ⟶ Y₂)
      (z : StableClassesOver 𝒜 X.obj.smul_pt Y₁.obj.smul_pt),
      E.onStable X Y₂ (m g z) = E.onStable X Y₁ z ≫ F.map g :=
    fun g z ↦ (E.onStable_mapHom (𝟙 X) g z).trans (by rw [F.map_id, Category.id_comp])
  have hm : ∀ {Y₁ Y₂ Y₃ : C.FullSubcategory} (g : Y₁ ⟶ Y₂) (g' : Y₂ ⟶ Y₃)
      (z : StableClassesOver 𝒜 X.obj.smul_pt Y₁.obj.smul_pt), m g' (m g z) = m (g ≫ g') z :=
    fun g g' z ↦ StableClassesOver.mapHom_mapHom _ _ _ _ z
  have hid : ∀ (Y₁ : C.FullSubcategory) (z : StableClassesOver 𝒜 X.obj.smul_pt Y₁.obj.smul_pt),
      m (𝟙 Y₁) z = z := fun Y₁ z ↦ DFunLike.congr_fun StableClassesOver.mapHom_id z
  have hzero : ∀ {Y₁ Y₂ : C.FullSubcategory} (g : Y₁ ⟶ Y₂), g.hom = constHom _ _ →
      ∀ z : StableClassesOver 𝒜 X.obj.smul_pt Y₁.obj.smul_pt, m g z = 0 := fun g hg z ↦
    (congrArg (fun g ↦ StableClassesOver.mapHom i (map g) z) hg).trans (DFunLike.congr_fun
        (mapHom_const_right i) z)
  let Φ : StableClassesOver 𝒜 X.obj.smul_pt Z.obj.smul_pt := m (j true) z + m (j false) w
  have hΦk : m k Φ = z + w := by rw [_root_.map_add, hm, hm, hjk, hjk, hid, hid]
  have hT : E.onStable X Z Φ ≫ F.map (p true) = E.onStable X Y z := by
    rw [← hc, _root_.map_add, hm, hm, h1, hid, hzero _ (h0 false true (by decide)), add_zero]
  have hB : E.onStable X Z Φ ≫ F.map (p false) = E.onStable X Y w := by
    rw [← hc, _root_.map_add, hm, hm, h1, hid, hzero _ (h0 true false (by decide)), zero_add]
  rw [← hΦk, hc, ← Category.comp_id (E.onStable X Z Φ), ← hr, Preadditive.comp_add, F.map_comp,
    F.map_comp, reassoc_of% hT, reassoc_of% hB, Preadditive.add_comp, Category.assoc,
    Category.assoc, ← F.map_comp, ← F.map_comp, hjk, hjk, F.map_id, Category.comp_id,
    Category.comp_id]

/-- The map `ω₀ᴳ(X; Y) → Hom(F(X), F(Y))` as a homomorphism of groups. -/
def onStableHom (hC : IsActionStable 𝒜 C) (hF : IsHalfExact F) (X Y : C.FullSubcategory) :
    StableClassesOver 𝒜 X.obj.smul_pt Y.obj.smul_pt →+ (F.obj X ⟶ F.obj Y) :=
  AddMonoidHom.mk' (E.onStable X Y) (E.onStable_add hC hF)

end StableExtensionOver

end Additive

/-! ### The extension of a stable homology theory -/

section Theories

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type*} [AddCommGroup A] (hC : IsSuspensionStableOver 𝒜 C)

/-- The degrees in the composite of two suspension maps. -/
theorem AdmissibleReps.map_classOf_add (ρ : 𝒜.RepGroup →+ A) {U V W : ComplexRep G} (hU : U ∈ 𝒜)
    (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (e : (U.prod V).Iso W) (a : A) :
    a + ρ (classOf hV) + ρ (classOf hU) = a + ρ (classOf hW) := by
  rw [← classOf_congr ⟨e.toEquiv, e.map_smul⟩ (prod_mem hU hV) hW, classOf_prod hU hV
      (prod_mem hU hV), _root_.map_add,
    add_right_comm, add_assoc]

namespace StableHomologyTheoryOver

variable (T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A)

include hC in
/-- The composite of two suspension maps for an isomorphism `U ⊕ V ≅ W`. -/
theorem σRep_sum {U V W : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (hW : W ∈ 𝒜)
    (e : (U.prod V).Iso W) (a : A) (X : C.FullSubcategory) (h1) (h2) (h3) :
    T.σRep V hV a X h1 ≫ T.σRep U hU _ ⟨_, h1⟩ h2 ≫ (T.h _).map (ObjectProperty.homMk
        (isoSumMap e X.obj) : (⟨_, h2⟩ : C.FullSubcategory) ⟶ ⟨_, h3⟩) ≫
          (eqToHom (congrArg T.h (map_classOf_add T.ρ hU hV hW e a))).app _ =
      T.σRep W hW a X h3 := by
  have h4 := hC _ (prod_mem hU hV) X.obj X.property
  have k1 := T.σRep_prod U V hU hV a X h1 h2 h4
  have k2 := T.σRep_congr (U := U.prod V) e.toEquiv e.map_smul (prod_mem hU hV) hW a X h4 h3
  have k3 : (ObjectProperty.homMk (isoSumMap e X.obj) : (⟨_, h2⟩ : C.FullSubcategory) ⟶ ⟨_, h3⟩) =
      (ObjectProperty.homMk (suspensionProd U V X.obj) : _ ⟶ (⟨_, h4⟩ : C.FullSubcategory)) ≫
        ObjectProperty.homMk (suspensionCongr (U := U.prod V) e.toEquiv e.map_smul X.obj) :=
    ObjectProperty.hom_ext _ (suspensionProd_comp_congr e X.obj).symm
  rw [← k2, ← k1, k3, Functor.map_comp]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  refine Eq.trans ?_ (NatTrans.naturality_assoc _ (ObjectProperty.homMk
    (suspensionCongr (U := U.prod V) e.toEquiv e.map_smul X.obj) :
      (⟨_, h4⟩ : C.FullSubcategory) ⟶ ⟨_, h3⟩) _)
  rw [← NatTrans.comp_app, eqToHom_trans]

/-- **The extension of the functor `h_a` of a stable homology theory to stable maps** (T. tom Dieck,
*Transformation Groups*, II.(8.13), Exercise 9, p. 160): a map `f : S^V ∧ X → S^V ∧ Y`, `V ∈ 𝒜`,
gives the composite `h_a(X) ≅ h_{a+V}(S^V ∧ X) → h_{a+V}(S^V ∧ Y) ≅ h_a(Y)`. -/
def extension (a : A) : StableExtensionOver 𝒜 (T.h a) where
  act V hV {X Y} f :=
    have := T.isIso_σRep V hV a Y (hC V hV _ Y.property)
    T.σRep V hV a X (hC V hV _ X.property) ≫ (T.h _).map (ObjectProperty.homMk f) ≫
      inv (T.σRep V hV a Y (hC V hV _ Y.property))
  act_comp V hV {X Y Z} f g := by
    have := T.isIso_σRep V hV a Y (hC V hV _ Y.property)
    have h : (ObjectProperty.homMk (f ≫ g) : (⟨_, hC V hV _ X.property⟩ : C.FullSubcategory) ⟶
        ⟨_, hC V hV _ Z.property⟩) = (ObjectProperty.homMk f : _ ⟶
          (⟨_, hC V hV _ Y.property⟩ : C.FullSubcategory)) ≫ ObjectProperty.homMk g := rfl
    simp only [h, Functor.map_comp, Category.assoc, IsIso.inv_hom_id_assoc]
  act_suspension V hV {X Y} f := by
    have := T.isIso_σRep V hV a Y (hC V hV _ Y.property)
    rw [← Category.assoc, IsIso.comp_inv_eq]
    exact (T.σRep_naturality V hV a f _ _).symm
  act_congr V hV {X Y} f g h := by
    have h' := T.homotopy_invariance (a + T.ρ (classOf hV))
      (ObjectProperty.homMk f : (⟨_, hC V hV _ X.property⟩ : C.FullSubcategory) ⟶
        ⟨_, hC V hV _ Y.property⟩) (ObjectProperty.homMk g) h
    rw [h']
  act_sum {U V W} hU hV hW e X Y f f' h := by
    have := T.isIso_σRep V hV a Y (hC V hV _ Y.property)
    have := T.isIso_σRep W hW a Y (hC W hW _ Y.property)
    have hX' := hC U hU _ (hC V hV _ X.property)
    have hY' := hC U hU _ (hC V hV _ Y.property)
    rw [← Category.assoc, IsIso.comp_inv_eq]
    rw [← T.σRep_sum hC hU hV hW e a X _ hX' _, ← T.σRep_sum hC hU hV hW e a Y _ hY' _]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    refine congrArg (_ ≫ ·) ?_
    have h1 := T.σRep_naturality U hU (a + T.ρ (classOf hV)) (ObjectProperty.homMk f :
      (⟨_, hC V hV _ X.property⟩ : C.FullSubcategory) ⟶ ⟨_, hC V hV _ Y.property⟩) hX' hY'
    have h2 : (ObjectProperty.homMk (isoSumMap e X.obj) : (⟨_, hX'⟩ : C.FullSubcategory) ⟶
        ⟨_, hC W hW _ X.property⟩) ≫ (ObjectProperty.homMk f' : _ ⟶
          (⟨_, hC W hW _ Y.property⟩ : C.FullSubcategory)) =
        (ObjectProperty.homMk ((suspension U).map f) : _ ⟶ (⟨_, hY'⟩ : C.FullSubcategory)) ≫
          ObjectProperty.homMk (isoSumMap e Y.obj) := ObjectProperty.hom_ext _ h
    rw [← NatTrans.naturality, ← Functor.map_comp_assoc, h2, Functor.map_comp_assoc]
    exact ((reassoc_of% h1) _).symm

end StableHomologyTheoryOver

/-! ### The extension of a stable cohomology theory -/

namespace StableCohomologyTheoryOver

variable (T : StableCohomologyTheoryOver.{u, v, w} 𝒜 C A)

include hC in
/-- The composite of two suspension maps for an isomorphism `U ⊕ V ≅ W`. -/
theorem σRep_sum {U V W : ComplexRep G} (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (hW : W ∈ 𝒜)
    (e : (U.prod V).Iso W) (a : A) (X : C.FullSubcategory) (h1) (h2) (h3) :
    T.σRep V hV a X h1 ≫ T.σRep U hU _ ⟨_, h1⟩ h2 ≫
          (eqToHom (congrArg T.h (map_classOf_add T.ρ hU hV hW e a))).app _ =
      T.σRep W hW a X h3 ≫ (T.h _).map (Quiver.Hom.op (ObjectProperty.homMk
        (isoSumMap e X.obj) : (⟨_, h2⟩ : C.FullSubcategory) ⟶ ⟨_, h3⟩)) := by
  have h4 := hC _ (prod_mem hU hV) X.obj X.property
  have k1 := T.σRep_prod U V hU hV a X h1 h2 h4
  have k2 := T.σRep_congr (U := U.prod V) e.toEquiv e.map_smul (prod_mem hU hV) hW a X h4 h3
  let q : (⟨_, h2⟩ : C.FullSubcategory) ⟶ ⟨_, h4⟩ :=
    ObjectProperty.homMk (suspensionProd U V X.obj)
  let r : (⟨_, h4⟩ : C.FullSubcategory) ⟶ ⟨_, h3⟩ :=
    ObjectProperty.homMk (suspensionCongr (U := U.prod V) e.toEquiv e.map_smul X.obj)
  have k3 : (ObjectProperty.homMk (isoSumMap e X.obj) : (⟨_, h2⟩ : C.FullSubcategory) ⟶ ⟨_, h3⟩) =
      q ≫ r := ObjectProperty.hom_ext _ (suspensionProd_comp_congr e X.obj).symm
  have h5 : T.h (a + T.ρ (classOf hW)) = T.h (a + T.ρ (classOf (prod_mem hU hV))) := by
    rw [classOf_congr ⟨e.toEquiv, e.map_smul⟩ (prod_mem hU hV) hW]
  rw [← cancel_mono ((eqToHom h5).app _)]
  simp only [Category.assoc]
  rw [← NatTrans.comp_app, eqToHom_trans, k3, (eqToHom h5).naturality (q ≫ r).op, op_comp,
    Functor.map_comp]
  refine k1.trans ?_
  rw [← k2]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  exact (eqToHom h5).naturality_assoc r.op _

/-- **The extension of the functor `h^a` of a stable cohomology theory to stable maps** (T. tom
Dieck, *Transformation Groups*, II.(8.13), Exercise 9, p. 160): a map `f : S^V ∧ X → S^V ∧ Y`,
`V ∈ 𝒜`, gives the composite `h^a(Y) ≅ h^{a+V}(S^V ∧ Y) → h^{a+V}(S^V ∧ X) ≅ h^a(X)`. -/
def extension (a : A) : StableExtensionOver 𝒜 (T.h a).rightOp where
  act V hV {X Y} f :=
    have := T.isIso_σRep V hV a X (hC V hV _ X.property)
    (T.σRep V hV a Y (hC V hV _ Y.property) ≫ (T.h _).map (Quiver.Hom.op
      (ObjectProperty.homMk f : (⟨_, hC V hV _ X.property⟩ : C.FullSubcategory) ⟶
        ⟨_, hC V hV _ Y.property⟩)) ≫ inv (T.σRep V hV a X (hC V hV _ X.property))).op
  act_comp V hV {X Y Z} f g := by
    have := T.isIso_σRep V hV a X (hC V hV _ X.property)
    have := T.isIso_σRep V hV a Y (hC V hV _ Y.property)
    have h : (ObjectProperty.homMk (f ≫ g) : (⟨_, hC V hV _ X.property⟩ : C.FullSubcategory) ⟶
        ⟨_, hC V hV _ Z.property⟩) = (ObjectProperty.homMk f : _ ⟶
          (⟨_, hC V hV _ Y.property⟩ : C.FullSubcategory)) ≫ ObjectProperty.homMk g := rfl
    rw [← op_comp]
    simp only [h, op_comp, Functor.map_comp, Category.assoc, IsIso.inv_hom_id_assoc]
  act_suspension V hV {X Y} f := by
    have := T.isIso_σRep V hV a X (hC V hV _ X.property)
    refine congrArg Quiver.Hom.op ?_
    rw [← Category.assoc, IsIso.comp_inv_eq]
    exact (T.σRep_naturality V hV a f _ _).symm
  act_congr V hV {X Y} f g h := by
    have h' := T.homotopy_invariance (a + T.ρ (classOf hV))
      (ObjectProperty.homMk f : (⟨_, hC V hV _ X.property⟩ : C.FullSubcategory) ⟶
        ⟨_, hC V hV _ Y.property⟩) (ObjectProperty.homMk g) h
    rw [h']
  act_sum {U V W} hU hV hW e X Y f f' h := by
    have := T.isIso_σRep V hV a X (hC V hV _ X.property)
    have := T.isIso_σRep W hW a X (hC W hW _ X.property)
    have hX' := hC U hU _ (hC V hV _ X.property)
    have hY' := hC U hU _ (hC V hV _ Y.property)
    let s : (⟨_, hX'⟩ : C.FullSubcategory) ⟶ ⟨_, hC W hW _ X.property⟩ :=
      ObjectProperty.homMk (isoSumMap e X.obj)
    have : IsIso s := ⟨ObjectProperty.homMk (sphereSumInv X.obj.smul_pt e.real e.map_smul),
      ObjectProperty.hom_ext _ (hom_ext_apply fun z ↦
        (sphereSumHomeomorph X.obj.smul_pt e.real).symm_apply_apply z),
      ObjectProperty.hom_ext _ (hom_ext_apply fun z ↦
        (sphereSumHomeomorph X.obj.smul_pt e.real).apply_symm_apply z)⟩
    have h1 := T.σRep_naturality U hU (a + T.ρ (classOf hV)) (ObjectProperty.homMk f :
      (⟨_, hC V hV _ X.property⟩ : C.FullSubcategory) ⟶ ⟨_, hC V hV _ Y.property⟩) hX' hY'
    have h2 : s ≫ (ObjectProperty.homMk f' : _ ⟶
          (⟨_, hC W hW _ Y.property⟩ : C.FullSubcategory)) =
        (ObjectProperty.homMk ((suspension U).map f) : _ ⟶ (⟨_, hY'⟩ : C.FullSubcategory)) ≫
          ObjectProperty.homMk (isoSumMap e Y.obj) := ObjectProperty.hom_ext _ h
    refine congrArg Quiver.Hom.op ?_
    rw [← Category.assoc, IsIso.comp_inv_eq, ← cancel_mono ((T.h _).map s.op)]
    simp only [Category.assoc]
    rw [← T.σRep_sum hC hU hV hW e a X _ hX' _, ← Functor.map_comp, ← op_comp, h2, op_comp,
      Functor.map_comp, ← Category.assoc, ← T.σRep_sum hC hU hV hW e a Y _ hY' _]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    refine congrArg (_ ≫ ·) ?_
    rw [← NatTrans.naturality]
    exact ((reassoc_of% h1) _).symm

end StableCohomologyTheoryOver

end Theories

end TopComb
