module

public import TopComb.EquivariantHomotopy.PairTheories.UnstableAdditivity
public import TopComb.EquivariantHomotopy.StablePairs.PairTheory
public import TopComb.EquivariantHomotopy.StableTheoryLie.SuspensionLinearity
public import TopComb.EquivariantHomotopy.StableTransfersLie.RestrictedStems

/-!
# Homology theories which are functors on stable maps

A homology theory `T` on pointed `G`-spaces with an extension of the functors `T_n` to stable maps
over a class `𝒜` of representations, compatible with the suspension isomorphisms.

* `TopComb.StableExtensionOver.ofStable`: an extension of a functor to stable maps is the same as an
  action of the groups `ω₀ᴳ(X; Y)` which is compatible with composition.
* `TopComb.UnstableHomologyTheory.StemExtension`: the notion for homology theories.
* `TopComb.UnstableHomologyTheory.StemExtension.stableInd`: the homomorphism `T_n(X) → T_n(Y)` of a
  stable map.
* `TopComb.StableHomologyTheoryOver.stemExtension`: the unstable theories in a stable homology
  theory have extensions.
* `TopComb.stemExtensionStableHomologyOver`: the theory `ω_nᴳ(A; -)` has an extension: it is given
  by the composition of stable maps.

This is used for the transfers of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.10,
p. 285.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti OnePoint

universe u v w

namespace TopComb

open AdmissibleReps StableClassesOver PointedGSpace ComplexRep

section OfStable

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)}
  {𝒟 : Type*} [Category 𝒟] {F : C.FullSubcategory ⥤ 𝒟}

/-- **Extensions to stable maps from an action of the groups `ω₀ᴳ(X; Y)`** which is compatible with
the composition and has the value `F(f)` on the class of a pointed `G`-map `f`. -/
def StableExtensionOver.ofStable
    (φ : ∀ X Y : C.FullSubcategory, StableClassesOver 𝒜 X.obj.smul_pt Y.obj.smul_pt →
      (F.obj X ⟶ F.obj Y))
    (hφ : ∀ {X Y Z : C.FullSubcategory} (z : StableClassesOver 𝒜 Y.obj.smul_pt Z.obj.smul_pt)
      (w : StableClassesOver 𝒜 X.obj.smul_pt Y.obj.smul_pt), φ X Z (z ⊚ₛ w) = φ X Y w ≫ φ Y Z z)
    (hF : ∀ {X Y : C.FullSubcategory} (f : X ⟶ Y),
      φ X Y (ofMap 𝒜 X.obj.smul_pt Y.obj.smul_pt (map f.hom)) = F.map f) :
    StableExtensionOver 𝒜 F where
  act V hV {X Y} f := φ X Y (stableClassOver hV (.mk (map f)))
  act_comp V hV {X Y Z} f g :=
    (congrArg (φ X Z) (comp_stableClassOver hV (.mk (map g)) (.mk (map f))).symm).trans (hφ _ _)
  act_suspension V hV {X Y} f :=
    (congrArg (φ X Y) (stableClassOver_mk_repSmashMap hV (map f.hom))).trans (hF f)
  act_congr V hV {X Y} f g h := congrArg (fun c ↦ φ X Y (stableClassOver hV c)) (Quotient.sound h)
  act_sum {U V W} hU hV hW e {X Y} f f' h := by
    refine congrArg (φ X Y) (Eq.trans ?_ (stableClassOver_stab hW e (.mk (map f))))
    refine congrArg (fun k ↦ stableClassOver hW (.mk k)) (Subtype.ext (EquivariantMap.ext
      fun z ↦ ?_))
    obtain ⟨z, rfl⟩ := (sphereSumHomeomorph X.obj.smul_pt e.real).surjective z
    refine (congrArg (fun k ↦ (map k).1 z) h).trans ?_
    exact congrArg (fun z ↦ (map ((suspension U).map f ≫ isoSumMap e Y.obj)).1 z)
      ((sphereSumHomeomorph X.obj.smul_pt e.real).symm_apply_apply z).symm

theorem StableExtensionOver.onStable_ofStable (φ) (hφ) (hF) (X Y : C.FullSubcategory)
    (z : StableClassesOver 𝒜 X.obj.smul_pt Y.obj.smul_pt) :
    (StableExtensionOver.ofStable (F := F) φ hφ hF).onStable X Y z = φ X Y z := by
  induction z using stableClassOver_induction with | _ V hV c
  rw [StableExtensionOver.onStable_stableClassOver]
  induction c using Quotient.inductionOn with | h f => rfl

end OfStable

/-- **The suspension of the class of `f ∧ id_X`** is the class of `f ∧ id` on `S^A ∧ X`. -/
theorem StableClassesOver.suspendHom_stemHom {G : Type v} [Group G] {𝒜 : AdmissibleReps G}
    {X : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀}
    (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [DistribMulAction G A] (s : StableStemOver 𝒜) :
    suspendHom A (stemHom 𝒜 hx₀ s) = stemHom 𝒜 (suspBase A hx₀) s := by
  induction s using stemClassOver_induction with | h V hV f
  rw [stemHom_stemClassOver, stemHom_stemClassOver, suspendHom_stableClassOver]
  refine congrArg (stableClassOver hV) (congrArg PointedEquivariantHomotopyClasses.mk
    (Subtype.ext (EquivariantMap.ext fun y ↦ ?_)))
  change (suspendMap A (sphereSmashSpace hx₀ f)).1 y = (sphereSmashSpace (suspBase A hx₀) f).1 y
  obtain ⟨a, z, rfl⟩ := exists_insertPoint_eq hx₀ y
  rw [suspendMap_insertPoint]
  induction z using RepSuspension.induction with
  | hbase => rw [insertPoint_base, (sphereSmashSpace hx₀ f).2, insertPoint_base,
      (sphereSmashSpace (suspBase A hx₀) f).2]
  | hmk v x =>
    rw [insertPoint_mk, sphereSmashSpace_mk, sphereSmashSpace_mk]
    induction f.1 (v : OnePoint V) using OnePoint.rec with
    | infty =>
      have h1 : (Smash.mk ∞ x : RepSuspension G V hx₀) = Smash.base := Smash.mk_left _
      have h2 : (Smash.mk ∞ (Smash.mk (a : OnePoint A) x) :
          RepSuspension G V (suspBase A hx₀)) = Smash.base := Smash.mk_left _
      rw [h1, h2, insertPoint_base]
    | coe w => exact insertPoint_mk hx₀ a w x

namespace UnstableHomologyTheory

/-- **An extension of a homology theory to stable maps** over a class `𝒜` of representations: the
functors `T_n` are extended to the stable maps, and the endomorphisms of the groups `T_n(X)` which
are given by the elements of `ω₀ᴳ` commute with the suspension isomorphisms. -/
structure StemExtension {G : Type v} [Group G] {C : ObjectProperty (PointedGSpace.{u} G)}
    (T : UnstableHomologyTheory.{u, v, w} C) (𝒜 : AdmissibleReps G) where
  /-- The extension of the functor `T_n`. -/
  ext : ∀ n, StableExtensionOver 𝒜 (T.h n)
  stemMap_σ : ∀ n X hX (s : StableStemOver 𝒜),
    (ext n).stemMap X s ≫ T.σ n X hX = T.σ n X hX ≫ (ext (n + 1)).stemMap ⟨_, hX⟩ s

namespace StemExtension

section Maps

variable {G : Type u} [Group G] {T : UnstableHomologyTheory.{u, u, w}
  (⊤ : ObjectProperty (PointedGSpace.{u} G))} {𝒜 : AdmissibleReps G} (E : T.StemExtension 𝒜)

/-- **The homomorphism `T_n(X) → T_n(Y)` of a stable map**, as an additive function of the stable
map. -/
def stableInd (n : ℤ) (X Y : PointedGSpace.{u} G) :
    StableClassesOver 𝒜 X.smul_pt Y.smul_pt →+
      (T.h n).obj (topObj X) →+ (T.h n).obj (topObj Y) :=
  AddCommGrpCat.homAddEquiv.toAddMonoidHom.comp ((E.ext n).onStableHom isActionStable_top
    (T.isHalfExact isConeStable_top.point n) (topObj X) (topObj Y))

variable {X Y Z : PointedGSpace.{u} G}

theorem stableInd_comp (n : ℤ) (z : StableClassesOver 𝒜 Y.smul_pt Z.smul_pt)
    (w : StableClassesOver 𝒜 X.smul_pt Y.smul_pt) (x : (T.h n).obj (topObj X)) :
    E.stableInd n X Z (z ⊚ₛ w) x = E.stableInd n Y Z z (E.stableInd n X Y w x) :=
  congrArg (fun f ↦ f.hom x)
    ((E.ext n).onStable_comp (X := topObj X) (Y := topObj Y) (Z := topObj Z) z w)

/-- The homomorphism of the class of a pointed `G`-map is the induced homomorphism. -/
theorem stableInd_ofMap (n : ℤ) (f : X ⟶ Y) (x : (T.h n).obj (topObj X)) :
    E.stableInd n X Y (ofMap 𝒜 X.smul_pt Y.smul_pt (map f)) x = T.ind n (topHom f) x :=
  congrArg (fun f ↦ f.hom x) ((E.ext n).onStable_ofMap (topHom f))

variable (X) in
/-- **The ring homomorphism `ω₀ᴳ(X; X) → End(T_n(X))`.** -/
def stableAct (n : ℤ) :
    StableClassesOver 𝒜 X.smul_pt X.smul_pt →+* AddMonoid.End ((T.h n).obj (topObj X)) where
  __ := E.stableInd n X X
  map_one' := AddMonoidHom.ext fun x ↦ (E.stableInd_ofMap n (𝟙 X) x).trans (T.ind_id n _ x)
  map_mul' z w := AddMonoidHom.ext fun x ↦ E.stableInd_comp n z w x

theorem stableAct_apply (n : ℤ) (z : StableClassesOver 𝒜 X.smul_pt X.smul_pt)
    (x : (T.h n).obj (topObj X)) : E.stableAct X n z x = E.stableInd n X X z x := rfl

end Maps

end StemExtension

end UnstableHomologyTheory

/-! ### Stable homotopy -/

namespace GradedStableClassesOver

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G}
  {X Y Z : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X} [TopologicalSpace Y]
  [MulAction G Y] {y₀ : Y} [TopologicalSpace Z] [MulAction G Z] {z₀ : Z}
  {hx₀ : ∀ g : G, g • x₀ = x₀} {hy₀ : ∀ g : G, g • y₀ = y₀} {hz₀ : ∀ g : G, g • z₀ = z₀}

/-- **The homomorphism `ω_nᴳ(X; Y) → ω_nᴳ(X; Z)`** of a stable map `z ∈ ω₀ᴳ(Y; Z)`: the composition
with `z` for `n ≥ 0` and with the suspension of `z` for `n < 0`. -/
def stableMap (hx₀ : ∀ g : G, g • x₀ = x₀) (z : StableClassesOver 𝒜 hy₀ hz₀) : ∀ n : ℤ,
    GradedStableClassesOver 𝒜 hx₀ hy₀ n →+ GradedStableClassesOver 𝒜 hx₀ hz₀ n
  | .ofNat 0 => compHom z
  | .ofNat (_ + 1) => compHom z
  | .negSucc n => compHom (StableClassesOver.suspendHom (TrivialRep G (n + 1)) z)

theorem stableMap_ofMap (f : PointedEquivariantMap G Y Z y₀ z₀) (n : ℤ) :
    stableMap hx₀ (ofMap 𝒜 hy₀ hz₀ f) n = mapHom (.id G x₀) f n :=
  match n with
  | .ofNat 0 => AddMonoidHom.ext fun w ↦ (mapHom_id_left f w).symm
  | .ofNat (_ + 1) => AddMonoidHom.ext fun w ↦ by
      rw [mapHom, repSmashMap_id]
      exact (mapHom_id_left f w).symm
  | .negSucc _ => AddMonoidHom.ext fun w ↦ (congrArg (· ⊚ₛ w)
      (StableClassesOver.suspendHom_ofMap (TrivialRep G _) f)).trans
      (mapHom_id_left _ w).symm

theorem stableMap_comp {W : Type*} [TopologicalSpace W] [MulAction G W] {w₀ : W}
    {hw₀ : ∀ g : G, g • w₀ = w₀} (z : StableClassesOver 𝒜 hz₀ hw₀)
    (y : StableClassesOver 𝒜 hy₀ hz₀) (n : ℤ) (x : GradedStableClassesOver 𝒜 hx₀ hy₀ n) :
    stableMap hx₀ (z ⊚ₛ y) n x = stableMap hx₀ z n (stableMap hx₀ y n x) :=
  match n with
  | .ofNat 0 => StableClassesOver.comp_assoc z y x
  | .ofNat (_ + 1) => StableClassesOver.comp_assoc z y x
  | .negSucc _ => (congrArg (· ⊚ₛ x) (StableClassesOver.suspendHom_comp _ z y)).trans
      (StableClassesOver.comp_assoc _ _ x)

/-- **The elements of `ω₀ᴳ` commute with the suspension isomorphisms** `ω_nᴳ(X; Y) ≅
ω_{n+1}ᴳ(X; S¹ ∧ Y)`. -/
theorem suspendRight_stableMap_stemHom (s : StableStemOver 𝒜) (n : ℤ)
    (x : GradedStableClassesOver 𝒜 hx₀ hy₀ n) :
    suspendRight 𝒜 hx₀ hy₀ n (stableMap hx₀ (stemHom 𝒜 hy₀ s) n x) =
      stableMap hx₀ (stemHom 𝒜 (trivialBase 1 hy₀) s) (n + 1) (suspendRight 𝒜 hx₀ hy₀ n x) :=
  match n with
  | .ofNat 0 => (StableClassesOver.suspendHom_comp _ _ x).trans
      (congrArg (· ⊚ₛ _) (suspendHom_stemHom _ s))
  | .ofNat (n + 1) => by
    have h1 := (StableClassesOver.suspendHom_comp (TrivialRep G 1) (stemHom 𝒜 hy₀ s) x).trans
      (congrArg (· ⊚ₛ _) (suspendHom_stemHom (TrivialRep G 1) s))
    refine (congrArg (StableClassesOver.mapHom _ _) h1).trans ((mapHom_id_right _ _).trans ?_)
    exact (StableClassesOver.comp_assoc _ _ _).trans
      (congrArg (_ ⊚ₛ ·) (mapHom_id_right _ _).symm)
  | .negSucc 0 => congrArg (· ⊚ₛ x) (suspendHom_stemHom (TrivialRep G 1) s)
  | .negSucc (n + 1) => by
    refine (congrArg (fun z ↦ StableClassesOver.mapHom _ _ (z ⊚ₛ x))
      (suspendHom_stemHom (TrivialRep G (n + 1 + 1)) s)).trans ((mapHom_id_left _ _).trans ?_)
    refine (StableClassesOver.comp_assoc _ _ _).symm.trans
      ((congrArg (· ⊚ₛ x) (stemHom_comp s _).symm).trans
        ((StableClassesOver.comp_assoc _ _ _).trans ?_))
    exact congrArg₂ (· ⊚ₛ ·) (suspendHom_stemHom (TrivialRep G (n + 1)) s).symm
      (mapHom_id_left _ x).symm

end GradedStableClassesOver

section Homotopy

variable {G : Type v} [Group G] (𝒜 : AdmissibleReps G) (C : ObjectProperty (PointedGSpace.{u} G))
  (A : PointedGSpace.{u} G)

/-- **The extension of the functor `ω_nᴳ(A; -)` to stable maps**: a stable map `z ∈ ω₀ᴳ(X; Y)`
induces the homomorphism `ω_nᴳ(A; X) → ω_nᴳ(A; Y)` which is given by the composition with `z`. -/
def stableHomologyExtension (n : ℤ) :
    StableExtensionOver 𝒜 ((stableHomologyOver 𝒜 C A).h n) :=
  .ofStable (fun _ _ z ↦ AddCommGrpCat.ofHom (GradedStableClassesOver.stableMap A.smul_pt z n))
    (fun z w ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦
      GradedStableClassesOver.stableMap_comp z w n x))
    fun f ↦ congrArg AddCommGrpCat.ofHom (GradedStableClassesOver.stableMap_ofMap (map f.hom) n)

/-- The homomorphism of a stable map `z` is the composition with `z`. -/
theorem onStable_stableHomologyExtension (n : ℤ) (X Y : C.FullSubcategory)
    (z : StableClassesOver 𝒜 X.obj.smul_pt Y.obj.smul_pt) :
    (stableHomologyExtension 𝒜 C A n).onStable X Y z =
      AddCommGrpCat.ofHom (GradedStableClassesOver.stableMap A.smul_pt z n) :=
  StableExtensionOver.onStable_ofStable _ _ _ X Y z

/-- **Stable equivariant homotopy is a functor on stable maps.** -/
def stemExtensionStableHomologyOver : (stableHomologyOver 𝒜 C A).StemExtension 𝒜 where
  ext := stableHomologyExtension 𝒜 C A
  stemMap_σ n X hX s := by
    have h1 := onStable_stableHomologyExtension 𝒜 C A n X X (stemHom 𝒜 X.obj.smul_pt s)
    have h2 := onStable_stableHomologyExtension 𝒜 C A (n + 1) ⟨_, hX⟩ ⟨_, hX⟩ (stemHom 𝒜 _ s)
    refine (congrArg (· ≫ _) h1).trans (Eq.trans ?_ (congrArg (_ ≫ ·) h2).symm)
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦
      GradedStableClassesOver.suspendRight_stableMap_stemHom s n x)

end Homotopy

/-! ### Stable homology theories -/

namespace StableHomologyTheoryOver

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type*} [AddCommGroup A] (T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A)

/-- The endomorphisms given by `ω₀ᴳ` for equal degrees. -/
theorem stemMap_eqToHom (hC : IsSuspensionStableOver 𝒜 C) {a b : A} (h : a = b)
    (X : C.FullSubcategory) (s : StableStemOver 𝒜) :
    (T.extension hC a).stemMap X s ≫ (eqToHom (congrArg T.h h)).app X =
      (eqToHom (congrArg T.h h)).app X ≫ (T.extension hC b).stemMap X s := by
  subst h
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- **The unstable theories `h_{a+n}`, `n ∈ ℤ`, in a stable equivariant homology theory** are
functors on stable maps. -/
def stemExtension (hC : IsSuspensionStableOver 𝒜 C)
    (hC' : ∀ X, C X → C ((suspension (TrivialRep G 1)).obj X)) (a : A) :
    (T.unstable a).StemExtension 𝒜 where
  ext n := T.extension hC (a + T.ι n)
  stemMap_σ n X hX s := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (T.stemMap_σ hC hC' (a + T.ι n) X s)).trans ((Category.assoc _ _ _).trans ?_))
    refine (congrArg (_ ≫ ·) (T.stemMap_eqToHom hC (by rw [map_add, add_assoc]) ⟨_, hX⟩ s)).trans ?_
    exact (Category.assoc _ _ _).symm

end StableHomologyTheoryOver

end TopComb
