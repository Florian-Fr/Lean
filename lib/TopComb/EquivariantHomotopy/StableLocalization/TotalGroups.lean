module

public import TopComb.EquivariantHomotopy.StableLocalization.GradedLocalization
public import TopComb.EquivariantHomotopy.StableLocalization.RepresentationClasses
public import TopComb.EquivariantHomotopy.StableLocalization.ZeroSection

/-!
# Sums of graded groups and pointed spaces: preparations for the localization of stable theories

* `TopComb.shiftHom`: the homomorphism `⨁ M_a → ⨁ M'_a` given by homomorphisms `M_a → M'_{s(a)}`.
  Equations between suspension maps of stable theories, which hold up to the identification of
  equal degrees, are honest equations between homomorphisms of this type.
* `TopComb.GradedMonoidAction.ofRep`: the action of the monoid of isomorphism classes of
  representations on `⨁ M_a` given by operators `E(V)` with `E(U ⊕ V) = E(U) E(V)`.
* `TopComb.IsSuspensionStable`: a class of pointed `G`-spaces is closed under suspensions.
* `TopComb.PointedGSpace.zeroSphereProj`: the inverse `S⁰ ∧ X → X` of the zero section for the
  representation `0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set Topology
open scoped DirectSum

universe u v w

namespace TopComb

open PointedGSpace

/-! ### Homomorphisms which shift the degree -/

section Shift

variable {A : Type*} [DecidableEq A] {M M' : A → Type*} [∀ a, AddCommGroup (M a)]
  [∀ a, AddCommGroup (M' a)]

/-- The homomorphism `⨁ M_a → ⨁ M'_a` given by homomorphisms `φ_a : M_a → M'_{s(a)}`. -/
def shiftHom (s : A → A) (φ : ∀ a, M a →+ M' (s a)) : (⨁ a, M a) →+ ⨁ a, M' a :=
  DirectSum.toAddMonoid fun a ↦ (DirectSum.of M' (s a)).comp (φ a)

theorem shiftHom_of (s : A → A) (φ : ∀ a, M a →+ M' (s a)) (a : A) (x : M a) :
    shiftHom s φ (.of M a x) = .of M' (s a) (φ a x) := DirectSum.toAddMonoid_of _ _ _

theorem shiftHom_apply {s : A → A} (hs : Function.Injective s) (φ : ∀ a, M a →+ M' (s a))
    (x : ⨁ a, M a) (a : A) : shiftHom s φ x (s a) = φ a (x a) := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | of b x =>
    rw [shiftHom_of]
    by_cases h : a = b
    · subst h
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h, DirectSum.of_eq_of_ne _ _ _ fun h' ↦ h (hs h'), map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add]

theorem shiftHom_injective {s : A → A} (hs : Function.Injective s) (φ : ∀ a, M a →+ M' (s a))
    (hφ : ∀ a, Function.Injective (φ a)) : Function.Injective (shiftHom s φ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine DFinsupp.ext fun a ↦ hφ a ?_
  rw [← shiftHom_apply hs, hx]
  exact (map_zero _).symm

theorem shiftHom_surjective {s : A → A} (hs : Function.Surjective s) (φ : ∀ a, M a →+ M' (s a))
    (hφ : ∀ a, Function.Surjective (φ a)) : Function.Surjective (shiftHom s φ) := by
  intro y
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of b y =>
    obtain ⟨a, rfl⟩ := hs b
    obtain ⟨x, rfl⟩ := hφ a y
    exact ⟨_, shiftHom_of _ _ _ _⟩
  | add y y' h h' =>
    obtain ⟨x, rfl⟩ := h
    obtain ⟨x', rfl⟩ := h'
    exact ⟨x + x', map_add _ _ _⟩

end Shift

section DegreeCast

variable {A : Type*} {D : Type*} [Category D] (F : A → D ⥤ AddCommGrpCat.{w})

/-- The identification of equal degrees `a = b` disappears in the sum of the groups `F_a(X)`. -/
theorem of_eqToHom_app [DecidableEq A] {a b : A} (h : a = b) (h' : F a = F b) (X : D)
    (x : (F a).obj X) : DirectSum.of (fun a ↦ (F a).obj X) b ((eqToHom h').app X x) =
      DirectSum.of (fun a ↦ (F a).obj X) a x := by
  subst h
  rfl

/-- **The homomorphism `⨁ F_a(X) → ⨁ F_a(Y)` of a morphism `f : X → Y`.** -/
def mapHom [DecidableEq A] {X Y : D} (f : X ⟶ Y) :
    (⨁ a, (F a).obj X) →+ ⨁ a, (F a).obj Y :=
  shiftHom id fun a ↦ ((F a).map f).hom

variable [DecidableEq A]

theorem mapHom_of {X Y : D} (f : X ⟶ Y) (a : A) (x : (F a).obj X) :
    mapHom F f (.of (fun a ↦ (F a).obj X) a x) = .of (fun a ↦ (F a).obj Y) a ((F a).map f x) :=
  shiftHom_of _ _ _ _

theorem mapHom_id (X : D) (x) : mapHom F (𝟙 X) x = x := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (g := .id _) fun a x ↦ ?_) x
  rw [mapHom_of, (F a).map_id]
  rfl

theorem mapHom_comp {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    mapHom F (f ≫ g) x = mapHom F g (mapHom F f x) := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (g := (mapHom F g).comp (mapHom F f))
    fun a x ↦ ?_) x
  rw [mapHom_of, (F a).map_comp, AddMonoidHom.comp_apply, mapHom_of, mapHom_of]
  rfl

theorem mapHom_congr {X Y : D} {f g : X ⟶ Y} (h : ∀ a, (F a).map f = (F a).map g) :
    mapHom F f = mapHom F g := DirectSum.addHom_ext fun a x ↦ by rw [mapHom_of, mapHom_of, h]

end DegreeCast

/-! ### Actions of the monoid of representations -/

/-- **The action of the monoid of isomorphism classes of representations** on `⨁ M_a` given by
operators `E(V)` of degree `δ(V)` with `E(U ⊕ V) = E(U) E(V)` and `E(0) = 1`, which depend only on
the isomorphism class of `V`. -/
def GradedMonoidAction.ofRep {G : Type v} [Group G] {A : Type*} [AddCommGroup A] [DecidableEq A]
    {M : A → Type*} [∀ a, AddCommGroup (M a)] (E : ComplexRep G → AddMonoid.End (⨁ a, M a))
    (hcongr : ∀ U V, U.IsIsomorphic V → E U = E V) (hprod : ∀ U V, E (U.prod V) = E U * E V)
    (hzero : E (.zero G) = 1) (δ : ComplexRepClass G →+ A)
    (hδ : ∀ V a x, ∃ y : M (a + δ (.mk V)), E V (.of M a x) = .of M _ y) :
    GradedMonoidAction (ComplexRepClass G) M where
  deg := δ
  act :=
    { toFun := fun n ↦ Quotient.lift E hcongr n.toAdd
      map_one' := hzero
      map_mul' := fun m n ↦ by
        induction m using Multiplicative.rec with | _ m
        induction n using Multiplicative.rec with | _ n
        induction m using ComplexRepClass.induction with | _ U
        induction n using ComplexRepClass.induction with | _ V
        exact hprod U V }
  homogeneous n a x := by
    induction n using ComplexRepClass.induction with | _ V
    exact hδ V a x

/-! ### Classes of pointed `G`-spaces -/

variable {G : Type v} [Group G]

instance (V : ComplexRep G) : SMulCommClass G ℝ V :=
  ⟨fun g r v ↦ by rw [← Complex.coe_smul, ← Complex.coe_smul, smul_comm]⟩

/-- The class `C` of pointed `G`-spaces is closed under the suspensions `X ↦ S^V ∧ X` with complex
representations `V`. -/
def IsSuspensionStable (C : ObjectProperty (PointedGSpace.{u} G)) : Prop :=
  ∀ (V : ComplexRep G) (X : PointedGSpace.{u} G), C X → C ((suspension V).obj X)

theorem isSuspensionStable_top : IsSuspensionStable (⊤ : ObjectProperty (PointedGSpace.{u} G)) :=
  fun _ _ _ ↦ trivial

/-- The suspension `S^V ∧ X` as an object of the full subcategory `C`. -/
abbrev IsSuspensionStable.obj {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsSuspensionStable C)
    (V : ComplexRep G) (X : C.FullSubcategory) : C.FullSubcategory :=
  ⟨(suspension V).obj X.obj, hC V X.obj X.property⟩

namespace PointedGSpace

instance : Finite (OnePoint (ComplexRep.zero G)) := inferInstanceAs (Finite (Option PUnit))

/-- The projection `S⁰ ∧ X → X`, where `S⁰` is the sphere of the representation `0`. -/
def zeroSphereProj (X : PointedGSpace.{u} G) : (suspension (ComplexRep.zero G)).obj X ⟶ X :=
  Smash.desc _ X.smul_pt X.smul_pt (fun s x ↦ s.elim X.pt fun _ ↦ x)
    (continuous_prod_of_discrete_left.2 fun s ↦ by
      cases s using OnePoint.rec with
      | infty => exact continuous_const
      | coe s => exact continuous_id)
    (fun g s x ↦ by
      cases s using OnePoint.rec with
      | infty => exact (X.smul_pt g).symm
      | coe s => rfl) (fun _ ↦ rfl) fun s ↦ by cases s using OnePoint.rec <;> rfl

theorem zeroSection_comp_zeroSphereProj (X : PointedGSpace.{u} G) :
    zeroSection (ComplexRep.zero G) X ≫ zeroSphereProj X = 𝟙 X :=
  Subtype.ext (EquivariantMap.ext fun _ ↦ rfl)

theorem zeroSphereProj_comp_zeroSection (X : PointedGSpace.{u} G) :
    zeroSphereProj X ≫ zeroSection (ComplexRep.zero G) X = 𝟙 _ := by
  refine Smash.map_ext fun s x ↦ ?_
  cases s using OnePoint.rec with
  | infty => exact (Smash.mk_right _).trans (Smash.mk_left _).symm
  | coe s =>
    exact congrArg (fun s : ComplexRep.zero G ↦ (Smash.mk (s : OnePoint (ComplexRep.zero G)) x :
      RepSuspension G (ComplexRep.zero G) X.smul_pt)) (Subsingleton.elim _ _)

/-- The one-point space. -/
def point (G : Type v) [Group G] : PointedGSpace.{u} G :=
  letI : MulAction G PUnit.{u + 1} :=
    { smul := fun _ _ ↦ PUnit.unit, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  ⟨PUnit.{u + 1}, PUnit.unit, fun _ ↦ rfl⟩

instance : Subsingleton (point.{u} G) := inferInstanceAs (Subsingleton PUnit)

/-- The cone of a map between one-point spaces is a one-point space. -/
theorem subsingleton_cone {X Y : PointedGSpace.{u} G} [Subsingleton X] [Subsingleton Y]
    (f : X ⟶ Y) : Subsingleton (cone f) := by
  have h : ∀ z : cone f, z = (cone f).pt := by
    intro z
    induction z using MappingCone.induction with
    | hcone x t =>
      obtain rfl := Subsingleton.elim x X.pt
      exact MappingCone.cone_pt X.smul_pt (map f) t
    | hincl y =>
      obtain rfl := Subsingleton.elim y Y.pt
      rfl
  exact ⟨fun z z' ↦ (h z).trans (h z').symm⟩

/-- Constant morphisms factor through the one-point space. -/
theorem constHom_comp_constHom (X Y Z : PointedGSpace.{u} G) :
    constHom X Y ≫ constHom Y Z = constHom X Z := Subtype.ext (EquivariantMap.ext fun _ ↦ rfl)

end PointedGSpace

/-- The class `C` contains the one-point spaces. -/
def ContainsPoints (C : ObjectProperty (PointedGSpace.{u} G)) : Prop :=
  ∀ X : PointedGSpace.{u} G, Subsingleton X → C X

end TopComb
