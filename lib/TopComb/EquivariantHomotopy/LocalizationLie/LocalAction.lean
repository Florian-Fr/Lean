module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.LocalAction
public import TopComb.EquivariantHomotopy.LocalizationLie.EulerTorsion

/-!
# Spaces on which the Euler classes act by isomorphisms, for theories over a class

Let `h` be a stable equivariant homology theory over the class `𝒜` of complex representations of
the group `G` and `S` a class of representations, closed under direct sums. As for finite groups
(`TopComb.EquivariantHomotopy.LocalizationFamilies.LocalAction`):

* `StableHomologyTheoryOver.euler_susp`, `StableHomologyTheoryOver.euler_lineSusp`: multiplication
  by the Euler class of `V` commutes with the suspension isomorphisms
  `h_a(X) ≅ h_{a+W}(S^W ∧ X)` and `h_a(X) ≅ h_{a+1}(S¹ ∧ X)`;
* `StableHomologyTheoryOver.bijective_euler_of_retraction`: if the zero section `X → S^V ∧ X` has a
  left inverse up to homotopy, then multiplication by the Euler class of `V` is an isomorphism;
* `StableHomologyTheoryOver.toLocalizedPiece_bijective`: if the Euler classes of the
  representations of `S` act on `h_*(X)` by isomorphisms, then `h_a(X) → (S⁻¹h_*(X))_a` is an
  isomorphism;
* `StableHomologyTheoryOver.bijective_localizedPieceMap`: a criterion for a map `X → Y` to induce
  isomorphisms `(S⁻¹h_*(X))_a → (S⁻¹h_*(Y))_a`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti

universe u v w

namespace TopComb

open PointedGSpace AdmissibleReps IsConeExact
open StableHomologyTheory (swapEquiv suspHom_zeroHom_comp
  suspension_zeroSection_comp_suspensionTwist)

namespace StableHomologyTheoryOver

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type*} [AddCommGroup A] [DecidableEq A] (T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A)
  (hC : IsSuspensionStable C)

/-- For the bijections `σ^V σ^W` the comparison map `S^V ∧ S^W ∧ X → S^{V ⊕ W} ∧ X` is
injective in homology. -/
theorem push_prodHom_injective {V W : ComplexRep G} (hV : V ∈ 𝒜) (hW : W ∈ 𝒜)
    (X : C.FullSubcategory) :
    Function.Injective (T.push (prodHom hC V W X)) := by
  have h1 : T.push (prodHom hC V W X) ∘ (T.susp hC hV _ ∘ T.susp hC hW X) =
      T.susp hC (prod_mem hV hW) X := funext (T.susp_prod hC hV hW X)
  have h2 : Function.Bijective (T.susp hC hV _ ∘ T.susp hC hW X) :=
    (T.susp_bijective hC hV _).comp (T.susp_bijective hC hW X)
  exact ((Function.Bijective.of_comp_iff _ h2).1 (h1 ▸ T.susp_bijective hC (prod_mem hV hW) X)).1

/-- **Multiplication by the Euler class of `V` commutes with the suspension isomorphisms `σ^W`.** -/
theorem euler_susp {V W : ComplexRep G} (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (X : C.FullSubcategory) (x) :
    T.euler hC hV (hC.obj W X) (T.susp hC hW X x) = T.susp hC hW X (T.euler hC hV X x) := by
  refine T.susp_injective hC hV _ (T.push_prodHom_injective hC hV hW X ?_)
  rw [susp_euler, T.susp_prod hC hV hW, ← T.susp_congr hC (prod_mem hW hV) (prod_mem hV hW)
    (swapEquiv W V) (fun _ _ ↦ rfl), ← T.susp_prod hC hW hV,
    susp_euler, susp_naturality, ← push_comp, ← push_comp, ← push_comp, suspHom_zeroHom_comp]

/-- The suspension isomorphisms `σ^W` commute with the operators given by the Euler classes. -/
theorem susp_op {W : ComplexRep G} (hW : W ∈ 𝒜) (X : C.FullSubcategory) (n : 𝒜.toAddSubmonoid) (x) :
    T.susp hC hW X ((T.eulerAction hC X).op n x) =
      (T.eulerAction hC (hC.obj W X)).op n (T.susp hC hW X x) := by
  obtain ⟨V, hV, rfl⟩ := exists_classMk_eq n
  rw [T.eulerAction_op hC X hV, T.eulerAction_op hC _ hV, euler_susp]

section Line

variable (hL : ∀ X, C X → C ((suspension (TrivialRep G 1)).obj X))

/-- The suspension isomorphism `σ : ⨁ h_a(X) → ⨁ h_a(S¹ ∧ X)`. -/
def lineSusp (X : C.FullSubcategory) : T.Total X →+ T.Total ⟨_, hL _ X.property⟩ :=
  shiftHom (· + T.ι 1) fun a ↦ (T.σ a X (hL _ X.property)).hom

/-- The suspension isomorphism on the summand of degree `a`. -/
theorem lineSusp_of (X : C.FullSubcategory) (a : A) (x : (T.h a).obj X) :
    T.lineSusp hL X (.of _ a x) = .of (fun a ↦ (T.h a).obj ⟨_, hL _ X.property⟩) _
      (T.σ a X (hL _ X.property) x) := shiftHom_of _ _ _ _

/-- The suspension isomorphism is an isomorphism. -/
theorem lineSusp_bijective (X : C.FullSubcategory) : Function.Bijective (T.lineSusp hL X) := by
  have hb : ∀ a, Function.Bijective (T.σ a X (hL _ X.property)) := fun a ↦ by
    have := T.isIso_σ a X (hL _ X.property)
    exact ConcreteCategory.bijective_of_isIso _
  refine ⟨shiftHom_injective (add_injective _) _ fun a ↦ (hb a).1, fun y ↦ ?_⟩
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of b y =>
    obtain ⟨a, rfl⟩ : ∃ a, b = a + T.ι 1 := ⟨b - T.ι 1, (sub_add_cancel _ _).symm⟩
    obtain ⟨x, rfl⟩ := (hb a).2 y
    exact ⟨_, T.lineSusp_of hL X a x⟩
  | add y y' h h' =>
    obtain ⟨x, rfl⟩ := h
    obtain ⟨x', rfl⟩ := h'
    exact ⟨x + x', map_add _ _ _⟩

/-- The suspension isomorphism is natural. -/
theorem lineSusp_naturality {X Y : C.FullSubcategory} (f : X ⟶ Y) (x) :
    T.lineSusp hL Y (T.push f x) = T.push (ObjectProperty.homMk
      ((suspension (TrivialRep G 1)).map f.hom)) (T.lineSusp hL X x) := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (f := (T.lineSusp hL Y).comp (T.push f))
    (g := (T.push _).comp (T.lineSusp hL X)) fun a x ↦ ?_) x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, push_of, lineSusp_of, lineSusp_of, push_of]
  exact congrArg _ (ConcreteCategory.congr_hom (T.σ_naturality a f _ _) x)

/-- The two suspension isomorphisms commute up to the exchange `S¹ ∧ S^V ∧ X → S^V ∧ S¹ ∧ X`. -/
theorem susp_lineSusp {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) (x) :
    T.susp hC hV _ (T.lineSusp hL X x) = T.push (ObjectProperty.homMk (suspensionTwist V X.obj))
      (T.lineSusp hL (hC.obj V X) (T.susp hC hV X x)) := by
  refine DFunLike.congr_fun (DirectSum.addHom_ext (f := (T.susp hC hV _).comp (T.lineSusp hL X))
    (g := (T.push _).comp ((T.lineSusp hL _).comp (T.susp hC hV X))) fun a x ↦ ?_) x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, susp_of,
    lineSusp_of, susp_of, lineSusp_of, push_of]
  have h := ConcreteCategory.congr_hom (T.σRep_twist V hV a X (hL _ X.property)
    (hC.obj V ⟨_, hL _ X.property⟩).property (hC.obj V X).property
    (hL _ (hC.obj V X).property)) x
  refine (congrArg _ h).trans ?_
  exact of_eqToHom_app T.h (add_right_comm _ _ _) _ _ _

/-- **Multiplication by the Euler class of `V` commutes with the suspension isomorphism `σ`.** -/
theorem euler_lineSusp {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) (x) :
    T.euler hC hV _ (T.lineSusp hL X x) = T.lineSusp hL X (T.euler hC hV X x) := by
  refine T.susp_injective hC hV _ ?_
  rw [susp_euler, susp_lineSusp, susp_euler, lineSusp_naturality, ← push_comp]
  exact congrArg (fun f ↦ T.push f _) (ObjectProperty.hom_ext _
    (suspension_zeroSection_comp_suspensionTwist V X.obj).symm)

/-- The suspension isomorphism `σ` commutes with the operators given by the Euler classes. -/
theorem lineSusp_op (X : C.FullSubcategory) (n : 𝒜.toAddSubmonoid) (x) :
    T.lineSusp hL X ((T.eulerAction hC X).op n x) =
      (T.eulerAction hC ⟨_, hL _ X.property⟩).op n (T.lineSusp hL X x) := by
  obtain ⟨V, hV, rfl⟩ := exists_classMk_eq n
  rw [T.eulerAction_op hC X hV, T.eulerAction_op hC _ hV, euler_lineSusp]

end Line

variable {T} in
/-- If the zero section `X → S^V ∧ X` has a left inverse up to homotopy, then multiplication by the
Euler class of `V` is an isomorphism on `h_*(X)`. -/
theorem bijective_euler_of_retraction {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory)
    (r : hC.obj V X ⟶ X) (hr : Homotopic (zeroHom hC V X ≫ r).hom (𝟙 X.obj)) :
    Function.Bijective (T.euler hC hV X) := by
  have h1 : ∀ x, T.push r (T.push (zeroHom hC V X) x) = x := fun x ↦ by
    rw [← push_comp, T.push_congr (f := zeroHom hC V X ≫ r) (g := 𝟙 X) hr, push_id]
  refine Function.bijective_iff_has_inverse.2 ⟨fun x ↦ T.push r (T.susp hC hV X x), fun x ↦ ?_,
    fun x ↦ ?_⟩
  · change T.push r (T.susp hC hV X (T.euler hC hV X x)) = x
    rw [susp_euler, h1]
  · change T.euler hC hV X (T.push r (T.susp hC hV X x)) = x
    rw [euler_naturality, euler_susp, susp_euler, h1]

variable (S : AddSubmonoid (ComplexRepClass G))

variable {S} in
/-- Two homomorphisms of the localizations which commute with the Euler classes are equal if they
agree on the images of the groups `h_a(X)`. -/
theorem localized_hom_ext {X Y : C.FullSubcategory}
    {θ θ' : T.Localized hC S X →ₗ[AddMonoidAlgebra ℤ 𝒜.toAddSubmonoid] T.Localized hC S Y}
    (h : ∀ a (x : (T.h a).obj X), θ (T.toLocalized hC S X a x) = θ' (T.toLocalized hC S X a x)) :
    θ = θ' := by
  let F (θ : T.Localized hC S X →ₗ[AddMonoidAlgebra ℤ 𝒜.toAddSubmonoid] T.Localized hC S Y) :
      T.Total X →+ T.Localized hC S Y :=
    { toFun := fun x ↦ θ ((T.eulerAction hC X).frac x 0)
      map_zero' := by rw [GradedMonoidAction.frac_zero, map_zero]
      map_add' := fun x y ↦ by rw [GradedMonoidAction.frac_add, map_add] }
  have h1 : F θ = F θ' := DirectSum.addHom_ext fun a x ↦ h a x
  exact IsLocalizedModule.ext (GradedMonoidAction.denominators (S.within 𝒜))
    (LocalizedModule.mkLinearMap _ (T.eulerAction hC X).Total)
    (IsLocalizedModule.map_units (LocalizedModule.mkLinearMap _ (T.eulerAction hC Y).Total))
    (LinearMap.ext fun x ↦ DFunLike.congr_fun h1 x)

/-- The canonical map `h_a(X) → (S⁻¹h_*(X))_a`, `x ↦ x / 1`. -/
def toLocalizedPiece (X : C.FullSubcategory) (a : A) :
    (T.h a).obj X →+ T.localizedPiece hC S X a :=
  (T.toLocalized hC S X a).codRestrict _ (T.toLocalized_mem hC S X a)

/-- The canonical map to the group of degree `a` as a map to the localization. -/
theorem coe_toLocalizedPiece (X : C.FullSubcategory) (a : A) (x : (T.h a).obj X) :
    (T.toLocalizedPiece hC S X a x : T.Localized hC S X) = T.toLocalized hC S X a x := rfl

variable {T S}

/-- **If the Euler classes of the representations of `S` act on `h_*(X)` by isomorphisms, then
`h_a(X) → (S⁻¹h_*(X))_a` is an isomorphism for each `a`.** -/
theorem toLocalizedPiece_bijective (X : C.FullSubcategory)
    (h : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜), ComplexRepClass.mk V ∈ S →
      Function.Bijective (T.euler hC hV X))
    (a : A) : Function.Bijective (T.toLocalizedPiece hC S X a) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨V, hV, hVS, hx⟩ := (T.toLocalized_eq_zero_iff hC X a x).1 (congrArg Subtype.val hx)
    refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj X) a ((h V hV hVS).1 ?_)
    rw [euler_of, hx, map_zero, map_zero, map_zero]
  · rintro ⟨-, ⟨s, hs⟩, y, rfl⟩
    obtain ⟨V, hV, rfl⟩ := exists_classMk_eq s
    obtain ⟨x, hx⟩ := (h V hV hs).2 (.of (fun a ↦ (T.h a).obj X) _ y)
    have h1 := (T.eulerAction hC X).of_op_apply (classMk hV) x a
    rw [show (T.eulerAction hC X).op (classMk hV) x = _ from
      (T.eulerAction_op hC X hV x).trans hx, DirectSum.of_eq_same] at h1
    refine ⟨x a, Subtype.ext ?_⟩
    change (T.eulerAction hC X).frac (.of _ a (x a)) 0 =
      (T.eulerAction hC X).frac (.of _ _ y) ⟨classMk hV, hs⟩
    rw [h1]
    exact ((T.eulerAction hC X).frac_op _ 0 ⟨classMk hV, hs⟩ (zero_add _).symm).symm

variable (T S)

/-- The map `f_* : (S⁻¹h_*(X))_a → (S⁻¹h_*(Y))_a` of a pointed `G`-map `f : X → Y`. -/
def localizedPieceMap {X Y : C.FullSubcategory} (f : X ⟶ Y) (a : A) :
    T.localizedPiece hC S X a →+ T.localizedPiece hC S Y a :=
  (T.eulerAction hC X).pieceMap (S.within 𝒜) (β := T.eulerAction hC Y) (T.push f) (T.push_op hC f)
    rfl
    (T.exists_push_of f) a

/-- The map of the groups of degree `a` is the restriction of the map of the localizations. -/
theorem coe_localizedPieceMap {X Y : C.FullSubcategory} (f : X ⟶ Y) (a : A)
    (z : T.localizedPiece hC S X a) :
    (T.localizedPieceMap hC S f a z : T.Localized hC S Y) = T.localizedPush hC S f z := rfl

/-- The identity induces the identity. -/
theorem localizedPieceMap_id (X : C.FullSubcategory) (a : A) (z) :
    T.localizedPieceMap hC S (𝟙 X) a z = z := Subtype.ext (T.localizedPush_id hC S X z)

/-- Functoriality: `(g f)_* = g_* f_*` on the groups of degree `a`. -/
theorem localizedPieceMap_comp {X Y Z : C.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z) (a : A) (z) :
    T.localizedPieceMap hC S (f ≫ g) a z =
      T.localizedPieceMap hC S g a (T.localizedPieceMap hC S f a z) :=
  Subtype.ext (T.localizedPush_comp hC S f g z)

/-- The map `h_a(X) → (S⁻¹h_*(X))_a` is natural. -/
theorem localizedPieceMap_toLocalizedPiece {X Y : C.FullSubcategory} (f : X ⟶ Y) (a : A)
    (x : (T.h a).obj X) : T.localizedPieceMap hC S f a (T.toLocalizedPiece hC S X a x) =
      T.toLocalizedPiece hC S Y a ((T.h a).map f x) := by
  refine Subtype.ext ((T.localizedPush_frac hC S f _ 0).trans ?_)
  rw [T.push_of]
  rfl

variable {T S}

/-- **A criterion for isomorphisms of the localizations.** Let `f : X → Y` be such that for all `a`
each element of the kernel of `h_a(X) → h_a(Y)` is annihilated by an Euler class of `S`, and
for each `y ∈ h_a(Y)` there is an Euler class of `S` which maps `y` to the image of `f`. Then `f`
induces isomorphisms `(S⁻¹h_*(X))_a ≅ (S⁻¹h_*(Y))_a`. -/
theorem bijective_localizedPieceMap {X Y : C.FullSubcategory} (f : X ⟶ Y)
    (hker : ∀ (a : A) (x : (T.h a).obj X), (T.h a).map f x = 0 → x ∈ T.eulerTorsion hC S X a)
    (hcok : ∀ (a : A) (y : (T.h a).obj Y), ∃ (V : ComplexRep G) (hV : V ∈ 𝒜),
      ComplexRepClass.mk V ∈ S ∧ ∃ x,
      (T.h (a - T.ρ (classOf hV))).map f x = T.eulerMap hC hV a Y y) (a : A) :
    Function.Bijective (T.localizedPieceMap hC S f a) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨-, s, x, rfl⟩ hz
    have h1 : (T.eulerAction hC Y).frac (T.push f (.of _ _ x)) s = 0 :=
      (T.localizedPush_frac hC S f _ s).symm.trans (congrArg Subtype.val hz)
    obtain ⟨t, ht⟩ := (GradedMonoidAction.frac_eq_zero_iff _).1 h1
    obtain ⟨b, x', hx'⟩ := exists_op_of hC X (t : 𝒜.toAddSubmonoid) _ x
    have h2 : (T.h b).map f x' = 0 := by
      refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj Y) b ?_
      rw [map_zero, ← T.push_of, ← hx', T.push_op, ht]
    obtain ⟨t', ht'⟩ := (mem_eulerTorsion_iff_op hC).1 (hker b x' h2)
    refine Subtype.ext ((GradedMonoidAction.frac_eq_zero_iff _).2 ⟨t' + t, ?_⟩)
    rw [AddSubmonoid.coe_add, GradedMonoidAction.op_add, hx', ht']
  · rintro ⟨-, ⟨s, hs⟩, y, rfl⟩
    obtain ⟨V, hV, hVS, x, hx⟩ := hcok _ y
    have h1 : T.push f (.of _ _ x) = (T.eulerAction hC Y).op (classMk hV) (.of _ _ y) := by
      rw [T.push_of, hx, eulerAction_op, euler_of]
    refine ⟨⟨(T.eulerAction hC X).frac (.of _ _ x) ⟨s + classMk hV, (S.within 𝒜).add_mem hs hVS⟩,
      (T.eulerAction hC X).frac_of_mem_piece _ ?_ x⟩, Subtype.ext ?_⟩
    · change _ = a + (T.eulerAction hC X).deg (s + classMk hV)
      rw [map_add, ← add_assoc]
      exact (sub_eq_add_neg _ _).trans
        (congrArg (fun b ↦ _ + -T.ρ b) (classHom_classMk hV).symm)
    · refine (T.localizedPush_frac hC S f _ _).trans ?_
      rw [h1]
      exact (T.eulerAction hC Y).frac_op _ ⟨s, hs⟩ ⟨s + classMk hV, (S.within 𝒜).add_mem hs hVS⟩ rfl

end StableHomologyTheoryOver

end TopComb
