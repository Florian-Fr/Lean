module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.LocalizationSuspension

/-!
# The exact triangle of the localization

Let `G` be a finite group, `h` an additive stable equivariant homology theory, `S` a class of
complex representations which is closed under direct sums, and `(E₁, E₂)` a pair of classifying
spaces for the family `𝔉_∞` of all subgroups and the family `𝔉_S` of the isotropy groups on the unit
spheres of the representations of `S`. The homology of `X` with the family `𝔉_S` is `h_a[𝔉_S](X) =
h_a(E₂⁺ ∧ X)`.

The canonical map `h_*(X) → S⁻¹h_*(X)` is part of the exact triangle

`… → h_{a+1}(X) → (S⁻¹h_*(X))_{a+1} → h_a[𝔉_S](X) → h_a(X) → (S⁻¹h_*(X))_a → …`

(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III.(3.12), p. 195):

* `StableHomologyTheory.localizationBoundary`: the homomorphism
  `(S⁻¹h_*(X))_{a+1} → h_a[𝔉_S](X)`, a natural transformation;
* `StableHomologyTheory.exact_proj_toLocalizedPiece`,
  `StableHomologyTheory.exact_toLocalizedPiece_boundary`,
  `StableHomologyTheory.exact_boundary_proj`: the exactness.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti

universe u v w

namespace TopComb

open PointedGSpace

namespace StableHomologyTheory

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A] [DecidableEq A]
  {T : StableHomologyTheory.{u, u, w} C A} (hC : IsFamilyStable C)
  {S : AddSubmonoid (ComplexRepClass G)} {E : GTopPair G}
  (hcof : IsGCofibration G (E.sub : Set E.carrier)) (hE : IsFamilyPair univ (eulerFamily S) E)
  (hT : T.IsAdditive) (e : E.carrier) (he : ∀ g : G, g • e = e)

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] [DecidableEq A] in
variable (T) in
/-- The suspension isomorphism `σ : h_a(X) ≅ h_{a+1}(S¹ ∧ X)`. -/
def lineEquiv (hL : ∀ X, C X → C ((suspension (TrivialRep G 1)).obj X)) (X : C.FullSubcategory)
    (a : A) : (T.h a).obj X ≃+ (T.h (a + T.ι 1)).obj ⟨_, hL _ X.property⟩ :=
  AddEquiv.ofBijective (T.σ a X (hL _ X.property)).hom
    (have := T.isIso_σ a X (hL _ X.property); ConcreteCategory.bijective_of_isIso _)

/-- **The boundary map `(S⁻¹h_*(X))_{a+1} → h_a[𝔉_S](X)`** (T. tom Dieck, *Transformation Groups*,
III.(3.12), p. 195): the composite
`(S⁻¹h_*(X))_{a+1} ≅ h_{a+1}(E ∧ X) → h_{a+1}(S¹ ∧ E₂⁺ ∧ X) ≅ h_a(E₂⁺ ∧ X)`. -/
def localizationBoundary (X : C.FullSubcategory) (a : A) :
    T.localizedPiece hC.suspension S X (a + T.ι 1) →+ (T.h a).obj (hC.halfObj E.sub X) :=
  (T.lineEquiv hC.line (hC.halfObj E.sub X) a).symm.toAddMonoidHom.comp
    (((T.h _).map (familyBoundaryHom hC hcof hE X)).hom.comp
      (localizationFamilyEquiv hC hcof hE hT e he X (a + T.ι 1)).toAddMonoidHom)

theorem σ_localizationBoundary (X : C.FullSubcategory) (a : A) (z) :
    T.σ a (hC.halfObj E.sub X) (hC.lineObj _).property
        (localizationBoundary hC hcof hE hT e he X a z) =
      (T.h _).map (familyBoundaryHom hC hcof hE X)
        (localizationFamilyEquiv hC hcof hE hT e he X _ z) :=
  (T.lineEquiv hC.line (hC.halfObj E.sub X) a).apply_symm_apply _

include hcof hE hT e he in
/-- **Exactness of `h_a[𝔉_S](X) → h_a(X) → (S⁻¹h_*(X))_a`.** -/
theorem exact_proj_toLocalizedPiece (X : C.FullSubcategory) (a : A) :
    Function.Exact ((T.h a).map (projHom hC E.sub X))
      (T.toLocalizedPiece hC.suspension S X a) := fun x ↦ by
  refine Iff.trans ?_ (T.exact_proj_point hC hcof hE e he X a x)
  rw [← localizationFamilyEquiv_toLocalizedPiece hC hcof hE hT e he]
  exact (EmbeddingLike.map_eq_zero_iff (f := localizationFamilyEquiv hC hcof hE hT e he X a)).symm

/-- **Exactness of `h_{a+1}(X) → (S⁻¹h_*(X))_{a+1} → h_a[𝔉_S](X)`.** -/
theorem exact_toLocalizedPiece_boundary (X : C.FullSubcategory) (a : A) :
    Function.Exact (T.toLocalizedPiece hC.suspension S X (a + T.ι 1))
      (localizationBoundary hC hcof hE hT e he X a) := fun z ↦ by
  let θ := localizationFamilyEquiv hC hcof hE hT e he X (a + T.ι 1)
  have h1 : localizationBoundary hC hcof hE hT e he X a z = 0 ↔
      (T.h _).map (familyBoundaryHom hC hcof hE X) (θ z) = 0 :=
    EmbeddingLike.map_eq_zero_iff (f := (T.lineEquiv hC.line (hC.halfObj E.sub X) a).symm)
  rw [h1, T.exact_point_familyBoundary hC hcof hE e he X (a + T.ι 1) (θ z)]
  refine exists_congr fun x ↦ ?_
  rw [← localizationFamilyEquiv_toLocalizedPiece hC hcof hE hT e he]
  exact θ.injective.eq_iff

/-- **Exactness of `(S⁻¹h_*(X))_{a+1} → h_a[𝔉_S](X) → h_a(X)`.** -/
theorem exact_boundary_proj (X : C.FullSubcategory) (a : A) :
    Function.Exact (localizationBoundary hC hcof hE hT e he X a)
      ((T.h a).map (projHom hC E.sub X)) := fun w ↦ by
  let σ₁ := T.lineEquiv hC.line (hC.halfObj E.sub X) a
  let σ₂ := T.lineEquiv hC.line X a
  have h1 : σ₂ ((T.h a).map (projHom hC E.sub X) w) =
      (T.h _).map (lineHom hC (projHom hC E.sub X)) (σ₁ w) :=
    ConcreteCategory.congr_hom (T.σ_naturality a (projHom hC E.sub X) (hC.lineObj _).property
      (hC.lineObj X).property) w
  rw [← EmbeddingLike.map_eq_zero_iff (f := σ₂), h1,
    T.exact_familyBoundary_lineProj hC hcof hE X (a + T.ι 1) (σ₁ w)]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := (localizationFamilyEquiv hC hcof hE hT e he X (a + T.ι 1)).surjective y
    exact ⟨z, σ₁.injective ((σ_localizationBoundary hC hcof hE hT e he X a z).trans hy)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, (σ_localizationBoundary hC hcof hE hT e he X a z).symm⟩

/-- **The boundary map is natural in `X`.** -/
theorem localizationBoundary_naturality {X Y : C.FullSubcategory} (f : X ⟶ Y) (a : A) (z) :
    localizationBoundary hC hcof hE hT e he Y a
        (T.localizedPieceMap hC.suspension S f (a + T.ι 1) z) =
      (T.h a).map (smashHom hC (isGCofibration_bot G) f : hC.halfObj E.sub X ⟶ hC.halfObj E.sub Y)
        (localizationBoundary hC hcof hE hT e he X a z) := by
  refine (T.lineEquiv hC.line (hC.halfObj E.sub Y) a).injective ?_
  refine (σ_localizationBoundary hC hcof hE hT e he Y a _).trans ?_
  rw [localizationFamilyEquiv_naturality, ← map_comp_apply]
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (T.σ_naturality a
    (smashHom hC (isGCofibration_bot G) f : hC.halfObj E.sub X ⟶ hC.halfObj E.sub Y)
    (hC.lineObj _).property (hC.lineObj _).property) _).symm
  refine Eq.trans ?_ (congrArg _ (σ_localizationBoundary hC hcof hE hT e he X a z)).symm
  refine Eq.trans ?_ (T.map_comp_apply _ _ _ _)
  exact congrArg (fun f ↦ (T.h _).map f _)
    (ObjectProperty.hom_ext _ (familyBoundary_naturality hE f.hom))

end StableHomologyTheory

end TopComb
