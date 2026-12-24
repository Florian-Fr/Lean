module

public import TopComb.EquivariantHomotopy.AdmissibleStable.CountableClasses
public import TopComb.EquivariantHomotopy.LocalizationFamilies.LocalizationIso
public import TopComb.EquivariantHomotopy.LocalizationLie.LocalPairs

/-!
# The localization as homology with families, for compact Lie groups

Let `G` be a compact Lie group, `𝒜` a class of complex representations of `G`, `h` an additive
stable equivariant homology theory over `𝒜`, `S` a class of continuous representations which belong
to `𝒜`, closed under direct sums, and `E = (E₁, E₂)` a pair of classifying spaces for the family
`𝔉_∞` of all subgroups and the family `𝔉_S` of the isotropy groups on the unit spheres of the
representations of `S`. The groups `h_a[𝔉_∞, 𝔉_S](X) = h_a(E ∧ X)` are the homology groups of `X`
with these families. There are natural isomorphisms

`(S⁻¹h_*(X))_a ≅ h_a[𝔉_∞, 𝔉_S](X)`

(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III.(3.11), p. 194), given by the maps
`h_a(X) → h_a(E ∧ X)`, `x ↦ e ∧ x`, for a fixed point `e` of `E₁`
(`TopComb.StableHomologyTheoryOver.localizationFamilyEquiv`), and they are determined by the
compatibility with these maps and the Euler classes
(`TopComb.StableHomologyTheoryOver.localizationFamilyEquiv_unique`).

* `AdmissibleReps.countable_continuous_of_isLieGroup`: a compact Lie group has only countably many
  continuous complex representations up to isomorphism.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti

universe u v w

namespace TopComb

open PointedGSpace AdmissibleReps IsConeExact IsFamilyStable
open StableHomologyTheory (pointHom projHom familyBoundaryHom smashHom)

/-- **The set of isomorphism classes of continuous complex representations of a compact Lie group is
countable.** -/
theorem AdmissibleReps.countable_continuous_of_isLieGroup {G : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ((continuous G).toAddSubmonoid : Set (ComplexRepClass G)).Countable := by
  obtain ⟨-, d, cs, -⟩ := hG
  exact countable_continuous_of_chartedSpace G (EuclideanSpace ℝ (Fin d))

namespace StableHomologyTheoryOver

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  [DecidableEq A] (T : StableHomologyTheoryOver.{u, u, w} 𝒜 C A)
  {S : AddSubmonoid (ComplexRepClass G)} (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hSA : S ≤ 𝒜.toAddSubmonoid) (hSc : S ≤ (AdmissibleReps.continuous G).toAddSubmonoid)
  (hC : IsFamilyStable C) {E : GTopPair G}
  (hcof : IsGCofibration G (E.sub : Set E.carrier)) (hE : IsFamilyPair univ (eulerFamily S) E)

include hG hSA hSc in
/-- For the space `E₂` of a pair of classifying spaces the localization of `h_*(E₂⁺ ∧ X)` is
zero. -/
theorem isEulerAcyclic_sub (hT : T.IsAdditive) (hE : IsFamilyPair univ (eulerFamily S) E)
    (X : C.FullSubcategory) :
    T.IsEulerAcyclic hC.suspension S (hC.halfObj E.sub X) :=
  .of_isFamilyNumerable hC hT hSA hSc ((countable_continuous_of_isLieGroup hG).mono hSc)
    hE.sub.isFamilyNumerable X

variable {T} in
include hG hSA hSc hE in
/-- **The map `X → E ∧ X`, `x ↦ e ∧ x`, induces isomorphisms of the localizations.** -/
theorem bijective_localizedPieceMap_pointHom (hT : T.IsAdditive) (e : E.carrier)
    (he : ∀ g : G, g • e = e) (X : C.FullSubcategory) (a : A) :
    Function.Bijective (T.localizedPieceMap hC.suspension S (pointHom hC hcof e he X) a) := by
  have h0 := T.isEulerAcyclic_sub hG hSA hSc hC hT hE X
  have h1 : T.IsEulerAcyclic hC.suspension S (hC.lineObj (hC.halfObj E.sub X)) :=
    h0.line hC.suspension _ fun V ↦ hC.line _ (hC.suspension V _ (hC.halfObj E.sub X).property)
  refine bijective_localizedPieceMap hC.suspension _ (fun a x hx ↦ ?_) (fun a y ↦ ?_) a
  · obtain ⟨z, rfl⟩ := ((T.isConeExact a).exact_proj_point hC hcof hE e he X x).1 hx
    exact map_mem_eulerTorsion hC.suspension _ (h0 a z)
  · obtain ⟨V, hV, hVS, hy⟩ := (T.toLocalized_eq_zero_iff hC.suspension _ a _).1
      (h1 a ((T.h a).map (familyBoundaryHom hC hcof hE X) y))
    refine ⟨V, hV, hVS, ((T.isConeExact _).exact_point_familyBoundary hC hcof hE e he X _).1 ?_⟩
    exact (ConcreteCategory.congr_hom (T.eulerMap_naturality hC.suspension hV a
      (familyBoundaryHom hC hcof hE X)) y).symm.trans hy

variable {T} in
include hG hSc hE in
/-- **The map `h_a(E ∧ X) → (S⁻¹h_*(E ∧ X))_a` is an isomorphism.** -/
theorem bijective_toLocalizedPiece_smashObj (X : C.FullSubcategory) (a : A) :
    Function.Bijective (T.toLocalizedPiece hC.suspension S (hC.smashObj E hcof X) a) :=
  toLocalizedPiece_bijective hC.suspension _
    (fun V hV hVS ↦
      have := mem_continuous_iff.1 (hSc hVS)
      T.bijective_euler_relSmash V hC hG hcof hE hV hVS X) a

variable {T}
variable (hT : T.IsAdditive) (e : E.carrier) (he : ∀ g : G, g • e = e)

/-- **The isomorphism `(S⁻¹h_*(X))_a ≅ h_a[𝔉_∞, 𝔉_S](X)`** (T. tom Dieck, *Transformation Groups*,
III.(3.11), p. 194), where `E = (E₁, E₂)` is a pair of classifying spaces for the families `𝔉_∞` and
`𝔉_S`, the right hand side is the group `h_a(E ∧ X)`, and `e` is a fixed point of `E₁`. -/
def localizationFamilyEquiv (X : C.FullSubcategory) (a : A) :
    T.localizedPiece hC.suspension S X a ≃+ (T.h a).obj (hC.smashObj E hcof X) :=
  (AddEquiv.ofBijective _ (bijective_localizedPieceMap_pointHom hG hSA hSc hC hcof hE hT e he X
    a)).trans
    (AddEquiv.ofBijective _ (bijective_toLocalizedPiece_smashObj hG hSc hC hcof hE X a)).symm

/-- The characterization of the isomorphism: the element `θ(z)` is mapped to `e_*(z)` in the
localization of `h_*(E ∧ X)`. -/
theorem toLocalizedPiece_localizationFamilyEquiv (X : C.FullSubcategory) (a : A) (z) :
    T.toLocalizedPiece hC.suspension S _ a
      (localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he X a z) =
        T.localizedPieceMap hC.suspension S (pointHom hC hcof e he X) a z :=
  (AddEquiv.ofBijective _ (bijective_toLocalizedPiece_smashObj hG hSc hC hcof hE X
    a)).apply_symm_apply _

/-- **Compatibility with the canonical maps**: the composite `h_a(X) → (S⁻¹h_*(X))_a → h_a(E ∧ X)`
is the map induced by `x ↦ e ∧ x`. -/
theorem localizationFamilyEquiv_toLocalizedPiece (X : C.FullSubcategory) (a : A)
    (x : (T.h a).obj X) :
    localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he X a (T.toLocalizedPiece hC.suspension S X
      a x) =
      (T.h a).map (pointHom hC hcof e he X) x := by
  refine (bijective_toLocalizedPiece_smashObj hG hSc hC hcof hE X a).1 ?_
  rw [toLocalizedPiece_localizationFamilyEquiv, localizedPieceMap_toLocalizedPiece]

/-- **The isomorphisms `(S⁻¹h_*(X))_a ≅ h_a(E ∧ X)` are natural in `X`.** -/
theorem localizationFamilyEquiv_naturality {X Y : C.FullSubcategory} (f : X ⟶ Y) (a : A) (z) :
    localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he Y a (T.localizedPieceMap hC.suspension S f
      a z) =
      (T.h a).map (smashHom hC hcof f) (localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he X a
        z) := by
  refine (bijective_toLocalizedPiece_smashObj hG hSc hC hcof hE Y a).1 ?_
  rw [toLocalizedPiece_localizationFamilyEquiv, ← localizedPieceMap_toLocalizedPiece,
    toLocalizedPiece_localizationFamilyEquiv, ← localizedPieceMap_comp, ← localizedPieceMap_comp]
  exact congrArg (fun f ↦ T.localizedPieceMap hC.suspension S f a z)
    (ObjectProperty.hom_ext _ (RelSmash.point_naturality e he f.hom))

/-- The isomorphism does not depend on the fixed point `e`. -/
theorem localizationFamilyEquiv_congr {e e' : E.carrier} (he : ∀ g : G, g • e = e)
    (he' : ∀ g : G, g • e' = e') (X : C.FullSubcategory) (a : A) (z) :
    localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he X a z =
      localizationFamilyEquiv hG hSA hSc hC hcof hE hT e' he' X a z := by
  refine (bijective_toLocalizedPiece_smashObj hG hSc hC hcof hE X a).1 (Subtype.ext ?_)
  rw [toLocalizedPiece_localizationFamilyEquiv, toLocalizedPiece_localizationFamilyEquiv,
    coe_localizedPieceMap, coe_localizedPieceMap]
  exact LinearMap.congr_fun (T.localizedPush_congr hC.suspension S
    (RelSmash.point_homotopic hE.space he he' X.obj)) _

include hG hSA hSc hE in
/-- **Uniqueness**: the only homomorphism `S⁻¹h_*(X) → S⁻¹h_*(E ∧ X)` which commutes with the
multiplications by the Euler classes and is compatible with the maps `h_a(X) → h_a(E ∧ X)` is, under
the isomorphisms `h_a(E ∧ X) ≅ (S⁻¹h_*(E ∧ X))_a`, given by `localizationFamilyEquiv`. -/
theorem localizationFamilyEquiv_unique (X : C.FullSubcategory)
    (θ : T.Localized hC.suspension S X →ₗ[AddMonoidAlgebra ℤ 𝒜.toAddSubmonoid]
      T.Localized hC.suspension S (hC.smashObj E hcof X))
    (hθ : ∀ a (x : (T.h a).obj X), θ (T.toLocalized hC.suspension S X a x) =
      T.toLocalized hC.suspension S _ a ((T.h a).map (pointHom hC hcof e he X) x)) (a : A)
    (z : T.localizedPiece hC.suspension S X a) :
    θ z = T.toLocalized hC.suspension S _ a (localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he X
      a z) := by
  have h1 : θ = T.localizedPush hC.suspension S (pointHom hC hcof e he X) := by
    refine T.localized_hom_ext hC.suspension fun a x ↦ ?_
    refine (hθ a x).trans ((T.localizedPush_frac hC.suspension S _ _ 0).trans ?_).symm
    rw [T.push_of]
    rfl
  rw [h1]
  exact (congrArg Subtype.val
    (toLocalizedPiece_localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he X a z)).symm

end StableHomologyTheoryOver

end TopComb
