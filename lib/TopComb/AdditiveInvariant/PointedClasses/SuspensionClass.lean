module

public import TopComb.AdditiveInvariant.PointedClasses.FiniteTypeClass

/-!
# Simply connected objects of a class closed under suspension

Let `C` be a class of well-pointed `G`-spaces which contains the point and is closed under
suspension, and let `C₁` be the class of the objects `X` of `C` such that `X^H` is simply connected
for all closed subgroups `H`. Then `K(C₁) ≅ K(C)`, and a universal additive invariant for `C₁`
extends to one for `C` (T. tom Dieck, *Transformation Groups*, IV (1.34), Exercise 7, p. 240).
Compared with `ConeGroup.simplyConnectedEquiv` mapping cones of arbitrary maps are not needed, and
hence the theorem applies to classes of complexes: the suspension of a complex is a complex, but the
mapping cone of a map is one only for a cellular map.

* `IsSuspensionClass C`: `C` consists of well-pointed spaces, contains the point and suspensions;
* `ConeGroup.simplyConnectedSuspEquiv`: `K(C₁) ≅ K(C)`;
* `MappingConeInvariant.isUniversal_extendSusp`: the extension of universal invariants;
* `isSuspensionClass_isFiniteTypeGComplex`: the class `𝔄_G` satisfies the conditions.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

universe w

namespace TopComb

namespace PointedGSpace

variable {G : Type} [Group G]

/-- **A class of well-pointed `G`-spaces with suspensions**: it contains the point, and with `X` the
suspension `ΣX`. -/
structure IsSuspensionClass (C : ObjectProperty (PointedGSpace.{0} G)) : Prop where
  isWellPointed : ∀ X, C X → IsWellPointed X
  point : C (PointedGSpace.point G)
  susp : ∀ {X : PointedGSpace.{0} G}, C X → C (coneSusp.obj X)

theorem IsConeClass.isSuspensionClass {C : ObjectProperty (PointedGSpace.{0} G)}
    (hC : IsConeClass C) (hw : ∀ X, C X → IsWellPointed X) : IsSuspensionClass C :=
  ⟨hw, hC.point, hC.susp⟩

variable [TopologicalSpace G] {C : ObjectProperty (PointedGSpace.{0} G)}

/-- The class `C₁` is again closed under suspension. -/
theorem IsSuspensionClass.simplyConnectedPart (hC : IsSuspensionClass C) :
    IsSuspensionClass (simplyConnectedPart C) where
  isWellPointed X hX := hC.isWellPointed X hX.1
  point := ⟨hC.point, fun _ _ ↦ inferInstance⟩
  susp {X} hX := ⟨hC.susp hX.1, fun H hH ↦
    have := hX.2 H hH
    simplyConnected_susp (hC.isWellPointed X hX.1) H⟩

/-- **The double suspension** `Σ²X` of an object of `C` belongs to `C₁`. -/
theorem IsSuspensionClass.susp_susp (hC : IsSuspensionClass C) {X : PointedGSpace.{0} G}
    (hX : C X) : PointedGSpace.simplyConnectedPart C (coneSusp.obj (coneSusp.obj X)) :=
  ⟨hC.susp (hC.susp hX), fun H _ ↦
    have := pathConnected_susp X H
    simplyConnected_susp (hC.isWellPointed _ (hC.susp hX)) H⟩

end PointedGSpace

open PointedGSpace

variable {G : Type} [Group G] {C : ObjectProperty (PointedGSpace.{0} G)}

namespace MappingConeInvariant

variable {A : Type w} [AddCommGroup A]

/-- `k(Σ²X) = k(X)` for an additive invariant for a class closed under suspension. -/
theorem k_susp_susp_of_isSuspensionClass (hC : IsSuspensionClass C) (K : MappingConeInvariant C A)
    (X : C.FullSubcategory) :
    K.k ⟨coneSusp.obj (coneSusp.obj X.obj), hC.susp (hC.susp X.property)⟩ = K.k X := by
  have key : ∀ X : C.FullSubcategory, K.k ⟨coneSusp.obj X.obj, hC.susp X.property⟩ = -K.k X := by
    intro X
    have h := K.k_sequence (X := X) (Y := ⟨point G, hC.point⟩) (Z := ⟨_, hC.susp X.property⟩)
      _ _ (isCofibrationSequence_coneIncl (constHom X.obj (point G)))
    have : Subsingleton (point.{0} G) := inferInstance
    rw [K.k_of_subsingleton ⟨point G, hC.point⟩, sub_zero] at h
    exact (neg_eq_of_add_eq_zero_right h).symm
  exact (key ⟨_, hC.susp X.property⟩).trans ((congrArg Neg.neg (key X)).trans (neg_neg _))

variable [TopologicalSpace G]

/-- **The extension of an additive invariant from `C₁` to `C`**: `X ↦ k(Σ²X)`. -/
def extendSusp (hC : IsSuspensionClass C) (K : MappingConeInvariant (simplyConnectedPart C) A) :
    MappingConeInvariant C A where
  k X := K.k ⟨_, hC.susp_susp X.property⟩
  k_congr h := K.k_congr h.susp.susp
  k_sequence _ _ h := K.k_sequence _ _ h.susp.susp

theorem extendSusp_k (hC : IsSuspensionClass C)
    (K : MappingConeInvariant (simplyConnectedPart C) A)
    (X : (simplyConnectedPart C).FullSubcategory) :
    (K.extendSusp hC).k ⟨X.obj, X.property.1⟩ = K.k X :=
  K.k_susp_susp_of_isSuspensionClass hC.simplyConnectedPart X

/-- **A universal additive invariant for `C₁` extends to one for `C`**, with values in the same
group. -/
theorem isUniversal_extendSusp (hC : IsSuspensionClass C)
    (K : MappingConeInvariant (simplyConnectedPart C) A) {B : Type*} [AddCommGroup B]
    (hK : ∀ J : MappingConeInvariant (simplyConnectedPart C) B,
      ∃! φ : A →+ B, ∀ X, φ (K.k X) = J.k X) (J : MappingConeInvariant C B) :
    ∃! φ : A →+ B, ∀ X, φ ((K.extendSusp hC).k X) = J.k X := by
  obtain ⟨φ, hφ, hu⟩ := hK (J.restrict fun _ h ↦ h.1)
  refine ⟨φ, fun X ↦ (hφ ⟨_, hC.susp_susp X.property⟩).trans
    (J.k_susp_susp_of_isSuspensionClass hC X), fun ψ hψ ↦ hu ψ fun X ↦ ?_⟩
  exact (congrArg ψ (K.extendSusp_k hC X).symm).trans (hψ ⟨X.obj, X.property.1⟩)

end MappingConeInvariant

variable [TopologicalSpace G]

/-- **The isomorphism `K(C₁) ≅ K(C)`** induced by the inclusion, for a class `C` of well-pointed
`G`-spaces closed under suspension. The inverse is `k(X) ↦ k(Σ²X)`. -/
def ConeGroup.simplyConnectedSuspEquiv (hC : IsSuspensionClass C) :
    ConeGroup (simplyConnectedPart C) ≃+ ConeGroup C :=
  AddMonoidHom.toAddEquiv (ConeGroup.inclusion fun _ h ↦ h.1)
    (ConeGroup.lift ((ConeGroup.univ _).extendSusp hC))
    (ConeGroup.hom_ext fun X ↦ by
      rw [AddMonoidHom.comp_apply, ConeGroup.inclusion_univ, ConeGroup.lift_univ,
        MappingConeInvariant.extendSusp_k]
      rfl)
    (ConeGroup.hom_ext fun X ↦ by
      rw [AddMonoidHom.comp_apply, ConeGroup.lift_univ]
      exact (ConeGroup.inclusion_univ (fun _ h ↦ h.1) ⟨_, hC.susp_susp X.property⟩).trans
        ((ConeGroup.univ C).k_susp_susp_of_isSuspensionClass hC X))

theorem ConeGroup.simplyConnectedSuspEquiv_univ (hC : IsSuspensionClass C)
    (X : (simplyConnectedPart C).FullSubcategory) :
    simplyConnectedSuspEquiv hC ((ConeGroup.univ _).k X) =
      (ConeGroup.univ C).k ⟨X.obj, X.property.1⟩ :=
  ConeGroup.inclusion_univ (fun _ h ↦ h.1) X

namespace PointedGSpace

/-- The suspension of an object of `𝔄_G` is an object of `𝔄_G`. -/
theorem IsFiniteTypeGComplex.susp [LocallyCompactSpace G] {X : PointedGSpace.{0} G}
    (hX : IsFiniteTypeGComplex X) : IsFiniteTypeGComplex (coneSusp.obj X) := by
  obtain ⟨K, m, hK⟩ := hX.exists_complex
  have hp : IsFiniteTypeGComplex (point.{0} G) := isFiniteTypeGComplex_of_subsingleton _
  obtain ⟨KY, n, hKY⟩ := hp.exists_complex
  exact hX.cone hp K KY hK hKY _ fun n _ _ ↦ KY.base_subset_skeletonLT n rfl

/-- **The class `𝔄_G` satisfies the conditions of the second part of Exercise 7**: its objects are
well-pointed, and it is closed under suspension. -/
theorem isSuspensionClass_isFiniteTypeGComplex [LocallyCompactSpace G] :
    IsSuspensionClass (IsFiniteTypeGComplex (G := G)) where
  isWellPointed X hX :=
    have := hX.continuousSMul
    isWellPointed_of_isGComplex X hX.isGComplex
  point := isFiniteTypeGComplex_of_subsingleton _
  susp hX := hX.susp

end PointedGSpace

end TopComb
