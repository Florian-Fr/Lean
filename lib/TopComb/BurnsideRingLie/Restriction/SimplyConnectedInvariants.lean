module

public import TopComb.BurnsideRingLie.Restriction.MappingConeInvariants
public import TopComb.EquivariantHopf.SuspensionMaps.WellPointed
public import TopComb.EquivariantHopf.SuspensionMaps.Collapse
public import TopComb.EquivariantHomotopy.RelativeHomotopySets.CofibrationDeformation
public import TopComb.GCW.BorelCofibration

/-!
# Additive invariants and simply connected fixed point sets

T. tom Dieck, *Transformation Groups*, IV(1.34), Exercise 7. Let `C` be a class of well-pointed
`G`-spaces with mapping cones, for instance of pointed `G`-complexes, and let `C₁` be the class of
the objects `X` of `C` for which all fixed point sets `X^H` are simply connected
(`PointedGSpace.simplyConnectedPart C`). The inclusion induces an isomorphism
`K(C₁) ≅ K(C)` of the groups of the universal additive invariants
(`ConeGroup.simplyConnectedEquiv`), since the double suspension `Σ²X` of an object of `C` belongs to
`C₁` (`PointedGSpace.IsConeClass.simplyConnected_susp_susp`) and has the same class as `X`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval

universe w

namespace TopComb

namespace PointedGSpace

variable {G : Type} [Group G]

/-- The base point of `X` is a `G`-neighbourhood deformation retract. -/
def IsWellPointed (X : PointedGSpace.{0} G) : Prop := Nonempty (GWellPointing G X.pt)

/-- The base point is well-pointed if its inclusion is a `G`-cofibration. -/
theorem isWellPointed_of_isGCofibration [TopologicalSpace G] (X : PointedGSpace.{0} G)
    [ContinuousSMul G X] (h : IsGCofibration G ({X.pt} : Set X)) : IsWellPointed X := by
  obtain ⟨H, φ, hHG, hφG, hH0, hHA, hφ, hH1⟩ := h.exists_invariant_deformation
  exact ⟨{ dist := φ
           dist_smul := hφG
           dist_eq_zero_iff := hφ
           homotopy := H
           homotopy_smul := fun g s a => hHG g s a
           homotopy_zero := hH0
           homotopy_base := fun s => hHA s _ rfl
           homotopy_one := fun a ha => hH1 1 a (φ a).2.2 (lt_of_le_of_ne (φ a).2.2 ha) }⟩

/-- **Pointed `G`-complexes are well-pointed.** -/
theorem isWellPointed_of_isGComplex [TopologicalSpace G] (X : PointedGSpace.{0} G)
    [ContinuousSMul G X] (h : isGComplex G X) : IsWellPointed X :=
  isWellPointed_of_isGCofibration X h.some.isGCofibration

/-- The reduced suspension `S¹ ∧ X`, a quotient of `I × X`. -/
def reducedSusp (X : PointedGSpace.{0} G) : PointedGSpace.{0} G :=
  ⟨GSuspension X.smul_pt, GSuspension.pt _, fun _ => rfl⟩

/-- The suspension `ΣX` is the reduced suspension `S¹ ∧ X`. -/
def suspIso (X : PointedGSpace.{0} G) : coneSusp.obj X ≅ reducedSusp X where
  hom := suspDesc (Y := reducedSusp X) (fun x t => GSuspension.q X.smul_pt t x) (by fun_prop)
    (fun _ _ _ => rfl) fun _ _ h => (GSuspension.q_eq_pt_iff _).2 h.symm
  inv := ⟨⟨GSuspension.lift X.smul_pt
      ⟨fun p => suspPt X p.2 p.1, continuous_suspPt.comp continuous_swap⟩ (coneSusp.obj X).pt
      fun _ _ h => suspPt_eq_pt h.symm, fun g z => by
        obtain ⟨t, x, rfl⟩ := GSuspension.exists_q _ z
        rfl⟩, rfl⟩
  hom_inv_id := susp_hom_ext fun _ _ => rfl
  inv_hom_id := hom_ext_apply (X := reducedSusp X) fun z => by
    obtain ⟨t, x, rfl⟩ := GSuspension.exists_q _ z
    rfl

/-- Isomorphic pointed `G`-spaces have homeomorphic fixed point sets. -/
def fixedPointsHomeomorph {X Y : PointedGSpace.{0} G} (e : X ≅ Y) (H : Subgroup G) :
    MulAction.fixedPoints H X ≃ₜ MulAction.fixedPoints H Y where
  toFun x := ⟨(map e.hom).1 x, fun h => ((map e.hom).1.map_smul (h : G) x).symm.trans
    (congrArg (map e.hom).1 (x.2 h))⟩
  invFun y := ⟨(map e.inv).1 y, fun h => ((map e.inv).1.map_smul (h : G) y).symm.trans
    (congrArg (map e.inv).1 (y.2 h))⟩
  left_inv x := Subtype.ext (congrArg (fun k : X ⟶ X => (map k).1 x) e.hom_inv_id)
  right_inv y := Subtype.ext (congrArg (fun k : Y ⟶ Y => (map k).1 y) e.inv_hom_id)
  continuous_toFun := ((map e.hom).1.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((map e.inv).1.continuous.comp continuous_subtype_val).subtype_mk _

/-- The fixed point sets of a suspension are path connected. -/
theorem pathConnected_susp (X : PointedGSpace.{0} G) (H : Subgroup G) :
    PathConnectedSpace (MulAction.fixedPoints H (coneSusp.obj X)) :=
  have : PathConnectedSpace (MulAction.fixedPoints H (reducedSusp X)) :=
    GSuspension.pathConnected_fixedPoints X.smul_pt H
  (fixedPointsHomeomorph (suspIso X) H).symm.surjective.pathConnectedSpace
    (fixedPointsHomeomorph (suspIso X) H).symm.continuous

/-- If `X` is well-pointed and `X^H` is path connected, then `(ΣX)^H` is simply connected. -/
theorem simplyConnected_susp {X : PointedGSpace.{0} G} (hX : IsWellPointed X) (H : Subgroup G)
    [PathConnectedSpace (MulAction.fixedPoints H X)] :
    SimplyConnectedSpace (MulAction.fixedPoints H (coneSusp.obj X)) :=
  have : SimplyConnectedSpace (MulAction.fixedPoints H (reducedSusp X)) :=
    GSuspension.simplyConnected_fixedPoints hX.some H
  (fixedPointsHomeomorph (suspIso X) H).toHomotopyEquiv.simplyConnectedSpace

variable [TopologicalSpace G]

/-- **The class `C₁`** of the objects `X` of `C` such that `X^H` is simply connected for all closed
subgroups `H` of `G`. -/
def simplyConnectedPart (C : ObjectProperty (PointedGSpace.{0} G)) :
    ObjectProperty (PointedGSpace.{0} G) :=
  fun X => C X ∧ ∀ H : Subgroup G, IsClosed (H : Set G) →
    SimplyConnectedSpace (MulAction.fixedPoints H X)

variable {C : ObjectProperty (PointedGSpace.{0} G)}

/-- The suspension of an object of `C₁` belongs to `C₁`. -/
theorem IsConeClass.simplyConnected_susp (hC : IsConeClass C) (hw : ∀ X, C X → IsWellPointed X)
    {X : PointedGSpace.{0} G} (hX : simplyConnectedPart C X) :
    simplyConnectedPart C (PointedGSpace.coneSusp.obj X) :=
  ⟨hC.susp hX.1, fun H hH =>
    have := hX.2 H hH
    PointedGSpace.simplyConnected_susp (hw X hX.1) H⟩

/-- **The double suspension** `Σ²X` of an object of `C` belongs to `C₁`. -/
theorem IsConeClass.simplyConnected_susp_susp (hC : IsConeClass C)
    (hw : ∀ X, C X → IsWellPointed X) {X : PointedGSpace.{0} G} (hX : C X) :
    simplyConnectedPart C (PointedGSpace.coneSusp.obj (PointedGSpace.coneSusp.obj X)) :=
  ⟨hC.susp (hC.susp hX), fun H _ =>
    have := pathConnected_susp X H
    PointedGSpace.simplyConnected_susp (hw _ (hC.susp hX)) H⟩

theorem simplyConnectedPart_point (hC : IsConeClass C) :
    simplyConnectedPart C (PointedGSpace.point G) :=
  ⟨hC.point, fun H _ => by
    have h : MulAction.fixedPoints H (PointedGSpace.point.{0} G) = univ :=
      eq_univ_of_forall fun _ _ => rfl
    have : Unique (MulAction.fixedPoints H (PointedGSpace.point.{0} G)) :=
      { default := ⟨(PointedGSpace.point G).pt, h ▸ mem_univ _⟩
        uniq := fun _ => Subtype.ext rfl }
    infer_instance⟩

end PointedGSpace

open PointedGSpace

variable {G : Type} [Group G] [TopologicalSpace G] {C : ObjectProperty (PointedGSpace.{0} G)}

namespace MappingConeInvariant

variable {A : Type w} [AddCommGroup A]

/-- `k(ΣX) = -k(X)` for an additive invariant for `C₁`. -/
theorem k_susp_simplyConnected (hC : IsConeClass C) (hw : ∀ X, C X → IsWellPointed X)
    (K : MappingConeInvariant (simplyConnectedPart C) A)
    (X : (simplyConnectedPart C).FullSubcategory) :
    K.k ⟨coneSusp.obj X.obj, hC.simplyConnected_susp hw X.property⟩ = -K.k X := by
  have h := K.k_sequence (X := X) (Y := ⟨point G, simplyConnectedPart_point hC⟩)
    (Z := ⟨_, hC.simplyConnected_susp hw X.property⟩) _ _
      (isCofibrationSequence_coneIncl (constHom X.obj (point G)))
  have : Subsingleton (point.{0} G) := inferInstance
  rw [K.k_of_subsingleton ⟨point G, simplyConnectedPart_point hC⟩, sub_zero] at h
  exact (neg_eq_of_add_eq_zero_right h).symm

/-- **The extension of an additive invariant from `C₁` to `C`**: `X ↦ k(Σ²X)`. -/
def extend (hC : IsConeClass C) (hw : ∀ X, C X → IsWellPointed X)
    (K : MappingConeInvariant (simplyConnectedPart C) A) : MappingConeInvariant C A where
  k X := K.k ⟨_, hC.simplyConnected_susp_susp hw X.property⟩
  k_congr h := K.k_congr h.susp.susp
  k_sequence _ _ h := K.k_sequence _ _ h.susp.susp

/-- The extension of `k` agrees with `k` on `C₁`. -/
theorem extend_k (hC : IsConeClass C) (hw : ∀ X, C X → IsWellPointed X)
    (K : MappingConeInvariant (simplyConnectedPart C) A)
    (X : (simplyConnectedPart C).FullSubcategory) :
    (K.extend hC hw).k ⟨X.obj, X.property.1⟩ = K.k X :=
  (k_susp_simplyConnected hC hw K ⟨_, hC.simplyConnected_susp hw X.property⟩).trans
    ((congrArg Neg.neg (k_susp_simplyConnected hC hw K X)).trans (neg_neg _))

omit [TopologicalSpace G] in
/-- **Additive invariants for `C` are determined by their values on `C₁`**: `k(X) = k(Σ²X)`. -/
theorem k_susp_susp (hC : IsConeClass C) (K : MappingConeInvariant C A) (X : C.FullSubcategory) :
    K.k ⟨coneSusp.obj (coneSusp.obj X.obj), hC.susp (hC.susp X.property)⟩ = K.k X :=
  (K.k_susp hC ⟨_, hC.susp X.property⟩).trans
    ((congrArg Neg.neg (K.k_susp hC X)).trans (neg_neg _))

end MappingConeInvariant

/-- **The isomorphism `K(C₁) ≅ K(C)`** induced by the inclusion (tom Dieck IV(1.34), Exercise 7),
for a class `C` of well-pointed `G`-spaces with mapping cones. The inverse is `k(X) ↦ k(Σ²X)`. -/
def ConeGroup.simplyConnectedEquiv (hC : IsConeClass C) (hw : ∀ X, C X → IsWellPointed X) :
    ConeGroup (simplyConnectedPart C) ≃+ ConeGroup C :=
  AddMonoidHom.toAddEquiv (ConeGroup.inclusion fun _ h => h.1)
    (ConeGroup.lift ((ConeGroup.univ _).extend hC hw))
    (ConeGroup.hom_ext fun X => by
      rw [AddMonoidHom.comp_apply, ConeGroup.inclusion_univ, ConeGroup.lift_univ,
        MappingConeInvariant.extend_k]
      rfl)
    (ConeGroup.hom_ext fun X => by
      rw [AddMonoidHom.comp_apply, ConeGroup.lift_univ]
      exact (ConeGroup.inclusion_univ (fun _ h => h.1)
        ⟨_, hC.simplyConnected_susp_susp hw X.property⟩).trans
          ((ConeGroup.univ C).k_susp_susp hC X))

/-- **A universal additive invariant for `C₁` extends to one for `C`** (tom Dieck IV(1.34),
Exercise 7): if `(K, k)` is universal for `C₁`, there is an additive invariant for `C` with values
in the same group which restricts to `k`, and it is universal. -/
theorem MappingConeInvariant.isUniversal_extend {A : Type w} [AddCommGroup A] (hC : IsConeClass C)
    (hw : ∀ X, C X → IsWellPointed X) (K : MappingConeInvariant (simplyConnectedPart C) A)
    {B : Type*} [AddCommGroup B]
    (hK : ∀ J : MappingConeInvariant (simplyConnectedPart C) B,
      ∃! φ : A →+ B, ∀ X, φ (K.k X) = J.k X) (J : MappingConeInvariant C B) :
    ∃! φ : A →+ B, ∀ X, φ ((K.extend hC hw).k X) = J.k X := by
  obtain ⟨φ, hφ, hu⟩ := hK (J.restrict fun _ h => h.1)
  refine ⟨φ, fun X =>
    (hφ ⟨_, hC.simplyConnected_susp_susp hw X.property⟩).trans (J.k_susp_susp hC X),
    fun ψ hψ => hu ψ fun X => ?_⟩
  exact (congrArg ψ (K.extend_k hC hw X).symm).trans (hψ ⟨X.obj, X.property.1⟩)

end TopComb
