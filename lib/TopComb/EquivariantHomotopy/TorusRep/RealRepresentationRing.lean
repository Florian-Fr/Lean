module

public import TopComb.EquivariantHomotopy.TorusRep.RepresentationGroups
public import TopComb.EquivariantHomotopy.ContinuousDimensions
import TopComb.TransformationGroups.Representation

/-!
# The real representation ring of a torus and homotopy representations

For a torus `T` the unit sphere `S(V)` of a continuous real representation `V`, for an invariant
inner product, is well defined up to `T`-homeomorphism, and `V ↦ S(V)` defines a homomorphism from
the additive group of `RO(T)` to the homotopy representation group `V(T)`. It is an isomorphism
(T. tom Dieck, *Transformation Groups*, III (5.15), (5.16)).

* `TopComb.TorusRep.exists_orthogonal_model`: invariant inner products;
* `TopComb.TorusRep.sphereHom`: the homomorphism `RO(T) → J(T, 𝔏)`, with `sphereHom_of`;
* `TopComb.TorusRep.finiteSphereHom`, `TopComb.TorusRep.finiteSphereHom_bijective`:
  the isomorphism `RO(T) ≅ V(T)`.
-/

@[expose] public section

noncomputable section

open Set MulAction Module TauCeti
open scoped InnerProductSpace

namespace TopComb.TorusRep

open HomotopyRep GHType ContinuousDimensions

section Compact

variable {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]

/-- A continuous representation is isomorphic to an orthogonal one. -/
theorem exists_orthogonal_model (V : ContFDRep ℝ T) :
    ∃ (n : ℕ) (ρ : T →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))),
      Continuous (fun p : T × EuclideanSpace ℝ (Fin n) => ρ p.1 p.2) ∧
        ∀ H, RepSphere.dim ρ H = rank V H := by
  obtain ⟨π, hπ, -, hd⟩ := exists_model V
  obtain ⟨e, he⟩ := exists_orthogonal_congr_euclideanSpace π hπ
  let E := EuclideanSpace ℝ (Fin (finrank ℝ (Fin (finrank ℝ V.obj.V) → ℝ)))
  let a (g : T) : E →ₗ[ℝ] E :=
    (e.toLinearEquiv.toLinearMap ∘ₗ (π g).toLinearMap) ∘ₗ e.symm.toLinearEquiv.toLinearMap
  have ha (g g' : T) (v : E) : a g (a g' v) = a (g * g') v := by
    change e (π g (e.symm (e (π g' (e.symm v))))) = e (π (g * g') (e.symm v))
    rw [e.symm_apply_apply, map_mul]
    rfl
  have h1 (v : E) : a 1 v = v := by
    change e (π 1 (e.symm v)) = v
    rw [map_one]
    exact e.apply_symm_apply v
  let l (g : T) : E ≃ₗᵢ[ℝ] E := LinearEquiv.isometryOfInner
    (LinearEquiv.ofLinearMap (a g) (a g⁻¹)
      (LinearMap.ext fun v => (ha _ _ v).trans (by rw [mul_inv_cancel]; exact h1 v))
      (LinearMap.ext fun v => (ha _ _ v).trans (by rw [inv_mul_cancel]; exact h1 v))) (he g)
  let ρ : T →* (E ≃ₗᵢ[ℝ] E) :=
    { toFun := l
      map_one' := LinearIsometryEquiv.ext h1
      map_mul' := fun g g' => LinearIsometryEquiv.ext fun v => (ha g g' v).symm }
  refine ⟨_, ρ, ?_, fun H => ?_⟩
  · refine e.continuous.comp ?_
    exact (hπ.comp continuous_fst).clm_apply (e.symm.continuous.comp continuous_snd)
  · rw [← hd H]
    refine (e.symm.toLinearEquiv.ofSubmodules (RepSphere.fixedSpace ρ H)
      (π.restrict H.subtype).invariants ?_).finrank_eq
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩ g
      exact (e.symm_apply_apply _).symm.trans (congrArg e.symm (hv g.1 g.2))
    · intro hx
      refine ⟨e x, fun g hg => ?_, e.symm_apply_apply x⟩
      change e (π g (e.symm (e x))) = e x
      rw [e.symm_apply_apply]
      exact congrArg e (hx ⟨g, hg⟩)

/-- An orthogonal representation as an object of the category of representations. -/
def toContFDRep {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    (ρ : T →* (U ≃ₗᵢ[ℝ] U)) [hρ : Fact (Continuous fun p : T × U => ρ p.1 p.2)] : ContFDRep ℝ T :=
  let _ := vecAction ρ
  have : ContinuousSMul T U := ⟨hρ.out⟩
  .ofContRepresentation (LinearSphere.operators (vecAction_isometric ρ) (vecAction_add ρ))
    (LinearSphere.continuous_operators _ _)

omit [IsTopologicalGroup T] [CompactSpace T] in
theorem rank_toContFDRep {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] (ρ : T →* (U ≃ₗᵢ[ℝ] U))
    [hρ : Fact (Continuous fun p : T × U => ρ p.1 p.2)] (H : Subgroup T) :
    rank (toContFDRep ρ) H = RepSphere.dim ρ H := by
  let _ := vecAction ρ
  let π := LinearSphere.operators (vecAction_isometric ρ) (vecAction_add ρ)
  let E := FDRep.ofShrinkEquiv π.toRepresentation
  refine (congrArg (fun W : FDRep ℝ T => finrank ℝ (Representation.invariants
    (W.ρ.comp H.subtype))) (ContFDRep.ofContRepresentation_obj π _)).trans ?_
  refine (E.toLinearEquiv.ofSubmodules (Representation.invariants
    ((FDRep.ofShrink π.toRepresentation).ρ.comp H.subtype)) (RepSphere.fixedSpace ρ H)
      ?_).finrank_eq
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩ g hg
    exact (E.toIntertwiningMap.isIntertwining _ _ g v).symm.trans (congrArg E (hv ⟨g, hg⟩))
  · intro hx
    refine ⟨E.symm x, fun g => ?_, E.apply_symm_apply x⟩
    exact (E.symm.toIntertwiningMap.isIntertwining _ _ g.1 x).symm.trans
      (congrArg E.symm (hx g.1 g.2))

end Compact

section Torus

variable {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]

/-- The class in `J(T, 𝔏)` of the unit sphere of an orthogonal representation. -/
def sphereClass {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    (ρ : T →* (U ≃ₗᵢ[ℝ] U)) [hρ : Fact (Continuous fun p : T × U => ρ p.1 p.2)] :
    RepGroup (linearTypes T) :=
  RepGroup.of ⟨mk (RepSphere ρ), U, inferInstance, inferInstance, inferInstance, ρ, hρ, rfl⟩

omit [CompactSpace T] in
theorem Dim_sphereClass {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] (ρ : T →* (U ≃ₗᵢ[ℝ] U))
    [hρ : Fact (Continuous fun p : T × U => ρ p.1 p.2)] (H : SubgroupSpace T) :
    Dim (HomotopyRep.linearTypes_le (G := T)) (sphereClass ρ) (.mk H) =
      RepSphere.dim ρ H.toSubgroup :=
  Dim_of _ (X := ⟨RepSphere ρ⟩) _ (hasDimensions_dim ρ) H

/-- The class of the unit sphere for some invariant inner product. -/
def modelClass (V : ContFDRep ℝ T) : RepGroup (linearTypes T) :=
  have := (exists_orthogonal_model V).choose_spec
  let _ : Fact _ := ⟨this.choose_spec.1⟩
  sphereClass this.choose

theorem Dim_modelClass (V : ContFDRep ℝ T) (H : SubgroupSpace T) :
    Dim (HomotopyRep.linearTypes_le (G := T)) (modelClass V) (.mk H) = rank V H.toSubgroup := by
  have h := (exists_orthogonal_model V).choose_spec
  let _ : Fact _ := ⟨h.choose_spec.1⟩
  exact (Dim_sphereClass h.choose H).trans (congrArg _ (h.choose_spec.2 H.toSubgroup))

variable [ConnectedSpace T]

/-- **The homomorphism `RO(T) → J(T, 𝔏)`, `V ↦ S(V)`** (T. tom Dieck, *Transformation Groups*,
II, p. 170). -/
def sphereHom : contRepRing ℝ T →+ RepGroup (linearTypes T) :=
  SplitK0.lift
    { obj := modelClass
      map_iso := fun V W e => Dim_linear_injective (funext fun c => by
        induction c using SubgroupClassSpace.ind with | h H =>
        rw [Dim_modelClass, Dim_modelClass]
        exact congrFun ((ContinuousDimensions.invariant T).map_iso e) ⟨_, H.isClosed⟩)
      map_biprod := fun V W => Dim_linear_injective (funext fun c => by
        induction c using SubgroupClassSpace.ind with | h H =>
        rw [map_add, Pi.add_apply, Dim_modelClass, Dim_modelClass, Dim_modelClass]
        exact congrFun ((ContinuousDimensions.invariant T).map_biprod V W) ⟨_, H.isClosed⟩) }

/-- The dimension homomorphism on `RO(T)` is the one of the unit spheres. -/
theorem Dim_sphereHom (x : contRepRing ℝ T) (H : SubgroupSpace T) :
    Dim (HomotopyRep.linearTypes_le (G := T)) (sphereHom x) (.mk H) =
      ContinuousDimensions.dim T x ⟨H.toSubgroup, H.isClosed⟩ := by
  let F : contRepRing ℝ T →+ ℤ := (Pi.evalAddMonoidHom _ (SubgroupClassSpace.mk H)).comp
    ((Dim (HomotopyRep.linearTypes_le (G := T))).comp sphereHom)
  let F' : contRepRing ℝ T →+ ℤ := (Pi.evalAddMonoidHom _
    (⟨H.toSubgroup, H.isClosed⟩ : {H : Subgroup T // IsClosed (H : Set T)})).comp
      (ContinuousDimensions.dim T)
  change F x = F' x
  induction x using SplitK0.induction_on with
  | zero => rw [map_zero, map_zero]
  | of V =>
    refine Eq.trans ?_ (dim_of V ⟨H.toSubgroup, H.isClosed⟩).symm
    change Dim _ (sphereHom (SplitK0.of V)) _ = _
    rw [sphereHom, SplitK0.lift_of]
    exact Dim_modelClass V H
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | neg a ha => rw [map_neg, map_neg, ha]

/-- **`V ↦ S(V)`.** The class of an orthogonal representation is sent to the class of its unit
sphere. -/
theorem sphereHom_of {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] (ρ : T →* (U ≃ₗᵢ[ℝ] U))
    [hρ : Fact (Continuous fun p : T × U => ρ p.1 p.2)] :
    sphereHom (SplitK0.of (toContFDRep ρ)) = sphereClass ρ :=
  Dim_linear_injective (funext fun c => by
    induction c using SubgroupClassSpace.ind with | h H =>
    rw [Dim_sphereHom, dim_of, Dim_sphereClass, rank_toContFDRep])

/-- The homomorphism `RO(T) → J(T, 𝔏)` is an isomorphism. -/
theorem sphereHom_bijective : Function.Bijective (sphereHom (T := T)) := by
  constructor
  · intro x y h
    refine dim_injective (funext fun H => ?_)
    have h1 := congrFun (congrArg (Dim (HomotopyRep.linearTypes_le (G := T))) h)
      (.mk ⟨H.1, H.2⟩)
    exact (Dim_sphereHom x ⟨H.1, H.2⟩).symm.trans (h1.trans (Dim_sphereHom y ⟨H.1, H.2⟩))
  · have key (a : linearTypes T) : RepGroup.of a ∈ (sphereHom (T := T)).range := by
      obtain ⟨_, U, _, _, _, ρ, hρ, rfl⟩ := a
      exact ⟨_, sphereHom_of ρ⟩
    intro x
    induction x using AddLocalization.ind with | H q =>
    rw [mk_eq_of_sub_of]
    exact sub_mem (key _) (key _)

variable (hT : TopologicalGroup.IsFiniteDimRealLieGroup T)

/-- **The homomorphism `RO(T) → V(T)`** (T. tom Dieck, *Transformation Groups*, III (5.15)). -/
def finiteSphereHom : contRepRing ℝ T →+ RepGroup (finiteRepTypes T) :=
  (RepGroup.map (linearTypes_le_finiteRepTypes hT)).comp sphereHom

/-- **The homotopy representation group of a torus is its real representation ring**
(T. tom Dieck, *Transformation Groups*, III (5.16)): `RO(T) → V(T)` is an isomorphism. -/
theorem finiteSphereHom_bijective : Function.Bijective (finiteSphereHom hT) :=
  (map_linear_bijective hT).comp sphereHom_bijective

/-- The homomorphisms from `RO(T)` to the groups of larger categories of homotopy representations
are injective. -/
theorem map_finiteSphereHom_injective {A : AddSubmonoid (GHType T)} (h : finiteRepTypes T ≤ A)
    (hA : A ≤ sphereTypes T) :
    Function.Injective ((RepGroup.map h).comp (finiteSphereHom hT)) := by
  have h1 := (map_linear_injective ((linearTypes_le_finiteRepTypes hT).trans h) hA).comp
    (sphereHom_bijective (T := T)).injective
  rw [← RepGroup.map_comp (linearTypes_le_finiteRepTypes hT) h] at h1
  exact h1

include hT in
/-- The homomorphisms from `V(T)` to the groups of larger categories of homotopy representations
are injective. -/
theorem map_finite_injective {A : AddSubmonoid (GHType T)} (h : finiteRepTypes T ≤ A)
    (hA : A ≤ sphereTypes T) : Function.Injective (RepGroup.map h) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := (finiteSphereHom_bijective hT).surjective x
  obtain ⟨b, rfl⟩ := (finiteSphereHom_bijective hT).surjective y
  exact congrArg _ (map_finiteSphereHom_injective hT h hA hxy)

end Torus

end TopComb.TorusRep
