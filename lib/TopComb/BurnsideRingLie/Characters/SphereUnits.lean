module

public import TopComb.BurnsideRingLie.RetractMarks
public import TopComb.GCW.LefschetzCompact.UnitSpheres

/-!
# Units of the Burnside ring of a compact Lie group from unit spheres

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section IV.2, pp. 242–243. Let `G` be a
compact Lie group and `V` a continuous finite-dimensional real representation of `G`.

* `CompactGENR.unitSphere`: the unit sphere `S(V)` of an orthogonal representation, a compact
  `G`-ENR;
* `LieBurnsideRing.representationUnit`: the element `e(V) ∈ A(G)` with
  `φ_H(e(V)) = (-1)^(dim V^H)`; for an orthogonal representation it is `1 - [S(V)]`
  (`LieBurnsideRing.representationUnit_eq_one_sub`);
* `LieBurnsideRing.representationUnit_sq`, `LieBurnsideRing.representationUnit_eq_mul`:
  `e(V)² = 1` and `e(V ⊕ W) = e(V) e(W)`;
* `LieBurnsideRing.unitHom` ((2.10)): the homomorphism `ν : R(G; ℝ) → A(G)*`, `V ↦ e(V)`, from the
  additive group of the real representation ring to the group of units of `A(G)`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Module TauCeti

namespace TopComb

/-! ### Orthogonal models -/

/-- **Invariant inner products**: a continuous representation of a compact group on a
finite-dimensional real vector space is equivalent to a continuous orthogonal representation on a
Euclidean space. -/
theorem exists_orthogonal_representation {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ρ : Representation ℝ G V)
    (hc : ∀ (f : Dual ℝ V) (v : V), Continuous fun g => f (ρ g v)) :
    ∃ (m : ℕ) (σ : Representation ℝ G (EuclideanSpace ℝ (Fin m)))
      (e : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m)), (∀ g v, ‖σ g v‖ = ‖v‖) ∧
        (Continuous fun p : G × EuclideanSpace ℝ (Fin m) => σ p.1 p.2) ∧
          ∀ g v, e (ρ g v) = σ g (e v) := by
  let b := finBasis ℝ V
  let e₀ : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V)) :=
    b.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin (finrank ℝ V) → ℝ)).symm
  let π : ContRepresentation ℝ G (EuclideanSpace ℝ (Fin (finrank ℝ V))) := ⟨
    { toFun := fun g => LinearMap.toContinuousLinearMap
        (e₀.toLinearMap ∘ₗ ρ g ∘ₗ e₀.symm.toLinearMap)
      map_one' := by
        ext1 v
        change e₀ (ρ 1 (e₀.symm v)) = v
        rw [map_one, one_apply_eq_self, e₀.apply_symm_apply]
      map_mul' := fun g h => by
        ext1 v
        change e₀ (ρ (g * h) (e₀.symm v)) = e₀ (ρ g (e₀.symm (e₀ (ρ h (e₀.symm v)))))
        rw [e₀.symm_apply_apply, map_mul, mul_apply_eq_comp] }⟩
  have hπ : Continuous π := continuous_clm_apply.2 fun v =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => hc (b.coord i) (e₀.symm v))
  obtain ⟨m, σ, e, hσ, he⟩ := exists_orthogonalOp_of_contRepresentation π hπ
  refine ⟨m, ⟨⟨fun g => (orthogonalOp σ g).toLinearMap, ?_⟩, ?_⟩, e₀.trans e.toLinearEquiv,
    fun g v => ContinuousLinearMap.norm_map_of_mem_unitary (orthogonalOp_mem_unitary σ g) v,
    ((continuous_orthogonalOp σ hσ).comp continuous_fst).clm_apply continuous_snd, fun g v => ?_⟩
  · rw [orthogonalOp_one]
    rfl
  · intro g h
    change (orthogonalOp σ (g * h)).toLinearMap = _
    rw [orthogonalOp_mul]
    rfl
  · have h := he g (e₀ v)
    have h' : π g (e₀ v) = e₀ (ρ g v) := congrArg (fun w => e₀ (ρ g w)) (e₀.symm_apply_apply v)
    rw [h'] at h
    exact h

/-! ### The unit sphere -/

section Sphere

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The unit sphere `S(V)`** of an orthogonal representation `V` of a compact group `G`, as a
compact `G`-ENR. -/
def CompactGENR.unitSphere (ρ : Representation ℝ G V) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (hc : Continuous fun p : G × V => ρ p.1 p.2) : CompactGENR G :=
  letI := unitSphereAction ρ hρ
  ⟨Metric.sphere (0 : V) 1, isGENR_unitSphere ρ hρ hc⟩

/-- `χ(S(V)^H) = 1 - (-1)^(dim V^H)`. -/
theorem CompactGENR.fixedEulerChar_unitSphere (ρ : Representation ℝ G V)
    (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) (hc : Continuous fun p : G × V => ρ p.1 p.2) (H : Subgroup G) :
    fixedEulerChar H (CompactGENR.unitSphere ρ hρ hc) =
      1 - (-1) ^ finrank ℝ (repFixedSpace ρ H) :=
  cech_eulerChar_fixed_unitSphere ρ hρ hc H

end Sphere

namespace LieBurnsideRing

attribute [local instance] finiteFixedOrbits_of_fact

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-! ### The element `e(V)` -/

section Unit

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W]
  [Module ℝ W] [FiniteDimensional ℝ W] (ρ : Representation ℝ G V)
  (hc : ∀ (f : Dual ℝ V) (v : V), Continuous fun g => f (ρ g v)) (σ : Representation ℝ G W)
  (hσ : ∀ (f : Dual ℝ W) (w : W), Continuous fun g => f (σ g w))

include hc in
/-- For a continuous real representation `V` there is an element of `A(G)` with
`φ_H(x) = (-1)^(dim V^H)`, the element `1 - [S(V)]` for an invariant inner product on `V`. -/
theorem exists_mark_eq_neg_one_pow : ∃ x : LieBurnsideRing G, ∀ H : SubgroupSpace G,
    mark H x = (-1) ^ finrank ℝ (repFixedSpace ρ H.toSubgroup) := by
  obtain ⟨m, τ, e, hτ, hcτ, he⟩ := exists_orthogonal_representation ρ hc
  refine ⟨1 - ofGENR (.unitSphere τ hτ hcτ), fun H => ?_⟩
  rw [map_sub, map_one, mark_ofGENR, CompactGENR.fixedEulerChar_unitSphere, sub_sub_cancel,
    finrank_repFixedSpace_of_equiv e he]

/-- **The element `e(V) ∈ A(G)`** of a continuous finite-dimensional real representation `V` of the
compact Lie group `G` (tom Dieck, *Transformation Groups*, p. 242): the element with
`φ_H(e(V)) = (-1)^(dim V^H)`. For an orthogonal representation it is `1 - [S(V)]`, see
`representationUnit_eq_one_sub`. -/
def representationUnit : LieBurnsideRing G := (exists_mark_eq_neg_one_pow ρ hc).choose

/-- `φ_H(e(V)) = (-1)^(dim V^H)`. -/
@[simp]
theorem mark_representationUnit (H : SubgroupSpace G) :
    mark H (representationUnit ρ hc) = (-1) ^ finrank ℝ (repFixedSpace ρ H.toSubgroup) :=
  (exists_mark_eq_neg_one_pow ρ hc).choose_spec H

/-- `e(V)` is the only element of `A(G)` with the values `φ_H(x) = (-1)^(dim V^H)`. -/
theorem representationUnit_unique {x : LieBurnsideRing G}
    (h : ∀ H : SubgroupSpace G, mark H x = (-1) ^ finrank ℝ (repFixedSpace ρ H.toSubgroup)) :
    x = representationUnit ρ hc :=
  ext_mark fun H => by rw [h, mark_representationUnit]

/-- **`e(V) = 1 - [S(V)]`** for an orthogonal representation `V`. -/
theorem representationUnit_eq_one_sub {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (ρ : Representation ℝ G V)
    (hc : ∀ (f : Dual ℝ V) (v : V), Continuous fun g => f (ρ g v))
    (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) (hc' : Continuous fun p : G × V => ρ p.1 p.2) :
    representationUnit ρ hc = 1 - ofGENR (.unitSphere ρ hρ hc') :=
  (representationUnit_unique ρ hc fun H => by
    rw [map_sub, map_one, mark_ofGENR, CompactGENR.fixedEulerChar_unitSphere,
      sub_sub_cancel]).symm

/-- **`e(V)² = 1`** (tom Dieck, *Transformation Groups*, p. 243). -/
theorem representationUnit_sq : representationUnit ρ hc ^ 2 = 1 :=
  ext_mark fun H => by
    rw [map_pow, mark_representationUnit, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow,
      map_one]

/-- Equivalent representations define the same element `e(V)`. -/
theorem representationUnit_congr (e : V ≃ₗ[ℝ] W) (he : ∀ g v, e (ρ g v) = σ g (e v)) :
    representationUnit ρ hc = representationUnit σ hσ :=
  representationUnit_unique σ hσ fun H => by
    rw [mark_representationUnit, finrank_repFixedSpace_of_equiv e he]

/-- **`e(V ⊕ W) = e(V) e(W)`** (tom Dieck, *Transformation Groups*, p. 243), for a representation
`U` equivalent to `V ⊕ W`. -/
theorem representationUnit_eq_mul {U : Type*} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] (τ : Representation ℝ G U)
    (hτ : ∀ (f : Dual ℝ U) (u : U), Continuous fun g => f (τ g u)) (e : U ≃ₗ[ℝ] V × W)
    (he : ∀ g u, e (τ g u) = (ρ g (e u).1, σ g (e u).2)) :
    representationUnit τ hτ = representationUnit ρ hc * representationUnit σ hσ :=
  ext_mark fun H => by
    rw [map_mul, mark_representationUnit, mark_representationUnit, mark_representationUnit,
      finrank_repFixedSpace_of_equiv_prod e he, pow_add]

/-- `e(V)` as a unit of `A(G)`; it is its own inverse. -/
def representationUnits : (LieBurnsideRing G)ˣ :=
  ⟨representationUnit ρ hc, representationUnit ρ hc, by rw [← sq, representationUnit_sq],
    by rw [← sq, representationUnit_sq]⟩

/-- The element of `A(G)` underlying the unit `e(V)`. -/
@[simp]
theorem coe_representationUnits :
    ((representationUnits ρ hc : (LieBurnsideRing G)ˣ) : LieBurnsideRing G) =
      representationUnit ρ hc := rfl

end Unit

/-! ### The homomorphism on the real representation ring -/

section UnitHom

open CategoryTheory Limits

variable (G) in
/-- `V ↦ e(V)` as an additive invariant of the continuous real representations of `G`. -/
def unitInvariant : SplitK0.AdditiveInvariant (ContFDRep ℝ G) (Additive (LieBurnsideRing G)ˣ) where
  obj V := Additive.ofMul (representationUnits V.obj.ρ (FDRep.isContinuous_iff.1 V.property))
  map_iso V W e := by
    let f : V.obj ≅ W.obj := (FDRep.isContinuous ℝ G).ι.mapIso e
    exact congrArg Additive.ofMul (Units.ext (representationUnit_congr V.obj.ρ
      (FDRep.isContinuous_iff.1 V.property) W.obj.ρ (FDRep.isContinuous_iff.1 W.property)
      (FDRep.isoToLinearEquiv f) fun g v => LinearMap.congr_fun (FDRep.hom_hom_hom_comm f.hom g) v))
  map_biprod V W := congrArg Additive.ofMul (Units.ext (representationUnit_eq_mul
    V.obj.ρ (FDRep.isContinuous_iff.1 V.property) W.obj.ρ (FDRep.isContinuous_iff.1 W.property)
    (V ⊞ W).obj.ρ (FDRep.isContinuous_iff.1 (V ⊞ W).property) (biprodLinearEquiv V W)
    fun g u => Prod.ext
      (LinearMap.congr_fun (FDRep.hom_hom_hom_comm (biprod.fst : V ⊞ W ⟶ V).hom g) u)
      (LinearMap.congr_fun (FDRep.hom_hom_hom_comm (biprod.snd : V ⊞ W ⟶ W).hom g) u)))

variable (G) in
/-- **The homomorphism `ν : R(G; ℝ) → A(G)*`**, `V ↦ e(V)` (tom Dieck, *Transformation Groups*,
IV.(2.10) (p. 243)), from the additive group of the ring of continuous real representations of the
compact Lie group `G` to the group of units of `A(G)`. -/
def unitHom : contRepRing ℝ G →+ Additive (LieBurnsideRing G)ˣ := SplitK0.lift (unitInvariant G)

/-- `ν(V) = e(V)`. -/
theorem unitHom_of (V : ContFDRep ℝ G) : unitHom G (SplitK0.of V) =
    Additive.ofMul (representationUnits V.obj.ρ (FDRep.isContinuous_iff.1 V.property)) :=
  SplitK0.lift_of _ _

/-- `ν` is determined by its values on the classes of representations. -/
theorem unitHom_unique (ν : contRepRing ℝ G →+ Additive (LieBurnsideRing G)ˣ)
    (h : ∀ V : ContFDRep ℝ G, ((ν (SplitK0.of V)).toMul : LieBurnsideRing G) =
      representationUnit V.obj.ρ (FDRep.isContinuous_iff.1 V.property)) : ν = unitHom G :=
  SplitK0.hom_ext fun V => (Additive.toMul.injective (Units.ext (h V))).trans (unitHom_of V).symm

/-- The values `φ_H(ν(x))` are those of the homomorphism `signHom` to the functions on the closed
subgroups. -/
theorem mark_unitHom (H : SubgroupSpace G) (x : contRepRing ℝ G) :
    mark H ((unitHom G x).toMul : LieBurnsideRing G) =
      ((signHom G x).toMul ⟨H.toSubgroup, H.isClosed_toSubgroup⟩ : ℤˣ) := by
  let f : contRepRing ℝ G →+ Additive ℤˣ :=
    (MonoidHom.toAdditive (Units.map (mark H).toMonoidHom)).comp (unitHom G)
  let g : contRepRing ℝ G →+ Additive ℤˣ := (MonoidHom.toAdditive (Pi.evalMonoidHom
    (fun _ : {H : Subgroup G // IsClosed (H : Set G)} => ℤˣ)
      ⟨H.toSubgroup, H.isClosed_toSubgroup⟩)).comp (signHom G)
  have h : f = g := SplitK0.hom_ext fun V => by
    refine Additive.toMul.injective (Units.ext ?_)
    change mark H ((unitHom G (SplitK0.of V)).toMul : LieBurnsideRing G) =
      (((signHom G (SplitK0.of V)).toMul ⟨H.toSubgroup, H.isClosed_toSubgroup⟩ : ℤˣ) : ℤ)
    rw [unitHom_of, signHom_of, toMul_ofMul, coe_representationUnits, mark_representationUnit,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  exact congrArg (fun u : Additive ℤˣ => ((u.toMul : ℤˣ) : ℤ)) (DFunLike.congr_fun h x)

end UnitHom

end LieBurnsideRing

end TopComb
