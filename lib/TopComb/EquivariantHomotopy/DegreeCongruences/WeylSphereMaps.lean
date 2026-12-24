module

public import TopComb.TransformationGroups.CircleDegrees.SumDegree
public import TopComb.BurnsideRing.Primes
public import TopComb.GroupTheory.ExteriorIntegral

/-!
# The action of the Weyl group on fixed point spheres, and the representation ring

Let `V` be a unitary representation of `G` and `H` a subgroup with Weyl group `WH = NH/H`.

* `TopComb.UnitaryRep.weylRep`: the unitary representation of `WH` on `V^H`.
* `TopComb.UnitaryRep.weylMap`: the `WH`-map `f^H : S(V^H) → S(W^H)` of a `G`-map
  `f : S(V) → S(W)`. For `H ⊆ K ⊆ NH` the degree of `(f^H)^(K/H)` is `d(f^K)`
  (`TopComb.UnitaryRep.fixedDegree_weylMap`).
* `TopComb.UnitaryRep.contRep`: the representation as an object of the category of continuous
  finite-dimensional representations of the discrete group `G`. Its dimension function is
  `H ↦ dim V^H` (`TopComb.UnitaryRep.dimensions_contRep`).
-/

@[expose] public section

noncomputable section

open Metric Module

namespace TopComb.UnitaryRep

section Weyl

variable {G : Type*} [Group G] {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] (ρ : G →* (V ≃ₗᵢ[ℂ] V)) {σ : G →* (W ≃ₗᵢ[ℂ] W)}
  (H : Subgroup G)

theorem apply_mem_fixed_of_normalizer (n : Subgroup.normalizer (H : Set G)) {v : V}
    (hv : v ∈ fixed ρ H) : ρ n v ∈ fixed ρ H := fun h hh ↦ by
  have h1 : (n : G)⁻¹ * h * n ∈ H := by
    have := (Subgroup.mem_normalizer_iff.1 (inv_mem n.2) h).1 hh
    rwa [inv_inv] at this
  have h2 : ρ h (ρ n v) = ρ (n * ((n : G)⁻¹ * h * n)) v := by
    rw [show (n : G) * ((n : G)⁻¹ * h * n) = h * n by group, map_mul]
    rfl
  rw [h2, map_mul]
  exact congrArg (ρ n) (hv _ h1)

/-- The unitary action of the normalizer of `H` on `V^H`. -/
def normalizerRep : Subgroup.normalizer (H : Set G) →* (fixed ρ H ≃ₗᵢ[ℂ] fixed ρ H) where
  toFun n :=
    { toFun := fun v ↦ ⟨ρ n v, apply_mem_fixed_of_normalizer ρ H n v.2⟩
      invFun := fun v ↦ ⟨ρ (n⁻¹ : Subgroup.normalizer (H : Set G)) v,
        apply_mem_fixed_of_normalizer ρ H n⁻¹ v.2⟩
      map_add' := fun v w ↦ Subtype.ext (map_add (ρ n) (v : V) w)
      map_smul' := fun c v ↦ Subtype.ext (map_smul (ρ n) c (v : V))
      left_inv := fun v ↦ Subtype.ext (by
        change ρ (n : G)⁻¹ (ρ n v) = v
        rw [map_inv]
        exact (ρ n).symm_apply_apply v)
      right_inv := fun v ↦ Subtype.ext (by
        change ρ n (ρ (n : G)⁻¹ v) = v
        rw [map_inv]
        exact (ρ n).apply_symm_apply v)
      norm_map' := fun v ↦ (ρ n).norm_map v }
  map_one' := LinearIsometryEquiv.ext fun v ↦ Subtype.ext (by
    change ρ 1 (v : V) = v
    rw [map_one]
    rfl)
  map_mul' n m := LinearIsometryEquiv.ext fun v ↦ Subtype.ext (by
    change ρ (n * m) (v : V) = ρ n (ρ m v)
    rw [map_mul]
    rfl)

theorem normalizerRep_of_mem (n : Subgroup.normalizer (H : Set G)) (hn : (n : G) ∈ H) :
    normalizerRep ρ H n = 1 := LinearIsometryEquiv.ext fun v ↦ Subtype.ext (v.2 n hn)

/-- **The unitary representation of `WH = NH/H` on `V^H`.** -/
def weylRep : H.WeylGroup →* (fixed ρ H ≃ₗᵢ[ℂ] fixed ρ H) :=
  H.normalizerQuotientLift (normalizerRep ρ H) (normalizerRep_of_mem ρ H)

/-- The class of `n ∈ NH` acts on `V^H` as `n`. -/
theorem coe_weylRep_mk (n : Subgroup.normalizer (H : Set G)) (v : fixed ρ H) :
    (weylRep ρ H (H.normalizerQuotientMk n) v : V) = ρ n v :=
  congrArg (fun e : fixed ρ H ≃ₗᵢ[ℂ] fixed ρ H ↦ (e v : V))
    (H.normalizerQuotientLift_mk (normalizerRep ρ H) (normalizerRep_of_mem ρ H) n)

theorem mem_fixed_weylRep {L : Subgroup H.WeylGroup} {v : fixed ρ H} :
    v ∈ fixed (weylRep ρ H) L ↔ (v : V) ∈ fixed ρ (weylPreimage H L) := by
  constructor
  · rintro hv _ ⟨n, hn, rfl⟩
    exact (coe_weylRep_mk ρ H n v).symm.trans (congrArg Subtype.val (hv _ hn))
  · intro hv w hw
    obtain ⟨n, rfl⟩ := H.normalizerQuotientMk_surjective w
    exact Subtype.ext ((coe_weylRep_mk ρ H n v).trans (hv _ ⟨n, hw, rfl⟩))

/-- `(V^H)^(K/H) = V^K`. -/
def fixedWeylRep (L : Subgroup H.WeylGroup) :
    fixed (weylRep ρ H) L ≃ₗᵢ[ℂ] fixed ρ (weylPreimage H L) where
  toFun v := ⟨(v : fixed ρ H), (mem_fixed_weylRep ρ H).1 v.2⟩
  invFun v := ⟨⟨v, fun h hh ↦ v.2 h (le_weylPreimage H L hh)⟩, (mem_fixed_weylRep ρ H).2 v.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

/-- `dim (V^H)^(K/H) = dim V^K`. -/
theorem finrank_fixed_weylRep (L : Subgroup H.WeylGroup) :
    finrank ℂ (fixed (weylRep ρ H) L) = finrank ℂ (fixed ρ (weylPreimage H L)) :=
  (fixedWeylRep ρ H L).toLinearEquiv.finrank_eq

variable {ρ}

/-- **The `WH`-map `f^H : S(V^H) → S(W^H)`** of a `G`-map `f : S(V) → S(W)`. -/
def weylMap (f : EquivariantMap G (Sphere ρ) (Sphere σ)) :
    EquivariantMap H.WeylGroup (Sphere (weylRep ρ H)) (Sphere (weylRep σ H)) :=
  ofRadial (fixedRadial f H) fun w v ↦ by
    obtain ⟨n, rfl⟩ := H.normalizerQuotientMk_surjective w
    refine Subtype.ext ?_
    rw [coe_fixedRadial, coe_weylRep_mk, radial_equivariant, coe_weylRep_mk, coe_fixedRadial]

/-- **The fixed point degrees of `f^H`**: `d((f^H)^(K/H)) = d(f^K)`. -/
theorem fixedDegree_weylMap [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (f : EquivariantMap G (Sphere ρ) (Sphere σ)) (L : Subgroup H.WeylGroup) :
    fixedDegree (weylMap H f) L = fixedDegree f (weylPreimage H L) := by
  rw [fixedDegree_eq, fixedDegree_eq]
  refine (RadialMap.complexDegree_congr (fixedWeylRep ρ H L) (fixedWeylRep σ H L) _ _
    fun v ↦ Subtype.ext ?_).symm
  rw [coe_fixedRadial]
  change radial f ((v : fixed ρ H) : V) = ((fixedRadial (weylMap H f) L v : fixed σ H) : W)
  rw [coe_fixedRadial, weylMap, radial_ofRadial, coe_fixedRadial]

end Weyl

section Category

open TauCeti ExteriorCharacters

variable {G : Type*} [Group G] {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- The complex representation given by a unitary representation. -/
def toRep (ρ : G →* (V ≃ₗᵢ[ℂ] V)) : Representation ℂ G V where
  toFun g := (ρ g).toLinearEquiv.toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

omit [FiniteDimensional ℂ V] in
@[simp]
theorem toRep_apply (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (g : G) (v : V) : toRep ρ g v = ρ g v := rfl

omit [FiniteDimensional ℂ V] in
theorem invariants_toRep (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (H : Subgroup G) :
    Representation.invariants ((toRep ρ).comp H.subtype) = fixed ρ H := by
  ext v
  rw [Representation.mem_invariants]
  exact ⟨fun h g hg ↦ h ⟨g, hg⟩, fun h g ↦ h g g.2⟩

variable [TopologicalSpace G] [DiscreteTopology G]

/-- The unitary representation as an object of the category of continuous finite-dimensional
representations of the discrete group `G`. -/
def contRep (ρ : G →* (V ≃ₗᵢ[ℂ] V)) : ContFDRep ℂ G :=
  ⟨FDRep.ofShrink (toRep ρ), FDRep.isContinuous_iff.2 fun _ _ ↦ continuous_of_discreteTopology⟩

/-- The equivariant isomorphism of `contRep ρ` and `V`. -/
def contRepEquiv (ρ : G →* (V ≃ₗᵢ[ℂ] V)) : (contRep ρ).obj.V ≃ₗ[ℂ] V :=
  (FDRep.ofShrinkEquiv (toRep ρ)).toLinearEquiv

theorem contRepEquiv_apply (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (g : G) (x : (contRep ρ).obj.V) :
    contRepEquiv ρ ((contRep ρ).obj.ρ g x) = ρ g (contRepEquiv ρ x) :=
  Representation.IntertwiningMap.isIntertwining _ _
    (FDRep.ofShrinkEquiv (toRep ρ)).toIntertwiningMap g x

variable [Fintype G]

/-- The dimension function of `contRep ρ` is `H ↦ dim V^H`. -/
theorem dimensions_contRep (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (H : Subgroup G) :
    dimensions (contRep ρ) H = finrank ℂ (fixed ρ H) := by
  rw [dimensions_eq, Nat.cast_inj]
  refine LinearEquiv.finrank_eq (((contRepEquiv ρ).submoduleMap _).trans
    (LinearEquiv.ofEq _ _ (Submodule.ext fun v ↦ ?_)))
  constructor
  · rintro ⟨x, hx, rfl⟩ g hg
    change ρ g (contRepEquiv ρ x) = contRepEquiv ρ x
    rw [← contRepEquiv_apply]
    exact congrArg _ (hx ⟨g, hg⟩)
  · intro hv
    refine ⟨(contRepEquiv ρ).symm v, fun g ↦ (contRepEquiv ρ).injective ?_,
      (contRepEquiv ρ).apply_symm_apply v⟩
    refine (contRepEquiv_apply ρ g _).trans ?_
    rw [(contRepEquiv ρ).apply_symm_apply]
    exact hv g g.2

end Category

end TopComb.UnitaryRep
