module

public import TopComb.TransformationGroups.CircleDegrees.ComplexDegree
public import PaperLib.Topology.Homotopy.EquivariantDescent

/-!
# Unit spheres of unitary representations and the degrees of fixed point maps

Let `ρ : G → U(V)` be a unitary representation of a group on a complex inner product space.

* `TopComb.UnitaryRep.fixed`: the subspace `V^H` of vectors fixed by a subgroup `H`.
* `TopComb.UnitaryRep.Sphere`: the unit sphere `S(V)` with its action of `G`.
* `TopComb.UnitaryRep.fixedSphereMap`: the map `f^H : S(V^H) → S(W^H)` of an equivariant map
  `f : S(V) → S(W)`.
* `TopComb.UnitaryRep.degree`, `TopComb.UnitaryRep.fixedDegree`: the degrees `d(f)` and `d(f^H)` for
  the canonical orientations of complex vector spaces.
-/

@[expose] public section

noncomputable section

open Metric Module

namespace TopComb.UnitaryRep

variable {G : Type*} [Group G] {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (σ : G →* (W ≃ₗᵢ[ℂ] W))

/-- The space `V^H` of the vectors fixed by the subgroup `H`. -/
def fixed (H : Subgroup G) : Submodule ℂ V where
  carrier := {v | ∀ g ∈ H, ρ g v = v}
  add_mem' hu hv g hg := by rw [map_add, hu g hg, hv g hg]
  zero_mem' g _ := map_zero _
  smul_mem' c v hv g hg := by rw [map_smul, hv g hg]

/-- A vector lies in `V^H` if it is fixed by all elements of `H`. -/
theorem mem_fixed {H : Subgroup G} {v : V} : v ∈ fixed ρ H ↔ ∀ g ∈ H, ρ g v = v := Iff.rfl

/-- All vectors are fixed by the trivial subgroup. -/
theorem fixed_bot : fixed ρ ⊥ = ⊤ := eq_top_iff.2 fun v _ g hg ↦ by
  rw [Subgroup.mem_bot.1 hg, map_one]
  rfl

/-- The unit sphere `S(V)` of a unitary representation, as a `G`-space. -/
def Sphere (_ρ : G →* (V ≃ₗᵢ[ℂ] V)) : Type _ := sphere (0 : V) 1

namespace Sphere

instance : TopologicalSpace (Sphere ρ) := inferInstanceAs (TopologicalSpace (sphere (0 : V) 1))

/-- The points of `S(V)` as vectors. -/
instance : CoeOut (Sphere ρ) V := ⟨Subtype.val⟩

instance : MulAction G (Sphere ρ) where
  smul g x := (RadialMap.ofIsometry (realIsometry (ρ g))).sphereMap x
  one_smul x := Subtype.ext (by
    change ρ 1 (x : V) = x
    rw [map_one]
    rfl)
  mul_smul g h x := Subtype.ext (by
    change ρ (g * h) (x : V) = ρ g (ρ h x)
    rw [map_mul]
    rfl)

variable {ρ}

/-- Two points of `S(V)` are equal if they are equal as vectors. -/
@[ext]
theorem ext {x y : Sphere ρ} (h : (x : V) = y) : x = y := Subtype.ext h

/-- The action of `G` on `S(V)` is the restriction of the action on `V`. -/
@[simp]
theorem coe_smul (g : G) (x : Sphere ρ) : ((g • x : Sphere ρ) : V) = ρ g x := rfl

/-- The points of `S(V)` have norm `1`. -/
theorem norm_coe (x : Sphere ρ) : ‖(x : V)‖ = 1 := norm_eq_of_mem_sphere (r := 1) x

/-- The inclusion `S(V) → V` is continuous. -/
theorem continuous_coe : Continuous fun x : Sphere ρ ↦ (x : V) := continuous_subtype_val

end Sphere

variable {ρ σ}

/-- An equivariant map `S(V) → S(W)` as a map of the unit spheres. -/
def toSphereMap (f : EquivariantMap G (Sphere ρ) (Sphere σ)) :
    C(sphere (0 : V) 1, sphere (0 : W) 1) := f.toContinuousMap

/-- The radial extension `V → W` of an equivariant map `S(V) → S(W)`. -/
def radial (f : EquivariantMap G (Sphere ρ) (Sphere σ)) : RadialMap V W :=
  .ofSphereMap (toSphereMap f)

/-- The radial extension of `f` agrees with `f` on `S(V)`. -/
theorem radial_coe (f : EquivariantMap G (Sphere ρ) (Sphere σ)) (x : Sphere ρ) :
    radial f x = f x := RadialMap.ofSphereMap_coe _ _

/-- The radial extension of an equivariant map is equivariant. -/
theorem radial_equivariant (f : EquivariantMap G (Sphere ρ) (Sphere σ)) (g : G) (v : V) :
    radial f (ρ g v) = σ g (radial f v) := by
  refine RadialMap.ofSphereMap_equivariant (toSphereMap f) (realIsometry (ρ g))
    (realIsometry (σ g)) (fun x y hxy ↦ ?_) v
  have h : y = (g • (show Sphere ρ from x) : Sphere ρ) := Subtype.ext hxy
  rw [h]
  exact congrArg Subtype.val (f.map_smul g x)

/-- The radial extension of an equivariant map sends `V^H` to `W^H`. -/
theorem radial_mem_fixed (f : EquivariantMap G (Sphere ρ) (Sphere σ)) {H : Subgroup G} {v : V}
    (hv : v ∈ fixed ρ H) : radial f v ∈ fixed σ H := fun g hg ↦ by
  rw [← radial_equivariant, hv g hg]

/-- The restriction `V^H → W^H` of the radial extension of an equivariant map. -/
def fixedRadial (f : EquivariantMap G (Sphere ρ) (Sphere σ)) (H : Subgroup G) :
    RadialMap (fixed ρ H) (fixed σ H) where
  toFun v := ⟨radial f v, radial_mem_fixed f v.2⟩
  continuous_toFun := ((radial f).continuous.comp continuous_subtype_val).subtype_mk _
  norm_map' v := (radial f).norm_map v
  map_smul' _ hc v := Subtype.ext ((radial f).map_smul hc v)

/-- The restriction `V^H → W^H` has the values of the radial extension. -/
@[simp]
theorem coe_fixedRadial (f : EquivariantMap G (Sphere ρ) (Sphere σ)) (H : Subgroup G)
    (v : fixed ρ H) : (fixedRadial f H v : W) = radial f v := rfl

/-- **The map `f^H : S(V^H) → S(W^H)`** of the unit spheres of the fixed spaces of `H` given by an
equivariant map `f : S(V) → S(W)`. -/
def fixedSphereMap (f : EquivariantMap G (Sphere ρ) (Sphere σ)) (H : Subgroup G) :
    C(sphere (0 : fixed ρ H) 1, sphere (0 : fixed σ H) 1) := (fixedRadial f H).sphereMap

/-- The unit sphere of `V^H` is the fixed point set of `H` in `S(V)`. -/
def fixedSphereHomeomorph (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (H : Subgroup G) :
    sphere (0 : fixed ρ H) 1 ≃ₜ MulAction.fixedPoints H (Sphere ρ) :=
  let i : sphere (0 : fixed ρ H) 1 → Sphere ρ := fun x ↦
    ⟨(x : fixed ρ H), mem_sphere_zero_iff_norm.2 (norm_eq_of_mem_sphere x)⟩
  let j : MulAction.fixedPoints H (Sphere ρ) → fixed ρ H := fun y ↦
    ⟨(y : Sphere ρ), fun g hg ↦ congrArg Subtype.val (y.2 ⟨g, hg⟩)⟩
  { toFun := fun x ↦ ⟨i x, fun g ↦ Subtype.ext ((x : fixed ρ H).2 g g.2)⟩
    invFun := fun y ↦ ⟨j y, mem_sphere_zero_iff_norm.2 (Sphere.norm_coe (y : Sphere ρ))⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := (Continuous.subtype_mk
      (continuous_subtype_val.comp continuous_subtype_val) _).subtype_mk _
    continuous_invFun := (Continuous.subtype_mk
      (Sphere.continuous_coe.comp continuous_subtype_val) _).subtype_mk _ }

/-- Under the identification of `S(V^H)` with the fixed point set `S(V)^H` the map
`fixedSphereMap f H` is the restriction of `f` to the fixed points. -/
theorem fixedSphereHomeomorph_fixedSphereMap (f : EquivariantMap G (Sphere ρ) (Sphere σ))
    (H : Subgroup G) (x : sphere (0 : fixed ρ H) 1) :
    fixedSphereHomeomorph σ H (fixedSphereMap f H x) =
      f.fixedPointMap H (fixedSphereHomeomorph ρ H x) :=
  Subtype.ext (Subtype.ext (radial_coe f (fixedSphereHomeomorph ρ H x : Sphere ρ)))

section Degree

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- The degree `d(f)` of an equivariant map `f : S(V) → S(W)`, for the canonical orientations of the
complex vector spaces. -/
def degree (f : EquivariantMap G (Sphere ρ) (Sphere σ)) : ℤ := complexSphereDegree (toSphereMap f)

/-- The degree `d(f^H)` of the map `f^H : S(V^H) → S(W^H)`. It is `1` if `V^H = W^H = 0`. -/
def fixedDegree (f : EquivariantMap G (Sphere ρ) (Sphere σ)) (H : Subgroup G) : ℤ :=
  complexSphereDegree (fixedSphereMap f H)

/-- The degree `d(f)` is the degree of the radial extension of `f`. -/
theorem degree_eq (f : EquivariantMap G (Sphere ρ) (Sphere σ)) :
    degree f = (radial f).complexDegree := rfl

/-- The degree `d(f^H)` is the degree of the restriction `V^H → W^H` of the radial extension. -/
theorem fixedDegree_eq (f : EquivariantMap G (Sphere ρ) (Sphere σ)) (H : Subgroup G) :
    fixedDegree f H = (fixedRadial f H).complexDegree := by
  refine congrArg RadialMap.complexDegree (RadialMap.ext_sphere fun x ↦ ?_)
  exact RadialMap.ofSphereMap_coe _ x

/-- The degree of the map on the fixed points of the trivial group is the degree. -/
theorem fixedDegree_bot (f : EquivariantMap G (Sphere ρ) (Sphere σ)) :
    fixedDegree f ⊥ = degree f := by
  rw [fixedDegree_eq, degree_eq]
  exact (RadialMap.complexDegree_congr (LinearIsometryEquiv.ofTop V _ (fixed_bot ρ))
    (LinearIsometryEquiv.ofTop W _ (fixed_bot σ)) (fixedRadial f ⊥) (radial f) fun _ ↦ rfl).symm

end Degree

end TopComb.UnitaryRep
