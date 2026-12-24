module

public import TopComb.GCW.Lefschetz.RepresentationUnits
public import TopComb.AdditiveInvariant.GComplex.ProductComplex
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere

/-!
# The class of a representation sphere in the Burnside ring

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV (2.10), pp. 242–243, for finite groups.
Let `V` be an orthogonal representation of the finite group `G`, and `S(V)` its unit sphere.

* `S(V)^H = S(V^H)` is a sphere of dimension `dim V^H - 1`, with
  `χ(S(V)^H) = 1 - (-1)^(dim V^H)` (`eulerChar_fixed_unitSphere`).
* `BurnsideRing.representationSphereClass ρ = [S(V)]` is the element of `A(G)` with the marks
  `χ(S(V)^H)` (`mark_representationSphereClass`), and `e(V) = 1 - [S(V)]`. An element of `A(G)` is
  determined by its marks. If `X` is a finite `G`-complex with fixed point sets homotopy equivalent to
  those of `S(V)`, then `[S(V)]` is the class of `X` (`cellSum_eq_representationSphereClass`).
-/

@[expose] public section

noncomputable section

open Module TauCeti

universe u

namespace TopComb

section Sphere

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : Representation ℝ G V)

/-- The action of `G` on the unit sphere `S(V)` of an orthogonal representation. -/
@[instance_reducible]
def unitSphereAction (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) : MulAction G (Metric.sphere (0 : V) 1) where
  smul g v := ⟨ρ g v, by rw [mem_sphere_zero_iff_norm, hρ, mem_sphere_zero_iff_norm.1 v.2]⟩
  one_smul v := Subtype.ext (by
    change ρ 1 v.1 = v.1
    rw [map_one, one_apply_eq_self])
  mul_smul g h v := Subtype.ext (by
    change ρ (g * h) v.1 = ρ g (ρ h v.1)
    rw [map_mul, mul_apply_eq_comp])

/-- `S(V)^H` is the unit sphere of `V^H`. -/
def fixedUnitSphereHomeomorph (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) (H : Subgroup G) :
    letI := unitSphereAction ρ hρ
    fixedSubMulAction H (Metric.sphere (0 : V) 1) ≃ₜ
      Metric.sphere (0 : repFixedSpace ρ H) 1 :=
  letI := unitSphereAction ρ hρ
  { toFun := fun v => ⟨⟨v.1.1, (mem_repFixedSpace ρ).2 fun g hg =>
        congrArg Subtype.val (v.2 g hg)⟩,
      mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 v.1.2)⟩
    invFun := fun v => ⟨⟨v.1.1, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 v.2)⟩,
      fun g hg => Subtype.ext ((mem_repFixedSpace ρ).1 v.1.2 g hg)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

variable [FiniteDimensional ℝ V]

/-- `S(V)^H` has the homotopy type of a finite CW complex. -/
theorem finiteCWType_fixed_unitSphere (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) (H : Subgroup G) :
    letI := unitSphereAction ρ hρ
    FiniteCWType (fixedSubMulAction H (Metric.sphere (0 : V) 1)) :=
  letI := unitSphereAction ρ hρ
  (fixedUnitSphereHomeomorph ρ hρ H).toHomotopyEquiv.finiteCWType

/-- `χ(S(V)^H) = 1 - (-1)^(dim V^H)`. -/
theorem eulerChar_fixed_unitSphere (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) (H : Subgroup G) :
    letI := unitSphereAction ρ hρ
    letI := finiteCWType_fixed_unitSphere ρ hρ H
    eulerChar (fixedSubMulAction H (Metric.sphere (0 : V) 1)) =
      1 - (-1) ^ finrank ℝ (repFixedSpace ρ H) := by
  let _ := unitSphereAction ρ hρ
  have := finiteCWType_fixed_unitSphere ρ hρ H
  rw [(fixedUnitSphereHomeomorph ρ hρ H).toHomotopyEquiv.eulerChar_eq]
  exact eulerChar_sphere_eq_one_sub

end Sphere

namespace BurnsideRing

section Class

variable {G : Type*} [Group G] [Finite G] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (ρ : Representation ℝ G V)

/-- **The class `[S(V)]`** of the unit sphere of an orthogonal representation in the Burnside ring:
the element with the marks `χ(S(V)^H)`; see `mark_representationSphereClass`. -/
def representationSphereClass : BurnsideRing G := 1 - representationUnit ρ

/-- `φ_H([S(V)]) = χ(S(V)^H)`. -/
theorem mark_representationSphereClass (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) (H : Subgroup G) :
    letI := unitSphereAction ρ hρ
    letI := finiteCWType_fixed_unitSphere ρ hρ H
    mark H (representationSphereClass ρ) =
      eulerChar (fixedSubMulAction H (Metric.sphere (0 : V) 1)) := by
  rw [eulerChar_fixed_unitSphere ρ hρ, representationSphereClass, map_sub, map_one,
    mark_representationUnit]

/-- `e(V) = 1 - [S(V)]`. -/
theorem representationUnit_eq_one_sub : representationUnit ρ = 1 - representationSphereClass ρ := by
  rw [representationSphereClass, sub_sub_cancel]

end Class

/-- If the fixed point sets of a finite `G`-complex `X` are homotopy equivalent to those of `S(V)`,
in particular if `X` is `G`-homotopy equivalent to `S(V)`, then `[S(V)]` is the class
`∑ (-1)ⁿ [G/H]` of `X`, the sum over the cells `G/H × Dⁿ`. -/
theorem cellSum_eq_representationSphereClass {G V : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Finite G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (ρ : Representation ℝ G V) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) (X : FiniteGComplex G)
    (h : letI := unitSphereAction ρ hρ
      ∀ H : Subgroup G, Nonempty (ContinuousMap.HomotopyEquiv (fixedSubMulAction H X.space)
        (fixedSubMulAction H (Metric.sphere (0 : V) 1)))) :
    X.cellSum orbitClass = representationSphereClass ρ := by
  let _ := unitSphereAction ρ hρ
  refine ext_mark fun H => ?_
  have := finiteCWType_fixed_unitSphere ρ hρ H
  have := (X.finiteCWType_fixed_and_eulerChar H).choose
  rw [mark_representationSphereClass ρ hρ, ← X.eulerChar_fixed]
  exact (h H).some.eulerChar_eq

end BurnsideRing

end TopComb
