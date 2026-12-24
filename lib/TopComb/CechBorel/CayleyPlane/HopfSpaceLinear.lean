module

public import TopComb.CechBorel.CayleyPlane.HopfSpaceRing

/-!
# Mapping cones of the Hopf constructions of linear multiplications

Let `B : V × V → V` be a map as in the Hopf construction such that `B(s, ·)` and `B(·, s')` are
linear isometries for two unit vectors `s`, `s'` of `V`, `dim V = n ≥ 2`. Then the mapping cone of
the Hopf construction of `B` has the cohomology ring of a projective plane `P²(n)`, over every
commutative ring.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TopComb.Cech

namespace TopComb.KTheory

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {R : Type} [CommRing R]

/-- A homeomorphism of the unit disk which preserves the boundary acts bijectively on
`Ȟ^*(D, ∂D)`. -/
theorem bijective_relPull_of_linearIsometry (L : V →ₗᵢ[ℝ] V) {f : UnitDisk V → UnitDisk V}
    (hf : Continuous f) (hf' : unitDiskBoundary V ⊆ f ⁻¹' unitDiskBoundary V)
    (h : ∀ b, (f b : V) = L b) (i : ℕ) : Function.Bijective (relPull R hf hf' i) := by
  let L' : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.ofSurjective L
    (LinearMap.injective_iff_surjective.1 L.injective)
  let e : UnitDisk V ≃ₜ UnitDisk V :=
    { toFun := f
      invFun := fun b => ⟨L'.symm b, mem_closedBall_zero_iff.2 (by
        rw [L'.symm.norm_map]
        exact norm_le_one_of_unitDisk b)⟩
      left_inv := fun b => Subtype.ext ((congrArg L'.symm (h b)).trans (L'.symm_apply_apply _))
      right_inv := fun b => Subtype.ext ((h _).trans (L'.apply_symm_apply _))
      continuous_toFun := hf
      continuous_invFun := by fun_prop }
  refine bijective_cohomologyMap_homeomorph (Smith.fieldCoeff.{0, 0} R) i e
    (A := unitDiskBoundary V) (B := unitDiskBoundary V) ?_
  ext b
  change ‖(f b : V)‖ = 1 ↔ ‖(b : V)‖ = 1
  rw [h, L.norm_map]

/-- **The mapping cone of a linear multiplication**: if `B(s, ·)` and `B(·, s')` are linear
isometries for two unit vectors `s, s'` of `V`, `dim V = n ≥ 2`, then `X ∼_R P²(n)` for every
commutative ring `R`. -/
theorem HopfSpace.isCohomologyProjectiveSpace_of_linearIsometry (B : BiradialMap V) {n : ℕ}
    (hV : finrank ℝ V = n) (hn : 2 ≤ n) {s s' : V} (hs : ‖s‖ = 1) (hs' : ‖s'‖ = 1)
    (L L' : V →ₗᵢ[ℝ] V) (hL : ∀ b, B.toFun (s, b) = L b) (hL' : ∀ a, B.toFun (a, s') = L' a) :
    IsCohomologyProjectiveSpace R (HopfSpace B) 2 n :=
  HopfSpace.isCohomologyProjectiveSpace B hV hn hs hs'
    (bijective_relPull_of_linearIsometry L _ _ (fun b => hL b) n)
    (bijective_relPull_of_linearIsometry L' _ _ (fun a => hL' a) n)

end TopComb.KTheory
