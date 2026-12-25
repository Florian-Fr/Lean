module

public import TopComb.TransformationGroups.SemifreeDisks.LinearOrbits
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# The fixed subspace of an orthogonal circle action

For a linear isometric action of the circle on an inner product space `V`, the space `V` is the
orthogonal sum of the fixed subspace `fixedSubspace V` and its invariant complement. A unit vector
with nonzero fixed part is determined by its normal part and the direction of its fixed part
(`joinVec`, `joinVec_eq`).
-/

@[expose] public section

noncomputable section

open Set Topology Module
open scoped InnerProductSpace

namespace TopComb.SemifreeDisks

variable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [DistribMulAction Circle V]
  [SMulCommClass Circle ℝ V]

/-- The subspace of the vectors that are fixed by the circle. -/
def fixedSubspace : Submodule ℝ V where
  carrier := {v | ∀ g : Circle, g • v = v}
  add_mem' hv hw g := by rw [smul_add, hv g, hw g]
  zero_mem' g := smul_zero g
  smul_mem' c v hv g := by rw [smul_comm, hv g]

variable {V}

theorem mem_fixedSubspace {v : V} : v ∈ fixedSubspace V ↔ ∀ g : Circle, g • v = v := Iff.rfl

theorem inner_smul_smul_of_norm (hiso : ∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖) (g : Circle)
    (v w : V) : ⟪g • v, g • w⟫_ℝ = ⟪v, w⟫_ℝ :=
  LinearIsometry.inner_map_map
    { toFun := fun v => g • v
      map_add' := smul_add g
      map_smul' := fun c v => smul_comm g c v
      norm_map' := hiso g } v w

theorem smul_mem_orthogonal (hiso : ∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖) (g : Circle) (v : V)
    (hv : v ∈ (fixedSubspace V)ᗮ) : g • v ∈ (fixedSubspace V)ᗮ := fun u hu => by
  rw [← hu g, inner_smul_smul_of_norm hiso]
  exact hv u hu

variable [FiniteDimensional ℝ V]

/-- The fixed part of a vector. -/
def fixedPart (v : V) : V := (fixedSubspace V).starProjection v

/-- The normal part of a vector. -/
def normalPart (v : V) : V := v - fixedPart v

theorem fixedPart_mem (v : V) : fixedPart v ∈ fixedSubspace V :=
  Submodule.starProjection_apply_mem _ _

theorem normalPart_mem (v : V) : normalPart v ∈ (fixedSubspace V)ᗮ :=
  Submodule.sub_starProjection_mem_orthogonal _

theorem normalPart_add_fixedPart (v : V) : normalPart v + fixedPart v = v := sub_add_cancel _ _

theorem continuous_fixedPart : Continuous (fixedPart : V → V) :=
  (fixedSubspace V).starProjection.continuous

theorem continuous_normalPart : Continuous (normalPart : V → V) :=
  continuous_id.sub continuous_fixedPart

/-- The two parts of a sum of vectors of the two summands. -/
theorem fixedPart_add {z s : V} (hz : z ∈ (fixedSubspace V)ᗮ) (hs : s ∈ fixedSubspace V) :
    fixedPart (z + s) = s := by
  refine Submodule.eq_starProjection_of_mem_orthogonal hs ?_
  rwa [add_sub_cancel_right]

theorem normalPart_add {z s : V} (hz : z ∈ (fixedSubspace V)ᗮ) (hs : s ∈ fixedSubspace V) :
    normalPart (z + s) = z := by
  rw [normalPart, fixedPart_add hz hs, add_sub_cancel_right]

theorem fixedPart_smul (hiso : ∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖) (g : Circle) (v : V) :
    fixedPart (g • v) = fixedPart v := by
  conv_lhs => rw [← normalPart_add_fixedPart v, smul_add, fixedPart_mem v g]
  exact fixedPart_add (smul_mem_orthogonal hiso g _ (normalPart_mem v)) (fixedPart_mem v)

theorem normalPart_smul (hiso : ∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖) (g : Circle) (v : V) :
    normalPart (g • v) = g • normalPart v := by
  conv_lhs => rw [← normalPart_add_fixedPart v, smul_add, fixedPart_mem v g]
  exact normalPart_add (smul_mem_orthogonal hiso g _ (normalPart_mem v)) (fixedPart_mem v)

theorem normalPart_eq_zero_iff {v : V} : normalPart v = 0 ↔ v ∈ fixedSubspace V := by
  rw [normalPart, sub_eq_zero, eq_comm]
  exact Submodule.starProjection_eq_self_iff

theorem norm_sq_eq_parts (v : V) : ‖v‖ ^ 2 = ‖normalPart v‖ ^ 2 + ‖fixedPart v‖ ^ 2 := by
  have h : ⟪normalPart v, fixedPart v⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact normalPart_mem v _ (fixedPart_mem v)
  have := norm_add_sq_real (normalPart v) (fixedPart v)
  rw [normalPart_add_fixedPart, h] at this
  linarith

/-- The unit vector with normal part `z` and fixed part in the direction of the unit vector `s`. -/
def joinVec (z s : V) : V := z + Real.sqrt (1 - ‖z‖ ^ 2) • s

section Join

variable {z s : V} (hz : z ∈ (fixedSubspace V)ᗮ) (hs : s ∈ fixedSubspace V) (hs1 : ‖s‖ = 1)
  (hz1 : ‖z‖ < 1)

include hz hs

theorem normalPart_joinVec : normalPart (joinVec z s) = z :=
  normalPart_add hz (Submodule.smul_mem _ _ hs)

theorem fixedPart_joinVec : fixedPart (joinVec z s) = Real.sqrt (1 - ‖z‖ ^ 2) • s :=
  fixedPart_add hz (Submodule.smul_mem _ _ hs)

include hs1 hz1

theorem norm_joinVec : ‖joinVec z s‖ = 1 := by
  have h := norm_sq_eq_parts (joinVec z s)
  rw [normalPart_joinVec hz hs, fixedPart_joinVec hz hs, norm_smul, hs1, mul_one,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt
      (by nlinarith [norm_nonneg z]), add_sub_cancel] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h, one_pow])

theorem direction_joinVec :
    ‖fixedPart (joinVec z s)‖⁻¹ • fixedPart (joinVec z s) = s := by
  have h : 0 < Real.sqrt (1 - ‖z‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg z])
  rw [fixedPart_joinVec hz hs, norm_smul, hs1, mul_one, Real.norm_of_nonneg h.le, smul_smul,
    inv_mul_cancel₀ h.ne', one_smul]

end Join

/-- The fixed part of a unit vector with normal part of norm less than `1` is not zero. -/
theorem fixedPart_ne_zero {v : V} (hv : ‖v‖ = 1) (hz : ‖normalPart v‖ < 1) : fixedPart v ≠ 0 := by
  intro h
  have := norm_sq_eq_parts v
  rw [hv, h, norm_zero] at this
  nlinarith [norm_nonneg (normalPart v)]

theorem joinVec_eq {v : V} (hv : ‖v‖ = 1) (hz : ‖normalPart v‖ < 1) :
    joinVec (normalPart v) (‖fixedPart v‖⁻¹ • fixedPart v) = v := by
  have h0 := norm_ne_zero_iff.2 (fixedPart_ne_zero hv hz)
  have h : Real.sqrt (1 - ‖normalPart v‖ ^ 2) = ‖fixedPart v‖ := by
    have := norm_sq_eq_parts v
    rw [hv] at this
    rw [show 1 - ‖normalPart v‖ ^ 2 = ‖fixedPart v‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  rw [joinVec, h, smul_smul, mul_inv_cancel₀ h0, one_smul, normalPart_add_fixedPart]

omit [DistribMulAction Circle V] [SMulCommClass Circle ℝ V] [FiniteDimensional ℝ V] in
theorem continuous_joinVec : Continuous fun p : V × V => joinVec p.1 p.2 := by
  unfold joinVec
  fun_prop

end TopComb.SemifreeDisks
