module

public import TopComb.Index.BorsukDegree

/-!
# Radial extension of sphere homeomorphisms

For the cylinder argument of Kushkuley and Balanov, Theorem 2.1, an action on the
target sphere extends to the ambient vector space. The extension fixes zero and
preserves the radius. No linearity of the sphere action is required.
-/

@[expose] public section

noncomputable section

open Metric TopComb.BorsukDegree

namespace TopComb.EquivHopf

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (e : sphere (0 : V) 1 ≃ₜ sphere (0 : V) 1)

private theorem coneMap_smul (f : C(sphere (0 : V) 1, sphere (0 : V) 1))
    {r : ℝ} (hr : 0 ≤ r) (x : sphere (0 : V) 1) :
    coneMap f (r • (x : V)) = r • (f x : V) := by
  rcases hr.eq_or_lt with he | h
  · subst r
    simp [coneMap]
  have hn : ‖r • (x : V)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr, mem_sphere_zero_iff_norm.mp x.property, mul_one]
  have hz : r • (x : V) ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne h.ne')
  have hx : (⟨‖r • (x : V)‖⁻¹ • r • (x : V), normalize_mem_sphere hz⟩ :
      sphere (0 : V) 1) = x := Subtype.ext (by
    change ‖r • (x : V)‖⁻¹ • r • (x : V) = x
    rw [hn, inv_smul_smul₀ h.ne'])
  rw [coneMap, dite_eq_right hz, hx, hn]

local notation "S" => sphere (0 : V) 1

/-- Coning the inverse undoes the radial extension on each ray and at the origin. -/
theorem coneMap_leftInverse :
    Function.LeftInverse (coneMap (e.symm : C(S, S))) (coneMap (e : C(S, S))) := by
  intro x
  by_cases hx : x = 0
  · simp [hx, coneMap]
  let u : sphere (0 : V) 1 := ⟨‖x‖⁻¹ • x, normalize_mem_sphere hx⟩
  have he : ‖x‖ • (u : V) = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x
  calc
    _ = coneMap (e.symm : C(S, S)) (‖x‖ • (e u : V)) := by
      apply congrArg (coneMap (e.symm : C(S, S)))
      rw [coneMap, dite_eq_right hx]
      rfl
    _ = _ := by
      rw [coneMap_smul _ (norm_nonneg x) (e u)]
      change ‖x‖ • (e.symm (e u) : V) = _
      rw [e.symm_apply_apply, he]

/-- Radial extension of a sphere homeomorphism to the ambient normed space,
with inverse given by the extension of the inverse homeomorphism. -/
def radialHomeomorph : V ≃ₜ V where
  toFun := coneMap (e : C(S, S))
  invFun := coneMap (e.symm : C(S, S))
  left_inv := coneMap_leftInverse e
  right_inv := coneMap_leftInverse e.symm
  continuous_toFun := continuous_coneMap _
  continuous_invFun := continuous_coneMap _

theorem radialHomeomorph_zero : radialHomeomorph e 0 = 0 := by
  change coneMap (e : C(S, S)) 0 = 0
  simp [coneMap]

/-- **Radial extension on each ray** (Kushkuley and Balanov, Theorem 2.1). -/
theorem radialHomeomorph_smul {r : ℝ} (hr : 0 ≤ r) (x : sphere (0 : V) 1) :
    radialHomeomorph e (r • (x : V)) = r • (e x : V) :=
  coneMap_smul (e : C(S, S)) hr x

end TopComb.EquivHopf
