module

public import TopComb.MW.LML.AssemblyFraming
public import TopComb.Homotopy.Freudenthal.Reflection

@[expose] public section

/-!
# Reflection at one endpoint of the zero-dimensional surgery sphere

For a two-point core the transverse orientation of either endpoint can be changed
independently. This gives the concrete change used to match the two components of
the framing group when `k = 0`.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Freudenthal

local notation "V" => fun n : ℕ => Fin n → ℝ

variable {n : ℕ}

private theorem zero_ne_coord {x : V 1} (hx : x ∈ CubeBd 1) : x 0 ≠ 0 := by
  intro h
  have he : x = 0 := funext fun j => (congrArg x (Subsingleton.elim j 0)).trans h
  have hn := mem_sphere_zero_iff_norm.1 hx
  simp [he] at hn

private theorem negCoord_invol (i : Fin n) (v : V n) : negCoord i (negCoord i v) = v := by
  ext j
  by_cases h : j = i <;> simp [negCoord_apply, h]

private theorem negCoord_norm (i : Fin n) (v : V n) : ‖negCoord i v‖ = ‖v‖ := by
  have h (v : V n) : ‖negCoord i v‖ ≤ ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    simpa only [Real.norm_eq_abs, abs_negCoord_apply] using (norm_le_pi_norm v j)
  exact (h v).antisymm (by simpa only [negCoord_invol] using h (negCoord i v))

/-- At the negative endpoint reflect a single transverse coordinate. -/
def endpointReflectMap (i : Fin n) (p : V 1 × V n) : V 1 × V n :=
  (p.1, if p.1 0 < 0 then negCoord i p.2 else p.2)

private theorem endpoint_invol (i : Fin n) (p : V 1 × V n) :
    endpointReflectMap i (endpointReflectMap i p) = p := by
  by_cases h : p.1 0 < 0 <;> simp [endpointReflectMap, h, negCoord_invol]

private theorem endpoint_norm (i : Fin n) (p : V 1 × V n) : ‖(endpointReflectMap i p).2‖ = ‖p.2‖ := by
  by_cases h : p.1 0 < 0 <;> simp [endpointReflectMap, h, negCoord_norm]

private theorem endpoint_pl (i : Fin n) : IsPiecewiseAffineOn (endpointReflectMap i) (tubeDomain 0 n) := by
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
    (ContinuousLinearMap.fst ℝ (V 1) (V n))
  let F := (ContinuousLinearMap.fst ℝ (V 1) (V n)).prod
    ((negCoord i).toLinearMap.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ (V 1) (V n)))
  let C : Bool → Set (V 1 × V n) := fun neg => if neg then {p | L p ≤ 0} else {p | -L p ≤ 0}
  let A : Bool → (V 1 × V n) →ᴬ[ℝ] (V 1 × V n) := fun neg =>
    if neg then F.toContinuousAffineMap else (ContinuousLinearMap.id ℝ _).toContinuousAffineMap
  refine isPiecewiseAffineOn_of_finite (C := C) (A := A) ?_ ?_ ?_
  · rintro (_ | _)
    · exact isConvexPolyhedron_setOf_le (-L.toContinuousAffineMap)
    · exact isConvexPolyhedron_setOf_le L.toContinuousAffineMap
  · intro x _
    rcases le_total (x.1 0) 0 with h | h
    · exact mem_iUnion.2 ⟨true, h⟩
    · exact mem_iUnion.2 ⟨false, neg_nonpos.2 h⟩
  · rintro (_ | _) p ⟨hp, hc⟩
    · have h : ¬ p.1 0 < 0 := not_lt_of_ge (neg_nonpos.1 hc)
      simp [A, endpointReflectMap, h]
    · have h : p.1 0 < 0 := lt_of_le_of_ne hc (zero_ne_coord hp.1)
      simp [A, F, endpointReflectMap, h]

/-- Reflection at one of the two endpoints as an admissible transverse block change. -/
def RibbonChange.endpointReflection (i : Fin n) : RibbonChange 0 n where
  map := endpointReflectMap i
  pl := by exact endpoint_pl i
  bij := by
    have ht : MapsTo (endpointReflectMap i) (tubeDomain 0 n) (tubeDomain 0 n) := by
      intro p hp
      exact ⟨hp.1, mem_closedBall_zero_iff.2 ((endpoint_norm i p).le.trans (mem_closedBall_zero_iff.1 hp.2))⟩
    exact ⟨ht, (Function.LeftInverse.injective (endpoint_invol i)).injOn,
      fun p hp => ⟨_, ht hp, endpoint_invol i p⟩⟩
  boundary := by intro p _; rw [endpoint_norm]

/-- The zero section is fixed, as required to preserve the annular ray after stabilization. -/
theorem RibbonChange.endpointReflection_zero (i : Fin n) (x : V 1) :
    (endpointReflection i).map (x,0) = (x,0) := by
  change endpointReflectMap i (x,0) = (x,0)
  simp [endpointReflectMap]

/-- The negative endpoint has exactly one reflected coordinate; the positive endpoint is unchanged. -/
theorem RibbonChange.endpointReflection_endpoints (i : Fin n) (v : V n) :
    (endpointReflection i).map ((fun _ => -1), v) = ((fun _ => -1), negCoord i v) ∧
    (endpointReflection i).map ((fun _ => 1), v) = ((fun _ => 1), v) := by
  change (endpointReflectMap i ((fun _ => -1),v) = _) ∧ (endpointReflectMap i ((fun _ => 1),v) = _)
  norm_num [endpointReflectMap]

end TopComb.MW.LinearFrame.LML
