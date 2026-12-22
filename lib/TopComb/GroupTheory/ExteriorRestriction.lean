module

public import TopComb.GroupTheory.ExteriorCyclic

/-!
# Restriction of the continuous representation ring

Restriction along a continuous homomorphism into a compact group commutes
with the signed exterior polynomial, its specialization and all the exterior
power operations on virtual classes.
-/

@[expose] public section

noncomputable section

open TauCeti

namespace TopComb.ExteriorCharacters

variable {k G H : Type*} [RCLike k] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] (φ : H →* G) (hφ : Continuous φ)

include hφ in
theorem exists_restriction (x : contRepRing k G) :
    ∃ y : contRepRing k H, contRepRingToRepRing k H y =
      repRingRes k φ (contRepRingToRepRing k G x) := by
  obtain ⟨V, W, rfl⟩ := exists_difference x
  refine ⟨SplitK0.of (restrict φ hφ V) - SplitK0.of (restrict φ hφ W), ?_⟩
  simp only [map_sub, contRepRingToRepRing_of, repRingRes_of]
  rfl

variable [IsTopologicalGroup H] [CompactSpace H]

/-- Restriction on the continuous representation ring. -/
def res (k : Type*) [RCLike k] (φ : H →* G) (hφ : Continuous φ) :
    contRepRing k G →+* contRepRing k H where
  toFun x := (exists_restriction φ hφ x).choose
  map_zero' := forget_injective (by rw [(exists_restriction φ hφ _).choose_spec]; simp)
  map_one' := forget_injective (by rw [(exists_restriction φ hφ _).choose_spec]; simp)
  map_add' x y := forget_injective (by
    rw [(exists_restriction φ hφ _).choose_spec, map_add, map_add, map_add,
      (exists_restriction φ hφ _).choose_spec, (exists_restriction φ hφ _).choose_spec])
  map_mul' x y := forget_injective (by
    rw [(exists_restriction φ hφ _).choose_spec, map_mul, map_mul, map_mul,
      (exists_restriction φ hφ _).choose_spec, (exists_restriction φ hφ _).choose_spec])

theorem forget_res (x : contRepRing k G) :
    contRepRingToRepRing k H (res k φ hφ x) =
      repRingRes k φ (contRepRingToRepRing k G x) :=
  (exists_restriction φ hφ x).choose_spec

theorem res_of (V : ContFDRep k G) :
    res k φ hφ (SplitK0.of V) = SplitK0.of (restrict φ hφ V) := by
  apply forget_injective
  rw [forget_res, contRepRingToRepRing_of, repRingRes_of, contRepRingToRepRing_of]
  rfl

theorem character_res (x : contRepRing k G) (h : H) :
    character k H (res k φ hφ x) h = character k G x (φ h) := by
  simp only [character, RingHom.comp_apply, forget_res, repRingCharacter_repRingRes_apply]

theorem res_contPoly (V : ContFDRep k G) :
    (contPoly V).map (res k φ hφ) = contPoly (restrict φ hφ V) := by
  apply Polynomial.map_injective _ forget_injective
  have he : (contRepRingToRepRing k H).comp (res k φ hφ) =
      (repRingRes k φ).comp (contRepRingToRepRing k G) :=
    RingHom.ext (forget_res φ hφ)
  rw [Polynomial.map_map, he, ← Polynomial.map_map, forget_contPoly, restrict_poly,
    forget_contPoly]
  rfl

theorem res_contLambda (V : ContFDRep k G) :
    res k φ hφ (contLambda V) = contLambda (restrict φ hφ V) := by
  rw [contLambda, ← Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map, map_one,
    res_contPoly, contLambda]

variable [IsTopologicalGroup G] [CompactSpace G]

theorem res_signedSeries (x : contRepRing k G) :
    PowerSeries.map (res k φ hφ) (signedSeries x) = signedSeries (res k φ hφ x) := by
  obtain ⟨V, W, rfl⟩ := exists_difference x
  have h := congrArg (PowerSeries.map (res k φ hφ)) (signedSeries_sub V W)
  have hp (U : ContFDRep k G) :
      PowerSeries.map (res k φ hφ) (contPoly U) = contPoly (restrict φ hφ U) := by
    rw [← res_contPoly]
    ext i
    rw [Polynomial.coeff_coe, Polynomial.coeff_map, PowerSeries.coeff_map,
      Polynomial.coeff_coe]
  rw [map_mul, hp, hp] at h
  rw [map_sub, res_of, res_of]
  have hu : IsUnit (contPoly (restrict φ hφ W) : PowerSeries (contRepRing k H)) :=
    (seriesUnit (restrict φ hφ W)).isUnit
  exact hu.mul_right_cancel
    (h.trans (signedSeries_sub (restrict φ hφ V) (restrict φ hφ W)).symm)

theorem res_operation (i : ℕ) (x : contRepRing k G) :
    res k φ hφ (operation i x) = operation i (res k φ hφ x) := by
  simp only [operation, total, PowerSeries.coeff_rescale, map_mul, map_pow, map_neg, map_one,
    ← res_signedSeries, PowerSeries.coeff_map]

end TopComb.ExteriorCharacters
