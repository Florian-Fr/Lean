module

public import TopComb.KTheory.EquivariantPairs.NearIdempotents
public import TopComb.KTheory.EquivariantPeriodicity.CompressedIdempotents

/-!
# Near idempotents and conjugate-linear symmetries

The idempotent `TopComb.nearIdem t` near an element `t` of a complex Banach algebra is natural for
conjugate-linear continuous ring automorphisms (`TopComb.nearIdem_conj_antilinear`): complex
conjugation maps the circle `|z| = 1/2` of the Riesz projection to itself.

Let `W : H → E` and `W' : E → H` be operators with `W' W = 1`, and let `J` be a conjugate-linear
homeomorphism of `E` which commutes with the projection `W W'` and with an operator `M`. Then the
conjugate-linear operator `W' J W` of `H` commutes with the idempotent
`TopComb.compressedIdem W W' M` (`TopComb.compressedIdem_antilinear`).
-/

@[expose] public section

noncomputable section

open Complex Metric MeasureTheory
open scoped Real ComplexConjugate

namespace TopComb

open KTheory

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

theorem pencilInv_antilinear (φ : A ≃+* A) (hs : ∀ (c : ℂ) a, φ (c • a) = conj c • φ a) (a b : A)
    (z : ℂ) : φ (pencilInv a b z) = pencilInv (φ a) (φ b) (conj z) := by
  rw [pencilInv, pencilInv, ← hs, ← map_add]
  by_cases h : IsUnit (z • a + b)
  · obtain ⟨u, hu⟩ := h
    rw [← hu, Ring.inverse_unit]
    exact (Ring.inverse_unit (Units.map (φ : A →* A) u)).symm
  · rw [Ring.inverse_non_unit _ h, map_zero, Ring.inverse_non_unit]
    exact fun h' ↦ h (by simpa using h'.map φ.symm)

variable [CompleteSpace A]

/-- The Riesz projection of a pencil for a circle with the centre zero is natural for
conjugate-linear continuous ring automorphisms. -/
theorem rieszProj_antilinear (φ : A ≃+* A) (hc : Continuous φ)
    (hs : ∀ (c : ℂ) a, φ (c • a) = conj c • φ a) (a b : A) (r : ℝ)
    (hi : CircleIntegrable (fun z ↦ pencilInv a b z * a) 0 r) :
    φ (rieszProj a b r) = rieszProj (φ a) (φ b) r := by
  let L : A →L[ℝ] A := ⟨⟨⟨φ, map_add φ⟩, fun c x ↦ by simpa using hs (c : ℂ) x⟩, hc⟩
  have hL (x : A) : L x = φ x := rfl
  let f (θ : ℝ) : A :=
    deriv (circleMap 0 r) θ • (pencilInv (φ a) (φ b) (circleMap 0 r θ) * φ a)
  have key : φ (∮ z in C(0, r), pencilInv a b z * a) =
      -∮ z in C(0, r), pencilInv (φ a) (φ b) z * φ a := by
    rw [circleIntegral, circleIntegral, ← hL, ← L.intervalIntegral_comp_comm hi.out]
    have e (θ : ℝ) : L (deriv (circleMap 0 r) θ • (pencilInv a b (circleMap 0 r θ) * a)) =
        -f (-θ) := by
      have h1 : conj (circleMap 0 r θ) = circleMap 0 r (-θ) := by
        simp [circleMap, ← Complex.exp_conj]
      rw [hL, hs, map_mul, pencilInv_antilinear φ hs, h1]
      simp only [f, deriv_circleMap]
      rw [map_mul, h1, conj_I, mul_neg, neg_smul]
    simp only [e, intervalIntegral.integral_neg]
    congr 1
    rw [intervalIntegral.integral_comp_neg f]
    have hp : Function.Periodic f (2 * π) := by
      intro θ
      simp only [f, deriv_circleMap, periodic_circleMap 0 r θ]
    have h2 := hp.intervalIntegral_add_eq (-(2 * π)) 0
    rw [neg_add_cancel, zero_add] at h2
    rw [neg_zero]
    exact h2
  rw [rieszProj, rieszProj, hs, key, smul_neg, ← neg_smul]
  congr 1
  simp [Complex.conj_ofNat]

/-- **Conjugate-linear naturality of the near idempotent.** A conjugate-linear continuous ring
automorphism commutes with `TopComb.nearIdem`. -/
theorem nearIdem_antilinear (φ : A ≃+* A) (hc : Continuous φ)
    (hs : ∀ (c : ℂ) a, φ (c • a) = conj c • φ a) {t : A} (ht : ‖t * t - t‖ < 1 / 6) :
    φ (nearIdem t) = nearIdem (φ t) := by
  have hu := pencilUnitOn_near ht
  rw [nearIdem, rieszProj_antilinear φ hc hs, nearIdem, map_sub, map_one]
  refine ((continuousOn_pencilInv hu).mono ?_ |>.mul continuousOn_const).circleIntegrable
    (by norm_num)
  exact sphere_subset_annulus (by norm_num) le_rfl

end Algebra

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The conjugate-linear ring automorphism `T ↦ J T J'` of the operators on `E`, for a
conjugate-linear operator `J` with the inverse `J'`. -/
def antilinearConj (J J' : E →L⋆[ℂ] E) (h : ∀ v, J (J' v) = v) (h' : ∀ v, J' (J v) = v) :
    (E →L[ℂ] E) ≃+* (E →L[ℂ] E) where
  toFun T := J.comp (T.comp J')
  invFun T := J'.comp (T.comp J)
  left_inv T := by
    ext v
    change J' (J (T (J' (J v)))) = T v
    rw [h', h']
  right_inv T := by
    ext v
    change J (J' (T (J (J' v)))) = T v
    rw [h, h]
  map_mul' S T := by
    ext v
    change J (S (T (J' v))) = J (S (J' (J (T (J' v)))))
    rw [h']
  map_add' S T := by
    ext v
    exact J.map_add _ _

variable {J J' : E →L⋆[ℂ] E} (h : ∀ v, J (J' v) = v) (h' : ∀ v, J' (J v) = v)

theorem antilinearConj_apply (T : E →L[ℂ] E) (v : E) :
    antilinearConj J J' h h' T v = J (T (J' v)) := rfl

theorem continuous_antilinearConj : Continuous (antilinearConj J J' h h') := by
  refine AddMonoidHomClass.continuous_of_bound (antilinearConj J J' h h') (‖J‖ * ‖J'‖) fun T ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  calc ‖J (T (J' v))‖ ≤ ‖J‖ * (‖T‖ * (‖J'‖ * ‖v‖)) :=
        (J.le_opNorm _).trans (by gcongr; exact (T.le_opNorm _).trans (by
          gcongr; exact J'.le_opNorm _))
    _ = _ := by ring

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace E]

/-- **Conjugate-linear symmetries of a compressed idempotent.** If the conjugate-linear operator `J`
commutes with the projection `W W'` and with the operator `M`, then `W' J W` commutes with the
idempotent `compressedIdem W W' M`. -/
theorem compressedIdem_antilinear {W : H →L[ℂ] E} {W' : E →L[ℂ] H} {M : E →L[ℂ] E}
    (hW : W' ∘L W = .id ℂ H) (h : ∀ v, J (J' v) = v) (h' : ∀ v, J' (J v) = v)
    (hP : ∀ v, J (W (W' v)) = W (W' (J v))) (hM : ∀ v, J (M v) = M (J v))
    (ht : ‖(W ∘L W') * M * (W ∘L W') * ((W ∘L W') * M * (W ∘L W')) -
      (W ∘L W') * M * (W ∘L W')‖ < 1 / 6) (v : H) :
    W' (J (W (compressedIdem W W' M v))) = compressedIdem W W' M (W' (J (W v))) := by
  set t := (W ∘L W') * M * (W ∘L W') with ht'
  have hWW (v : H) : W' (W v) = v := DFunLike.congr_fun hW v
  have h1 (u : E) : J (t u) = t (J u) := by
    change J (W (W' (M (W (W' u))))) = W (W' (M (W (W' (J u)))))
    rw [hP, hM, hP]
  have h2 : antilinearConj J J' h h' t = t := by
    ext u
    rw [antilinearConj_apply, h1, h]
  have h3 := nearIdem_antilinear (antilinearConj J J' h h') (continuous_antilinearConj h h')
    (fun c T ↦ by ext u; exact J.map_smulₛₗ c _) ht
  rw [h2] at h3
  have h4 (u : E) : J (nearIdem t u) = nearIdem t (J u) := by
    have h5 := DFunLike.congr_fun h3 (J u)
    rwa [antilinearConj_apply, h'] at h5
  change W' (J (W (W' (nearIdem t (W v))))) = W' (nearIdem t (W (W' (J (W v)))))
  rw [hP, hWW, h4, ← hP, hWW]

end Operators

end TopComb
