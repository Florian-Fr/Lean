module

public import TopComb.EquivariantHomotopy.StableTheories.GradedRepresentations
public import TopComb.EquivariantHomotopy.StableTheory.StableExact
public import TopComb.EquivariantHomotopy.LocalizationFamilies.RelSmash

/-!
# The exchange of two 2-spheres

For a pointed `G`-space `Y` the exchange `S² ∧ S² ∧ Y → S² ∧ S² ∧ Y` of the two 2-spheres with
trivial action is homotopic to the identity (`TopComb.homotopic_exchangeTwo`). On `ℂ ⊕ ℂ` the
exchange is connected with the identity by the isomorphisms
`(u, v) ↦ (½(1 + c) u + ½(1 - c) v, ½(1 - c) u + ½(1 + c) v)` for `c` in the unit circle.
-/

@[expose] public section

noncomputable section

open CategoryTheory OnePoint unitInterval

universe u v

namespace TopComb

open PointedGSpace

/-- The isomorphism `½(1 + c) + ½(1 - c) T` of `ℂ ⊕ ℂ` for the exchange `T`. -/
def exchangePath (c : Circle) : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) where
  toFun p := ((1 + (c : ℂ)) / 2 * p.1 + (1 - (c : ℂ)) / 2 * p.2,
    (1 - (c : ℂ)) / 2 * p.1 + (1 + (c : ℂ)) / 2 * p.2)
  invFun p := ((1 + ((c⁻¹ : Circle) : ℂ)) / 2 * p.1 + (1 - ((c⁻¹ : Circle) : ℂ)) / 2 * p.2,
    (1 - ((c⁻¹ : Circle) : ℂ)) / 2 * p.1 + (1 + ((c⁻¹ : Circle) : ℂ)) / 2 * p.2)
  map_add' p q := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (by simp only [Prod.fst_add, Prod.snd_add]; ring)
  map_smul' a p := Prod.ext
    (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)
    (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)
  left_inv p := by
    have h : ((c⁻¹ : Circle) : ℂ) * (c : ℂ) = 1 := by rw [← Circle.coe_mul, inv_mul_cancel]; rfl
    refine Prod.ext ?_ ?_
    · linear_combination (p.1 - p.2) / 2 * h
    · linear_combination (p.2 - p.1) / 2 * h
  right_inv p := by
    have h : ((c⁻¹ : Circle) : ℂ) * (c : ℂ) = 1 := by rw [← Circle.coe_mul, inv_mul_cancel]; rfl
    refine Prod.ext ?_ ?_
    · linear_combination (p.1 - p.2) / 2 * h
    · linear_combination (p.2 - p.1) / 2 * h

variable (G : Type u) [Group G]

/-- The coordinates of the trivial representation `ℝ²` in `ℂ`. -/
def planeComplexEquiv : TrivialRep G 2 ≃ₗ[ℝ] ℂ := Complex.basisOneI.equivFun.symm

/-- The path from the identity to the exchange of `ℝ² ⊕ ℝ²`. -/
def planeExchange (t : I) :
    (TrivialRep G 2 × TrivialRep G 2) ≃ₗ[ℝ] (TrivialRep G 2 × TrivialRep G 2) :=
  ((planeComplexEquiv G).prodCongr (planeComplexEquiv G)).trans
    (((exchangePath (Circle.exp (Real.pi * t))).restrictScalars ℝ).trans
      ((planeComplexEquiv G).prodCongr (planeComplexEquiv G)).symm)

omit [Group G] in
theorem planeExchange_zero (w) : planeExchange G 0 w = w := by
  have h (p : ℂ × ℂ) : exchangePath 1 p = p := Prod.ext
    (by change (1 + ((1 : Circle) : ℂ)) / 2 * p.1 + (1 - ((1 : Circle) : ℂ)) / 2 * p.2 = p.1
        rw [Circle.coe_one]; ring)
    (by change (1 - ((1 : Circle) : ℂ)) / 2 * p.1 + (1 + ((1 : Circle) : ℂ)) / 2 * p.2 = p.2
        rw [Circle.coe_one]; ring)
  let e := (planeComplexEquiv G).prodCongr (planeComplexEquiv G)
  change e.symm (exchangePath (Circle.exp (Real.pi * 0)) (e w)) = w
  rw [mul_zero, Circle.exp_zero, h, e.symm_apply_apply]

omit [Group G] in
theorem planeExchange_one (w) : planeExchange G 1 w = w.swap := by
  have h1 : ((Circle.exp (Real.pi * 1) : Circle) : ℂ) = -1 := by
    rw [mul_one, Circle.coe_exp, Complex.exp_pi_mul_I]
  have h (p : ℂ × ℂ) : exchangePath (Circle.exp (Real.pi * 1)) p = p.swap := Prod.ext
    (by change (1 + (Circle.exp (Real.pi * 1) : ℂ)) / 2 * p.1 +
          (1 - (Circle.exp (Real.pi * 1) : ℂ)) / 2 * p.2 = p.2
        rw [h1]; ring)
    (by change (1 - (Circle.exp (Real.pi * 1) : ℂ)) / 2 * p.1 +
          (1 + (Circle.exp (Real.pi * 1) : ℂ)) / 2 * p.2 = p.1
        rw [h1]; ring)
  let e := (planeComplexEquiv G).prodCongr (planeComplexEquiv G)
  change e.symm (exchangePath (Circle.exp (Real.pi * 1)) (e w)) = w.swap
  rw [h, LinearEquiv.symm_apply_eq]
  rfl

omit [Group G] in
theorem continuous_planeExchange :
    Continuous fun p : I × (TrivialRep G 2 × TrivialRep G 2) ↦ planeExchange G p.1 p.2 := by
  let e := ((planeComplexEquiv G).prodCongr (planeComplexEquiv G))
  have he : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have he' : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  have hc : Continuous fun p : I × (TrivialRep G 2 × TrivialRep G 2) ↦
      ((Circle.exp (Real.pi * p.1) : Circle) : ℂ) := by fun_prop
  have h1 : Continuous fun p : I × (TrivialRep G 2 × TrivialRep G 2) ↦ (e p.2).1 :=
    continuous_fst.comp (he.comp continuous_snd)
  have h2 : Continuous fun p : I × (TrivialRep G 2 × TrivialRep G 2) ↦ (e p.2).2 :=
    continuous_snd.comp (he.comp continuous_snd)
  refine he'.comp (Continuous.prodMk ?_ ?_)
  · exact (((continuous_const.add hc).div_const 2).mul h1).add
      (((continuous_const.sub hc).div_const 2).mul h2)
  · exact (((continuous_const.sub hc).div_const 2).mul h1).add
      (((continuous_const.add hc).div_const 2).mul h2)

variable {G} (Y : PointedGSpace.{v} G)

/-- The exchange `S² ∧ S² ∧ Y → S² ∧ S² ∧ Y`. -/
def exchangeTwo : (suspension (TrivialRep G 2)).obj ((suspension (TrivialRep G 2)).obj Y) ⟶
    (suspension (TrivialRep G 2)).obj ((suspension (TrivialRep G 2)).obj Y) :=
  twistMap Y.smul_pt (TrivialRep G 2) (TrivialRep G 2)

theorem exchangeTwo_mk (s t : OnePoint (TrivialRep G 2)) (y : Y) :
    (map (exchangeTwo Y)).1 (Smash.mk s (Smash.mk t y)) = Smash.mk t (Smash.mk s y) :=
  twistMap_mk Y.smul_pt s t y

/-- **The exchange of two 2-spheres is homotopic to the identity.** -/
theorem homotopic_exchangeTwo : Homotopic (exchangeTwo Y) (𝟙 _) := by
  have h := homotopic_sphereSumMap Y.smul_pt
    (LinearEquiv.refl ℝ (TrivialRep G 2 × TrivialRep G 2))
    (swapIso (TrivialRep G 2) (TrivialRep G 2) ℝ) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (planeExchange G) (continuous_planeExchange G) (fun _ _ _ ↦ rfl) (planeExchange_zero G)
    (planeExchange_one G)
  have h1 := PointedEquivariantHomotopic.comp (PointedEquivariantHomotopic.refl
    (assocInv (V := TrivialRep G 2) (A := TrivialRep G 2) Y.smul_pt)) h
  have h2 : (assocInv (V := TrivialRep G 2) (A := TrivialRep G 2) Y.smul_pt).comp
      (assocMap Y.smul_pt) = .id G _ :=
    Subtype.ext (EquivariantMap.ext fun z ↦ assocInv_assocMap Y.smul_pt z)
  exact Homotopic.symm (h2 ▸ h1 : PointedEquivariantHomotopic (.id G _) _)

end TopComb
