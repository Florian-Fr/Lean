module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Normed.Ring.Units

@[expose] public section

/-!
# Riesz projections of linear pencils

Atiyah–Bott, *On the periodicity theorem for complex vector bundles* (1964), §2; Atiyah,
*K-Theory*, §2.2. Let `a`, `b` be elements of a complex Banach algebra such that the pencil
`P(z) = z a + b` is invertible on a closed annulus `r₁ ≤ |z| ≤ r₂` with `r₁ < 1 < r₂`. The
*Riesz projection*
```
  Q₀ = (2πi)⁻¹ ∮_{|z| = r} P(z)⁻¹ a dz
```
does not depend on `r ∈ [r₁, r₂]` (Cauchy's theorem), is idempotent (a double contour integral
and Fubini's theorem), and splits the pencil: with `Q_∞ = (2πi)⁻¹ ∮ a P(z)⁻¹ dz`, we have
`a Q₀ = Q_∞ a`, `b Q₀ = Q_∞ b`, `P(μ)` is injective on `Q₀` for `|μ| > r₁` and on `1 - Q₀` for
`|μ| < r₂`. Hence
for `|z| = 1` and `s ∈ [0, 1]` the element
```
  M_s(z) = (z a + s b) Q₀ + (s z a + b) (1 - Q₀)
```
is left-cancellable; `M₁(z) = P(z)` and `M₀(z) = (a Q₀ + b (1 - Q₀)) (z Q₀ + 1 - Q₀)`.

* `TopComb.KTheory.rieszProj`, `rieszProj_eq_of_le`: the Riesz projection and its independence
  of the radius;
* `TopComb.KTheory.rieszProj_mul_rieszProj`: it is idempotent;
* `TopComb.KTheory.rieszHomotopy_eq_zero`: the injectivity of `M_s(z)`.
-/

noncomputable section

namespace TopComb.KTheory

open Complex Metric Set

open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-! ### Generalities on circle integrals -/

theorem circleIntegral_clm_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (L : E →L[ℂ] F) {f : ℂ → E} {R : ℝ} (hf : CircleIntegrable f 0 R) :
    (∮ z in C(0, R), L (f z)) = L (∮ z in C(0, R), f z) := by
  simp only [circleIntegral]
  rw [← L.intervalIntegral_comp_comm hf.out]
  simp only [map_smul]

omit [CompleteSpace E] in
/-- **Fubini's theorem for circle integrals** of functions continuous on a torus. -/
theorem circleIntegral_comm {F : ℂ → ℂ → E} {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hF : ContinuousOn (Function.uncurry F) (sphere 0 r ×ˢ sphere 0 R)) :
    (∮ z in C(0, r), ∮ w in C(0, R), F z w) = ∮ w in C(0, R), ∮ z in C(0, r), F z w := by
  simp only [circleIntegral, ← intervalIntegral.integral_smul]
  have hc : Continuous fun q : ℝ × ℝ =>
      deriv (circleMap 0 r) q.1 • deriv (circleMap 0 R) q.2 •
        F (circleMap 0 r q.1) (circleMap 0 R q.2) := by
    simp only [deriv_circleMap]
    refine ((continuous_circleMap 0 r).comp continuous_fst |>.mul continuous_const).smul
      (((continuous_circleMap 0 R).comp continuous_snd |>.mul continuous_const).smul ?_)
    exact hF.comp_continuous (((continuous_circleMap 0 r).comp continuous_fst).prodMk
      ((continuous_circleMap 0 R).comp continuous_snd))
      fun q => ⟨circleMap_mem_sphere _ hr _, circleMap_mem_sphere _ hR _⟩
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap]
  · refine intervalIntegral.integral_congr fun φ _ => intervalIntegral.integral_congr
      fun θ _ => ?_
    exact smul_comm _ _ _
  · refine (hc.continuousOn.integrableOn_compact ((isCompact_uIcc (a := 0) (b := 2 * π)).prod
      (isCompact_uIcc (a := 0) (b := 2 * π)))).mono_set ?_
    exact Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc

theorem circleIntegral_sub_inv_swap_of_lt {μ : ℂ} {r : ℝ} (hr : 0 ≤ r) (hμ : r < ‖μ‖) :
    (∮ z in C(0, r), (μ - z)⁻¹) = 0 := by
  have hne : ∀ z ∈ closedBall (0 : ℂ) r, μ - z ≠ 0 := fun z hz h => by
    rw [sub_eq_zero] at h
    subst h
    exact (not_le.2 hμ) (by simpa using hz)
  refine circleIntegral_eq_zero_of_differentiable_on_off_countable hr Set.countable_empty
    ((continuousOn_const.sub continuousOn_id).inv₀ hne) fun z hz => ?_
  exact ((differentiableAt_const _).sub differentiableAt_id).inv
    (hne z (ball_subset_closedBall hz.1))

theorem circleIntegral_sub_inv_swap_of_lt' {μ : ℂ} {r : ℝ} (hμ : ‖μ‖ < r) :
    (∮ z in C(0, r), (μ - z)⁻¹) = -(2 * π * I) := by
  calc (∮ z in C(0, r), (μ - z)⁻¹) = ∮ z in C(0, r), (-1) * (z - μ)⁻¹ :=
        circleIntegral.integral_congr (by linarith [norm_nonneg μ]) fun z _ => by
          rw [← neg_sub, inv_neg]; ring
    _ = -1 * ∮ z in C(0, r), (z - μ)⁻¹ := circleIntegral.integral_const_mul _ _ _ _
    _ = -(2 * π * I) := by
        rw [circleIntegral.integral_sub_inv_of_mem_ball (by simpa using hμ)]; ring

/-! ### The Riesz projection of a pencil -/

section Pencil

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The inverse `P(z)⁻¹` of the pencil `P(z) = z a + b` (zero where it is not invertible). -/
def pencilInv (a b : A) (z : ℂ) : A := Ring.inverse (z • a + b)

/-- The Riesz projection `(2πi)⁻¹ ∮_{|z| = r} P(z)⁻¹ a dz`. -/
def rieszProj (a b : A) (r : ℝ) : A := (2 * π * I)⁻¹ • ∮ z in C(0, r), pencilInv a b z * a

/-- The Riesz projection on the other side, `(2πi)⁻¹ ∮_{|z| = r} a P(z)⁻¹ dz`. -/
def rieszProjR (a b : A) (r : ℝ) : A := (2 * π * I)⁻¹ • ∮ z in C(0, r), a * pencilInv a b z

/-- The resolvent `(2πi)⁻¹ ∮_{|z| = r} (μ - z)⁻¹ P(z)⁻¹ dz`. -/
def rieszRes (a b : A) (r : ℝ) (μ : ℂ) : A :=
  (2 * π * I)⁻¹ • ∮ z in C(0, r), (μ - z)⁻¹ • pencilInv a b z

variable {a b : A} {r₁ r₂ : ℝ}

/-- The pencil is invertible on the closed annulus `r₁ ≤ |z| ≤ r₂`. -/
def PencilUnitOn (a b : A) (r₁ r₂ : ℝ) : Prop :=
  ∀ w : ℂ, r₁ ≤ ‖w‖ → ‖w‖ ≤ r₂ → IsUnit (w • a + b)

theorem two_pi_I_ne_zero : (2 * π * I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, I_ne_zero]

omit [CompleteSpace A] in
theorem pencilInv_mul {z : ℂ} (h : IsUnit (z • a + b)) : pencilInv a b z * (z • a + b) = 1 :=
  Ring.inverse_mul_cancel _ h

omit [CompleteSpace A] in
theorem mul_pencilInv {z : ℂ} (h : IsUnit (z • a + b)) : (z • a + b) * pencilInv a b z = 1 :=
  Ring.mul_inverse_cancel _ h

theorem continuousAt_pencilInv {z : ℂ} (h : IsUnit (z • a + b)) :
    ContinuousAt (pencilInv a b) z :=
  (NormedRing.inverse_continuousAt h.unit).comp_of_eq
    (by fun_prop : Continuous fun w : ℂ => w • a + b).continuousAt h.unit_spec.symm

theorem differentiableAt_pencilInv {z : ℂ} (h : IsUnit (z • a + b)) :
    DifferentiableAt ℂ (pencilInv a b) z :=
  (differentiableAt_inverse h).comp z (by fun_prop)

theorem continuousOn_pencilInv (hP : PencilUnitOn a b r₁ r₂) :
    ContinuousOn (pencilInv a b) {w | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂} := fun w hw =>
  (continuousAt_pencilInv (hP w hw.1 hw.2)).continuousWithinAt

theorem sphere_subset_annulus {r : ℝ} (h₁ : r₁ ≤ r) (h₂ : r ≤ r₂) :
    sphere (0 : ℂ) r ⊆ {w | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂} := fun w hw => by
  rw [mem_sphere_zero_iff_norm] at hw
  exact ⟨hw ▸ h₁, hw ▸ h₂⟩

theorem circleIntegral_mul_const {f : ℂ → A} {r : ℝ} (hf : CircleIntegrable f 0 r) (c : A) :
    (∮ z in C(0, r), f z * c) = (∮ z in C(0, r), f z) * c :=
  circleIntegral_clm_comm ((ContinuousLinearMap.mul ℂ A).flip c) hf

theorem circleIntegral_const_mul {f : ℂ → A} {r : ℝ} (hf : CircleIntegrable f 0 r) (c : A) :
    (∮ z in C(0, r), c * f z) = c * ∮ z in C(0, r), f z :=
  circleIntegral_clm_comm (ContinuousLinearMap.mul ℂ A c) hf

theorem circleIntegrable_pencilInv_mul (hP : PencilUnitOn a b r₁ r₂) {r : ℝ} (h₀ : 0 ≤ r)
    (h₁ : r₁ ≤ r) (h₂ : r ≤ r₂) (c : A) : CircleIntegrable (fun z => pencilInv a b z * c) 0 r :=
  ((continuousOn_pencilInv hP).mono (sphere_subset_annulus h₁ h₂)).mul continuousOn_const
    |>.circleIntegrable h₀

theorem circleIntegrable_mul_pencilInv (hP : PencilUnitOn a b r₁ r₂) {r : ℝ} (h₀ : 0 ≤ r)
    (h₁ : r₁ ≤ r) (h₂ : r ≤ r₂) (c : A) : CircleIntegrable (fun z => c * pencilInv a b z) 0 r :=
  (continuousOn_const.mul ((continuousOn_pencilInv hP).mono (sphere_subset_annulus h₁ h₂)))
    |>.circleIntegrable h₀

/-- **Independence of the radius** (Cauchy's theorem on the annulus). -/
theorem rieszProj_eq_of_le (hP : PencilUnitOn a b r₁ r₂) (h₀ : 0 < r₁) {r r' : ℝ}
    (h₁ : r₁ ≤ r) (hr : r ≤ r') (h₂ : r' ≤ r₂) : rieszProj a b r' = rieszProj a b r := by
  unfold rieszProj
  have hsub : closedBall (0 : ℂ) r' \ ball 0 r ⊆ {w | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂} := by
    intro w hw
    simp only [mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt] at hw
    exact ⟨h₁.trans hw.2, hw.1.trans h₂⟩
  have hc : ContinuousOn (fun z => pencilInv a b z * a) (closedBall 0 r' \ ball 0 r) :=
    ((continuousOn_pencilInv hP).mono hsub).mul continuousOn_const
  rw [circleIntegral_eq_of_differentiable_on_annulus_off_countable (h₀.trans_le h₁) hr
    Set.countable_empty hc fun z hz => ?_]
  have hz' : z ∈ closedBall (0 : ℂ) r' \ ball 0 r :=
    ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩
  exact (differentiableAt_pencilInv (hP z (hsub hz').1 (hsub hz').2)).mul_const _

/-- **The resolvent identity** `S(μ) P(μ) = c(μ) + Q₀`, with `c(μ) = (2πi)⁻¹ ∮ (μ - z)⁻¹ dz`. -/
theorem rieszRes_mul (hP : PencilUnitOn a b r₁ r₂) {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r₁ ≤ r)
    (h₂ : r ≤ r₂) {μ : ℂ} (hμ : ‖μ‖ ≠ r) :
    rieszRes a b r μ * (μ • a + b) =
      ((2 * π * I)⁻¹ * ∮ z in C(0, r), (μ - z)⁻¹) • 1 + rieszProj a b r := by
  have hcont : ContinuousOn (fun z : ℂ => (μ - z)⁻¹) (sphere 0 r) :=
    (continuousOn_const.sub continuousOn_id).inv₀ fun z hz h => hμ (by
      rw [sub_eq_zero.1 (show μ - z = 0 from h)]; simpa using hz)
  have hint : CircleIntegrable (fun z => (μ - z)⁻¹ • pencilInv a b z) 0 r :=
    (hcont.smul ((continuousOn_pencilInv hP).mono (sphere_subset_annulus h₁ h₂))).circleIntegrable
      h₀
  unfold rieszRes rieszProj
  rw [smul_mul_assoc, ← circleIntegral_mul_const hint, mul_smul, ← smul_add,
    ← circleIntegral.integral_smul_const]
  congr 1
  have hint1 : CircleIntegrable (fun z => (μ - z)⁻¹ • (1 : A)) 0 r :=
    (hcont.smul continuousOn_const).circleIntegrable h₀
  rw [← circleIntegral.integral_add hint1 (circleIntegrable_pencilInv_mul hP h₀ h₁ h₂ a)]
  refine circleIntegral.integral_congr h₀ fun z hz => ?_
  have hu := hP z (sphere_subset_annulus h₁ h₂ hz).1 (sphere_subset_annulus h₁ h₂ hz).2
  have hne : μ - z ≠ 0 := fun h => by
    rw [sub_eq_zero] at h
    subst h
    exact hμ (by simpa using hz)
  have e : μ • a + b = (z • a + b) + (μ - z) • a := by rw [sub_smul]; abel
  rw [smul_mul_assoc, e, mul_add, pencilInv_mul hu, mul_smul_comm, smul_add, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

/-- `a Q₀ = Q_∞ a`. -/
theorem mul_rieszProj (hP : PencilUnitOn a b r₁ r₂) {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r₁ ≤ r)
    (h₂ : r ≤ r₂) : a * rieszProj a b r = rieszProjR a b r * a := by
  unfold rieszProj rieszProjR
  rw [mul_smul_comm, smul_mul_assoc, ← circleIntegral_const_mul
    (circleIntegrable_pencilInv_mul hP h₀ h₁ h₂ a), ← circleIntegral_mul_const
    (circleIntegrable_mul_pencilInv hP h₀ h₁ h₂ a)]
  simp only [mul_assoc]

/-- `b Q₀ = Q_∞ b`. -/
theorem mul_rieszProj' (hP : PencilUnitOn a b r₁ r₂) {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r₁ ≤ r)
    (h₂ : r ≤ r₂) : b * rieszProj a b r = rieszProjR a b r * b := by
  unfold rieszProj rieszProjR
  rw [mul_smul_comm, smul_mul_assoc, ← circleIntegral_const_mul
    (circleIntegrable_pencilInv_mul hP h₀ h₁ h₂ a), ← circleIntegral_mul_const
    (circleIntegrable_mul_pencilInv hP h₀ h₁ h₂ a)]
  congr 1
  refine circleIntegral.integral_congr h₀ fun z hz => ?_
  have hu := hP z (sphere_subset_annulus h₁ h₂ hz).1 (sphere_subset_annulus h₁ h₂ hz).2
  have e : b = (z • a + b) - z • a := by abel
  calc b * (pencilInv a b z * a) = ((z • a + b) - z • a) * pencilInv a b z * a := by
        rw [← e, mul_assoc]
    _ = a - z • (a * pencilInv a b z * a) := by
        rw [sub_mul, sub_mul, mul_pencilInv hu, one_mul, smul_mul_assoc, smul_mul_assoc]
    _ = a * pencilInv a b z * ((z • a + b) - z • a) := by
        rw [mul_sub, mul_assoc a (pencilInv a b z) (z • a + b), pencilInv_mul hu, mul_one,
          mul_smul_comm]
    _ = a * pencilInv a b z * b := by rw [← e]

theorem rieszRes_mul_of_lt (hP : PencilUnitOn a b r₁ r₂) {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r₁ ≤ r)
    (h₂ : r ≤ r₂) {μ : ℂ} (hμ : r < ‖μ‖) :
    rieszRes a b r μ * (μ • a + b) = rieszProj a b r := by
  rw [rieszRes_mul hP h₀ h₁ h₂ hμ.ne', circleIntegral_sub_inv_swap_of_lt h₀ hμ, mul_zero,
    zero_smul, zero_add]

theorem rieszRes_mul_of_gt (hP : PencilUnitOn a b r₁ r₂) {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r₁ ≤ r)
    (h₂ : r ≤ r₂) {μ : ℂ} (hμ : ‖μ‖ < r) :
    rieszRes a b r μ * (μ • a + b) = rieszProj a b r - 1 := by
  rw [rieszRes_mul hP h₀ h₁ h₂ hμ.ne, circleIntegral_sub_inv_swap_of_lt' hμ, mul_neg,
    inv_mul_cancel₀ two_pi_I_ne_zero, neg_smul, one_smul]
  abel

theorem rieszProj_mul_eq_zero {r : ℝ} {v : A} (hr : CircleIntegrable (fun z => pencilInv a b z * a)
    0 r) (hv : a * v = 0) : rieszProj a b r * v = 0 := by
  unfold rieszProj
  rw [smul_mul_assoc, ← circleIntegral_mul_const hr]
  simp [mul_assoc, hv, circleIntegral]

/-- **Idempotency of the Riesz projection**, `Q₀(r₁) Q₀(r₂) = Q₀(r₁)`, by Fubini's theorem for the
double contour integral. -/
theorem rieszProj_mul_rieszProj (hP : PencilUnitOn a b r₁ r₂) (h₀ : 0 < r₁) (h₁₂ : r₁ < r₂) :
    rieszProj a b r₁ * rieszProj a b r₂ = rieszProj a b r₁ := by
  have hV : ContinuousOn (fun z => pencilInv a b z * a) (sphere 0 r₁) :=
    ((continuousOn_pencilInv hP).mono (sphere_subset_annulus le_rfl h₁₂.le)).mul
      continuousOn_const
  have hne : ∀ w ∈ sphere (0 : ℂ) r₂, ∀ z ∈ sphere (0 : ℂ) r₁, w - z ≠ 0 := fun w hw z hz h => by
    rw [sub_eq_zero] at h
    subst h
    rw [mem_sphere_zero_iff_norm] at hw hz
    exact h₁₂.ne (hz.symm.trans hw)
  -- `Q₀(r₁) P(w)⁻¹ a = S(w) a` for `|w| = r₂`
  have hS : ∀ w ∈ sphere (0 : ℂ) r₂, rieszProj a b r₁ * (pencilInv a b w * a) =
      (2 * π * I)⁻¹ • ∮ z in C(0, r₁), (w - z)⁻¹ • (pencilInv a b z * a) := by
    intro w hw
    have hw' : ‖w‖ = r₂ := by simpa using hw
    have hu := hP w (hw' ▸ h₁₂.le) hw'.le
    have hint : CircleIntegrable (fun z => (w - z)⁻¹ • pencilInv a b z) 0 r₁ :=
      (((continuousOn_const.sub continuousOn_id).inv₀ fun z hz => hne w hw z hz).smul
        ((continuousOn_pencilInv hP).mono (sphere_subset_annulus le_rfl h₁₂.le))).circleIntegrable
        h₀.le
    rw [← rieszRes_mul_of_lt hP h₀.le le_rfl h₁₂.le (hw' ▸ h₁₂), mul_assoc,
      ← mul_assoc (w • a + b), mul_pencilInv hu, one_mul, rieszRes, smul_mul_assoc,
      ← circleIntegral_mul_const hint]
    simp only [smul_mul_assoc]
  have hF : ContinuousOn (Function.uncurry fun w z => (w - z)⁻¹ • (pencilInv a b z * a))
      (sphere (0 : ℂ) r₂ ×ˢ sphere 0 r₁) := by
    refine ContinuousOn.smul ?_ (hV.comp continuousOn_snd fun q hq => hq.2)
    exact (continuousOn_fst.sub continuousOn_snd).inv₀ fun q hq => hne q.1 hq.1 q.2 hq.2
  have hdef : rieszProj a b r₂ = (2 * π * I)⁻¹ • ∮ z in C(0, r₂), pencilInv a b z * a := rfl
  rw [hdef, mul_smul_comm, ← circleIntegral_const_mul
    (circleIntegrable_pencilInv_mul hP (h₀.trans h₁₂).le h₁₂.le le_rfl a)]
  rw [circleIntegral.integral_congr (h₀.trans h₁₂).le hS, circleIntegral.integral_smul,
    circleIntegral_comm (h₀.trans h₁₂).le h₀.le hF]
  have hin : ∀ z ∈ sphere (0 : ℂ) r₁,
      (∮ w in C(0, r₂), (w - z)⁻¹ • (pencilInv a b z * a)) = (2 * π * I) • (pencilInv a b z * a) :=
    fun z hz => by
      rw [circleIntegral.integral_smul_const, circleIntegral.integral_sub_inv_of_mem_ball]
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hz]
      exact h₁₂
  rw [circleIntegral.integral_congr h₀.le hin, circleIntegral.integral_smul, smul_smul,
    smul_smul, inv_mul_cancel_right₀ two_pi_I_ne_zero]
  rfl

/-- The homotopy `M_s(z) = (z a + s b) Q₀ + (s z a + b) (1 - Q₀)` from
`(a Q₀ + b (1 - Q₀)) (z Q₀ + 1 - Q₀)` (`s = 0`) to `P(z)` (`s = 1`). -/
def rieszHomotopy (a b : A) (s z : ℂ) : A :=
  (z • a + s • b) * rieszProj a b 1 + ((s * z) • a + b) * (1 - rieszProj a b 1)

/-- **The splitting homotopy consists of non-zero-divisors**: for `|z| = 1` and `s ∈ [0, 1]`,
`M_s(z) u = 0` implies `u = 0`. -/
theorem rieszHomotopy_eq_zero (hP : PencilUnitOn a b r₁ r₂) (h₀ : 0 < r₁) (h₁ : r₁ < 1)
    (h₂ : 1 < r₂) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) {u : A}
    (hu : rieszHomotopy a b s z * u = 0) : u = 0 := by
  set Q := rieszProj a b 1 with hQdef
  have hQ1 : rieszProj a b r₁ = Q := (rieszProj_eq_of_le hP h₀ le_rfl h₁.le h₂.le).symm
  have hQ2 : rieszProj a b r₂ = Q := rieszProj_eq_of_le hP h₀ h₁.le h₂.le le_rfl
  have hQQ : Q * Q = Q := by
    have := rieszProj_mul_rieszProj hP h₀ (h₁.trans h₂)
    rwa [hQ1, hQ2] at this
  have haQ := mul_rieszProj hP zero_le_one h₁.le h₂.le
  have hbQ := mul_rieszProj' hP zero_le_one h₁.le h₂.le
  have hQinf : ∀ c d : ℂ, rieszProjR a b 1 * (c • a + d • b) = (c • a + d • b) * Q := by
    intro c d
    rw [mul_add, mul_smul_comm, mul_smul_comm, ← haQ, ← hbQ, add_mul, smul_mul_assoc,
      smul_mul_assoc]
  -- the `Q₀`-component
  set u₁ := Q * u with hu₁
  have hQu₁ : Q * u₁ = u₁ := by rw [hu₁, ← mul_assoc, hQQ]
  have hM : rieszProjR a b 1 * (rieszHomotopy a b s z * u) = (z • a + (s : ℂ) • b) * u₁ := by
    have e : (s * z : ℂ) • a + b = ((s : ℂ) * z) • a + (1 : ℂ) • b := by rw [one_smul]
    rw [rieszHomotopy, e, ← mul_assoc, mul_add, ← mul_assoc, ← mul_assoc, hQinf, hQinf,
      mul_assoc _ Q Q, hQQ, mul_assoc _ Q (1 - Q), mul_sub, mul_one, hQQ, sub_self, mul_zero,
      add_zero, mul_assoc]
  rw [hu, mul_zero] at hM
  have hu₁0 : u₁ = 0 := by
    rcases hs0.eq_or_lt with hs | hs
    · subst hs
      have hz0 : z ≠ 0 := by rintro rfl; simp at hz
      have : a * u₁ = 0 := by
        simpa [smul_mul_assoc, hz0] using hM.symm
      rw [← hQu₁, ← hQ1]
      exact rieszProj_mul_eq_zero (circleIntegrable_pencilInv_mul hP h₀.le le_rfl
        (h₁.trans h₂).le a) this
    · have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      have e : z • a + (s : ℂ) • b = (s : ℂ) • ((z / s) • a + b) := by
        rw [smul_add, smul_smul, mul_div_cancel₀ _ hs']
      rw [e, smul_mul_assoc] at hM
      have hP0 := (smul_eq_zero.1 hM.symm).resolve_left hs'
      have hnorm : r₁ < ‖z / s‖ := by
        rw [norm_div, hz, Complex.norm_real, Real.norm_of_nonneg hs.le]
        exact h₁.trans_le ((one_le_div hs).2 hs1)
      rw [← hQu₁, ← hQ1, ← rieszRes_mul_of_lt hP h₀.le le_rfl (h₁.trans h₂).le hnorm,
        mul_assoc, hP0, mul_zero]
  -- the complementary component
  have hQu : Q * u = 0 := hu₁0
  have hPu : ((s * z : ℂ) • a + b) * u = 0 := by
    have : rieszHomotopy a b s z * u = ((s * z : ℂ) • a + b) * u := by
      rw [rieszHomotopy, add_mul, mul_assoc, hQu, mul_zero, zero_add, mul_assoc, sub_mul,
        one_mul, hQu, sub_zero]
    rw [← this, hu]
  have hnorm : ‖(s * z : ℂ)‖ < r₂ := by
    rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg hs0]
    exact hs1.trans_lt h₂
  have := congrArg (fun v => rieszRes a b r₂ (s * z) * v) hPu
  simp only [← mul_assoc, rieszRes_mul_of_gt hP (h₀.trans (h₁.trans h₂)).le (h₁.trans h₂).le
    le_rfl hnorm, hQ2, mul_zero, sub_mul, one_mul, hQu, zero_sub, neg_eq_zero] at this
  exact this

end Pencil

end TopComb.KTheory
