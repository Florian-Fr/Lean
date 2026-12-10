module

public import AdmissiblePrescribable.PLTop.Whitney.FramePath

@[expose] public section

/-!
# Building the cell chain (C2♭)

From the local structure of `G` along the path:

* `linMat_eq_of_eqOn`: affine maps agreeing on a nonempty open set have the same linear part;
* `two_piece_rank_one`: across a wall through the centre of a ball where `G` is injective, the two
  linear parts differ by rank one, and no `L_λ` folds (`two_piece_inj`).
-/

noncomputable section

open Set Filter Topology Metric Matrix

namespace AdmissiblePrescribable

variable {p q d : ℕ}

/-- Affine maps agreeing on a nonempty open set have the same linear part. -/
theorem linMat_eq_of_eqOn {m n : ℕ} {A B : (Fin m → ℝ) →ᴬ[ℝ] (Fin n → ℝ)}
    {U : Set (Fin m → ℝ)} (hU : IsOpen U) {x₀ : Fin m → ℝ} (hx₀ : x₀ ∈ U) (h : EqOn A B U) :
    linMat A = linMat B := by
  unfold linMat
  congr 1
  refine LinearMap.ext fun u => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  -- a small multiple of `u`
  set t : ℝ := ε / (2 * (‖u‖ + 1))
  have ht : 0 < t := div_pos hε (by positivity)
  have hmem : x₀ + t • u ∈ U := by
    apply hball
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    calc t * ‖u‖ ≤ t * (‖u‖ + 1) := by nlinarith [norm_nonneg u]
      _ = ε / 2 := by simp only [t]; field_simp
      _ < ε := by linarith
  have e := h hmem
  have e0 := h hx₀
  have hA := Collar.aff_sub A (x₀ + t • u) x₀
  have hB := Collar.aff_sub B (x₀ + t • u) x₀
  rw [add_sub_cancel_left, map_smul] at hA hB
  rw [e, e0, hB] at hA
  exact (smul_right_injective _ ht.ne' hA).symm

/-- Near a point of a two-piece ball, a locally affine `G` has one of the two linear parts. -/
theorem linMat_single_mem {G : (Fin q → ℝ) → Fin d → ℝ} {C : CellData d q}
    (htwo : ∀ x ∈ ball C.c C.r, (C.φ x ≤ 0 → G x = C.A₁ x) ∧ (0 ≤ C.φ x → G x = C.A₂ x))
    {y : Fin q → ℝ} (hy : y ∈ ball C.c C.r) {ρ : ℝ} (hρ : 0 < ρ)
    {A : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)} (hA : ∀ x ∈ ball y ρ, G x = A x) :
    linMat A = linMat C.A₁ ∨ linMat A = linMat C.A₂ := by
  set U := ball y ρ ∩ ball C.c C.r
  have hU : IsOpen U := isOpen_ball.inter isOpen_ball
  by_cases hpos : ∃ x ∈ U, 0 < C.φ x
  · obtain ⟨x, hxU, hx⟩ := hpos
    right
    refine linMat_eq_of_eqOn (hU.inter (isOpen_lt continuous_const C.φ.cont)) ⟨hxU, hx⟩
      fun z hz => ?_
    rw [← hA z hz.1.1, (htwo z hz.1.2).2 (le_of_lt hz.2)]
  · simp only [not_exists, not_and, not_lt] at hpos
    left
    refine linMat_eq_of_eqOn hU ⟨mem_ball_self hρ, hy⟩ fun z hz => ?_
    rw [← hA z hz.1, (htwo z hz.2).1 (hpos z hz)]

theorem linMat_mulVec {m n : ℕ} (A : (Fin m → ℝ) →ᴬ[ℝ] (Fin n → ℝ)) (w : Fin m → ℝ) :
    linMat A *ᵥ w = (A : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ)).linear w := by
  simp [linMat, LinearMap.toMatrix'_mulVec]

theorem aff_add (A : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)) (c u : Fin q → ℝ) :
    A (c + u) = A c + (A : (Fin q → ℝ) →ᵃ[ℝ] (Fin d → ℝ)).linear u := by
  have := Collar.aff_sub A (c + u) c
  rw [add_sub_cancel_left] at this
  rw [← this]
  abel

/-- A vector of norm `< r` for any direction: `t • w` with `t = r / (2 (‖w‖ + 1))`. -/
theorem norm_smul_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r)
    (w : E) {a : ℝ} (ha : |a| ≤ 1) : ‖(a * (r / (2 * (‖w‖ + 1)))) • w‖ < r := by
  have hpos : 0 < 2 * (‖w‖ + 1) := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hr hpos)]
  calc |a| * (r / (2 * (‖w‖ + 1))) * ‖w‖ ≤ 1 * (r / (2 * (‖w‖ + 1))) * (‖w‖ + 1) := by
        gcongr
        · linarith
    _ = r / 2 := by field_simp
    _ < r := by linarith

/-- **No folding at a wall.** -/
theorem two_piece_inj {G : (Fin q → ℝ) → Fin d → ℝ} {c : Fin q → ℝ} {r : ℝ} (hr : 0 < r)
    {φ : (Fin q → ℝ) →ᴬ[ℝ] ℝ} {A₁ A₂ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)}
    (htwo : ∀ x ∈ ball c r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x)) (hφc : φ c = 0)
    (hinj : InjOn G (ball c r)) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {w : Fin q → ℝ}
    (hw : ((1 - l) • linMat A₁ + l • linMat A₂) *ᵥ w = 0) : w = 0 := by
  have key : ∀ w : Fin q → ℝ, ((1 - l) • linMat A₁ + l • linMat A₂) *ᵥ w = 0 →
      0 ≤ (φ : (Fin q → ℝ) →ᵃ[ℝ] ℝ).linear w → w = 0 := by
    intro w hw hκ
    set t : ℝ := r / (2 * (‖w‖ + 1))
    have ht : 0 < t := div_pos hr (by positivity)
    set x₁ := c + (-(1 - l) * t) • w
    set x₂ := c + (l * t) • w
    have hx₁ : x₁ ∈ ball c r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact norm_smul_small hr w (by rw [abs_le]; constructor <;> linarith [hl.1, hl.2])
    have hx₂ : x₂ ∈ ball c r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact norm_smul_small hr w (by rw [abs_le]; constructor <;> linarith [hl.1, hl.2])
    have hφ : ∀ a : ℝ, φ (c + a • w) = a * (φ : (Fin q → ℝ) →ᵃ[ℝ] ℝ).linear w := by
      intro a
      have := Collar.aff_sub φ (c + a • w) c
      rw [add_sub_cancel_left, map_smul, hφc, sub_zero] at this
      rw [this, smul_eq_mul]
    have hφ₁ : φ x₁ ≤ 0 := by
      rw [hφ]; exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hl.2]) hκ
    have hφ₂ : 0 ≤ φ x₂ := by rw [hφ]; exact mul_nonneg (by nlinarith [hl.1]) hκ
    have hc₁ : G c = A₁ c := (htwo c (mem_ball_self hr)).1 hφc.le
    have hc₂ : G c = A₂ c := (htwo c (mem_ball_self hr)).2 hφc.ge
    have heq : G x₁ = G x₂ := by
      rw [(htwo x₁ hx₁).1 hφ₁, (htwo x₂ hx₂).2 hφ₂, aff_add, aff_add, ← hc₁, ← hc₂, map_smul,
        map_smul]
      have : (1 - l) • (A₁ : (Fin q → ℝ) →ᵃ[ℝ] (Fin d → ℝ)).linear w +
          l • (A₂ : (Fin q → ℝ) →ᵃ[ℝ] (Fin d → ℝ)).linear w = 0 := by
        rw [← linMat_mulVec, ← linMat_mulVec, ← smul_mulVec, ← smul_mulVec, ← add_mulVec]
        exact hw
      have e2 : (l * t) • (A₂ : (Fin q → ℝ) →ᵃ[ℝ] (Fin d → ℝ)).linear w =
          (-(1 - l) * t) • (A₁ : (Fin q → ℝ) →ᵃ[ℝ] (Fin d → ℝ)).linear w := by
        have := congrArg (fun v => t • v) this
        simp only [smul_add, smul_zero, smul_smul] at this
        rw [show -(1 - l) * t = -(t * (1 - l)) by ring, neg_smul, eq_neg_iff_add_eq_zero,
          add_comm, mul_comm l t]
        exact this
      rw [e2]
    have := hinj hx₁ hx₂ heq
    simp only [x₁, x₂, add_right_inj] at this
    have h2 : ((-(1 - l) * t) - l * t) • w = 0 := by rw [sub_smul, this, sub_self]
    rw [show -(1 - l) * t - l * t = -t by ring] at h2
    exact (smul_eq_zero.1 h2).resolve_left (neg_ne_zero.2 ht.ne')
  rcases le_total 0 ((φ : (Fin q → ℝ) →ᵃ[ℝ] ℝ).linear w) with hκ | hκ
  · exact key w hw hκ
  · have := key (-w) (by rw [mulVec_neg, hw, neg_zero]) (by rw [map_neg]; linarith)
    exact neg_eq_zero.1 this

/-- **Rank one at a wall.** -/
theorem two_piece_rank {G : (Fin q → ℝ) → Fin d → ℝ} {c : Fin q → ℝ} {r : ℝ} (hr : 0 < r)
    {φ : (Fin q → ℝ) →ᴬ[ℝ] ℝ} {A₁ A₂ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)}
    (htwo : ∀ x ∈ ball c r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x)) (hφc : φ c = 0) :
    ∃ (δ : Fin d → ℝ) (ℓ : Fin q → ℝ), linMat A₂ = linMat A₁ + vecMulVec δ ℓ := by
  set φl := (φ : (Fin q → ℝ) →ᵃ[ℝ] ℝ).linear
  set L₁ := (A₁ : (Fin q → ℝ) →ᵃ[ℝ] (Fin d → ℝ)).linear
  set L₂ := (A₂ : (Fin q → ℝ) →ᵃ[ℝ] (Fin d → ℝ)).linear
  have hφx : ∀ x, φ x = φl (x - c) := by
    intro x
    have := Collar.aff_sub φ x c
    rw [hφc, sub_zero] at this
    exact this
  -- on the wall the two maps agree, hence on `ker φl` the linear parts agree
  have hker : ∀ u, φl u = 0 → L₁ u = L₂ u := by
    intro u hu
    set t : ℝ := 1 * (r / (2 * (‖u‖ + 1)))
    have ht : 0 < t := by positivity
    have hx : c + t • u ∈ ball c r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact norm_smul_small hr u (by norm_num)
    have hφ0 : φ (c + t • u) = 0 := by rw [hφx, add_sub_cancel_left, map_smul, hu, smul_zero]
    have e1 := (htwo _ hx).1 hφ0.le
    have e2 := (htwo _ hx).2 hφ0.ge
    have c1 := (htwo c (mem_ball_self hr)).1 hφc.le
    have c2 := (htwo c (mem_ball_self hr)).2 hφc.ge
    rw [aff_add] at e1 e2
    rw [← c1] at e1
    rw [← c2] at e2
    have : t • L₁ u = t • L₂ u := by
      rw [← map_smul, ← map_smul]
      exact add_left_cancel (e1.symm.trans e2)
    exact smul_right_injective _ ht.ne' this
  by_cases hφ0 : φl = 0
  · refine ⟨0, 0, ?_⟩
    simp only [vecMulVec_zero, add_zero]
    have : L₁ = L₂ := LinearMap.ext fun u => hker u (by rw [hφ0]; rfl)
    show LinearMap.toMatrix' L₂ = LinearMap.toMatrix' L₁
    rw [this]
  · obtain ⟨u₀, hu₀⟩ : ∃ u, φl u ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      exact hφ0 (LinearMap.ext hcon)
    obtain ⟨ν, hν⟩ : ∃ ν, φl ν = 1 :=
      ⟨(φl u₀)⁻¹ • u₀, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu₀]⟩
    refine ⟨L₂ ν - L₁ ν, fun j => φl (Pi.single j 1), ?_⟩
    ext a j
    simp only [linMat, LinearMap.toMatrix'_apply, Matrix.add_apply, vecMulVec_apply]
    have hu : φl (Pi.single j 1 - φl (Pi.single j 1) • ν) = 0 := by
      rw [map_sub, map_smul, hν, smul_eq_mul, mul_one, sub_self]
    have := hker _ hu
    rw [map_sub, map_sub, map_smul, map_smul] at this
    have e : L₂ (Pi.single j 1) = L₁ (Pi.single j 1) + φl (Pi.single j 1) • (L₂ ν - L₁ ν) := by
      rw [smul_sub]
      linear_combination (norm := module) -this
    change L₂ (Pi.single j 1) a = L₁ (Pi.single j 1) a + (L₂ ν - L₁ ν) a * φl (Pi.single j 1)
    rw [e]
    simp [mul_comm]

end AdmissiblePrescribable
