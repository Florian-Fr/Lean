import SphericalRips.RipsMWField

/-!
# Descent without flows, III: the discrete descent deformation

Let `N` be a number
of labels and suppose `[a, b] ⊂ (0, π)` contains no `N`-label stationary diameter
(`StationaryN`). We deform the closed diameter sublevel
`DiamLe n N b = {x : Fin N → S^n | diam x ≤ b}` into `DiamLe n N a`
(`exists_descentDeformation`) by finitely many *discrete* steps
`x ↦ normalize (x + s·h·ψ(x)·V(x))` of the ascent field `V` of `RipsMWField`, where `ψ` is a
cutoff in the diameter. No ODE and no hitting times are used. The deformation `H`
(`IsDescentDeformation`):

* starts at the identity and ends in `DiamLe n N a`;
* never increases the diameter (every pair bound is preserved; in particular `H s` maps every
  sublevel `DiamLe n N t` into itself);
* commutes with relabelings `τ ∈ S_N`;
* keeps equal labels equal and distinct labels distinct;
* preserves every set that is clopen in `DiamLe n N b` (`IsDescentDeformation.mem_of_isClopen`;
  the hook for the conditions "`C`" and "full positive span" of the balanced machinery).

Consequences: the inclusion `DiamLe n N a ↪ DiamLe n N b` is a homotopy equivalence whose
inverse and homotopies are `S_N`-equivariant (`diamLe_homotopyEquiv`), and the form used for
`MWCriterion` (`exists_descentDeformation_of_mw`): if no `StationaryDiam n D` lies in `[r, s)`,
then for every `N` and every `b < s` the sublevel `DiamLe n N b` deforms into some
`DiamLe n N a` with `a < r`.
-/

noncomputable section

open Real Finset
open scoped RealInnerProductSpace

namespace SphericalRips

/-! ## One step for a pair -/

section PairStep

variable {m : ℕ}

/-- Radial normalization `p ↦ p / ‖p‖`. -/
def nrm (p : Eu m) : Eu m := ‖p‖⁻¹ • p

theorem norm_nrm {p : Eu m} (hp : p ≠ 0) : ‖nrm p‖ = 1 := by
  rw [nrm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp)]

theorem nrm_of_norm_eq_one {p : Eu m} (hp : ‖p‖ = 1) : nrm p = p := by
  rw [nrm, hp, inv_one, one_smul]

theorem inner_nrm (p q : Eu m) : ⟪nrm p, nrm q⟫ = ⟪p, q⟫ / (‖p‖ * ‖q‖) := by
  rw [nrm, nrm, real_inner_smul_left, real_inner_smul_right, div_eq_mul_inv, mul_inv]; ring

theorem norm_add_smul_tangent_sq {p u : Eu m} (hp : ‖p‖ = 1) (hu : ⟪u, p⟫ = 0) (t : ℝ) :
    ‖p + t • u‖ ^ 2 = 1 + t ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_add_sq_real, hp, real_inner_smul_right, real_inner_comm, hu, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem one_le_norm_add_smul_tangent {p u : Eu m} (hp : ‖p‖ = 1) (hu : ⟪u, p⟫ = 0) (t : ℝ) :
    1 ≤ ‖p + t • u‖ := by
  have h := norm_add_smul_tangent_sq hp hu t
  nlinarith [norm_nonneg (p + t • u), sq_nonneg (t * ‖u‖)]

theorem norm_add_smul_tangent_le {p u : Eu m} (hp : ‖p‖ = 1) (hu : ⟪u, p⟫ = 0) {t M : ℝ}
    (hub : ‖u‖ ≤ M) : ‖p + t • u‖ ≤ 1 + t ^ 2 * M ^ 2 := by
  have h := norm_add_smul_tangent_sq hp hu t
  have h1 : t ^ 2 * ‖u‖ ^ 2 ≤ t ^ 2 * M ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hub 2) (sq_nonneg t)
  have h2 : 0 ≤ t ^ 2 * M ^ 2 := by positivity
  nlinarith [norm_nonneg (p + t • u)]

theorem add_tangent_ne_zero {p u : Eu m} (hp : ‖p‖ = 1) (hu : ⟪u, p⟫ = 0) (t : ℝ) :
    p + t • u ≠ 0 := by
  intro h
  have := one_le_norm_add_smul_tangent hp hu t
  rw [h, norm_zero] at this
  linarith

/-- The scalar core of the one-step estimate. -/
theorem real_step_estimate {c g q A B t M : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) (htM : t * M ≤ 1)
    (hA1 : 1 ≤ A) (hA2 : A ≤ 1 + t ^ 2 * M ^ 2) (hB1 : 1 ≤ B) (hB2 : B ≤ 1 + t ^ 2 * M ^ 2)
    (hc : |c| ≤ 1) (hq : |q| ≤ M ^ 2) (hg : -(2 * M) ≤ g) :
    c - 6 * t * M ≤ (c + t * g + t ^ 2 * q) / (A * B) ∧
      ∀ σ, σ ≤ g → 8 * t * M ^ 2 ≤ σ → c + t * σ / 8 ≤ (c + t * g + t ^ 2 * q) / (A * B) := by
  obtain ⟨e, he⟩ : ∃ e, e = t ^ 2 * M ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = A * B := ⟨_, rfl⟩
  rw [← he] at hA2 hB2
  rw [← hD]
  have htM0 : 0 ≤ t * M := mul_nonneg ht hM
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hetM : e ≤ t * M := by
    have : e = (t * M) * (t * M) := by rw [he]; ring
    rw [this]; nlinarith
  have he1 : e ≤ 1 := hetM.trans htM
  have hD1 : 1 ≤ D := by rw [hD]; exact one_le_mul_of_one_le_of_one_le hA1 hB1
  have hD2 : D ≤ 1 + 3 * e := by
    have : A * B ≤ (1 + e) * (1 + e) := mul_le_mul hA2 hB2 (by linarith) (by linarith)
    rw [hD]; nlinarith
  have hDpos : 0 < D := by linarith
  have F1 : 1 - D ≤ c - c * D := by
    have := mul_nonneg (show 0 ≤ 1 - c by linarith [(abs_le.1 hc).2])
      (show 0 ≤ D - 1 by linarith)
    nlinarith
  have F3 : -e ≤ t ^ 2 * q := by
    have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hq) (sq_nonneg t)
    rw [he]; linarith
  constructor
  · rw [le_div_iff₀ hDpos]
    have F2 : -(2 * (t * M)) ≤ t * g := by
      have := mul_le_mul_of_nonneg_left hg ht; linarith
    have F4 : t * M ≤ t * M * D := le_mul_of_one_le_right htM0 hD1
    nlinarith
  · intro σ hσg hσM
    rw [le_div_iff₀ hDpos]
    have F6 : t * σ ≤ t * g := mul_le_mul_of_nonneg_left hσg ht
    have hσ0 : 0 ≤ σ := (by positivity : (0 : ℝ) ≤ 8 * t * M ^ 2).trans hσM
    have htσ : 0 ≤ t * σ := mul_nonneg ht hσ0
    have F7 : 4 * e ≤ t * σ / 2 := by
      have : 8 * t * M ^ 2 * t ≤ σ * t := mul_le_mul_of_nonneg_right hσM ht
      rw [he]; nlinarith
    have F8 : t * σ * D ≤ t * σ * 4 :=
      mul_le_mul_of_nonneg_left (by linarith) htσ
    nlinarith

/-- **The one-step estimate.** For unit `p, q` and tangent variations `u ⊥ p`, `w ⊥ q` of norm at
most `M`, a step of size `t` (`tM ≤ 1`) lowers the pair inner product by at most `6tM`, and if
the variation ascends at rate `σ ≥ 8tM²`, it raises the inner product by at least `tσ/8`. -/
theorem step_pair_estimate {p q u w : Eu m} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hu : ⟪u, p⟫ = 0)
    (hw : ⟪w, q⟫ = 0) {t M : ℝ} (ht : 0 ≤ t) (htM : t * M ≤ 1) (hub : ‖u‖ ≤ M)
    (hwb : ‖w‖ ≤ M) :
    ⟪p, q⟫ - 6 * t * M ≤ ⟪nrm (p + t • u), nrm (q + t • w)⟫ ∧
      ∀ σ, σ ≤ ⟪u, q⟫ + ⟪p, w⟫ → 8 * t * M ^ 2 ≤ σ →
        ⟪p, q⟫ + t * σ / 8 ≤ ⟪nrm (p + t • u), nrm (q + t • w)⟫ := by
  have hM : 0 ≤ M := (norm_nonneg u).trans hub
  have hnum : ⟪p + t • u, q + t • w⟫ = ⟪p, q⟫ + t * (⟪u, q⟫ + ⟪p, w⟫) + t ^ 2 * ⟪u, w⟫ := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have hc : |⟪p, q⟫| ≤ 1 := by
    have := abs_real_inner_le_norm p q; rwa [hp, hq, mul_one] at this
  have huw : |⟪u, w⟫| ≤ M ^ 2 := by
    have := abs_real_inner_le_norm u w
    nlinarith [mul_le_mul hub hwb (norm_nonneg w) hM]
  have huq : |⟪u, q⟫| ≤ M := by
    have := abs_real_inner_le_norm u q; rw [hq, mul_one] at this; linarith
  have hpw : |⟪p, w⟫| ≤ M := by
    have := abs_real_inner_le_norm p w; rw [hp, one_mul] at this; linarith
  rw [inner_nrm, hnum]
  exact real_step_estimate hM ht htM (one_le_norm_add_smul_tangent hp hu t)
    (norm_add_smul_tangent_le hp hu hub) (one_le_norm_add_smul_tangent hq hw t)
    (norm_add_smul_tangent_le hq hw hwb) hc huw (by linarith [(abs_le.1 huq).1, (abs_le.1 hpw).1])

/-- **Distinct points stay distinct** under a step whose variation is `1/4`-Lipschitz across the
pair. -/
theorem nrm_ne_of_ne {p q u w : Eu m} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hu : ⟪u, p⟫ = 0)
    (hw : ⟪w, q⟫ = 0) (hlip : ‖u - w‖ ≤ ‖p - q‖ / 4) (hpq : p ≠ q) :
    nrm (p + u) ≠ nrm (q + w) := by
  intro h
  set P := p + u
  set Q := q + w
  have hP2 : ‖P‖ ^ 2 = 1 + ‖u‖ ^ 2 := by
    have := norm_add_smul_tangent_sq hp hu 1; simpa [P] using this
  have hQ2 : ‖Q‖ ^ 2 = 1 + ‖w‖ ^ 2 := by
    have := norm_add_smul_tangent_sq hq hw 1; simpa [Q] using this
  have hP1 : 1 ≤ ‖P‖ := by have := one_le_norm_add_smul_tangent hp hu 1; simpa [P] using this
  have hQ1 : 1 ≤ ‖Q‖ := by have := one_le_norm_add_smul_tangent hq hw 1; simpa [Q] using this
  have hPu : ‖u‖ ≤ ‖P‖ := by nlinarith [norm_nonneg u, norm_nonneg P]
  have hQw : ‖w‖ ≤ ‖Q‖ := by nlinarith [norm_nonneg w, norm_nonneg Q]
  have hP0 : P ≠ 0 := by have := add_tangent_ne_zero hp hu 1; simpa [P] using this
  have hQ0 : Q ≠ 0 := by have := add_tangent_ne_zero hq hw 1; simpa [Q] using this
  have hPn : ‖P‖ • nrm P = P := by rw [nrm, smul_inv_smul₀ (norm_ne_zero_iff.2 hP0)]
  have hQn : ‖Q‖ • nrm Q = Q := by rw [nrm, smul_inv_smul₀ (norm_ne_zero_iff.2 hQ0)]
  have hnorm : ‖P - Q‖ = |‖P‖ - ‖Q‖| := by
    have : P - Q = (‖P‖ - ‖Q‖) • nrm Q := by
      calc P - Q = ‖P‖ • nrm P - ‖Q‖ • nrm Q := by rw [hPn, hQn]
        _ = (‖P‖ - ‖Q‖) • nrm Q := by rw [h, sub_smul]
    rw [this, norm_smul, norm_nrm hQ0, mul_one, Real.norm_eq_abs]
  have hdiff : |‖P‖ - ‖Q‖| ≤ ‖u - w‖ := by
    have e1 : (‖P‖ - ‖Q‖) * (‖P‖ + ‖Q‖) = (‖u‖ - ‖w‖) * (‖u‖ + ‖w‖) := by nlinarith
    have h1 : |‖P‖ - ‖Q‖| * (‖P‖ + ‖Q‖) ≤ |‖u‖ - ‖w‖| * (‖P‖ + ‖Q‖) := by
      have := congrArg abs e1
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < ‖P‖ + ‖Q‖),
        abs_of_nonneg (by positivity : 0 ≤ ‖u‖ + ‖w‖)] at this
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have h2 := le_of_mul_le_mul_right h1 (by linarith : 0 < ‖P‖ + ‖Q‖)
    exact h2.trans (abs_norm_sub_norm_le u w)
  have hlow : ‖p - q‖ - ‖u - w‖ ≤ ‖P - Q‖ := by
    have : p - q = (P - Q) - (u - w) := by simp only [P, Q]; abel
    have := norm_sub_le (P - Q) (u - w)
    rw [← ‹p - q = (P - Q) - (u - w)›] at this
    linarith
  have hpq' : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq)
  linarith

end PairStep

/-! ## The ascent-field data -/

/-- The data produced by `exists_ascentField`: an `S_N`-equivariant tangent field `V`, bounded by
`M` and `L`-Lipschitz on unit tuples, pushing apart the `η`-near-tight pairs at rate `σ` on the
band of diameters `[a, b]`. -/
structure AscentField (n N : ℕ) (a b : ℝ) where
  /-- The field. -/
  V : (Fin N → Eu (n + 1)) → Fin N → Eu (n + 1)
  /-- The ascent rate. -/
  σ : ℝ
  /-- The near-tightness margin. -/
  η : ℝ
  /-- The bound. -/
  M : ℝ
  /-- The Lipschitz constant. -/
  L : NNReal
  σ_pos : 0 < σ
  η_pos : 0 < η
  M_pos : 0 < M
  tangent : ∀ x, IsUnit x → ∀ i, ⟪V x i, x i⟫ = 0
  bound : ∀ x, IsUnit x → ∀ i, ‖V x i‖ ≤ M
  lipschitz : LipschitzOnWith L V {x | IsUnit x}
  equivariant : ∀ (τ : Equiv.Perm (Fin N)) x, V (fun i => x (τ i)) = fun i => V x (τ i)
  ascent : ∀ x, x ∈ DiamBand n N a b → ∀ i j, NearTight x η i j → σ ≤ pairVar x (V x) i j

theorem nonempty_ascentField {n N : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π)
    (hst : ∀ D, a ≤ D → D ≤ b → ¬ StationaryN n N D) : Nonempty (AscentField n N a b) := by
  obtain ⟨V, σ, η, M, L, hσ, hη, hM, h1, h2, h3, h4, h5⟩ := exists_ascentField ha hab hb hst
  exact ⟨⟨V, σ, η, M, L, hσ, hη, hM, h1, h2, h3, h4, h5⟩⟩

namespace AscentField

variable {n N : ℕ} {a' b : ℝ} (F : AscentField n N a' b)

/-- Equal labels have equal field values. -/
theorem V_eq_of_eq {x : Fin N → Eu (n + 1)} {i j : Fin N} (h : x i = x j) :
    F.V x i = F.V x j := by
  have hx : (fun k => x (Equiv.swap i j k)) = x := by
    ext1 k
    rcases eq_or_ne k i with rfl | hki
    · simp [h]
    rcases eq_or_ne k j with rfl | hkj
    · simp [h]
    simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have := congrFun (F.equivariant (Equiv.swap i j) x) i
  rw [hx] at this
  simpa using this

/-- The field is `L`-Lipschitz across each pair of labels. -/
theorem norm_V_sub_le {x : Fin N → Eu (n + 1)} (hx : IsUnit x) (i j : Fin N) :
    ‖F.V x i - F.V x j‖ ≤ (F.L : ℝ) * ‖x i - x j‖ := by
  set y : Fin N → Eu (n + 1) := fun k => x (Equiv.swap i j k)
  have hy : IsUnit y := isUnit_comp_perm hx _
  have h1 := F.lipschitz.dist_le_mul x hx y hy
  rw [F.equivariant] at h1
  have h2 : ‖F.V x i - F.V x j‖ ≤ dist (F.V x) (fun k => F.V x (Equiv.swap i j k)) := by
    rw [dist_eq_norm]
    have := norm_le_pi_norm (F.V x - fun k => F.V x (Equiv.swap i j k)) i
    simpa using this
  have h3 : dist x y ≤ ‖x i - x j‖ := by
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
    simp only [Pi.sub_apply, y]
    rcases eq_or_ne k i with rfl | hki
    · simp
    rcases eq_or_ne k j with rfl | hkj
    · simp [norm_sub_rev]
    simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  calc ‖F.V x i - F.V x j‖ ≤ F.L * dist x y := h2.trans h1
    _ ≤ F.L * ‖x i - x j‖ := mul_le_mul_of_nonneg_left h3 F.L.2

/-- The step size. -/
def stepSize : ℝ :=
  min (1 / F.M) (min (F.σ / (8 * F.M ^ 2)) (min (F.η / (6 * F.M + F.σ))
    (1 / (4 * ((F.L : ℝ) + 1)))))

theorem stepSize_pos : 0 < F.stepSize := by
  have := F.M_pos; have := F.σ_pos; have := F.η_pos; have := F.L.2
  unfold stepSize
  refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

theorem stepSize_mul_M : F.stepSize * F.M ≤ 1 := by
  have := F.M_pos
  have h : F.stepSize ≤ 1 / F.M := min_le_left _ _
  calc F.stepSize * F.M ≤ 1 / F.M * F.M := mul_le_mul_of_nonneg_right h this.le
    _ = 1 := by field_simp

theorem stepSize_sigma : 8 * F.stepSize * F.M ^ 2 ≤ F.σ := by
  have := F.M_pos
  have h : F.stepSize ≤ F.σ / (8 * F.M ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
  calc 8 * F.stepSize * F.M ^ 2 = F.stepSize * (8 * F.M ^ 2) := by ring
    _ ≤ F.σ / (8 * F.M ^ 2) * (8 * F.M ^ 2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = F.σ := by field_simp

theorem stepSize_eta : F.stepSize * (6 * F.M + F.σ) ≤ F.η := by
  have := F.M_pos; have := F.σ_pos
  have h : F.stepSize ≤ F.η / (6 * F.M + F.σ) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  calc F.stepSize * (6 * F.M + F.σ) ≤ F.η / (6 * F.M + F.σ) * (6 * F.M + F.σ) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = F.η := by field_simp

theorem stepSize_L : F.stepSize * F.L ≤ 1 / 4 := by
  have hL := F.L.2
  have h : F.stepSize ≤ 1 / (4 * ((F.L : ℝ) + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  calc F.stepSize * F.L ≤ 1 / (4 * ((F.L : ℝ) + 1)) * F.L :=
        mul_le_mul_of_nonneg_right h hL
    _ ≤ 1 / (4 * ((F.L : ℝ) + 1)) * ((F.L : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1 / 4 := by field_simp

/-- The cutoff in the diameter: `1` at diameters `≥ a`, `0` at diameters `≤ a'`. -/
def cutoff (a : ℝ) (y : Fin N → Eu (n + 1)) : ℝ :=
  max 0 (min 1 ((cos a' - minIn y) / (cos a' - cos a)))

omit F in
theorem cutoff_nonneg (a : ℝ) (y : Fin N → Eu (n + 1)) : 0 ≤ cutoff (a' := a') a y :=
  le_max_left _ _

omit F in
theorem cutoff_le_one (a : ℝ) (y : Fin N → Eu (n + 1)) : cutoff (a' := a') a y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

omit F in
theorem continuous_cutoff (a : ℝ) : Continuous (cutoff (n := n) (N := N) (a' := a') a) := by
  have := continuous_minIn (ι := Fin N) (m := n + 1)
  unfold cutoff; fun_prop

omit F in
theorem cutoff_comp_perm (a : ℝ) (y : Fin N → Eu (n + 1)) (τ : Equiv.Perm (Fin N)) :
    cutoff (a' := a') a (fun i => y (τ i)) = cutoff (a' := a') a y := by
  simp [cutoff, minIn_comp_perm]

omit F in
theorem minIn_lt_of_cutoff_pos {a : ℝ} (ha : cos a < cos a') {y : Fin N → Eu (n + 1)}
    (h : 0 < cutoff (a' := a') a y) : minIn y < cos a' := by
  by_contra hle
  push Not at hle
  have : (cos a' - minIn y) / (cos a' - cos a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have : cutoff (a' := a') a y = 0 :=
    max_eq_left ((min_le_right _ _).trans this)
  linarith

omit F in
theorem cutoff_eq_one {a : ℝ} (ha : cos a < cos a') {y : Fin N → Eu (n + 1)}
    (h : minIn y ≤ cos a) : cutoff (a' := a') a y = 1 := by
  have : 1 ≤ (cos a' - minIn y) / (cos a' - cos a) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  unfold cutoff
  rw [min_eq_left this, max_eq_right zero_le_one]

/-- One discrete descent step with parameter `s ∈ [0, 1]`:
`x ↦ normalize (x + s·h·ψ(x)·V(x))`. -/
def step (a s : ℝ) (y : Fin N → Eu (n + 1)) : Fin N → Eu (n + 1) :=
  fun i => nrm (y i + (s * F.stepSize * cutoff (a' := a') a y) • F.V y i)

theorem step_isUnit (a s : ℝ) {y : Fin N → Eu (n + 1)} (hy : IsUnit y) :
    IsUnit (F.step a s y) := fun i =>
  norm_nrm (add_tangent_ne_zero (hy i) (F.tangent y hy i) _)

theorem step_zero (a : ℝ) {y : Fin N → Eu (n + 1)} (hy : IsUnit y) : F.step a 0 y = y := by
  ext1 i; simp [step, nrm_of_norm_eq_one (hy i)]

theorem step_comp_perm (a s : ℝ) (y : Fin N → Eu (n + 1)) (τ : Equiv.Perm (Fin N)) :
    F.step a s (fun i => y (τ i)) = fun i => F.step a s y (τ i) := by
  ext1 i
  simp only [step, cutoff_comp_perm, F.equivariant]

theorem step_eq_iff (a : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {y : Fin N → Eu (n + 1)}
    (hy : IsUnit y) (i j : Fin N) : F.step a s y i = F.step a s y j ↔ y i = y j := by
  constructor
  · intro h
    by_contra hne
    set t := s * F.stepSize * cutoff (a' := a') a y
    have ht0 : 0 ≤ t := mul_nonneg (mul_nonneg hs0 F.stepSize_pos.le) (cutoff_nonneg a y)
    have ht1 : t ≤ F.stepSize := by
      have := mul_le_mul hs1 (cutoff_le_one (a' := a') a y) (cutoff_nonneg a y) zero_le_one
      calc t = F.stepSize * (s * cutoff (a' := a') a y) := by ring
        _ ≤ F.stepSize * (1 * 1) := mul_le_mul_of_nonneg_left this F.stepSize_pos.le
        _ = F.stepSize := by ring
    refine nrm_ne_of_ne (hy i) (hy j) ?_ ?_ ?_ hne h
    · rw [real_inner_smul_left, F.tangent y hy i, mul_zero]
    · rw [real_inner_smul_left, F.tangent y hy j, mul_zero]
    · rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      have h1 := F.norm_V_sub_le hy i j
      have h2 := F.stepSize_L
      calc t * ‖F.V y i - F.V y j‖ ≤ F.stepSize * (F.L * ‖y i - y j‖) :=
            mul_le_mul ht1 h1 (norm_nonneg _) F.stepSize_pos.le
        _ = F.stepSize * F.L * ‖y i - y j‖ := by ring
        _ ≤ 1 / 4 * ‖y i - y j‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = ‖y i - y j‖ / 4 := by ring
  · intro h
    simp only [step, h, F.V_eq_of_eq h]

/-- **Monotonicity of the diameter along one step**: for a unit tuple of diameter at most `b`,
the minimum pair inner product after a step of parameter `s ∈ [0, 1]` is at least
`min 1 (minIn y + s·h·ψ(y)·σ/8)`. -/
theorem le_minIn_step {a : ℝ} (ha : cos a < cos a') {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {y : Fin N → Eu (n + 1)} (hy : IsUnit y) (hyb : cos b ≤ minIn y) :
    min 1 (minIn y + s * F.stepSize * cutoff (a' := a') a y * F.σ / 8) ≤
      minIn (F.step a s y) := by
  set t := s * F.stepSize * cutoff (a' := a') a y with htdef
  have ht0 : 0 ≤ t := mul_nonneg (mul_nonneg hs0 F.stepSize_pos.le) (cutoff_nonneg a y)
  have ht1 : t ≤ F.stepSize := by
    have := mul_le_mul hs1 (cutoff_le_one (a' := a') a y) (cutoff_nonneg a y) zero_le_one
    calc t = F.stepSize * (s * cutoff (a' := a') a y) := by ring
      _ ≤ F.stepSize * (1 * 1) := mul_le_mul_of_nonneg_left this F.stepSize_pos.le
      _ = F.stepSize := by ring
  have hM := F.M_pos
  have hσ := F.σ_pos
  have htM : t * F.M ≤ 1 := (mul_le_mul_of_nonneg_right ht1 hM.le).trans F.stepSize_mul_M
  have htσ : 8 * t * F.M ^ 2 ≤ F.σ := by
    have : 8 * t * F.M ^ 2 ≤ 8 * F.stepSize * F.M ^ 2 := by gcongr
    exact this.trans F.stepSize_sigma
  have htη : t * (6 * F.M + F.σ) ≤ F.η :=
    (mul_le_mul_of_nonneg_right ht1 (by positivity)).trans F.stepSize_eta
  refine le_minIn_iff.2 ⟨min_le_left _ _, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [real_inner_self_eq_norm_sq, F.step_isUnit a s hy i]
    simp
  have est := step_pair_estimate (hy i) (hy j) (F.tangent y hy i) (F.tangent y hy j) ht0 htM
    (F.bound y hy i) (F.bound y hy j)
  change min 1 (minIn y + t * F.σ / 8) ≤ ⟪nrm (y i + t • F.V y i), nrm (y j + t • F.V y j)⟫
  refine (min_le_right _ _).trans ?_
  by_cases hnt : ⟪y i, y j⟫ ≤ minIn y + F.η
  · rcases ht0.lt_or_eq with htpos | htz
    · -- a genuine step: the tuple lies in the band, and the pair is near-tight
      have hψ : 0 < cutoff (a' := a') a y := by
        by_contra h
        have : cutoff (a' := a') a y = 0 := le_antisymm (not_lt.1 h) (cutoff_nonneg a y)
        rw [htdef, this, mul_zero] at htpos
        exact lt_irrefl _ htpos
      have hband : y ∈ DiamBand n N a' b :=
        ⟨hy, hyb, (minIn_lt_of_cutoff_pos ha hψ).le⟩
      have hasc := F.ascent y hband i j ⟨hij, hnt⟩
      have := est.2 F.σ hasc htσ
      have := minIn_le_inner y i j
      linarith
    · rw [← htz]
      have := est.1
      rw [← htz] at this
      have := minIn_le_inner y i j
      simp only [zero_mul, zero_div, add_zero, mul_zero, sub_zero] at *
      linarith
  · push Not at hnt
    have := est.1
    have h6 : t * F.σ / 8 + 6 * t * F.M ≤ F.η := by nlinarith
    linarith

theorem minIn_le_minIn_step {a : ℝ} (ha : cos a < cos a') {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {y : Fin N → Eu (n + 1)} (hy : IsUnit y) (hyb : cos b ≤ minIn y) :
    minIn y ≤ minIn (F.step a s y) := by
  refine le_trans ?_ (F.le_minIn_step ha hs0 hs1 hy hyb)
  refine le_min (minIn_le_one y) ?_
  have : 0 ≤ s * F.stepSize * cutoff (a' := a') a y * F.σ / 8 := by
    have := F.σ_pos; have := F.stepSize_pos
    have := cutoff_nonneg (a' := a') a y
    positivity
  linarith

end AscentField

/-! ## Closed diameter sublevels -/

section Sublevel

variable {n N : ℕ}

/-- The closed diameter sublevel `{x : Fin N → S^n | diam x ≤ b}`: unit tuples with all pair
inner products at least `cos b`. -/
def DiamLe (n N : ℕ) (b : ℝ) : Set (Fin N → Eu (n + 1)) :=
  {x | IsUnit x ∧ PairBound x (-cos b)}

theorem mem_diamLe_iff {b : ℝ} {x : Fin N → Eu (n + 1)} :
    x ∈ DiamLe n N b ↔ IsUnit x ∧ cos b ≤ minIn x := by
  constructor
  · rintro ⟨hx, hb⟩
    refine ⟨hx, ?_⟩
    have := (pairBound_iff_le_minIn hx (a := -cos b) (by rw [neg_neg]; exact cos_le_one b)).1 hb
    rwa [neg_neg] at this
  · rintro ⟨hx, hb⟩
    exact ⟨hx, (pairBound_iff_le_minIn hx (by rw [neg_neg]; exact cos_le_one b)).2
      (by rwa [neg_neg])⟩

theorem diamLe_subset {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
    DiamLe n N a ⊆ DiamLe n N b := by
  intro x hx
  rw [mem_diamLe_iff] at hx ⊢
  exact ⟨hx.1, (cos_le_cos_of_nonneg_of_le_pi ha hb hab).trans hx.2⟩

theorem comp_perm_mem_diamLe {b : ℝ} {x : Fin N → Eu (n + 1)} (hx : x ∈ DiamLe n N b)
    (τ : Equiv.Perm (Fin N)) : (fun i => x (τ i)) ∈ DiamLe n N b := by
  rw [mem_diamLe_iff] at hx ⊢
  rw [minIn_comp_perm]
  exact ⟨isUnit_comp_perm hx.1 τ, hx.2⟩

/-- A unit tuple whose pair bound fails for no pair keeps it: pair bounds transfer along any
map that does not decrease `minIn`. -/
theorem pairBound_of_minIn_le {x y : Fin N → Eu (n + 1)} (hx : IsUnit x) (hy : IsUnit y)
    (hxy : minIn x ≤ minIn y) {c : ℝ} (h : PairBound x c) : PairBound y c := by
  by_cases hc : -c ≤ 1
  · exact (pairBound_iff_le_minIn hy hc).2
      (((pairBound_iff_le_minIn hx hc).1 h).trans hxy)
  · intro i j hij
    exfalso
    have h1 := h i j hij
    have h2 := abs_real_inner_le_norm (x i) (x j)
    rw [hx i, hx j, mul_one] at h2
    linarith [(abs_le.1 h2).2]

end Sublevel

/-! ## The step as a self-map of the sublevel -/

/-- Joint continuity of iterates of a continuous family of self-maps. -/
theorem continuous_iterate_param {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    (T : S → X → X) (hT : Continuous fun q : S × X => T q.1 q.2) (k : ℕ) :
    Continuous fun q : S × X => (T q.1)^[k] q.2 := by
  induction k with
  | zero => exact continuous_snd
  | succ k ih =>
    have : (fun q : S × X => (T q.1)^[k + 1] q.2) =
        (fun q : S × X => T q.1 q.2) ∘ (fun q : S × X => (q.1, (T q.1)^[k] q.2)) := by
      ext1 q; simp only [Function.comp_apply, Function.iterate_succ_apply']
    rw [this]
    exact hT.comp (Continuous.prodMk continuous_fst ih)

namespace AscentField

variable {n N : ℕ} {a' b : ℝ} (F : AscentField n N a' b)

theorem step_mem_diamLe {a : ℝ} (hcos : cos a < cos a') (s : unitInterval)
    (x : DiamLe n N b) : F.step a s x.1 ∈ DiamLe n N b := by
  have hx := mem_diamLe_iff.1 x.2
  rw [mem_diamLe_iff]
  exact ⟨F.step_isUnit a s hx.1, hx.2.trans (F.minIn_le_minIn_step hcos s.2.1 s.2.2 hx.1 hx.2)⟩

/-- One descent step as a self-map of the closed sublevel `DiamLe n N b`. -/
def stepSub {a : ℝ} (hcos : cos a < cos a') (s : unitInterval) (x : DiamLe n N b) :
    DiamLe n N b :=
  ⟨F.step a s x.1, F.step_mem_diamLe hcos s x⟩

theorem continuous_stepSub {a : ℝ} (hcos : cos a < cos a') :
    Continuous fun q : unitInterval × DiamLe n N b => F.stepSub hcos q.1 q.2 := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have hy : Continuous fun q : unitInterval × DiamLe n N b => q.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have hV : Continuous fun q : unitInterval × DiamLe n N b => F.V q.2.1 :=
    F.lipschitz.continuousOn.comp_continuous hy (fun q => (q.2.2).1)
  have hψ : Continuous fun q : unitInterval × DiamLe n N b => cutoff (a' := a') a q.2.1 :=
    (continuous_cutoff a).comp hy
  have hs : Continuous fun q : unitInterval × DiamLe n N b => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hP : Continuous fun q : unitInterval × DiamLe n N b =>
      q.2.1 i + ((q.1 : ℝ) * F.stepSize * cutoff (a' := a') a q.2.1) • F.V q.2.1 i :=
    ((continuous_apply i).comp hy).add (((hs.mul continuous_const).mul hψ).smul
      ((continuous_apply i).comp hV))
  exact (hP.norm.inv₀ fun q => norm_ne_zero_iff.2
    (add_tangent_ne_zero ((q.2.2).1 i) (F.tangent _ (q.2.2).1 i) _)).smul hP

end AscentField

end SphericalRips
