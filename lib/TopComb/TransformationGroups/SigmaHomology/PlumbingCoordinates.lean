module

public import TopComb.TransformationGroups.SigmaHomology.PlumbingPlane
public import TopComb.TransformationGroups.PlumbingChain
public import TopComb.TransformationGroups.KnotSpaceGram

/-!
# Coordinates of the orbits of the plumbing

The plumbing `P^{2n}(A_m)` of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), pp. 267–269, carries three invariant functions `s`, `t`, `u`. On the copy
`i` of the tangent disk bundle they are `3 i + σ`, `τ` and `(-1)^i 2 b / max(|x|, 3/5)`, where `σ`
and `τ` are the plane coordinates of `PlumbingPlane`. They separate the orbits, and for `n ≥ 2`
their values are the triples with `u² ≤ t² ≤ 4`, `t ≥ 0` and `|s - 3(m-1)/2| ≤ 3m/2 + 1 - t²/4`.
-/

@[expose] public section

noncomputable section

open MulAction Matrix Metric Set Function TopComb.PlumbingPlane

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ}

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-! ### Pairs of vectors in the ball -/

/-- **Pairs of vectors of the unit ball with prescribed invariants.** -/
theorem exists_ball_pair (hn : 2 ≤ n) {d t u : ℝ} (ht : 0 ≤ t) (hu : u ^ 2 ≤ t ^ 2)
    (hd : |d| ≤ 1 - t ^ 2 / 4) : ∃ x y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖y.1‖ ^ 2 - ‖x.1‖ ^ 2 = d ∧ 2 * ‖x.1‖ * ‖y.1‖ = t ∧ 2 * ⟪x.1, y.1⟫ = u ∧
        (|d| < 1 - t ^ 2 / 4 → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1) := by
  have h₀ : 0 ≤ d ^ 2 + t ^ 2 := by positivity
  have hq : ((√(d ^ 2 + t ^ 2), ⟨d, u⟩) : ℝ × ℂ) ∈ gramCone := by
    change ‖(⟨d, u⟩ : ℂ)‖ ≤ √(d ^ 2 + t ^ 2)
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    nlinarith
  obtain ⟨M, hM⟩ : ∃ M : FramePair n, pairGram M = (√(d ^ 2 + t ^ 2), ⟨d, u⟩) :=
    ⟨_, pairGram_gramSection hn hq⟩
  have h₁ : ‖M.1‖ ^ 2 + ‖M.2‖ ^ 2 = √(d ^ 2 + t ^ 2) := congrArg Prod.fst hM
  have h₂ : ‖M.1‖ ^ 2 - ‖M.2‖ ^ 2 = d := congrArg (fun p => (p.2 : ℂ).re) hM
  have h₃ : 2 * ⟪M.1, M.2⟫ = u := congrArg (fun p => (p.2 : ℂ).im) hM
  have h₄ : 4 * (‖M.1‖ ^ 2 * ‖M.2‖ ^ 2) = t ^ 2 := by
    have h₅ := Real.sq_sqrt h₀
    rw [← h₁] at h₅
    rw [← h₂] at h₅
    linear_combination h₅
  have ht' : 2 * ‖M.2‖ * ‖M.1‖ = t := by
    refine (pow_left_inj₀ (by positivity) ht two_ne_zero).1 ?_
    rw [← h₄]
    ring
  obtain ⟨hd₁, hd₂⟩ := abs_le.1 hd
  -- the two bounds, from `(1 - X) (1 + Y) = c`
  have key {X Y c : ℝ} (hY : 0 ≤ Y) (h : (1 - X) * (1 + Y) = c) :
      (0 ≤ c → X ≤ 1) ∧ (0 < c → X < 1) := by
    have p : 0 < 1 + Y := by linarith
    exact ⟨fun hc => sub_nonneg.1 (nonneg_of_mul_nonneg_left (h ▸ hc) p),
      fun hc => sub_pos.1 (pos_of_mul_pos_left (h ▸ hc) p.le)⟩
  obtain ⟨hx, hx'⟩ := key (X := ‖M.2‖ ^ 2) (sq_nonneg ‖M.1‖) (c := 1 - t ^ 2 / 4 + d)
    (by rw [← h₄, ← h₂]; ring)
  obtain ⟨hy, hy'⟩ := key (X := ‖M.1‖ ^ 2) (sq_nonneg ‖M.2‖) (c := 1 - t ^ 2 / 4 - d)
    (by rw [← h₄, ← h₂]; ring)
  refine ⟨⟨M.2, mem_closedBall_zero_iff.2 ((sq_le_one_iff₀ (norm_nonneg _)).1
      (hx (by linarith)))⟩, ⟨M.1, mem_closedBall_zero_iff.2 ((sq_le_one_iff₀ (norm_nonneg _)).1
      (hy (by linarith)))⟩, h₂, ht', by rw [real_inner_comm, h₃], fun h => ?_⟩
  obtain ⟨hd₁, hd₂⟩ := abs_lt.1 h
  exact ⟨(sq_lt_one_iff₀ (norm_nonneg _)).1 (hx' (by linarith)),
    (sq_lt_one_iff₀ (norm_nonneg _)).1 (hy' (by linarith))⟩

/-! ### The tangent disk bundle -/

namespace TangentDisk

/-- The length `r` of a tangent vector. -/
def len (p : TangentDisk n) : ℝ := √(p.val.2.1 ^ 2 + ‖p.val.2.2‖ ^ 2)

theorem len_nonneg (p : TangentDisk n) : 0 ≤ p.len := Real.sqrt_nonneg _

theorem len_sq (p : TangentDisk n) : p.len ^ 2 = p.val.2.1 ^ 2 + ‖p.val.2.2‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem len_le_one (p : TangentDisk n) : p.len ≤ 1 := Real.sqrt_le_one.2 p.norm_sq_le

theorem isUnit_iff_len (p : TangentDisk n) : p.IsUnit ↔ p.len = 1 := by
  rw [IsUnit, ← len_sq, pow_eq_one_iff_of_nonneg p.len_nonneg two_ne_zero]

/-- The coordinate `σ` of a tangent vector. -/
def sigma (p : TangentDisk n) : ℝ := sig p.height ‖p.base‖ p.len

/-- The coordinate `τ` of a tangent vector. -/
def tau (p : TangentDisk n) : ℝ := PlumbingPlane.tau ‖p.base‖ p.len

/-- The coordinate `2 b / max(|x|, 3/5)` of a tangent vector. -/
def kappa (p : TangentDisk n) : ℝ := 2 * p.val.2.1 / max ‖p.base‖ (3 / 5)

theorem continuous_len : Continuous (len : TangentDisk n → ℝ) :=
  Real.continuous_sqrt.comp (((continuous_val.snd.fst).pow 2).add
    ((continuous_val.snd.snd).norm.pow 2))

theorem continuous_fraction_base : Continuous fun p : TangentDisk n => fraction ‖p.base‖ :=
  continuous_base.norm.div (continuous_base.norm.max continuous_const) fun _ => (max_pos _).ne'

theorem continuous_sigma : Continuous (sigma : TangentDisk n → ℝ) :=
  (continuous_const.max (continuous_const.min (continuous_const.mul continuous_height))).mul
    ((continuous_const.add (continuous_len.pow 2)).sub (continuous_fraction_base.pow 2))

theorem continuous_tau : Continuous (tau : TangentDisk n → ℝ) :=
  (continuous_const.mul continuous_len).mul continuous_fraction_base

theorem continuous_kappa : Continuous (kappa : TangentDisk n → ℝ) :=
  (continuous_const.mul continuous_val.snd.fst).div (continuous_base.norm.max continuous_const)
    fun _ => (max_pos _).ne'

theorem len_smul (A : orthogonalGroup (Fin n) ℝ) (p : TangentDisk n) : (A • p).len = p.len := by
  rw [len, val_smul, norm_orthogonalGroup_smul]
  rfl

theorem sigma_smul (A : orthogonalGroup (Fin n) ℝ) (p : TangentDisk n) :
    (A • p).sigma = p.sigma := by
  rw [sigma, len_smul, base_smul, norm_orthogonalGroup_smul, height_smul, sigma]

theorem tau_smul (A : orthogonalGroup (Fin n) ℝ) (p : TangentDisk n) : (A • p).tau = p.tau := by
  rw [tau, len_smul, base_smul, norm_orthogonalGroup_smul, tau]

theorem kappa_smul (A : orthogonalGroup (Fin n) ℝ) (p : TangentDisk n) :
    (A • p).kappa = p.kappa := by
  rw [kappa, base_smul, norm_orthogonalGroup_smul]
  rfl

theorem len_reflect (p : TangentDisk n) : p.reflect.len = p.len := by
  change √((-p.val.2.1) ^ 2 + _) = _
  rw [neg_sq]
  rfl

theorem sigma_reflect (p : TangentDisk n) : p.reflect.sigma = -p.sigma := by
  rw [sigma, len_reflect, height_reflect, base_reflect, sig_neg, sigma]

theorem tau_reflect (p : TangentDisk n) : p.reflect.tau = p.tau := by
  rw [tau, len_reflect, base_reflect, tau]

theorem kappa_reflect (p : TangentDisk n) : p.reflect.kappa = -p.kappa := by
  change 2 * -p.val.2.1 / _ = -(2 * p.val.2.1 / _)
  rw [mul_neg, neg_div]
  rfl

section Chart

variable (x y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)

theorem norm_base_chart : ‖(chart (x, y)).base‖ = 3 / 5 * ‖x.1‖ := by
  rw [base_chart, norm_smul, Real.norm_of_nonneg (by norm_num)]

theorem fraction_chart : fraction ‖(chart (x, y)).base‖ = ‖x.1‖ := by
  have := mem_closedBall_zero_iff.1 x.2
  rw [norm_base_chart, fraction, max_eq_right (by linarith)]
  ring

theorem len_chart : (chart (x, y)).len = ‖y.1‖ := by
  have h₀ := four_fifths_le_height_chart (x, y)
  rw [len, ← norm_coord (by linarith), coord_chart, Real.sqrt_sq (norm_nonneg _)]

theorem sigma_chart : (chart (x, y)).sigma = -(3 / 2) - (‖y.1‖ ^ 2 - ‖x.1‖ ^ 2) := by
  have h₀ := four_fifths_le_height_chart (x, y)
  rcases cases (chart (x, y)).height_sq_add (norm_nonneg _) with h | h | h
  · linarith
  · linarith
  · rw [sigma, sig, h.2.1, fraction_chart, len_chart]
    ring

theorem tau_chart : (chart (x, y)).tau = 2 * ‖x.1‖ * ‖y.1‖ := by
  rw [tau, PlumbingPlane.tau, fraction_chart, len_chart]
  ring

theorem kappa_chart : (chart (x, y)).kappa = -(2 * ⟪x.1, y.1⟫) := by
  have := mem_closedBall_zero_iff.1 x.2
  rw [kappa, norm_base_chart, max_eq_right (by linarith), val_chart, real_inner_smul_left]
  ring

end Chart

theorem abs_sigma_le (p : TangentDisk n) : |p.sigma| ≤ 5 / 2 - p.tau ^ 2 / 4 := by
  refine abs_le'.2 ⟨(sig_le p.height_sq_add (norm_nonneg _) p.len_nonneg p.len_le_one).1, ?_⟩
  rw [← sigma_reflect, ← tau_reflect]
  exact (sig_le p.reflect.height_sq_add (norm_nonneg _) p.reflect.len_nonneg
    p.reflect.len_le_one).1

/-- The square of `|x|` times the length of the vector dominates that of `b`; the difference is the
Gram determinant of the two components `x`, `w`. -/
theorem gram_det (p : TangentDisk n) :
    ‖p.base‖ ^ 2 * ‖p.val.2.2‖ ^ 2 - ⟪p.base, p.val.2.2⟫ ^ 2 =
      ‖p.base‖ ^ 2 * p.len ^ 2 - p.val.2.1 ^ 2 := by
  have h₁ : ⟪p.base, p.val.2.2⟫ = -(p.height * p.val.2.1) := by linarith [p.mul_add_inner]
  rw [h₁, len_sq]
  linear_combination -p.val.2.1 ^ 2 * p.height_sq_add

theorem sub_kappa_sq (p : TangentDisk n) : p.tau ^ 2 - p.kappa ^ 2 =
    4 / max ‖p.base‖ (3 / 5) ^ 2 * (‖p.base‖ ^ 2 * p.len ^ 2 - p.val.2.1 ^ 2) := by
  have := (max_pos ‖p.base‖).ne'
  rw [tau, tau_sq, fraction, kappa]
  field_simp
  ring

theorem kappa_sq_le (p : TangentDisk n) : p.kappa ^ 2 ≤ p.tau ^ 2 := by
  have h := real_inner_mul_inner_self_le p.base p.val.2.2
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← pow_two] at h
  have h₁ : 0 ≤ p.tau ^ 2 - p.kappa ^ 2 := by
    rw [sub_kappa_sq, ← gram_det]
    exact mul_nonneg (by positivity) (by linarith)
  linarith

/-- **The three coordinates determine the orbit.** -/
theorem exists_smul_eq {p q : TangentDisk n} (hσ : p.sigma = q.sigma) (hτ : p.tau = q.tau)
    (hκ : p.kappa = q.kappa) : ∃ A : orthogonalGroup (Fin n) ℝ, A • p = q := by
  obtain ⟨ha, hr⟩ := PlumbingPlane.injective p.height_sq_add (norm_nonneg _) p.len_nonneg
    q.height_sq_add (norm_nonneg _) q.len_nonneg hσ hτ
  have hβ₂ : ‖p.base‖ ^ 2 = ‖q.base‖ ^ 2 := by
    have h₁ := p.height_sq_add
    rw [ha] at h₁
    linarith [q.height_sq_add]
  have hβ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hβ₂
  have hb : p.val.2.1 = q.val.2.1 := by
    have := (max_pos ‖q.base‖).ne'
    rw [kappa, kappa, hβ, div_left_inj₀ this] at hκ
    linarith
  have hw : ‖p.val.2.2‖ ^ 2 = ‖q.val.2.2‖ ^ 2 := by
    have h₁ := p.len_sq
    rw [hr, hb] at h₁
    linarith [q.len_sq]
  have hi : ⟪p.base, p.val.2.2⟫ = ⟪q.base, q.val.2.2⟫ := by
    have h₁ := p.mul_add_inner
    rw [ha, hb] at h₁
    linarith [q.mul_add_inner]
  obtain ⟨A, hA⟩ := exists_smul_eq_of_pairGram_eq (M := (p.base, p.val.2.2))
    (M' := (q.base, q.val.2.2)) (by simp only [pairGram, hβ₂, hw, hi])
  have hA₁ : A • p.val.1.2 = q.val.1.2 := congrArg Prod.fst hA
  have hA₂ : A • p.val.2.2 = q.val.2.2 := congrArg Prod.snd hA
  exact ⟨A, val_injective (Prod.ext (Prod.ext ha hA₁) (Prod.ext hb hA₂))⟩

/-- **The values of the three coordinates.** -/
theorem exists_coordinates (hn : 2 ≤ n) {s t u : ℝ} (ht : 0 ≤ t) (ht₂ : t ^ 2 ≤ 4)
    (hu : u ^ 2 ≤ t ^ 2) (hs : |s| ≤ 5 / 2 - t ^ 2 / 4) :
    ∃ p : TangentDisk n, p.sigma = s ∧ p.tau = t ∧ p.kappa = u := by
  obtain ⟨hs₁, hs₂⟩ := abs_le.1 hs
  rcases le_or_gt |s| (1 / 2 + t ^ 2 / 4) with h | h
  · obtain ⟨a, β, r, h₁, h₀, hr, hr₁, hσ, hτ⟩ := exists_middle ht ht₂ h
    set D := max β (3 / 5) with hD
    have hD₀ : 0 < D := max_pos β
    have hb : (u * D / 2) ^ 2 ≤ r ^ 2 * β ^ 2 := by
      have h₂ : t * D = 2 * r * β := by
        rw [← hτ, PlumbingPlane.tau, mul_assoc, fraction_mul]
      calc (u * D / 2) ^ 2 = u ^ 2 * (D ^ 2 / 4) := by ring
        _ ≤ t ^ 2 * (D ^ 2 / 4) := mul_le_mul_of_nonneg_right hu (by positivity)
        _ = (t * D) ^ 2 / 4 := by ring
        _ = r ^ 2 * β ^ 2 := by rw [h₂]; ring
    generalize hbu : u * D / 2 = b at hb
    have hβ₁ : β ^ 2 ≤ 1 := by nlinarith
    have hw : 0 ≤ r ^ 2 - b ^ 2 := by nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.2 hβ₁)]
    have hq : ((β ^ 2 + (r ^ 2 - b ^ 2), ⟨β ^ 2 - (r ^ 2 - b ^ 2), 2 * -(a * b)⟩) : ℝ × ℂ) ∈
        gramCone := by
      change ‖(⟨_, _⟩ : ℂ)‖ ≤ _
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
      have : a ^ 2 = 1 - β ^ 2 := by linarith
      nlinarith
    obtain ⟨M, hM⟩ : ∃ M : FramePair n, pairGram M = _ := ⟨_, pairGram_gramSection hn hq⟩
    have e₁ : ‖M.1‖ ^ 2 + ‖M.2‖ ^ 2 = β ^ 2 + (r ^ 2 - b ^ 2) := congrArg Prod.fst hM
    have e₂ : ‖M.1‖ ^ 2 - ‖M.2‖ ^ 2 = β ^ 2 - (r ^ 2 - b ^ 2) :=
      congrArg (fun p => (p.2 : ℂ).re) hM
    have e₃ : 2 * ⟪M.1, M.2⟫ = 2 * -(a * b) := congrArg (fun p => (p.2 : ℂ).im) hM
    have hβ : ‖M.1‖ = β :=
      (pow_left_inj₀ (norm_nonneg _) h₀ two_ne_zero).1 (by linarith)
    let p : TangentDisk n := mk ((a, M.1), (b, M.2))
      ⟨by change a ^ 2 + ‖M.1‖ ^ 2 = 1; rw [hβ, h₁], by
        change b ^ 2 + ‖M.2‖ ^ 2 ≤ 1
        have := pow_le_one₀ hr hr₁ (n := 2)
        linarith, by change a * b + ⟪M.1, M.2⟫ = 0; linarith⟩
    have hp : p.len = r := by
      change √(b ^ 2 + ‖M.2‖ ^ 2) = r
      rw [show b ^ 2 + ‖M.2‖ ^ 2 = r ^ 2 by linarith, Real.sqrt_sq hr]
    refine ⟨p, ?_, ?_, ?_⟩
    · rw [sigma, hp]
      change sig a ‖M.1‖ r = s
      rw [hβ, hσ]
    · rw [tau, hp]
      change PlumbingPlane.tau ‖M.1‖ r = t
      rw [hβ, hτ]
    · change 2 * b / max ‖M.1‖ (3 / 5) = u
      rw [hβ, ← hD, ← hbu]
      field_simp
  · rcases le_total 0 s with h₀ | h₀
    · rw [abs_of_nonneg h₀] at h
      obtain ⟨x, y, h₁, h₂, h₃, -⟩ := exists_ball_pair hn (d := s - 3 / 2) ht hu
        (abs_le.2 ⟨by linarith, by linarith⟩)
      refine ⟨(chart (x, y)).reflect, ?_, ?_, ?_⟩
      · rw [sigma_reflect, sigma_chart, h₁]
        ring
      · rw [tau_reflect, tau_chart, h₂]
      · rw [kappa_reflect, kappa_chart, h₃, neg_neg]
    · rw [abs_of_nonpos h₀] at h
      obtain ⟨x, y, h₁, h₂, h₃, -⟩ := exists_ball_pair hn (d := -s - 3 / 2) (u := -u) ht
        (by rwa [neg_sq]) (abs_le.2 ⟨by linarith, by linarith⟩)
      refine ⟨chart (x, y), ?_, by rw [tau_chart, h₂], by rw [kappa_chart, h₃, neg_neg]⟩
      rw [sigma_chart, h₁]
      ring

end TangentDisk

/-! ### The plumbing -/

namespace Plumbing

variable {m : ℕ}

/-- The coordinates `(s, t, u)` on the copies of the tangent disk bundle. -/
def pieceCoord (p : PlumbingPieces n m) : ℝ × ℝ × ℝ :=
  (3 * (p.1 : ℕ) + p.2.sigma, p.2.tau, (-1) ^ (p.1 : ℕ) * p.2.kappa)

theorem continuous_pieceCoord : Continuous (pieceCoord : PlumbingPieces n m → ℝ × ℝ × ℝ) :=
  continuous_prod_of_discrete_left.2 fun i => by
    have h₁ := TangentDisk.continuous_sigma (n := n)
    have h₂ := TangentDisk.continuous_tau (n := n)
    have h₃ := TangentDisk.continuous_kappa (n := n)
    change Continuous fun p : TangentDisk n =>
      (3 * ((i : ℕ) : ℝ) + p.sigma, p.tau, (-1) ^ (i : ℕ) * p.kappa)
    fun_prop

theorem pieceCoord_eq_of_glue {p q : PlumbingPieces n m} (h : PlumbingGlue p q) :
    pieceCoord p = pieceCoord q := by
  obtain ⟨hi, x, y, hp, hq⟩ := h
  have hi' : ((q.1 : ℕ) : ℝ) = (p.1 : ℕ) + 1 := by exact_mod_cast hi.symm
  rw [pieceCoord, pieceCoord, hp, hq, TangentDisk.sigma_reflect, TangentDisk.tau_reflect,
    TangentDisk.kappa_reflect, TangentDisk.sigma_chart, TangentDisk.sigma_chart,
    TangentDisk.tau_chart, TangentDisk.tau_chart, TangentDisk.kappa_chart, TangentDisk.kappa_chart,
    hi', ← hi, real_inner_comm y.1 x.1]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

/-- **The coordinates `(s, t, u)` of the plumbing.** -/
def coord : C(Plumbing n m, ℝ × ℝ × ℝ) :=
  ⟨Quotient.lift pieceCoord fun _ _ h => h.elim (congrArg _) fun h => h.elim pieceCoord_eq_of_glue
    fun h => (pieceCoord_eq_of_glue h).symm, continuous_pieceCoord.quotient_lift _⟩

theorem coord_mk (p : PlumbingPieces n m) : coord (mk p) = pieceCoord p := rfl

theorem coord_smul (A : orthogonalGroup (Fin n) ℝ) (z : Plumbing n m) :
    coord (A • z) = coord z := by
  obtain ⟨p, rfl⟩ := surjective_mk z
  rw [smul_mk, coord_mk, coord_mk, pieceCoord, TangentDisk.sigma_smul, TangentDisk.tau_smul,
    TangentDisk.kappa_smul, pieceCoord]

/-- **The coordinates separate the orbits.** -/
theorem exists_smul_eq {z w : Plumbing n m} (h : coord z = coord w) :
    ∃ A : orthogonalGroup (Fin n) ℝ, A • z = w := by
  -- representatives in the same copy
  have key {p q : PlumbingPieces n m} (hi : p.1 = q.1) (h : pieceCoord p = pieceCoord q) :
      ∃ A : orthogonalGroup (Fin n) ℝ, A • mk p = mk q := by
    obtain ⟨i, p⟩ := p
    obtain ⟨j, q⟩ := q
    obtain rfl : i = j := hi
    obtain ⟨A, hA⟩ := TangentDisk.exists_smul_eq (add_left_cancel (congrArg Prod.fst h))
      (congrArg (fun q => q.2.1) h) (mul_left_cancel₀ (pow_ne_zero _ (by norm_num))
        (congrArg (fun q => q.2.2) h))
    exact ⟨A, by rw [smul_mk]; exact congrArg (fun q => mk (i, q)) hA⟩
  -- representatives in different copies
  have key' {p q : PlumbingPieces n m} (hi : (p.1 : ℕ) < q.1) (h : pieceCoord p = pieceCoord q) :
      ∃ A : orthogonalGroup (Fin n) ℝ, A • mk p = mk q := by
    have h₁ : 3 * ((p.1 : ℕ) : ℝ) + p.2.sigma = 3 * (q.1 : ℕ) + q.2.sigma := congrArg Prod.fst h
    have h₂ : p.2.tau = q.2.tau := congrArg (fun q => q.2.1) h
    have h₃ := abs_le.1 p.2.abs_sigma_le
    have h₄ := abs_le.1 q.2.abs_sigma_le
    rw [← h₂] at h₄
    have h₅ : (p.1 : ℕ) + 1 = q.1 := by
      by_contra hne
      have : ((p.1 : ℕ) : ℝ) + 2 ≤ (q.1 : ℕ) := by
        exact_mod_cast (show (p.1 : ℕ) + 2 ≤ q.1 by omega)
      nlinarith [sq_nonneg p.2.tau]
    have h₆ : ((p.1 : ℕ) : ℝ) + 1 = (q.1 : ℕ) := by exact_mod_cast h₅
    obtain ⟨q', hq'⟩ := exists_plumbingGlue_right (p := p) (h₅ ▸ q.1.2)
      ((half_add_le_sig_iff p.2.height_sq_add (norm_nonneg _)).1 (by
        change 1 / 2 + p.2.tau ^ 2 / 4 ≤ p.2.sigma
        linarith))
    rw [mk_eq_iff.2 (.inr (.inl hq'))]
    exact key (Fin.ext (hq'.1.symm.trans h₅)) ((pieceCoord_eq_of_glue hq').symm.trans h)
  obtain ⟨p, rfl⟩ := surjective_mk z
  obtain ⟨q, rfl⟩ := surjective_mk w
  rcases lt_trichotomy (p.1 : ℕ) q.1 with hi | hi | hi
  · exact key' hi h
  · exact key (Fin.ext hi) h
  · obtain ⟨A, hA⟩ := key' hi h.symm
    exact ⟨A⁻¹, by rw [← hA, inv_smul_smul]⟩

/-- The set of the values of the coordinates. -/
def region (m : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.2.1 ∧ p.2.1 ^ 2 ≤ 4 ∧ p.2.2 ^ 2 ≤ p.2.1 ^ 2 ∧
    |p.1 - 3 * (m - 1) / 2| ≤ 3 * m / 2 + 1 - p.2.1 ^ 2 / 4}

theorem neg_one_pow_mul_sq (i : ℕ) (u : ℝ) : ((-1) ^ i * u) ^ 2 = u ^ 2 := by
  rw [mul_pow, ← pow_mul, mul_comm i, pow_mul, neg_one_sq, one_pow, one_mul]

theorem coord_mem (z : Plumbing n m) : coord z ∈ region m := by
  obtain ⟨p, rfl⟩ := surjective_mk z
  have h₁ := abs_le.1 p.2.abs_sigma_le
  have h₂ : ((p.1 : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast p.1.2
  have h₃ : (0 : ℝ) ≤ (p.1 : ℕ) := Nat.cast_nonneg _
  refine ⟨PlumbingPlane.tau_nonneg (norm_nonneg _) p.2.len_nonneg,
    tau_sq_le (norm_nonneg _) p.2.len_nonneg p.2.len_le_one, ?_, ?_⟩
  · exact (neg_one_pow_mul_sq _ _).trans_le p.2.kappa_sq_le
  · change |3 * ((p.1 : ℕ) : ℝ) + p.2.sigma - _| ≤ 3 * m / 2 + 1 - p.2.tau ^ 2 / 4
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Every value of `region` is attained.** -/
theorem exists_coord_eq (hn : 2 ≤ n) (hm : 1 ≤ m) {q : ℝ × ℝ × ℝ} (hq : q ∈ region m) :
    ∃ z : Plumbing n m, coord z = q := by
  obtain ⟨s, t, u⟩ := q
  obtain ⟨ht, ht₂, hu, hs⟩ := hq
  dsimp only at ht ht₂ hu hs
  obtain ⟨hs₁, hs₂⟩ := abs_le.1 hs
  have key (m : ℕ) (h₁ : s ≤ 3 * m + 5 / 2 - t ^ 2 / 4) (h₂ : -(5 / 2) + t ^ 2 / 4 ≤ s) :
      ∃ i ≤ m, |s - 3 * (i : ℕ)| ≤ 5 / 2 - t ^ 2 / 4 := by
    induction m with
    | zero => exact ⟨0, le_rfl, abs_le.2 (by constructor <;> push_cast at * <;> linarith)⟩
    | succ m ih =>
      push_cast at h₁
      rcases le_or_gt s (3 * m + 5 / 2 - t ^ 2 / 4) with h | h
      · obtain ⟨i, hi, h₃⟩ := ih h
        exact ⟨i, hi.trans (Nat.le_succ _), h₃⟩
      · exact ⟨m + 1, le_rfl, abs_le.2 (by constructor <;> push_cast <;> linarith)⟩
  have hm' : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  obtain ⟨i, hi, h⟩ := key (m - 1) (by rw [hm']; linarith) (by linarith)
  obtain ⟨p, h₁, h₂, h₃⟩ := TangentDisk.exists_coordinates hn (u := (-1) ^ i * u) ht ht₂
    ((neg_one_pow_mul_sq _ _).trans_le hu) h
  refine ⟨mk (⟨i, by omega⟩, p), ?_⟩
  rw [coord_mk, pieceCoord, h₁, h₂, h₃, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨i, rfl⟩, one_mul]
  exact Prod.ext (by dsimp only; ring) rfl

end Plumbing

end TopComb
