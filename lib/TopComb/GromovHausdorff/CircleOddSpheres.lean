module

public import TopComb.Circle.SzegoInequality
public import TopComb.Circle.TrigMoment
public import TopComb.GromovHausdorff.Codistortion
public import TopComb.Rips.Critical.GeoSphere
import TopComb.Circle.TrigPoly
import TopComb.Rips.Critical.CircleCosineForm
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# The circle and the spheres of odd dimension: an upper bound for the Gromov–Hausdorff distance

`TopComb.CircleOddSpheres.momentCurve k` is the symmetric moment curve
`g(t) = (cos t, sin t, cos 3t, sin 3t, …, cos (2k+1)t, sin (2k+1)t) / √(k+1)`, a map from the
circle to the sphere `S^{2k+1}`. Both spheres carry the geodesic metric. If `g(t)` is a point of
the curve closest to `x`, and `g(t')` one closest to `x'`, then `d(x, x')` and `d(t, t')` differ by
at most `2πk/(2k+1)` (`TopComb.CircleOddSpheres.abs_dist_sub_dist_le`). It follows that
`2 d_GH(S¹, S^{2k+1}) ≤ 2πk/(2k+1)` (`TopComb.CircleOddSpheres.two_mul_ghDist_le`).

The source is H. Adams, *Tight upper bound on d_GH(S¹, S^{2k+1}): GPT's short proof*,
arXiv:2608.21587. The inequality for the Gromov–Hausdorff distance is due to M. Harrison and
R. A. Jeffs.

The function `u ↦ ⟨x, g(u)⟩` is a trigonometric polynomial of degree `2k+1`. Its maximum is at
least `1/√(2k+2)`, since its quadratic mean over a period is `1/√(2k+2)`
(`TopComb.CircleOddSpheres.sum_sq_inner_nodes`; the mean is taken over `4k+3` equally spaced
points), and near a maximum it is bounded from below by a cosine of frequency `2k+1`
(`TopComb.Circle.cos_le_trigPoly`).
-/

noncomputable section

open Real Set Metric TopComb.Rips TopComb.Circle GromovHausdorff
open scoped RealInnerProductSpace

namespace TopComb.CircleOddSpheres

/-- For an integer `m ≥ 3` and `0 ≤ z ≤ π/(2m)` one has `√(m+1) sin z ≤ sin (m z)` (Lemma 2 of
arXiv:2608.21587, where `m` is odd). -/
theorem sqrt_mul_sin_le_sin_mul {m : ℕ} (hm : 3 ≤ m) {z : ℝ} (h0 : 0 ≤ z)
    (hz : z ≤ π / (2 * m)) : √(m + 1) * sin z ≤ sin (m * z) := by
  have hπ := pi_pos
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hmz : m * z ≤ π / 2 := by
    rw [le_div_iff₀ (by positivity)] at hz
    linarith
  have hsin : 0 ≤ sin z := sin_nonneg_of_nonneg_of_le_pi h0 (by nlinarith)
  rcases hm.eq_or_lt with rfl | hm4
  · have h1 : sin z ≤ 1 / 2 := by
      rw [← sin_pi_div_six]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
        (by push_cast at hmz; linarith)
    push_cast
    rw [sin_three_mul, show (3 : ℝ) + 1 = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    nlinarith [mul_nonneg hsin (show 0 ≤ (1 / 2 - sin z) * (1 / 2 + sin z) from
      mul_nonneg (by linarith) (by linarith))]
  · have hm4' : (4 : ℝ) ≤ m := by exact_mod_cast hm4
    have h1 : 2 / π * (m * z) ≤ sin (m * z) := mul_le_sin (by positivity) hmz
    have h2 : √(m + 1) ≤ 2 / π * m := by
      rw [sqrt_le_left (by positivity), div_mul_eq_mul_div, div_pow, le_div_iff₀ (by positivity)]
      have h3 : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2]
      nlinarith
    calc √(m + 1) * sin z ≤ (2 / π * m) * z :=
          mul_le_mul h2 (sin_le h0) hsin (by positivity)
      _ = 2 / π * (m * z) := by ring
      _ ≤ _ := h1

/-! ### The trigonometric polynomials `u ↦ ⟨y, symTrigMoment (k+1) u⟩` -/

variable {k : ℕ}

theorem sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), f i = ∑ q ∈ Finset.range n, (f (2 * q) + f (2 * q + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

/-- The coordinates of a vector, extended by zero to all indices. -/
def coord {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (i : ℕ) : ℝ := if h : i < n then y ⟨i, h⟩ else 0

@[simp] theorem coord_val {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coord y i.val = y i := by simp [coord]

theorem inner_symTrigMoment (y : EuclideanSpace ℝ (Fin (2 * k))) (u : ℝ) :
    ⟪y, symTrigMoment k u⟫ = ∑ q ∈ Finset.range k,
      (coord y (2 * q) * cos ((2 * q + 1 : ℕ) * u) +
        coord y (2 * q + 1) * sin ((2 * q + 1 : ℕ) * u)) := by
  have h : ⟪y, symTrigMoment k u⟫ = ∑ i ∈ Finset.range (2 * k), coord y i *
      (if i % 2 = 0 then cos ((2 * (i / 2) + 1 : ℕ) * u)
        else sin ((2 * (i / 2) + 1 : ℕ) * u)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => coord y i *
      (if i % 2 = 0 then cos ((2 * (i / 2) + 1 : ℕ) * u)
        else sin ((2 * (i / 2) + 1 : ℕ) * u))), PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coord_val]
    simp [symTrigMoment, mul_comm]
  rw [h, sum_range_two_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h1 : (2 * q + 1) / 2 = q := by omega
  have h2 : (2 * q + 1) % 2 = 1 := by omega
  simp [h1, h2]

theorem norm_sq_eq_sum_coord (y : EuclideanSpace ℝ (Fin (2 * k))) :
    ‖y‖ ^ 2 = ∑ q ∈ Finset.range k, (coord y (2 * q) ^ 2 + coord y (2 * q + 1) ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, ← sum_range_two_mul (fun i => coord y i ^ 2),
    ← Fin.sum_univ_eq_sum_range (fun i => coord y i ^ 2)]
  simp [coord]

/-- The moment curve lies on the sphere of radius `√k`. -/
theorem norm_symTrigMoment (k : ℕ) (u : ℝ) : ‖symTrigMoment k u‖ = √k := by
  rw [← sqrt_sq (norm_nonneg _), norm_sq_eq_sum_coord]
  congr 1
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun q hq => ?_]
  · simp
  · have hq' : q < k := Finset.mem_range.1 hq
    have h1 : (2 * q + 1) / 2 = q := by omega
    have h2 : (2 * q + 1) % 2 = 1 := by omega
    simp [coord, symTrigMoment, show 2 * q < 2 * k by omega, show 2 * q + 1 < 2 * k by omega,
      h1, h2]

/-- `u ↦ ⟨y, symTrigMoment (k+1) u⟩` is a trigonometric polynomial of degree at most `2k+1`. -/
theorem exists_trigPoly_eq (y : EuclideanSpace ℝ (Fin (2 * (k + 1)))) :
    ∃ a b : ℕ → ℝ, ∀ u, trigPoly (2 * k + 1) a b u = ⟪y, symTrigMoment (k + 1) u⟫ := by
  refine ⟨fun j => if Odd j then coord y (j - 1) else 0, fun j => if Odd j then coord y j else 0,
    fun u => ?_⟩
  rw [inner_symTrigMoment, trigPoly, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, sum_range_two_mul]
  exact Finset.sum_congr rfl fun q _ => by simp [show ¬Odd (2 * q) by simp]

private theorem sum_nodes_mul {N P Q : ℕ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hN : P + Q < N)
    (A B A' B' : ℝ) :
    ∑ m ∈ Finset.range N, (A * cos (P * (2 * π * (m / N))) + B * sin (P * (2 * π * (m / N)))) *
      (A' * cos (Q * (2 * π * (m / N))) + B' * sin (Q * (2 * π * (m / N)))) =
      if P = Q then N / 2 * (A * A' + B * B') else 0 := by
  have key : ∀ j : ℕ, 1 ≤ j → j < N → ∑ m ∈ Finset.range N, cos (j * (2 * π * (m / N))) = 0 ∧
      ∑ m ∈ Finset.range N, sin (j * (2 * π * (m / N))) = 0 := by
    intro j h1 h2
    have h := sum_cos_sin_nodes h1 h2 0
    have e : ∀ m : ℕ, 2 * π * j * (0 + (m : ℝ) / N) = j * (2 * π * (m / N)) := fun m => by ring
    simpa only [e] using h
  have hs := key (P + Q) (by omega) hN
  have expand : ∀ u : ℝ, (A * cos (P * u) + B * sin (P * u)) * (A' * cos (Q * u) +
      B' * sin (Q * u)) = (A * A' - B * B') / 2 * cos ((P + Q : ℕ) * u) +
        (A * B' + B * A') / 2 * sin ((P + Q : ℕ) * u) + ((A * A' + B * B') / 2 * cos (P * u - Q * u)
          + (B * A' - A * B') / 2 * sin (P * u - Q * u)) := by
    intro u
    rw [show ((P + Q : ℕ) : ℝ) * u = P * u + Q * u by push_cast; ring, cos_add, sin_add, cos_sub,
      sin_sub]
    ring
  simp only [expand, Finset.sum_add_distrib, ← Finset.mul_sum, hs.1, hs.2, mul_zero, zero_add]
  split_ifs with h
  · subst h
    simp
    ring
  · rcases lt_or_gt_of_ne h with h | h
    · have hd := key (Q - P) (by omega) (by omega)
      have e : ∀ u : ℝ, P * u - Q * u = -((Q - P : ℕ) * u) := fun u => by
        rw [Nat.cast_sub h.le]; ring
      simp [e, hd.1, hd.2]
    · have hd := key (P - Q) (by omega) (by omega)
      have e : ∀ u : ℝ, P * u - Q * u = (P - Q : ℕ) * u := fun u => by
        rw [Nat.cast_sub h.le]; ring
      simp [e, hd.1, hd.2]

/-- The quadratic mean of `u ↦ ⟨y, symTrigMoment k u⟩` over `N ≥ 4k - 1` equally spaced points of
a period is `‖y‖/√2`. -/
theorem sum_sq_inner_nodes {N : ℕ} (hN : 4 * k ≤ N + 1) (y : EuclideanSpace ℝ (Fin (2 * k))) :
    ∑ m ∈ Finset.range N, ⟪y, symTrigMoment k (2 * π * (m / N))⟫ ^ 2 = N / 2 * ‖y‖ ^ 2 := by
  simp only [inner_symTrigMoment, sq (Finset.sum _ _), Finset.sum_mul_sum]
  rw [Finset.sum_comm, norm_sq_eq_sum_coord, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.mem_range.1 hp
  rw [Finset.sum_comm, Finset.sum_congr rfl fun q hq => sum_nodes_mul (N := N) (P := 2 * p + 1)
    (Q := 2 * q + 1) (by omega) (by omega) (by have := Finset.mem_range.1 hq; omega) _ _ _ _]
  rw [Finset.sum_eq_single p]
  · rw [ite_eq_left rfl]
    ring
  · intro q _ hq
    rw [ite_eq_right (by omega)]
  · intro h
    exact absurd hp h

theorem inner_symTrigMoment_add_pi (y : EuclideanSpace ℝ (Fin (2 * k))) (u : ℝ) :
    ⟪y, symTrigMoment k (u + π)⟫ = -⟪y, symTrigMoment k u⟫ := by
  rw [symTrigMoment_add_pi, inner_neg_right]

theorem abs_inner_le_of_forall_le {y : EuclideanSpace ℝ (Fin (2 * k))} {s : ℝ}
    (h : ∀ u, ⟪y, symTrigMoment k u⟫ ≤ ⟪y, symTrigMoment k s⟫) (u : ℝ) :
    |⟪y, symTrigMoment k u⟫| ≤ ⟪y, symTrigMoment k s⟫ := by
  refine abs_le.2 ⟨?_, h u⟩
  have := h (u + π)
  rw [inner_symTrigMoment_add_pi] at this
  linarith

/-- The maximum of `u ↦ ⟨y, symTrigMoment (k+1) u⟩` is at least `1/√2` for a unit vector `y`. -/
theorem one_div_sqrt_two_le {y : EuclideanSpace ℝ (Fin (2 * (k + 1)))} (hy : ‖y‖ = 1) {s : ℝ}
    (h : ∀ u, ⟪y, symTrigMoment (k + 1) u⟫ ≤ ⟪y, symTrigMoment (k + 1) s⟫) :
    1 / √2 ≤ ⟪y, symTrigMoment (k + 1) s⟫ := by
  set M := ⟪y, symTrigMoment (k + 1) s⟫
  have hM : 0 ≤ M := (abs_nonneg _).trans (abs_inner_le_of_forall_le h s)
  have h1 := sum_sq_inner_nodes (k := k + 1) (N := 4 * k + 3) (by omega) y
  have h2 : ∑ m ∈ Finset.range (4 * k + 3),
      ⟪y, symTrigMoment (k + 1) (2 * π * (m / (4 * k + 3 : ℕ)))⟫ ^ 2 ≤
        ∑ _m ∈ Finset.range (4 * k + 3), M ^ 2 :=
    Finset.sum_le_sum fun m _ => sq_le_sq' (abs_le.1 (abs_inner_le_of_forall_le h _)).1 (h _)
  rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hy] at h2
  have hN : (0 : ℝ) < (4 * k + 3 : ℕ) := by positivity
  have h3 : 1 / 2 ≤ M ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hN
    linarith
  refine abs_le_of_sq_le_sq' ?_ hM |>.2
  rwa [div_pow, sq_sqrt zero_le_two, one_pow]

/-- Near a maximum, `u ↦ ⟨y, symTrigMoment (k+1) u⟩` is bounded from below by a cosine of
frequency `2k+1`. -/
theorem mul_cos_le_inner {y : EuclideanSpace ℝ (Fin (2 * (k + 1)))} (hy : ‖y‖ = 1) {s : ℝ}
    (h : ∀ u, ⟪y, symTrigMoment (k + 1) u⟫ ≤ ⟪y, symTrigMoment (k + 1) s⟫) {u : ℝ}
    (hu : |u - s| ≤ π / (2 * k + 1 : ℕ)) :
    ⟪y, symTrigMoment (k + 1) s⟫ * cos ((2 * k + 1 : ℕ) * |u - s|) ≤
      ⟪y, symTrigMoment (k + 1) u⟫ := by
  set M := ⟪y, symTrigMoment (k + 1) s⟫ with hMdef
  have hM : 0 < M := (by positivity : (0 : ℝ) < 1 / √2).trans_le (one_div_sqrt_two_le hy h)
  obtain ⟨a, b, hab⟩ := exists_trigPoly_eq y
  have h1 := cos_le_trigPoly (m := 2 * k + 1) (a := fun j => M⁻¹ * a j) (b := fun j => M⁻¹ * b j)
    (by omega) (s := s) (u := u) (fun v => ?_) ?_ hu
  · rw [trigPoly_smul, hab] at h1
    rwa [← le_div_iff₀' hM, div_eq_inv_mul]
  · rw [trigPoly_smul, hab, abs_mul, abs_of_pos (inv_pos.2 hM), inv_mul_le_iff₀ hM, mul_one]
    exact abs_inner_le_of_forall_le h v
  · rw [trigPoly_smul, hab, ← hMdef, inv_mul_cancel₀ hM.ne']

/-- The lower bound for the distance of two unit vectors `x`, `x'` for which
`u ↦ ⟨x, symTrigMoment (k+1) u⟩` and `u ↦ ⟨x', symTrigMoment (k+1) u⟩` have maxima at `s` and
`s'`, where `s' - s` exceeds `2πk/(2k+1)` by `β`. -/
theorem two_mul_sin_le_norm_sub (hk : 1 ≤ k) {x x' : EuclideanSpace ℝ (Fin (2 * (k + 1)))}
    (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1) {s s' β : ℝ} (hβ : 0 ≤ β) (hss : s' - s ≤ π)
    (hβs : s' - s = 2 * π * k / (2 * k + 1) + β)
    (h : ∀ u, ⟪x, symTrigMoment (k + 1) u⟫ ≤ ⟪x, symTrigMoment (k + 1) s⟫)
    (h' : ∀ u, ⟪x', symTrigMoment (k + 1) u⟫ ≤ ⟪x', symTrigMoment (k + 1) s'⟫) :
    2 * sin (β / 2) ≤ ‖x' - x‖ := by
  set D : ℝ := ((2 * k + 1 : ℕ) : ℝ) with hD
  have hD0 : 0 < D := by positivity
  have hDk : D = 2 * k + 1 := by rw [hD]; push_cast; ring
  set η := π - (s' - s) with hη
  have hη0 : 0 ≤ η := by linarith
  have hDη : D * η = π - D * β := by
    rw [hη, hβs, ← hDk]
    field_simp
    rw [hDk]
    ring
  have hηle : η / 2 ≤ π / D := by
    rw [le_div_iff₀ hD0]
    nlinarith [mul_nonneg hD0.le hβ, mul_nonneg hD0.le hη0]
  set u₀ := s' + η / 2 with hu₀
  have habs : |η / 2| = η / 2 := abs_of_nonneg (by linarith)
  have hcos : cos (D * (η / 2)) = sin (D * (β / 2)) := by
    rw [← cos_pi_div_two_sub]
    congr 1
    linarith
  have hM := one_div_sqrt_two_le hx h
  have hM' := one_div_sqrt_two_le hx' h'
  have h1 := mul_cos_le_inner hx' h' (u := u₀) (by rw [hu₀, add_sub_cancel_left, habs]; exact hηle)
  have h2 := mul_cos_le_inner hx h (u := u₀ - π) (by
    rw [show u₀ - π - s = -(η / 2) by rw [hu₀, hη]; ring, abs_neg, habs]; exact hηle)
  rw [hu₀, add_sub_cancel_left, habs, ← hD, hcos, ← hu₀] at h1
  rw [show u₀ - π - s = -(η / 2) by rw [hu₀, hη]; ring, abs_neg, habs, ← hD, hcos] at h2
  have h3 : ⟪x, symTrigMoment (k + 1) u₀⟫ = -⟪x, symTrigMoment (k + 1) (u₀ - π)⟫ := by
    rw [← inner_symTrigMoment_add_pi, sub_add_cancel]
  have hβπ : D * (β / 2) ≤ π / 2 := by nlinarith [mul_nonneg hD0.le hη0]
  have hsin : 0 ≤ sin (D * (β / 2)) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
  have h4 : 2 / √2 * sin (D * (β / 2)) ≤ ‖x' - x‖ * √(k + 1 : ℕ) := by
    refine le_trans ?_ (norm_symTrigMoment (k + 1) u₀ ▸ real_inner_le_norm (x' - x) _)
    rw [inner_sub_left, h3]
    have e : 2 / √2 = 1 / √2 + 1 / √2 := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hM hsin, mul_le_mul_of_nonneg_right hM' hsin]
  have h5 := sqrt_mul_sin_le_sin_mul (m := 2 * k + 1) (by omega) (z := β / 2) (by linarith) (by
    rw [← hD, le_div_iff₀ (by positivity)]; linarith)
  rw [← hD] at h5
  have h6 : √(D + 1) = √2 * √(k + 1 : ℕ) := by
    rw [← sqrt_mul zero_le_two, hDk]
    congr 1
    push_cast
    ring
  have hs2 : 0 < √2 := by positivity
  have hk1 : 0 < √(k + 1 : ℕ) := by positivity
  rw [h6] at h5
  refine le_of_mul_le_mul_right ?_ hk1
  refine le_trans ?_ h4
  rw [div_mul_eq_mul_div, le_div_iff₀ hs2]
  linarith

/-! ### The spheres with the geodesic metric -/

/-- The symmetric moment curve `g : S¹ → S^{2k+1}`,
`g(t) = (cos t, sin t, cos 3t, sin 3t, …, cos (2k+1)t, sin (2k+1)t) / √(k+1)`
(`TopComb.CircleOddSpheres.momentCurve_circlePoint`). -/
def momentCurve (k : ℕ) (x : GeoSphere 1) : GeoSphere (2 * k + 1) :=
  GeoSphere.ofSphere ⟨(√(k + 1 : ℕ))⁻¹ • WithLp.toLp 2 (smOnCircle (k + 1) x.toSphere), by
    obtain ⟨u, hu⟩ := circlePoint_surjective x.toSphere
    rw [← hu, smOnCircle_circlePoint, WithLp.toLp_ofLp, mem_sphere_zero_iff_norm]
    refine (norm_smul _ (symTrigMoment (k + 1) u)).trans ?_
    rw [norm_symTrigMoment, norm_inv, norm_of_nonneg (sqrt_nonneg _), inv_mul_cancel₀]
    positivity⟩

theorem momentCurve_circlePoint (k : ℕ) (u : ℝ) :
    (momentCurve k (GeoSphere.ofSphere (circlePoint u))).toSphere.val =
      (√(k + 1 : ℕ))⁻¹ • symTrigMoment (k + 1) u := by
  change (√(k + 1 : ℕ))⁻¹ • WithLp.toLp 2 (smOnCircle (k + 1) (circlePoint u)) = _
  rw [smOnCircle_circlePoint, WithLp.toLp_ofLp]

theorem momentCurve_neg (k : ℕ) (x : GeoSphere 1) : momentCurve k (-x) = -momentCurve k x := by
  apply Subtype.ext
  change (√(k + 1 : ℕ))⁻¹ • WithLp.toLp 2 (smOnCircle (k + 1) (-x.toSphere)) =
    -((√(k + 1 : ℕ))⁻¹ • WithLp.toLp 2 (smOnCircle (k + 1) x.toSphere))
  rw [smOnCircle_neg, WithLp.toLp_neg, smul_neg]

theorem continuous_momentCurve (k : ℕ) : Continuous (momentCurve k) := by
  refine (GeoSphere.homeomorph (2 * k + 1)).symm.continuous.comp (Continuous.subtype_mk ?_ _)
  have h : Continuous fun x : GeoSphere 1 => WithLp.toLp 2 (smOnCircle (k + 1) x.toSphere) :=
    (PiLp.continuous_toLp 2 _).comp ((smOnCircle (k + 1)).continuous.comp
      (GeoSphere.homeomorph 1).continuous)
  exact h.const_smul (√(k + 1 : ℕ))⁻¹

theorem dist_momentCurve (x : GeoSphere (2 * k + 1)) (u : ℝ) :
    dist x (momentCurve k (GeoSphere.ofSphere (circlePoint u))) =
      arccos ((√(k + 1 : ℕ))⁻¹ *
        inner ℝ (show EuclideanSpace ℝ (Fin (2 * (k + 1))) from x.toSphere.val)
          (symTrigMoment (k + 1) u)) := by
  rw [GeoSphere.dist_eq_theta, angle_formula, momentCurve_circlePoint]
  exact congrArg arccos (inner_smul_right _ _ _)

/-- If `g(t)` is a point of the curve closest to `x`, then `⟨x, g⟩` has its maximum at `t`. -/
theorem inner_le_of_infDist {x : GeoSphere (2 * k + 1)} {s : ℝ}
    (h : dist x (momentCurve k (GeoSphere.ofSphere (circlePoint s))) =
      infDist x (range (momentCurve k))) (u : ℝ) :
    inner ℝ (show EuclideanSpace ℝ (Fin (2 * (k + 1))) from x.toSphere.val)
        (symTrigMoment (k + 1) u) ≤
      inner ℝ (show EuclideanSpace ℝ (Fin (2 * (k + 1))) from x.toSphere.val)
        (symTrigMoment (k + 1) s) := by
  have h1 : dist x (momentCurve k (GeoSphere.ofSphere (circlePoint s))) ≤
      dist x (momentCurve k (GeoSphere.ofSphere (circlePoint u))) :=
    h ▸ infDist_le_dist_of_mem (mem_range_self _)
  rw [dist_momentCurve, dist_momentCurve] at h1
  have hk : 0 < (√(k + 1 : ℕ))⁻¹ := by positivity
  have hb : ∀ v : ℝ, |(√(k + 1 : ℕ))⁻¹ *
      inner ℝ (show EuclideanSpace ℝ (Fin (2 * (k + 1))) from x.toSphere.val)
        (symTrigMoment (k + 1) v)| ≤ 1 := by
    intro v
    rw [abs_mul, abs_of_pos hk, inv_mul_le_iff₀ (by positivity), mul_one]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_symTrigMoment]
    exact (mul_le_of_le_one_left (sqrt_nonneg _) (Rips.unit x.toSphere).le)
  have h2 := (strictAntiOn_arccos.le_iff_ge (abs_le.1 (hb s)) (abs_le.1 (hb u))).1 h1
  exact le_of_mul_le_mul_left h2 hk

private theorem lower_aux (hk : 1 ≤ k) {x x' : GeoSphere (2 * k + 1)} {s s' : ℝ}
    (hss : s' - s ≤ π)
    (h : dist x (momentCurve k (GeoSphere.ofSphere (circlePoint s))) =
      infDist x (range (momentCurve k)))
    (h' : dist x' (momentCurve k (GeoSphere.ofSphere (circlePoint s'))) =
      infDist x' (range (momentCurve k))) :
    s' - s - 2 * π * k / (2 * k + 1) ≤ dist x x' := by
  rcases le_total (s' - s - 2 * π * k / (2 * k + 1)) 0 with hneg | hβ
  · exact hneg.trans dist_nonneg
  set β := s' - s - 2 * π * k / (2 * k + 1) with hβdef
  have h1 := two_mul_sin_le_norm_sub hk (x := x.toSphere.val) (x' := x'.toSphere.val)
    (Rips.unit x.toSphere) (Rips.unit x'.toSphere) hβ hss (by rw [hβdef]; ring)
    (inner_le_of_infDist h) (inner_le_of_infDist h')
  have h2 : ‖x'.toSphere.val - x.toSphere.val‖ = 2 * sin (dist x x' / 2) := by
    rw [dist_comm, GeoSphere.dist_eq_theta, ← GeoSphere.chord_eq_two_mul_sin]
    rfl
  have h3 : 2 * sin (β / 2) ≤ 2 * sin (dist x x' / 2) := h1.trans_eq h2
  have hπ := pi_pos
  have hq : 0 ≤ 2 * π * k / (2 * k + 1) := by positivity
  by_contra! hlt
  have h4 : sin (dist x x' / 2) < sin (β / 2) :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [dist_nonneg (x := x) (y := x')])
      (by linarith) (by linarith)
  linarith

/-- One half of the distortion bound: `d(t, t') - d(x, x') ≤ 2πk/(2k+1)`. -/
theorem dist_sub_le (hk : 1 ≤ k) {x x' : GeoSphere (2 * k + 1)} {t t' : GeoSphere 1}
    (h : dist x (momentCurve k t) = infDist x (range (momentCurve k)))
    (h' : dist x' (momentCurve k t') = infDist x' (range (momentCurve k))) :
    dist t t' - 2 * π * k / (2 * k + 1) ≤ dist x x' := by
  obtain ⟨s, s', hs, hs', hd⟩ := exists_short_arc_lifts t.toSphere t'.toSphere
  have hd' : |s' - s| = dist t t' := hd
  have ht : GeoSphere.ofSphere (circlePoint s) = t := hs
  have ht' : GeoSphere.ofSphere (circlePoint s') = t' := hs'
  have hπ : |s' - s| ≤ π := hd' ▸ GeoSphere.dist_le_pi t t'
  rw [← hd']
  rw [← ht] at h
  rw [← ht'] at h'
  rcases abs_cases (s' - s) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hπ ⊢
  · exact lower_aux hk hπ h h'
  · rw [dist_comm x, neg_sub]
    exact lower_aux hk (by linarith) h' h

theorem infDist_neg_neg (x : GeoSphere (2 * k + 1)) :
    infDist (-x) (range (momentCurve k)) = infDist x (range (momentCurve k)) := by
  have h : range (momentCurve k) = (fun y => -y) '' range (momentCurve k) := by
    rw [← range_comp]
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨-t, by simp [momentCurve_neg]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨-t, by simp [momentCurve_neg]⟩
  conv_lhs => rw [h]
  exact infDist_image GeoSphere.isometry_neg

/-- **The distortion bound for the symmetric moment curve** `g : S¹ → S^{2k+1}`, `k ≥ 1`. If `g(t)`
is a point of the curve closest to `x`, and `g(t')` is one closest to `x'`, then
`|d(x, x') - d(t, t')| ≤ 2πk/(2k+1)`, for the geodesic metrics (Theorem 1 of arXiv:2608.21587). -/
theorem abs_dist_sub_dist_le (hk : 1 ≤ k) {x x' : GeoSphere (2 * k + 1)} {t t' : GeoSphere 1}
    (h : dist x (momentCurve k t) = infDist x (range (momentCurve k)))
    (h' : dist x' (momentCurve k t') = infDist x' (range (momentCurve k))) :
    |dist x x' - dist t t'| ≤ 2 * π * k / (2 * k + 1) := by
  refine abs_le.2 ⟨by linarith [dist_sub_le hk h h'], ?_⟩
  have h1 := dist_sub_le hk (x' := -x') (t' := -t') h (by
    rw [momentCurve_neg, GeoSphere.dist_neg_neg, infDist_neg_neg, h'])
  rw [GeoSphere.dist_neg_right, GeoSphere.dist_neg_right] at h1
  linarith

/-- Every point of `S^{2k+1}` has a closest point on the moment curve. -/
theorem exists_closest (x : GeoSphere (2 * k + 1)) :
    ∃ t, dist x (momentCurve k t) = infDist x (range (momentCurve k)) := by
  obtain ⟨y, ⟨t, rfl⟩, ht⟩ := (isCompact_range (continuous_momentCurve k)).exists_infDist_eq_dist
    (range_nonempty _) x
  exact ⟨t, ht.symm⟩

theorem dist_momentCurve_self (t : GeoSphere 1) :
    dist (momentCurve k t) (momentCurve k t) =
      infDist (momentCurve k t) (range (momentCurve k)) := by
  rw [dist_self, infDist_zero_of_mem (mem_range_self t)]

/-- **Upper bound of M. Harrison and R. A. Jeffs, in the odd-dimensional case.** For the geodesic
metrics, `2 d_GH(S¹, S^{2k+1}) ≤ 2πk/(2k+1)` for every `k ≥ 1`. The proof with the symmetric moment
curve is that of arXiv:2608.21587. -/
theorem two_mul_ghDist_le (hk : 1 ≤ k) :
    2 * ghDist (GeoSphere 1) (GeoSphere (2 * k + 1)) ≤ 2 * π * k / (2 * k + 1) := by
  have hq : 0 ≤ 2 * π * k / (2 * k + 1) := by positivity
  choose h hh using exists_closest (k := k)
  rw [← ENNReal.ofReal_le_ofReal_iff hq, ofReal_two_mul_ghDist_eq_iInf_codistortion]
  have key : ∀ r r' : ℝ, |r - r'| ≤ 2 * π * k / (2 * k + 1) →
      edist r r' ≤ ENNReal.ofReal (2 * π * k / (2 * k + 1)) := fun r r' h => by
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal h
  refine (iInf₂_le (momentCurve k) h).trans (max_le (max_le ?_ ?_) ?_)
  · refine mapEDistortion_le_iff.2 fun t t' => key _ _ ?_
    rw [abs_sub_comm]
    exact abs_dist_sub_dist_le hk (dist_momentCurve_self t) (dist_momentCurve_self t')
  · exact mapEDistortion_le_iff.2 fun x x' => key _ _ (abs_dist_sub_dist_le hk (hh x) (hh x'))
  · refine pairECodistortion_le_iff.2 fun t x => key _ _ ?_
    rw [abs_sub_comm]
    exact abs_dist_sub_dist_le hk (dist_momentCurve_self t) (hh x)

end TopComb.CircleOddSpheres
