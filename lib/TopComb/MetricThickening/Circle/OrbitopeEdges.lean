module

public import TopComb.MetricThickening.Circle.CircleDiameter
public import TopComb.MetricThickening.Circle.Faces
public import TopComb.MetricThickening.Circle.FaceStructure
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Algebra.Polynomial

/-!
# The edges of the Barvinok–Novik orbitopes

C. Vinzant, *Edges of the Barvinok–Novik orbitope* (2011, arXiv:1003.4528): for two points of the
circle at arc length `d > 0` the segment between their points on the symmetric moment curve
`sm_{2k}` is an exposed edge of `B_{2k}` if `d < 2π(k-1)/(2k-1)`, and it is not an edge if
`d > 2π(k-1)/(2k-1)`. The first part is due to A. Barvinok and I. Novik, the second part to Vinzant.

## Main results

* `TopComb.CircleThickening.isExposed_segment_orbitope`: the first part.
* `TopComb.CircleThickening.not_isExtreme_segment_orbitope`: the second part.

For the first part let the two points be `±θ` after a rotation, and put `n = 2k - 1` and
`s = cos θ > s₀ = sin(π/(2n))`. The odd polynomial `f` of degree `n` with `f(sin ψ) = sin(nψ)` has
maximum one on `[-1, 1]`, and `s₀` is its least positive maximum. Hence `f((s₀/s) x)` attains its
maximum on `[-1, 1]` at `s` and at at most `k - 2` further points, whose squares are distinct. An
odd polynomial `x (x² - s²)² R(x²)` of degree at most `n` is negative at these points for a suitable
interpolation polynomial `R`. A small multiple of it, added to `f((s₀/s) x)`, yields an odd
polynomial `p` with unique maximum at `s`, and the function `p(cos t)` exposes the segment.
-/

@[expose] public section

noncomputable section

namespace TopComb.CircleThickening

open Set Real TopComb TopComb.Circle TopComb.Rips Polynomial

/-! ### Odd polynomials in the cosine -/

/-- The function `g` is a raked trigonometric polynomial of degree at most `2k - 1`. -/
def IsRaked (k : ℕ) (g : ℝ → ℝ) : Prop := ∃ z, ∀ t, rakedPoly k z t = g t

theorem IsRaked.add {k : ℕ} {f g : ℝ → ℝ} (hf : IsRaked k f) (hg : IsRaked k g) :
    IsRaked k fun t => f t + g t := by
  obtain ⟨z, hz⟩ := hf
  obtain ⟨w, hw⟩ := hg
  exact ⟨z + w, fun t => by simp only [← hz, ← hw, rakedPoly, inner_add_left]⟩

theorem IsRaked.const_mul {k : ℕ} {f : ℝ → ℝ} (hf : IsRaked k f) (c : ℝ) :
    IsRaked k fun t => c * f t := by
  obtain ⟨z, hz⟩ := hf
  exact ⟨c • z, fun t => by simp only [rakedPoly_smul, hz]⟩

theorem IsRaked.sum {k : ℕ} {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, IsRaked k (f i)) : IsRaked k fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun t => by simp [rakedPoly]⟩
  | insert a s ha ih =>
    have h' := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using h'

/-- The odd harmonics of degree at most `2k - 1`, translated by `m`, are raked. -/
theorem isRaked_cos {k l : ℕ} (hl : l < k) (m : ℝ) :
    IsRaked k fun t => cos ((2 * l + 1 : ℕ) * (t - m)) := by
  refine ⟨EuclideanSpace.single ⟨2 * l, by omega⟩ (cos ((2 * l + 1 : ℕ) * m)) +
    EuclideanSpace.single ⟨2 * l + 1, by omega⟩ (sin ((2 * l + 1 : ℕ) * m)), fun t => ?_⟩
  have h1 : (2 * l) % 2 = 0 := by omega
  have h2 : (2 * l) / 2 = l := by omega
  have h3 : (2 * l + 1) % 2 = 1 := by omega
  have h4 : (2 * l + 1) / 2 = l := by omega
  rw [rakedPoly, inner_add_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  dsimp only
  rw [mul_sub, cos_sub]
  simp only [symTrigMoment, h1, h2, h3, h4, one_ne_zero, ite_true, ite_false, conj_trivial]
  ring

theorem isRaked_pow_mul_cos {k : ℕ} (m : ℝ) (j : ℕ) : ∀ l, j + l < k →
    IsRaked k fun t => (cos (t - m) ^ 2) ^ j * cos ((2 * l + 1 : ℕ) * (t - m)) := by
  induction j with
  | zero => intro l hl; simpa using isRaked_cos (by omega : l < k) m
  | succ j ih =>
    intro l hl
    -- `cos² u cos(nu)` is a combination of the frequencies `n - 2`, `n` and `n + 2`
    have key : ∀ x y : ℝ, cos x ^ 2 * cos y =
        1 / 2 * cos y + 1 / 4 * cos (y + 2 * x) + 1 / 4 * cos (y - 2 * x) := fun x y => by
      rw [cos_add, cos_sub, cos_two_mul]
      ring
    rcases l with _ | l
    · convert ((ih 0 (by omega)).const_mul (3 / 4)).add ((ih 1 (by omega)).const_mul (1 / 4))
        using 2 with t
      have h := key (t - m) (t - m)
      rw [show t - m - 2 * (t - m) = -(t - m) by ring, cos_neg] at h
      have h' : cos (t - m + 2 * (t - m)) = cos ((2 * 1 + 1 : ℕ) * (t - m)) := by
        congr 1; push_cast; ring
      rw [h'] at h
      simp only [Nat.mul_zero, Nat.zero_add, Nat.cast_one, one_mul]
      linear_combination (cos (t - m) ^ 2) ^ j * h
    · convert (((ih (l + 1) (by omega)).const_mul (1 / 2)).add
        ((ih (l + 2) (by omega)).const_mul (1 / 4))).add ((ih l (by omega)).const_mul (1 / 4))
        using 2 with t
      have h := key (t - m) ((2 * (l + 1) + 1 : ℕ) * (t - m))
      rw [show ((2 * (l + 1) + 1 : ℕ) : ℝ) * (t - m) + 2 * (t - m) =
          (2 * (l + 2) + 1 : ℕ) * (t - m) by push_cast; ring,
        show ((2 * (l + 1) + 1 : ℕ) : ℝ) * (t - m) - 2 * (t - m) =
          (2 * l + 1 : ℕ) * (t - m) by push_cast; ring] at h
      linear_combination (cos (t - m) ^ 2) ^ j * h

/-- For a polynomial `P` of degree less than `k`, the function `cos(t - m) P(cos²(t - m))` is a
raked trigonometric polynomial of degree at most `2k - 1`. -/
theorem isRaked_eval {k : ℕ} {P : ℝ[X]} (hP : P.degree < k) (m : ℝ) :
    IsRaked k fun t => cos (t - m) * P.eval (cos (t - m) ^ 2) := by
  rcases eq_or_ne P 0 with rfl | hP0
  · exact ⟨0, fun t => by simp [rakedPoly]⟩
  have hn : P.natDegree < k := (Polynomial.natDegree_lt_iff_degree_lt hP0).mpr hP
  have := IsRaked.sum (Finset.range k) fun j hj =>
    (isRaked_pow_mul_cos (k := k) m j 0 (by simpa using hj)).const_mul (P.coeff j)
  convert this using 2 with t
  rw [Polynomial.eval_eq_sum_range' hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Nat.mul_zero, Nat.zero_add, Nat.cast_one, one_mul]
  ring

/-! ### The polynomial of `sin(nψ)` -/

/-- `sin((2j + 1)ψ) = sin ψ · A(sin² ψ)` for a polynomial `A` of degree at most `j`. -/
theorem exists_sin_odd_polynomial (j : ℕ) : ∃ A : ℝ[X], A.natDegree ≤ j ∧
    ∀ ψ : ℝ, sin ((2 * j + 1) * ψ) = sin ψ * A.eval (sin ψ ^ 2) := by
  suffices ∀ j : ℕ, (∃ A : ℝ[X], A.natDegree ≤ j ∧
      ∀ ψ : ℝ, sin ((2 * j + 1) * ψ) = sin ψ * A.eval (sin ψ ^ 2)) ∧
      ∃ A : ℝ[X], A.natDegree ≤ j + 1 ∧
        ∀ ψ : ℝ, sin ((2 * (j + 1 : ℕ) + 1) * ψ) = sin ψ * A.eval (sin ψ ^ 2) from (this j).1
  intro j
  induction j with
  | zero =>
    refine ⟨⟨1, by simp, fun ψ => by simp⟩, ⟨C 3 - C 4 * X, by compute_degree, fun ψ => ?_⟩⟩
    rw [show (2 * ((0 + 1 : ℕ) : ℝ) + 1) * ψ = 3 * ψ by push_cast; ring, sin_three_mul]
    simp
    ring
  | succ j ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨⟨A, hA, hA'⟩, B, hB, hB'⟩ := ih
    refine ⟨C 2 * (1 - C 2 * X) * B - A, ?_, fun ψ => ?_⟩
    · refine (natDegree_sub_le _ _).trans (max_le ?_ (hA.trans (by omega)))
      refine (natDegree_mul_le).trans ?_
      have : (C 2 * (1 - C 2 * X) : ℝ[X]).natDegree ≤ 1 := by compute_degree
      omega
    · have h : sin ((2 * (j + 1 + 1 : ℕ) + 1) * ψ) =
          2 * cos (2 * ψ) * sin ((2 * (j + 1 : ℕ) + 1) * ψ) - sin ((2 * j + 1) * ψ) := by
        have h1 := sin_add ((2 * (j + 1 : ℕ) + 1) * ψ) (2 * ψ)
        have h2 := sin_sub ((2 * (j + 1 : ℕ) + 1) * ψ) (2 * ψ)
        rw [show (2 * ((j + 1 : ℕ) : ℝ) + 1) * ψ + 2 * ψ = (2 * (j + 1 + 1 : ℕ) + 1) * ψ by
          push_cast; ring] at h1
        rw [show (2 * ((j + 1 : ℕ) : ℝ) + 1) * ψ - 2 * ψ = (2 * j + 1) * ψ by
          push_cast; ring] at h2
        linarith
      rw [h, hA', hB', cos_two_mul, cos_sq']
      simp
      ring

/-! ### An odd polynomial with one maximum -/

/-- For `n = 2k - 1` and `nψ₀ = π/2`, the points of `(-1/c, 1/c)` at which
`sin(n · arcsin(c x))` has the value one are the point with `arcsin(c x) = ψ₀` and points
`(-1) ^ l sin((2l + 1)ψ₀)/c` with `1 ≤ l < k - 1`. -/
theorem arcsin_eq_or_exists_of_sin_mul_arcsin_eq_one {k : ℕ} {n c ψ₀ x : ℝ} (hn : n = 2 * k - 1)
    (hn0 : 0 < n) (hc0 : 0 < c) (hψ₀0 : 0 < ψ₀) (hψ₀n : n * ψ₀ = π / 2)
    (hx : -1 < c * x ∧ c * x < 1) (h : sin (n * arcsin (c * x)) = 1) :
    arcsin (c * x) = ψ₀ ∨
      ∃ l : ℕ, 1 ≤ l ∧ l < k - 1 ∧ x = (-1) ^ l * (sin ((2 * l + 1) * ψ₀) / c) := by
  obtain ⟨i, hi⟩ := Real.sin_eq_one_iff.mp h
  have h1 : arcsin (c * x) = (1 + 4 * i) * ψ₀ := by
    have : n * arcsin (c * x) = n * ((1 + 4 * i) * ψ₀) := by
      rw [← hi, mul_left_comm n, hψ₀n]
      ring
    exact mul_left_cancel₀ (by positivity) this
  have h2 : -(π / 2) < arcsin (c * x) := neg_pi_div_two_lt_arcsin.mpr hx.1
  have h3 : arcsin (c * x) < π / 2 := arcsin_lt_pi_div_two.mpr hx.2
  rw [h1, ← hψ₀n] at h2 h3
  have h4 : (1 + 4 * i : ℝ) < n := lt_of_mul_lt_mul_right h3 hψ₀0.le
  have h5 : -n < (1 + 4 * i : ℝ) := by
    refine lt_of_mul_lt_mul_right ?_ hψ₀0.le
    linarith
  rw [hn] at h4 h5
  have h4' : (1 + 4 * i : ℤ) < 2 * k - 1 := by exact_mod_cast h4
  have h5' : -(2 * k - 1 : ℤ) < 1 + 4 * i := by exact_mod_cast h5
  have hx' : x = sin (arcsin (c * x)) / c := by
    rw [sin_arcsin hx.1.le hx.2.le, mul_div_cancel_left₀ _ hc0.ne']
  rcases lt_trichotomy i 0 with h0 | h0 | h0
  · obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = -2 * i - 1 := ⟨(-2 * i - 1).toNat, by omega⟩
    refine Or.inr ⟨l, by omega, by omega, ?_⟩
    have hodd : Odd l := by
      rw [← Int.odd_natCast, hl]
      exact ⟨-i - 1, by ring⟩
    have hl' : (l : ℝ) = -2 * i - 1 := by exact_mod_cast hl
    rw [hodd.neg_one_pow, hx', h1]
    rw [hl', show (1 + 4 * (i : ℝ)) * ψ₀ = -((2 * (-2 * i - 1) + 1) * ψ₀) by ring, sin_neg]
    ring
  · exact Or.inl (by rw [h1, h0]; simp)
  · obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = 2 * i := ⟨(2 * i).toNat, by omega⟩
    refine Or.inr ⟨l, by omega, by omega, ?_⟩
    have heven : Even l := by
      rw [← Int.even_natCast, hl]
      exact even_two_mul i
    have hl' : (l : ℝ) = 2 * i := by exact_mod_cast hl
    rw [heven.neg_one_pow, one_mul, hx', h1]
    rw [hl']
    congr 2
    ring

/-- If `r(x) = (x - s)² H(x)` is negative at the maxima of `sin(n · arcsin(c x))` in `[-1, 1]` other
than `s`, then `sin(n · arcsin(c x)) + ε r(x)` is less than one on `[-1, 1]` outside `s` for a
suitable `ε > 0`. -/
theorem exists_sin_mul_arcsin_add_lt_one {n c s ψ₀ : ℝ} (hn0 : 0 < n) (hc0 : 0 < c)
    (hψ₀n : n * ψ₀ = π / 2) (hcs : c * s = sin ψ₀)
    (hcx : ∀ x ∈ Icc (-1 : ℝ) 1, -1 < c * x ∧ c * x < 1) {r H : ℝ → ℝ}
    (hrc : Continuous r) (hHc : Continuous H) (hrH : ∀ x, r x = (x - s) ^ 2 * H x)
    (hzero : ∀ x ∈ Icc (-1 : ℝ) 1, sin (n * arcsin (c * x)) = 1 → arcsin (c * x) ≠ ψ₀ → r x < 0) :
    ∃ ε > 0, ∀ x ∈ Icc (-1 : ℝ) 1, x ≠ s → sin (n * arcsin (c * x)) + ε * r x < 1 := by
  have hπ := pi_pos
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : ℝ → ℝ, ψ = fun x => arcsin (c * x) := ⟨_, rfl⟩
  have hψc : Continuous ψ := by rw [hψdef]; fun_prop
  have hψ : ∀ x ∈ Icc (-1 : ℝ) 1, sin (ψ x) = c * x := fun x hx => by
    rw [hψdef]
    exact sin_arcsin (hcx x hx).1.le (hcx x hx).2.le
  have hψx : ∀ x, arcsin (c * x) = ψ x := fun x => by rw [hψdef]
  simp only [hψx] at hzero ⊢
  clear hψx hψdef
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 < B ∧ ∀ x ∈ Icc (-1 : ℝ) 1, r x ≤ B ∧ H x ≤ B := by
    obtain ⟨B₁, h₁⟩ := (isCompact_Icc.image hrc).bddAbove
    obtain ⟨B₂, h₂⟩ := (isCompact_Icc.image hHc).bddAbove
    exact ⟨max 1 (max B₁ B₂), lt_of_lt_of_le one_pos (le_max_left _ _), fun x hx =>
      ⟨(h₁ ⟨x, hx, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (h₂ ⟨x, hx, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  obtain ⟨c₁, hc₁, hfar⟩ : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ r x →
      π ≤ |n * (ψ x - ψ₀)| → c₁ ≤ 1 - sin (n * ψ x) := by
    let K : Set ℝ := Icc (-1 : ℝ) 1 ∩ {x | 0 ≤ r x} ∩ {x | π ≤ |n * (ψ x - ψ₀)|}
    have hK : IsCompact K := (isCompact_Icc.inter_right
      (isClosed_le continuous_const hrc)).inter_right (isClosed_le continuous_const (by fun_prop))
    rcases K.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun x h1 h2 h3 => absurd (show x ∈ K from ⟨⟨h1, h2⟩, h3⟩) (by simp [h0])⟩
    · obtain ⟨x₀, ⟨⟨h1, h2⟩, h3⟩, hmin⟩ := hK.exists_isMinOn h0
        (f := fun x => 1 - sin (n * ψ x)) (by fun_prop)
      refine ⟨1 - sin (n * ψ x₀), ?_, fun x h1 h2 h3 => hmin ⟨⟨h1, h2⟩, h3⟩⟩
      refine sub_pos.mpr ((sin_le_one _).lt_of_ne fun h => ?_)
      refine not_lt.mpr h2 (hzero x₀ h1 h fun h4 => ?_)
      have h3' : π ≤ |n * (ψ x₀ - ψ₀)| := h3
      rw [h4, sub_self, mul_zero, abs_zero] at h3'
      linarith
  set c₂ : ℝ := 2 / π ^ 2 * (n * c) ^ 2 with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  have hnear : ∀ x ∈ Icc (-1 : ℝ) 1, |n * (ψ x - ψ₀)| ≤ π →
      c₂ * (x - s) ^ 2 ≤ 1 - sin (n * ψ x) := by
    intro x hx h
    have h1 : sin (n * ψ x) = cos (n * (ψ x - ψ₀)) := by
      rw [mul_sub, hψ₀n, cos_sub_pi_div_two]
    have h3 : cos (n * (ψ x - ψ₀)) ≤ 1 - 2 / π ^ 2 * (n * (ψ x - ψ₀)) ^ 2 :=
      Real.cos_le_one_sub_mul_cos_sq h
    have h4 : (c * (x - s)) ^ 2 ≤ (ψ x - ψ₀) ^ 2 := by
      rw [sq_le_sq]
      have := abs_sin_sub_sin_le (ψ x) ψ₀
      rwa [hψ x hx, ← hcs, ← mul_sub] at this
    have h5 : c₂ * (x - s) ^ 2 ≤ 2 / π ^ 2 * (n * (ψ x - ψ₀)) ^ 2 := by
      rw [hc₂, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (n * c) ^ 2 * (x - s) ^ 2 = n ^ 2 * (c * (x - s)) ^ 2 := by ring
        _ ≤ n ^ 2 * (ψ x - ψ₀) ^ 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
    rw [h1]
    linarith
  set ε : ℝ := min c₁ c₂ / (2 * B) with hε
  have hε0 : 0 < ε := by positivity
  have hεB : ε * B = min c₁ c₂ / 2 := by rw [hε]; field_simp
  have hεB₁ : ε * B < c₁ := by
    rw [hεB]; linarith [min_le_left c₁ c₂]
  have hεB₂ : ε * B < c₂ := by
    rw [hεB]; linarith [min_le_right c₁ c₂]
  refine ⟨ε, hε0, fun x hx hxs => ?_⟩
  have hxs' : 0 < (x - s) ^ 2 := by
    have := sub_ne_zero.mpr hxs
    positivity
  rcases le_total |n * (ψ x - ψ₀)| π with h | h
  · have h1 := hnear x hx h
    have h2 : ε * r x ≤ ε * B * (x - s) ^ 2 := by
      rw [hrH]
      nlinarith [mul_le_mul_of_nonneg_left (hB x hx).2 (mul_pos hε0 hxs').le]
    nlinarith [mul_lt_mul_of_pos_right hεB₂ hxs']
  · rcases le_or_gt 0 (r x) with h0 | h0
    · have h1 := hfar x hx h0 h
      nlinarith [mul_le_mul_of_nonneg_left (hB x hx).1 hε0.le]
    · nlinarith [sin_le_one (n * ψ x), mul_neg_of_pos_of_neg hε0 h0]

/-- Interpolation at the squares of distinct positive numbers. -/
theorem exists_eval_sq_eq {I : Finset ℕ} {y : ℕ → ℝ} (h0 : ∀ l ∈ I, 0 < y l)
    (hinj : Set.InjOn y I) (v : ℕ → ℝ) :
    ∃ R : ℝ[X], R.degree < I.card ∧ ∀ l ∈ I, R.eval (y l ^ 2) = v l := by
  have h : Set.InjOn (fun l => y l ^ 2) I := fun l hl l' hl' h =>
    hinj hl hl' ((pow_left_inj₀ (h0 l hl).le (h0 l' hl').le two_ne_zero).mp h)
  exact ⟨Lagrange.interpolate I (fun l => y l ^ 2) v, Lagrange.degree_interpolate_lt v h,
    fun l hl => Lagrange.eval_interpolate_at_node v h hl⟩

/-- Let `n = 2k - 1` with `k ≥ 2` and `sin(π/(2n)) < s ≤ 1`. There is a polynomial `P` of degree
less than `k` such that `x P(x²)` has maximum one on `[-1, 1]`, attained only at `s`. -/
theorem exists_unique_max_polynomial {k : ℕ} (hk : 2 ≤ k) {s : ℝ}
    (hs : sin (π / (2 * (2 * k - 1))) < s) (hs1 : s ≤ 1) :
    ∃ P : ℝ[X], P.degree < k ∧ s * P.eval (s ^ 2) = 1 ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, x ≠ s → x * P.eval (x ^ 2) < 1 := by
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = 2 * k - 1 := ⟨_, rfl⟩
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn3 : 3 ≤ n := by linarith
  have hπ := pi_pos
  rw [← hn] at hs
  set ψ₀ : ℝ := π / (2 * n) with hψ₀
  have hψ₀n : n * ψ₀ = π / 2 := by rw [hψ₀]; field_simp
  have hψ₀0 : 0 < ψ₀ := by positivity
  have hψ₀1 : ψ₀ < π / 2 := by nlinarith
  have hs₀ : 0 < sin ψ₀ := sin_pos_of_pos_of_lt_pi hψ₀0 (by linarith)
  have hs0 : 0 < s := hs₀.trans hs
  set c : ℝ := sin ψ₀ / s with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := (div_lt_one hs0).mpr hs
  have hcs : c * s = sin ψ₀ := div_mul_cancel₀ _ hs0.ne'
  obtain ⟨A, hA, hAsin⟩ := exists_sin_odd_polynomial (k - 1)
  have hAn : ∀ ψ : ℝ, sin (n * ψ) = sin ψ * A.eval (sin ψ ^ 2) := fun ψ => by
    rw [← hAsin, hn, Nat.cast_sub (by omega)]
    congr 2
    push_cast
    ring
  -- the angle of `x`
  let ψ : ℝ → ℝ := fun x => arcsin (c * x)
  have hcx : ∀ x ∈ Icc (-1 : ℝ) 1, -1 < c * x ∧ c * x < 1 := fun x hx =>
    ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
  have hψ : ∀ x ∈ Icc (-1 : ℝ) 1, sin (ψ x) = c * x := fun x hx =>
    sin_arcsin (hcx x hx).1.le (hcx x hx).2.le
  have hψs : ψ s = ψ₀ := by
    simp only [ψ]
    rw [hcs, arcsin_sin (by linarith) hψ₀1.le]
  -- the other maxima are the points `± y l`
  let y : ℕ → ℝ := fun l => sin ((2 * l + 1) * ψ₀) / c
  have hyarg : ∀ l : ℕ, l < k → 0 < (2 * l + 1) * ψ₀ ∧ (2 * l + 1) * ψ₀ ≤ π / 2 := by
    intro l hl
    have : (l : ℝ) + 1 ≤ k := by exact_mod_cast hl
    refine ⟨by positivity, ?_⟩
    rw [← hψ₀n]
    exact mul_le_mul_of_nonneg_right (by linarith) hψ₀0.le
  have hy0 : ∀ l, l < k → 0 < y l := fun l hl =>
    div_pos (sin_pos_of_pos_of_lt_pi (hyarg l hl).1 (by linarith [(hyarg l hl).2])) hc0
  have hyinj : ∀ l < k, ∀ l' < k, y l = y l' → l = l' := by
    intro l hl l' hl' h
    have h1 := (div_left_inj₀ hc0.ne').mp h
    have h2 := injOn_sin ⟨by linarith [(hyarg l hl).1], (hyarg l hl).2⟩
      ⟨by linarith [(hyarg l' hl').1], (hyarg l' hl').2⟩ h1
    have h3 := mul_right_cancel₀ hψ₀0.ne' h2
    have h4 : (l : ℝ) = l' := by linarith
    exact_mod_cast h4
  have hys : y 0 = s := by
    simp only [y, Nat.cast_zero, mul_zero, zero_add, one_mul]
    rw [← hcs, mul_div_cancel_left₀ _ hc0.ne']
  have hI : ∀ l ∈ Finset.Ico 1 (k - 1), 1 ≤ l ∧ l < k - 1 := fun l hl => Finset.mem_Ico.mp hl
  obtain ⟨R, hRdeg, hR⟩ := exists_eval_sq_eq (I := Finset.Ico 1 (k - 1)) (y := y)
    (fun l hl => hy0 l (by have := hI l hl; omega)) (fun l hl l' hl' h => hyinj l
      (by have := hI l hl; omega) l' (by have := hI l' hl'; omega) h) fun l => -((-1) ^ l * y l)
  rw [Nat.card_Ico] at hRdeg
  let r : ℝ → ℝ := fun x => x * ((x ^ 2 - s ^ 2) ^ 2 * R.eval (x ^ 2))
  let H : ℝ → ℝ := fun x => x * ((x + s) ^ 2 * R.eval (x ^ 2))
  have hrH : ∀ x, r x = (x - s) ^ 2 * H x := fun x => by simp only [r, H]; ring
  have hRc : Continuous fun x : ℝ => R.eval (x ^ 2) := R.continuous.comp (by fun_prop)
  have hrc : Continuous r := continuous_id.mul (Continuous.mul (by fun_prop) hRc)
  have hHc : Continuous H := continuous_id.mul (Continuous.mul (by fun_prop) hRc)
  -- `r` is negative at the other maxima
  have hzero : ∀ x ∈ Icc (-1 : ℝ) 1, sin (n * ψ x) = 1 → ψ x ≠ ψ₀ → r x < 0 := by
    intro x hx h hne
    have hneg : ∀ l, l ∈ Finset.Ico 1 (k - 1) → x = (-1) ^ l * y l → r x < 0 := by
      intro l hl hxl
      have h1 := hI l hl
      have hy := hy0 l (by omega)
      have hsq : x ^ 2 = y l ^ 2 := by
        rw [hxl, mul_pow, ← pow_mul, mul_comm l 2, pow_mul]
        norm_num
      have hne' : y l ^ 2 - s ^ 2 ≠ 0 := by
        intro h0
        have h2 := (pow_left_inj₀ hy.le hs0.le two_ne_zero).mp (sub_eq_zero.mp h0)
        have := hyinj l (by omega) 0 (by omega) (h2.trans hys.symm)
        omega
      have : r x = -(y l ^ 2 * (y l ^ 2 - s ^ 2) ^ 2) := by
        simp only [r]
        rw [hsq, hR l hl, ← hxl, ← hsq]
        ring
      rw [this]
      have : 0 < y l ^ 2 * (y l ^ 2 - s ^ 2) ^ 2 := by positivity
      linarith
    rcases arcsin_eq_or_exists_of_sin_mul_arcsin_eq_one hn (by linarith) hc0 hψ₀0 hψ₀n (hcx x hx) h
      with h1 | ⟨l, h1, h2, h3⟩
    · exact absurd h1 hne
    · exact hneg l (Finset.mem_Ico.mpr ⟨h1, h2⟩) h3
  obtain ⟨ε, -, hε⟩ := exists_sin_mul_arcsin_add_lt_one (by linarith) hc0 hψ₀n hcs hcx hrc hHc hrH
    hzero
  let P : ℝ[X] := C c * A.comp (C (c ^ 2) * X) + C ε * ((X - C (s ^ 2)) ^ 2 * R)
  have hP : ∀ x ∈ Icc (-1 : ℝ) 1, x * P.eval (x ^ 2) = sin (n * ψ x) + ε * r x := by
    intro x hx
    rw [hAn, hψ x hx]
    simp only [P, r, eval_add, eval_mul, eval_C, eval_comp, eval_X, eval_pow, eval_sub]
    ring_nf
  refine ⟨P, ?_, ?_, fun x hx hxs => ?_⟩
  · refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degree_le_natDegree) ?_
      refine Nat.cast_lt.mpr ?_
      have h1 : (C c * A.comp (C (c ^ 2) * X)).natDegree ≤ A.natDegree := by
        refine (natDegree_C_mul_le _ _).trans ((natDegree_comp_le).trans ?_)
        have : (C (c ^ 2) * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
        nlinarith
      omega
    · rcases eq_or_ne R 0 with h0 | h0
      · rw [h0, mul_zero, mul_zero, degree_zero]
        exact WithBot.bot_lt_coe _
      · have h1 := (natDegree_lt_iff_degree_lt h0).mpr hRdeg
        refine lt_of_le_of_lt (degree_le_natDegree) (Nat.cast_lt.mpr ?_)
        refine (natDegree_C_mul_le _ _).trans_lt ((natDegree_mul_le).trans_lt ?_)
        have : ((X - C (s ^ 2)) ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree
        omega
  · rw [hP s ⟨by linarith, hs1⟩, hψs, hψ₀n, sin_pi_div_two]
    simp [r]
  · rw [hP x hx]
    exact hε x hx hxs

/-! ### The edges -/

/-- **Theorem 1 of C. Vinzant**, *Edges of the Barvinok–Novik orbitope* (2011, arXiv:1003.4528),
first part, due to A. Barvinok and I. Novik. If the arc between two distinct points `α` and `β` of
the circle is shorter than `2π(k - 1)/(2k - 1)`, then the segment between `sm_{2k}(α)` and
`sm_{2k}(β)` is an exposed edge of the orbitope `B_{2k}`. -/
theorem isExposed_segment_orbitope {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hne : (α : Real.Angle) ≠ β)
    (h : dist (GeoSphere.ofSphere (circlePoint α)) (GeoSphere.ofSphere (circlePoint β)) <
      2 * π * ((k : ℝ) - 1) / (2 * k - 1)) :
    IsExposed ℝ (orbitope k) (segment ℝ (symTrigMoment k α) (symTrigMoment k β)) ∧
      IsProperFace (orbitope k) (segment ℝ (symTrigMoment k α) (symTrigMoment k β)) := by
  have hk2 : 2 ≤ k := by
    by_contra h'
    obtain rfl : k = 1 := by omega
    rw [Nat.cast_one, sub_self, mul_zero, zero_div] at h
    exact not_lt.mpr dist_nonneg h
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hπ := pi_pos
  -- the arc from `α` to `β` and its midpoint
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ((β - α : ℝ) : Real.Angle).toReal := ⟨_, rfl⟩
  have hαδ : ((α + δ : ℝ) : Real.Angle) = β := by rw [hδ]; exact coe_add_toReal_sub α β
  have hδπ : |δ| ≤ π := by rw [hδ]; exact Real.Angle.abs_toReal_le_pi _
  have hδ0 : δ ≠ 0 := fun h0 => hne (by rw [← hαδ, h0, add_zero])
  have hdist : dist (GeoSphere.ofSphere (circlePoint α)) (GeoSphere.ofSphere (circlePoint β)) =
      |δ| := by
    have h1 : cos (α - β) = cos (α - (α + δ)) := by
      rw [← Real.Angle.cos_coe, ← Real.Angle.cos_coe, Real.Angle.coe_sub, Real.Angle.coe_sub, hαδ]
    rw [dist_circlePoint, h1, ← dist_circlePoint, dist_circlePoint_of_abs_le (by simpa using hδπ)]
    simp
  rw [hdist] at h
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = α + δ / 2 := ⟨_, rfl⟩
  have hs : sin (π / (2 * (2 * k - 1))) < cos (δ / 2) := by
    rw [← cos_pi_div_two_sub, ← cos_abs (δ / 2), abs_div, abs_two]
    refine cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · have : 0 < π / (2 * (2 * k - 1)) := div_pos hπ (by linarith)
      linarith
    · have h1 : π / 2 - π / (2 * (2 * k - 1)) = 2 * π * ((k : ℝ) - 1) / (2 * k - 1) / 2 := by
        have : (2 * k - 1 : ℝ) ≠ 0 := by linarith
        field_simp
        ring
      rw [h1]
      linarith
  obtain ⟨P, hPdeg, hP1, hP⟩ := exists_unique_max_polynomial hk2 hs (cos_le_one _)
  obtain ⟨z, hz⟩ := isRaked_eval hPdeg m
  beta_reduce at hz
  have hiff : ∀ t, rakedPoly k z t = 1 ↔ cos (t - m) = cos (δ / 2) := fun t => by
    rw [hz]
    refine ⟨fun h1 => ?_, fun h1 => by rw [h1, hP1]⟩
    by_contra h2
    exact (hP _ ⟨neg_one_le_cos _, cos_le_one _⟩ h2).ne h1
  have hle : ∀ t, rakedPoly k z t ≤ 1 := fun t => by
    by_cases h1 : cos (t - m) = cos (δ / 2)
    · exact ((hiff t).mpr h1).le
    · rw [hz]
      exact (hP _ ⟨neg_one_le_cos _, cos_le_one _⟩ h1).le
  have himg : symTrigMoment k '' {t | rakedPoly k z t = 1} =
      {symTrigMoment k α, symTrigMoment k β} := by
    ext x
    simp only [mem_image, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, hiff]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      rcases Real.Angle.cos_eq_iff_coe_eq_or_eq_neg.1 hτ with h1 | h1
      · right
        refine symTrigMoment_congr ?_
        rw [angle_coe_eq_add_of_sub_eq h1, ← hαδ, hm]
        congr 1
        ring
      · left
        rw [← Real.Angle.coe_neg] at h1
        refine symTrigMoment_congr ?_
        rw [angle_coe_eq_add_of_sub_eq h1, hm]
        congr 1
        ring
    · rintro (rfl | rfl)
      · exact ⟨α, by rw [hm, show α - (α + δ / 2) = -(δ / 2) by ring, cos_neg], rfl⟩
      · exact ⟨α + δ, by rw [hm, show α + δ - (α + δ / 2) = δ / 2 by ring],
          symTrigMoment_congr hαδ⟩
  have hface := (isProperFace_of_rakedPoly_max one_pos hle
    ⟨α, (hiff α).mpr (by rw [hm, show α - (α + δ / 2) = -(δ / 2) by ring, cos_neg])⟩).1
  rw [himg, convexHull_pair] at hface
  refine ⟨fun _ => ⟨innerSL ℝ z, ?_⟩, hface⟩
  have hrange : ∀ x ∈ range (symTrigMoment k), innerₛₗ ℝ z x ≤ 1 := by
    rintro _ ⟨t, rfl⟩
    exact hle t
  have e : {x ∈ range (symTrigMoment k) | innerₛₗ ℝ z x = 1} =
      symTrigMoment k '' {t | rakedPoly k z t = 1} := by
    ext x
    constructor
    · rintro ⟨⟨t, rfl⟩, hx⟩
      exact ⟨t, hx, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, rfl⟩, ht⟩
  have h1 := (convexHull_sep_eq_of_le (innerₛₗ ℝ z) hrange).1
  rw [e, himg, convexHull_pair] at h1
  have hC : ∀ y ∈ orbitope k, inner ℝ z y ≤ 1 := fun y hy =>
    convexHull_min (t := {y | innerₛₗ ℝ z y ≤ 1}) hrange
      (convex_halfSpace_le (innerₛₗ ℝ z).isLinear 1) hy
  have hα : symTrigMoment k α ∈ orbitope k ∧ inner ℝ z (symTrigMoment k α) = 1 := by
    have := left_mem_segment ℝ (symTrigMoment k α) (symTrigMoment k β)
    rw [h1] at this
    exact this
  rw [h1]
  ext x
  refine ⟨fun hx => ⟨hx.1, fun y hy => (hC y hy).trans_eq (Eq.symm hx.2)⟩, fun hx => ⟨hx.1, ?_⟩⟩
  exact le_antisymm (hC x hx.1) (hα.2.symm.le.trans (hx.2 _ hα.1))

/-- **Theorem 1 of C. Vinzant**, *Edges of the Barvinok–Novik orbitope* (2011, arXiv:1003.4528),
second part. If the arc between `α` and `β` is longer than `2π(k - 1)/(2k - 1)`, then the segment
between `sm_{2k}(α)` and `sm_{2k}(β)` is not an edge of the orbitope `B_{2k}`: it is not a face. -/
theorem not_isExtreme_segment_orbitope {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (h : 2 * π * ((k : ℝ) - 1) / (2 * k - 1) <
      dist (GeoSphere.ofSphere (circlePoint α)) (GeoSphere.ofSphere (circlePoint β))) :
    ¬ IsExtreme ℝ (orbitope k) (segment ℝ (symTrigMoment k α) (symTrigMoment k β)) := by
  classical
  intro hF
  have hne : segment ℝ (symTrigMoment k α) (symTrigMoment k β) ≠ orbitope k := by
    intro heq
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (α + β) / 2 := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ := isRaked_cos (k := k) (l := 0) hk m
    simp only [mul_zero, zero_add, Nat.cast_one, one_mul] at hz
    have hval : ∀ x ∈ segment ℝ (symTrigMoment k α) (symTrigMoment k β),
        inner ℝ z x = cos ((α - β) / 2) := by
      rintro x ⟨a, b, -, -, hab, rfl⟩
      have h1 := hz α
      have h2 := hz β
      rw [hm, show α - (α + β) / 2 = (α - β) / 2 by ring] at h1
      rw [hm, show β - (α + β) / 2 = -((α - β) / 2) by ring, cos_neg] at h2
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      change a * rakedPoly k z α + b * rakedPoly k z β = _
      rw [h1, h2, ← add_mul, hab, one_mul]
    rw [heq] at hval
    have h1 := hval _ (symTrigMoment_mem_orbitope k m)
    have h2 := hval _ (symTrigMoment_mem_orbitope k (m + π))
    have h3 := hz m
    have h4 := hz (m + π)
    rw [sub_self, cos_zero] at h3
    rw [add_sub_cancel_left, cos_pi] at h4
    rw [rakedPoly] at h3 h4
    linarith
  have hproper : IsProperFace (orbitope k) (segment ℝ (symTrigMoment k α) (symTrigMoment k β)) :=
    ⟨⟨_, left_mem_segment ℝ _ _⟩, convex_segment _ _, hF, hne⟩
  obtain ⟨z, M, hM, hle, hmax⟩ := hproper.exists_rakedPoly_max_finset {α, β} (by simp) (by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact left_mem_segment ℝ _ _
    · rw [Finset.mem_singleton.mp ht]
      exact right_mem_segment ℝ _ _)
  exact not_lt.mpr (dist_le_of_rakedPoly_max hk hM hle (hmax α (by simp)) (hmax β (by simp))) h

end TopComb.CircleThickening
