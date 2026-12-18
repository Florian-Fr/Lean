module

public import TopComb.MetricThickening.Circle.FaceDiameter
public import TopComb.MetricThickening.Circle.Cones
public import TopComb.Rips.Critical.CirclePeakSpacing
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

/-!
# The faces of the Barvinok–Novik orbitopes `B_{2k}` (Corollary 12 for every `k`)

Corollary 12 of arXiv:1907.06276, cited there from Sinn (the orbitopes `B_{2k}` are simplicial) and
Vinzant (the edges of `B_{2k}` are the segments `conv(sm_{2k}({t₀, t₁}))` with
`|t₀ − t₁| ≤ 2π(k−1)/(2k−1)`), states that every face of `B_{2k}` is a simplex whose vertex set in
`S¹` has diameter at most `2π(k−1)/(2k−1)`. This file proves it for every `k`
(`exists_vertices_properFace`) with a direct argument; only the parts of Sinn's and Vinzant's
results that Corollary 12 needs are proved.

Every proper face lies in an exposed face, the convex hull of the moment points at which a raked
polynomial `q(t) = ⟪z, sm_{2k}(t)⟫` attains its maximum `M > 0`. Three facts describe the set of
these maxima:

* **Few maxima** (`card_le_of_rakedPoly_max`). The derivative `q'` is again a raked polynomial and
  vanishes at every maximum; maxima are never antipodal. A raked polynomial of degree at most
  `2k − 1` is a binary form of degree `2k − 1` on the circle (`isCircleForm_rakedPoly`), and a
  nonzero one has at most `2k − 1` zeros on a half-open half-circle (lib's projective root bound
  `TopComb.Rips.card_circle_poly_roots`). Hence there are at most `2k − 1` maxima.
* **Short edges** (`dist_le_of_rakedPoly_max`). If `s` and `t` are maxima, `t + π` is a minimum,
  and the maxima and minima of a nonzero odd binary form of degree `2k − 1` are at least
  `π/(2k − 1)` apart (lib's `TopComb.Rips.moment_peak_spacing`, a comparison with a translate of
  `cos((2k − 1)t)`). So `s` and `t` are at most `π − π/(2k − 1) = 2π(k−1)/(2k−1)` apart.
* **Simplices** (`affineIndepOn_symTrigMoment`). For at most `2k` points of the circle, no two of
  them equal or antipodal, the moment points are linearly, hence affinely, independent: for each
  point a product of `2k − 1` sines (a raked polynomial, Theorem 26) vanishes at the others but not
  at it.

The maxima of `q` are thus finitely many points `S` (`exists_finset_rakedPoly_max`) of diameter at
most `2π(k−1)/(2k−1)` with affinely independent moment points, and every proper face of `B_{2k}` is
`conv(sm_{2k}(Z))` for such a set `Z` (`exists_vertices_properFace`). The boundary points of
`B_{2k}` are the points of these simplices (`exists_face_vertices_of_mem_frontier`, in
`BoundaryRep.lean`).
-/

noncomputable section

namespace TopComb.CircleThickening

open Set Real TopComb TopComb.Circle TopComb.Rips

local notation "V" n:arg => EuclideanSpace ℝ (Fin n)

/-! ### Raked polynomials as binary forms -/

/-- A function of the angle is a binary form of degree `D` on the circle: `g(t) = L(x^D)` for a
linear functional `L` of the degree-`D` monomials `x₀^{D−i} x₁^i` of `x = (cos t, sin t)`. -/
def IsCircleForm (D : ℕ) (g : ℝ → ℝ) : Prop :=
  ∃ L : V (D + 1) →ₗ[ℝ] ℝ, ∀ t, L (circleMoment D (circlePoint t).val) = g t

theorem IsCircleForm.add {D : ℕ} {f g : ℝ → ℝ} (hf : IsCircleForm D f) (hg : IsCircleForm D g) :
    IsCircleForm D fun t => f t + g t := by
  obtain ⟨L, hL⟩ := hf
  obtain ⟨L', hL'⟩ := hg
  exact ⟨L + L', fun t => by rw [LinearMap.add_apply, hL, hL']⟩

theorem IsCircleForm.const_mul {D : ℕ} {f : ℝ → ℝ} (c : ℝ) (hf : IsCircleForm D f) :
    IsCircleForm D fun t => c * f t := by
  obtain ⟨L, hL⟩ := hf
  exact ⟨c • L, fun t => by rw [LinearMap.smul_apply, hL, smul_eq_mul]⟩

theorem IsCircleForm.sum {D : ℕ} {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, IsCircleForm D (f i)) : IsCircleForm D fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun t => by simp⟩
  | insert a s ha ih =>
    have h' := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using h'

/-- Multiplying by `x₀² + x₁² = 1` raises the degree of a binary form by two. -/
theorem IsCircleForm.add_two {D : ℕ} {f : ℝ → ℝ} (hf : IsCircleForm D f) :
    IsCircleForm (D + 2) f := by
  obtain ⟨L, hL⟩ := hf
  let p₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
  let p₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
  obtain ⟨A, hA⟩ := exists_circleMoment_mul_linear L p₀
  obtain ⟨A', hA'⟩ := exists_circleMoment_mul_linear A p₀
  obtain ⟨B, hB⟩ := exists_circleMoment_mul_linear L p₁
  obtain ⟨B', hB'⟩ := exists_circleMoment_mul_linear B p₁
  refine ⟨A' + B', fun t => ?_⟩
  rw [LinearMap.add_apply, hA', hA, hB', hB, hL]
  have h0 : p₀ (circlePoint t).val = cos t := by simp [p₀, circlePoint]
  have h1 : p₁ (circlePoint t).val = sin t := by simp [p₁, circlePoint]
  rw [h0, h1]
  linear_combination f t * sin_sq_add_cos_sq t

/-- A binary form of degree `d` is one of every degree `D ≥ d` of the same parity. -/
theorem IsCircleForm.mono {d D : ℕ} {f : ℝ → ℝ} (hf : IsCircleForm d f) (h : d ≤ D)
    (he : Even (D - d)) : IsCircleForm D f := by
  obtain ⟨r, hr⟩ := he
  obtain rfl : D = d + 2 * r := by omega
  clear h hr
  induction r with
  | zero => simpa using hf
  | succ r ih =>
    rw [show d + 2 * (r + 1) = d + 2 * r + 2 by ring]
    exact ih.add_two

theorem isCircleForm_cos_mul {m D : ℕ} (hm : m ≤ D) (he : Even (D - m)) :
    IsCircleForm D fun t => cos (m * t) := by
  obtain ⟨F, G, h⟩ := exists_cosine_sine_forms m 0
  exact (show IsCircleForm m fun t => cos (m * t) from
    ⟨F, fun t => by simpa using (h t).1⟩).mono hm he

theorem isCircleForm_sin_mul {m D : ℕ} (hm : m ≤ D) (he : Even (D - m)) :
    IsCircleForm D fun t => sin (m * t) := by
  obtain ⟨F, G, h⟩ := exists_cosine_sine_forms m 0
  exact (show IsCircleForm m fun t => sin (m * t) from
    ⟨G, fun t => by simpa using (h t).2⟩).mono hm he

/-- The coordinates of `sm_{2k}` have the frequencies `2⌊i/2⌋ + 1 ≤ 2k − 1`. -/
theorem freq_le {k : ℕ} (i : Fin (2 * k)) :
    2 * (i.val / 2) + 1 ≤ 2 * k - 1 ∧ Even (2 * k - 1 - (2 * (i.val / 2) + 1)) := by
  have hi := i.isLt
  exact ⟨by omega, ⟨k - 1 - i.val / 2, by omega⟩⟩

/-- A raked polynomial of degree at most `2k − 1` is a binary form of degree `2k − 1`. -/
theorem isCircleForm_rakedPoly {k : ℕ} (z : V (2 * k)) :
    IsCircleForm (2 * k - 1) (rakedPoly k z) := by
  have e : rakedPoly k z = fun t => ∑ i, z i * symTrigMoment k t i := funext (rakedPoly_eq_sum k z)
  rw [e]
  refine IsCircleForm.sum _ fun i _ => IsCircleForm.const_mul _ ?_
  obtain ⟨hm, he⟩ := freq_le i
  by_cases hi : i.val % 2 = 0
  · convert isCircleForm_cos_mul hm he using 2 with t
    simp [symTrigMoment, hi]
  · convert isCircleForm_sin_mul hm he using 2 with t
    simp [symTrigMoment, hi]

/-- A binary form of odd degree changes sign under the antipodal map. -/
theorem IsCircleForm.add_pi {D : ℕ} (hD : Odd D) {g : ℝ → ℝ} (hg : IsCircleForm D g) (t : ℝ) :
    g (t + π) = -g t := by
  obtain ⟨L, hL⟩ := hg
  rw [← hL, ← hL, circlePoint_add_pi]
  change L (circleMoment D (-(circlePoint t).val)) = _
  rw [circleMoment_neg hD, map_neg]

/-- A binary form of odd degree has the same absolute value at `t` and `t + nπ`. -/
theorem IsCircleForm.abs_add_int_mul_pi {D : ℕ} (hD : Odd D) {g : ℝ → ℝ} (hg : IsCircleForm D g)
    (t : ℝ) (n : ℤ) : |g (t + n * π)| = |g t| := by
  have step : ∀ x, |g (x + π)| = |g x| := fun x => by rw [hg.add_pi hD, abs_neg]
  have hnat : ∀ (m : ℕ) (x : ℝ), |g (x + m * π)| = |g x| := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [show x + ((m + 1 : ℕ) : ℝ) * π = x + m * π + π by push_cast; ring, step, ih]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · push_cast
    exact hnat m t
  · have h := hnat m (t + -(m : ℝ) * π)
    rw [show t + -(m : ℝ) * π + m * π = t by ring] at h
    push_cast
    exact h.symm

/-! ### Derivatives of raked polynomials -/

/-- The derivative of the coordinate `i` of `sm_{2k}`. -/
def symTrigMomentDeriv (k : ℕ) (t : ℝ) (i : Fin (2 * k)) : ℝ :=
  if i.val % 2 = 0 then -((2 * (i.val / 2) + 1 : ℕ) : ℝ) * sin ((2 * (i.val / 2) + 1 : ℕ) * t)
  else ((2 * (i.val / 2) + 1 : ℕ) : ℝ) * cos ((2 * (i.val / 2) + 1 : ℕ) * t)

theorem hasDerivAt_symTrigMoment_apply (k : ℕ) (i : Fin (2 * k)) (t : ℝ) :
    HasDerivAt (fun t => symTrigMoment k t i) (symTrigMomentDeriv k t i) t := by
  set m : ℝ := ((2 * (i.val / 2) + 1 : ℕ) : ℝ)
  have hlin : HasDerivAt (fun t : ℝ => m * t) m t := by
    simpa using (hasDerivAt_id t).const_mul m
  by_cases hi : i.val % 2 = 0
  · have e : (fun t => symTrigMoment k t i) = fun t => cos (m * t) := by
      funext t
      simp [symTrigMoment, hi, m]
    rw [e]
    convert hlin.cos using 1
    simp only [symTrigMomentDeriv, hi, ↓reduceIte, m]
    ring
  · have e : (fun t => symTrigMoment k t i) = fun t => sin (m * t) := by
      funext t
      simp [symTrigMoment, hi, m]
    rw [e]
    convert hlin.sin using 1
    simp only [symTrigMomentDeriv, hi, ↓reduceIte, m]
    ring

/-- The derivative `q'` of the raked polynomial `q = rakedPoly k z`. -/
def rakedPolyDeriv (k : ℕ) (z : V (2 * k)) (t : ℝ) : ℝ :=
  ∑ i, z i * symTrigMomentDeriv k t i

theorem hasDerivAt_rakedPoly (k : ℕ) (z : V (2 * k)) (t : ℝ) :
    HasDerivAt (rakedPoly k z) (rakedPolyDeriv k z t) t := by
  have e : rakedPoly k z = fun t => ∑ i, z i * symTrigMoment k t i := funext (rakedPoly_eq_sum k z)
  rw [e]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_symTrigMoment_apply k i t).const_mul (z i)

/-- The derivative of a raked polynomial is again a raked polynomial, so a binary form of degree
`2k − 1`. -/
theorem isCircleForm_rakedPolyDeriv {k : ℕ} (z : V (2 * k)) :
    IsCircleForm (2 * k - 1) (rakedPolyDeriv k z) := by
  refine IsCircleForm.sum _ fun i _ => IsCircleForm.const_mul _ ?_
  obtain ⟨hm, he⟩ := freq_le i
  by_cases hi : i.val % 2 = 0
  · convert (isCircleForm_sin_mul hm he).const_mul (-((2 * (i.val / 2) + 1 : ℕ) : ℝ)) using 2 with t
    simp only [symTrigMomentDeriv, hi, ↓reduceIte]
  · convert (isCircleForm_cos_mul hm he).const_mul ((2 * (i.val / 2) + 1 : ℕ) : ℝ) using 2 with t
    simp only [symTrigMomentDeriv, hi, ↓reduceIte]

/-! ### Maxima of raked polynomials -/

/-- A raked polynomial changes sign under the antipodal map `t ↦ t + π`. -/
theorem rakedPoly_add_pi (k : ℕ) (z : V (2 * k)) (t : ℝ) :
    rakedPoly k z (t + π) = -rakedPoly k z t := by
  simp only [rakedPoly, symTrigMoment_add_pi, inner_neg_right]

/-- `s = s' + mπ` means that `s` is the point `s'` or its antipode on the circle. -/
theorem angle_eq_or_eq_add_pi_of_eq_add_int_mul_pi {s s' : ℝ} {m : ℤ} (h : s = s' + m * π) :
    (s : Real.Angle) = s' ∨ (s : Real.Angle) = (s' + π : ℝ) := by
  obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' m
  · left
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    exact ⟨j, by rw [h]; push_cast; ring⟩
  · right
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    exact ⟨j, by rw [h]; push_cast; ring⟩

/-- Two maxima of a raked polynomial with positive maximum are not antipodal. -/
theorem angle_ne_add_pi_of_rakedPoly_max {k : ℕ} {z : V (2 * k)} {M : ℝ} (hM : 0 < M) {s t : ℝ}
    (hs : rakedPoly k z s = M) (ht : rakedPoly k z t = M) : (s : Real.Angle) ≠ (t + π : ℝ) := by
  intro h
  have e : rakedPoly k z s = rakedPoly k z (t + π) := by
    simp only [rakedPoly]
    rw [symTrigMoment_congr h]
  rw [rakedPoly_add_pi, hs, ht] at e
  linarith

/-- Two distinct maxima `s`, `t` of a raked polynomial with positive maximum have
`sin(s − t) ≠ 0`. -/
theorem sin_sub_ne_zero_of_rakedPoly_max {k : ℕ} {z : V (2 * k)} {M : ℝ} (hM : 0 < M) {s t : ℝ}
    (hs : rakedPoly k z s = M) (ht : rakedPoly k z t = M) (hne : (s : Real.Angle) ≠ t) :
    sin (s - t) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  rcases angle_eq_or_eq_add_pi_of_eq_add_int_mul_pi (show s = t + n * π by linarith) with h' | h'
  · exact hne h'
  · exact angle_ne_add_pi_of_rakedPoly_max hM hs ht h'

/-- **Short edges** (the part of Vinzant's theorem that Corollary 12 of arXiv:1907.06276 uses).
Two maxima `s`, `t` of a raked polynomial of degree at most `2k − 1` with positive maximum are at
distance at most `2π(k − 1)/(2k − 1)` on the circle. -/
theorem dist_le_of_rakedPoly_max {k : ℕ} (hk : 1 ≤ k) {z : V (2 * k)} {M : ℝ} (hM : 0 < M)
    (hle : ∀ t, rakedPoly k z t ≤ M) {s t : ℝ} (hs : rakedPoly k z s = M)
    (ht : rakedPoly k z t = M) :
    dist (GeoSphere.ofSphere (circlePoint s)) (GeoSphere.ofSphere (circlePoint t)) ≤
      2 * π * ((k : ℝ) - 1) / (2 * k - 1) := by
  obtain ⟨L, hL⟩ := isCircleForm_rakedPoly (k := k) z
  have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
  have hL0 : L ≠ 0 := by
    rintro rfl
    have h := hL s
    rw [LinearMap.zero_apply, hs] at h
    linarith
  have key := moment_peak_spacing hodd L hL0 (x := circlePoint s) (y := circlePoint (t + π))
    (fun w => by
      obtain ⟨τ, rfl⟩ := circlePoint_surjective w
      rw [hL, hL, hs]
      exact hle τ)
    (fun w => by
      obtain ⟨τ, rfl⟩ := circlePoint_surjective w
      rw [hL, hL, rakedPoly_add_pi, ht]
      have h := hle (τ + π)
      rw [rakedPoly_add_pi] at h
      linarith)
  rw [circlePoint_add_pi] at key
  have hθ : θ (circlePoint s) (-circlePoint t) = π - θ (circlePoint s) (circlePoint t) := by
    simp only [θ]
    rw [show ((-circlePoint t : S 1) : V 2) = -((circlePoint t : S 1) : V 2) from rfl,
      InnerProductGeometry.angle_neg_right]
  have hD : ((2 * k - 1 : ℕ) : ℝ) = 2 * k - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]
    norm_num
  rw [hθ, hD] at key
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < 2 * k - 1 := by linarith
  rw [GeoSphere.dist_eq_theta, GeoSphere.toSphere_ofSphere, GeoSphere.toSphere_ofSphere,
    le_div_iff₀ hpos]
  rw [div_le_iff₀ hpos] at key
  nlinarith [pi_pos]

/-- **Few maxima.** A raked polynomial of degree at most `2k − 1` with positive maximum attains its
maximum at no more than `2k − 1` points of the circle. -/
theorem card_le_of_rakedPoly_max {k : ℕ} (hk : 1 ≤ k) {z : V (2 * k)} {M : ℝ} (hM : 0 < M)
    (hle : ∀ t, rakedPoly k z t ≤ M) (S : Finset ℝ) (hS : ∀ s ∈ S, rakedPoly k z s = M)
    (hinj : Set.InjOn (fun s : ℝ => (s : Real.Angle)) S) : S.card ≤ 2 * k - 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · simp
  have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
  obtain ⟨L, hL⟩ := isCircleForm_rakedPolyDeriv (k := k) z
  -- The derivative vanishes at the maxima.
  have hzero : ∀ s ∈ S, rakedPolyDeriv k z s = 0 := fun s hs =>
    IsLocalMax.hasDerivAt_eq_zero
      (Filter.Eventually.of_forall fun y => by rw [hS s hs]; exact hle y)
      (hasDerivAt_rakedPoly k z s)
  -- A base point `a` that is not a point of `S` modulo `π`.
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ s ∈ S, ∀ n : ℤ, a ≠ s + n * π := by
    by_contra h
    push Not at h
    apply Set.not_countable_univ (α := ℝ)
    refine (S.finite_toSet.countable.biUnion fun s _ =>
      Set.countable_range fun n : ℤ => s + n * π).mono fun a _ => ?_
    obtain ⟨s, hs, n, hn⟩ := h a
    exact Set.mem_biUnion hs ⟨n, hn.symm⟩
  -- Representatives of the points of `S` modulo `π` in `(a, a + π)`.
  set rep : ℝ → ℝ := fun s => toIcoMod pi_pos a s
  have hrep : ∀ s, ∃ n : ℤ, rep s = s + n * π := fun s =>
    ⟨-toIcoDiv pi_pos a s, by
      simp only [rep]
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
      push_cast
      ring⟩
  have hmem : ∀ s ∈ S, rep s ∈ Set.Ioo a (a + π) := by
    intro s hs
    obtain ⟨h1, h2⟩ := toIcoMod_mem_Ico pi_pos a s
    refine ⟨lt_of_le_of_ne h1 fun h => ?_, h2⟩
    obtain ⟨n, hn⟩ := hrep s
    exact ha s hs n (h.trans hn)
  have hzrep : ∀ s ∈ S, L (circleMoment (2 * k - 1) (circlePoint (rep s)).val) = 0 := by
    intro s hs
    obtain ⟨n, hn⟩ := hrep s
    rw [hL, hn, ← abs_eq_zero, (isCircleForm_rakedPolyDeriv z).abs_add_int_mul_pi hodd,
      abs_eq_zero]
    exact hzero s hs
  have hinjrep : Set.InjOn rep S := by
    intro s hs s' hs' h
    obtain ⟨n, hn⟩ := hrep s
    obtain ⟨n', hn'⟩ := hrep s'
    have e : s = s' + ((n' - n : ℤ) : ℝ) * π := by
      have h' : rep s = rep s' := h
      push_cast
      linarith
    rcases angle_eq_or_eq_add_pi_of_eq_add_int_mul_pi e with h' | h'
    · exact hinj hs hs' h'
    · exact absurd h' (angle_ne_add_pi_of_rakedPoly_max hM (hS s hs) (hS s' hs'))
  have hnz : ∃ x : TopComb.Rips.S 1, L (circleMoment (2 * k - 1) x.val) ≠ 0 := by
    by_contra h
    push Not at h
    have hd : ∀ t, rakedPolyDeriv k z t = 0 := fun t => (hL t).symm.trans (h _)
    have hconst := is_const_of_deriv_eq_zero
      (fun t => (hasDerivAt_rakedPoly k z t).differentiableAt)
      (fun t => (hasDerivAt_rakedPoly k z t).deriv.trans (hd t)) (s₀ + π) s₀
    rw [rakedPoly_add_pi, hS s₀ hs₀] at hconst
    linarith
  have hcard := card_circle_poly_roots (S.image rep)
    (fun t ht => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      exact hmem s hs)
    (fun t ht => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      exact hzrep s hs) hnz
  rwa [Finset.card_image_of_injOn hinjrep] at hcard

/-! ### Affinely independent moment points -/

/-- For at most `2k` points of the circle, no two of them equal or antipodal, and one of them
`s₀`, some raked polynomial vanishes at the others but not at `s₀`: a product of `2k − 1` sines. -/
theorem exists_rakedPoly_separating {k : ℕ} (S : Finset ℝ) (hcard : S.card ≤ 2 * k)
    (hS : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → sin (s - s') ≠ 0) {s₀ : ℝ} (hs₀ : s₀ ∈ S) :
    ∃ w : V (2 * k), rakedPoly k w s₀ ≠ 0 ∧ ∀ s ∈ S, s ≠ s₀ → rakedPoly k w s = 0 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
    ⟨k - 1, by have := Finset.card_pos.2 ⟨s₀, hs₀⟩; omega⟩
  set T := S.erase s₀
  have hT : T.card ≤ 2 * m + 1 := by
    rw [Finset.card_erase_of_mem hs₀]
    omega
  let e := T.equivFin
  let v : Fin (2 * m + 1) → ℝ := fun l =>
    if h : l.val < T.card then (e.symm ⟨l.val, h⟩ : ℝ) else s₀ + π / 2
  obtain ⟨w, -, hw⟩ := exists_rakedPoly_eq_prod_sin m v
  refine ⟨w, ?_, ?_⟩
  · rw [hw, Finset.prod_ne_zero_iff]
    intro l _
    by_cases h : l.val < T.card
    · have hmem : (e.symm ⟨l.val, h⟩ : ℝ) ∈ T := (e.symm ⟨l.val, h⟩).2
      obtain ⟨hne, hmS⟩ := Finset.mem_erase.1 hmem
      simp only [v, h, ↓reduceDIte]
      exact hS _ hmS s₀ hs₀ hne
    · simp only [v, h, ↓reduceDIte, add_sub_cancel_left, sin_pi_div_two]
      exact one_ne_zero
  · intro s hs hne
    have hsT : s ∈ T := Finset.mem_erase.2 ⟨hne, hs⟩
    have hl : (e ⟨s, hsT⟩).val < T.card := (e ⟨s, hsT⟩).isLt
    let l : Fin (2 * m + 1) := ⟨(e ⟨s, hsT⟩).val, lt_of_lt_of_le hl hT⟩
    rw [hw]
    refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
    have hv : v l = s := by
      simp only [v, l, hl, ↓reduceDIte]
      rw [Fin.eta, Equiv.symm_apply_apply]
    rw [hv, sub_self, sin_zero]

/-- **Simplices** (the part of Sinn's theorem that Corollary 12 of arXiv:1907.06276 uses). The
moment points `sm_{2k}(s)` of at most `2k` points `s` of the circle, no two of them equal or
antipodal, are affinely independent. -/
theorem affineIndepOn_symTrigMoment {k : ℕ} (S : Finset ℝ) (hcard : S.card ≤ 2 * k)
    (hS : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → sin (s - s') ≠ 0) :
    AffineIndepOn ℝ (symTrigMoment k) (S : Set ℝ) := by
  classical
  apply affineIndependent_iff.2
  intro u w _ hsum i hi
  obtain ⟨p, hp, hp0⟩ := exists_rakedPoly_separating S hcard hS i.2
  have hq : ∀ x : (S : Set ℝ), inner ℝ p (w x • symTrigMoment k x) = w x * rakedPoly k p x :=
    fun x => by rw [inner_smul_right]; rfl
  have h := congrArg (inner ℝ p) hsum
  rw [inner_sum, inner_zero_right, Finset.sum_eq_single i, hq] at h
  · exact (mul_eq_zero.1 h).resolve_right hp
  · intro j _ hji
    rw [hq, hp0 j j.2 fun h => hji (Subtype.ext h), mul_zero]
  · intro hi'
    exact absurd hi hi'

/-- The maxima of a raked polynomial with positive maximum, if no two of them are the same point of
the circle, have affinely independent moment points. -/
theorem affineIndepOn_of_rakedPoly_max {k : ℕ} (hk : 1 ≤ k) {z : V (2 * k)} {M : ℝ} (hM : 0 < M)
    (hle : ∀ t, rakedPoly k z t ≤ M) (S : Finset ℝ) (hS : ∀ s ∈ S, rakedPoly k z s = M)
    (hinj : Set.InjOn (fun s : ℝ => (s : Real.Angle)) S) :
    AffineIndepOn ℝ (symTrigMoment k) (S : Set ℝ) :=
  affineIndepOn_symTrigMoment S ((card_le_of_rakedPoly_max hk hM hle S hS hinj).trans (by omega))
    fun s hs s' hs' hne =>
      sin_sub_ne_zero_of_rakedPoly_max hM (hS s hs) (hS s' hs') fun h => hne (hinj hs hs' h)

/-- The maxima of a raked polynomial with positive maximum are finitely many points of the circle:
the points of a finite set `S` of angles, no two of them the same point. -/
theorem exists_finset_rakedPoly_max {k : ℕ} (hk : 1 ≤ k) {z : V (2 * k)} {M : ℝ} (hM : 0 < M)
    (hle : ∀ t, rakedPoly k z t ≤ M) :
    ∃ S : Finset ℝ, (∀ s ∈ S, rakedPoly k z s = M) ∧
      Set.InjOn (fun s : ℝ => (s : Real.Angle)) S ∧
      ∀ t, rakedPoly k z t = M → ∃ s ∈ S, (t : Real.Angle) = s := by
  classical
  set A : Set Real.Angle := {θ | rakedPoly k z θ.toReal = M}
  have hval : ∀ t : ℝ, rakedPoly k z ((t : Real.Angle).toReal) = rakedPoly k z t := fun t => by
    simp only [rakedPoly]
    rw [symTrigMoment_congr (Real.Angle.coe_toReal _)]
  have himg : ∀ B : Finset Real.Angle,
      Set.InjOn (fun s : ℝ => (s : Real.Angle)) (B.image Real.Angle.toReal : Set ℝ) := by
    intro B s hs s' hs' h
    obtain ⟨θ, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨θ', -, rfl⟩ := Finset.mem_image.1 hs'
    simp only [Real.Angle.coe_toReal] at h
    rw [h]
  have hA : A.Finite := by
    by_contra hinf
    obtain ⟨B, hBA, hB⟩ := Set.Infinite.exists_subset_card_eq hinf (2 * k)
    have h := card_le_of_rakedPoly_max hk hM hle (B.image Real.Angle.toReal)
      (fun s hs => by
        obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.1 hs
        exact hBA hθ) (himg B)
    rw [Finset.card_image_of_injective _ Real.Angle.toReal_injective, hB] at h
    omega
  refine ⟨hA.toFinset.image Real.Angle.toReal, ?_, himg _, ?_⟩
  · intro s hs
    obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.1 hs
    exact hA.mem_toFinset.1 hθ
  · intro t ht
    refine ⟨(t : Real.Angle).toReal, Finset.mem_image.2 ⟨t, hA.mem_toFinset.2 ?_, rfl⟩,
      (Real.Angle.coe_toReal _).symm⟩
    change rakedPoly k z ((t : Real.Angle).toReal) = M
    rw [hval, ht]

/-! ### Corollary 12 -/

/-- Finitely many moment points of a proper face of `B_{2k}` are maxima of one raked polynomial with
positive maximum. -/
theorem IsProperFace.exists_rakedPoly_max_finset {k : ℕ} {F : Set (V (2 * k))}
    (hF : IsProperFace (orbitope k) F) (S : Finset ℝ) (hS : S.Nonempty)
    (hSF : ∀ s ∈ S, symTrigMoment k s ∈ F) :
    ∃ z M, 0 < M ∧ (∀ t, rakedPoly k z t ≤ M) ∧ ∀ s ∈ S, rakedPoly k z s = M := by
  set n : ℝ := (S.card : ℝ)
  have hn : 0 < n := by
    simp only [n]
    exact_mod_cast Finset.card_pos.2 hS
  set x := ∑ s ∈ S, (1 / n) • symTrigMoment k s
  have hx : x ∈ F := hF.2.1.sum_mem (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp; rfl) hSF
  obtain ⟨z, hz0, hz⟩ := exists_support_orbitope (hF.notMem_interior hx)
  have hle : ∀ t, rakedPoly k z t ≤ inner ℝ z x := fun t => hz _ (symTrigMoment_mem_orbitope k t)
  refine ⟨z, inner ℝ z x, hz0, hle, ?_⟩
  have hx' : inner ℝ z x = ∑ s ∈ S, (1 / n) * rakedPoly k z s := by
    simp only [x, inner_sum, inner_smul_right]
    rfl
  have hsum : ∑ s ∈ S, (1 / n) * (inner ℝ z x - rakedPoly k z s) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hx']
    field_simp
    ring
  intro s hs
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
    mul_nonneg (by positivity) (sub_nonneg.2 (hle s))).1 hsum s hs
  rcases mul_eq_zero.1 h0 with h | h
  · simp only [one_div, inv_eq_zero] at h
    linarith
  · linarith

/-- **Corollary 12** of arXiv:1907.06276 (cited there from Sinn and Vinzant). Every proper face of
`B_{2k}` is a simplex `conv(sm_{2k}(Z))`, with affinely independent vertices `sm_{2k}(Z)`, whose
vertex set `Z ⊆ S¹` has diameter at most `2π(k − 1)/(2k − 1)` on the circle. (For `k = 0`, `B_0`
is a point and has no proper face.) -/
theorem exists_vertices_properFace {k : ℕ} {F : Set (V (2 * k))}
    (hF : IsProperFace (orbitope k) F) :
    ∃ Z : Finset ℝ, F = convexHull ℝ (symTrigMoment k '' Z) ∧
      AffineIndepOn ℝ (symTrigMoment k) (Z : Set ℝ) ∧
      Metric.diam (circlePoint '' (Z : Set ℝ) : Set (GeoSphere 1)) ≤
        2 * π * ((k : ℝ) - 1) / (2 * k - 1) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact exists_vertices_properFace_le_two (by norm_num) hF
  have hsm : ∀ t : ℝ, symTrigMoment k ((t : Real.Angle).toReal) = symTrigMoment k t := fun t =>
    symTrigMoment_congr (Real.Angle.coe_toReal _)
  have himg : ∀ B : Finset Real.Angle,
      Set.InjOn (fun s : ℝ => (s : Real.Angle)) (B.image Real.Angle.toReal : Set ℝ) := by
    intro B s hs s' hs' h
    obtain ⟨θ, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨θ', -, rfl⟩ := Finset.mem_image.1 hs'
    simp only [Real.Angle.coe_toReal] at h
    rw [h]
  -- The points of the circle whose moment points lie in `F`.
  set A : Set Real.Angle := {θ | symTrigMoment k θ.toReal ∈ F}
  have hfin : ∀ B : Finset Real.Angle, (B : Set Real.Angle) ⊆ A → B.card ≤ 2 * k - 1 := by
    intro B hB
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · simp
    obtain ⟨z, M, hM, hle, hmax⟩ := hF.exists_rakedPoly_max_finset (B.image Real.Angle.toReal)
      (hBne.image _) fun s hs => by
        obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.1 hs
        exact hB hθ
    have h := card_le_of_rakedPoly_max hk hM hle _ hmax (himg B)
    rwa [Finset.card_image_of_injective _ Real.Angle.toReal_injective] at h
  have hA : A.Finite := by
    by_contra hinf
    obtain ⟨B, hBA, hB⟩ := Set.Infinite.exists_subset_card_eq hinf (2 * k)
    have := hfin B hBA
    omega
  set Z := hA.toFinset.image Real.Angle.toReal
  have hZF : ∀ s ∈ Z, symTrigMoment k s ∈ F := fun s hs => by
    obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.1 hs
    exact hA.mem_toFinset.1 hθ
  have hTZ : ∀ t, symTrigMoment k t ∈ F → (t : Real.Angle).toReal ∈ Z := fun t ht =>
    Finset.mem_image.2 ⟨t, hA.mem_toFinset.2 (by
      change symTrigMoment k ((t : Real.Angle).toReal) ∈ F
      rw [hsm]
      exact ht), rfl⟩
  have hFeq := hF.eq_convexHull_orbitope
  have hZne : Z.Nonempty := by
    obtain ⟨x, hx⟩ := hF.1
    rw [hFeq] at hx
    obtain ⟨_, ⟨t, ht, -⟩⟩ := convexHull_nonempty_iff.1 ⟨x, hx⟩
    exact ⟨_, hTZ t ht⟩
  obtain ⟨z, M, hM, hle, hmax⟩ := hF.exists_rakedPoly_max_finset Z hZne hZF
  refine ⟨Z, ?_, affineIndepOn_of_rakedPoly_max hk hM hle Z hmax (himg _), ?_⟩
  · rw [hFeq]
    congr 1
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, hTZ t ht, hsm t⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hZF s hs, rfl⟩
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    refine Metric.diam_le_of_forall_dist_le
      (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) ?_
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    exact dist_le_of_rakedPoly_max hk hM hle (hmax s hs) (hmax t ht)

end TopComb.CircleThickening
