module

public import PaperLib.Topology.MetricSpace.Correspondence
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Gromov–Hausdorff distances between vertex sets of regular polygons

The circle of circumference `2π` with its geodesic metric is `AddCircle (2 * π)`. Its subset
`TopComb.regularPolygon n` consists of the points `2πk/n`: the vertex set `Pₙ` of a regular `n`-gon
inscribed in the unit circle, with the geodesic distance of the circle.

* `TopComb.correspondenceEGHDist_regularPolygon_of_dvd`: `d_GH(Pₙ, Pₘ) = π/n - π/m` if `n ≥ 2`
  divides `m`.
* `TopComb.correspondenceEGHDist_regularPolygon_two`: the distances `d_GH(P₂, Pₘ)`.
* `TopComb.correspondenceEGHDist_regularPolygon_three`: the distances `d_GH(P₃, Pₘ)`.

These are Theorems 3.1–3.3 of T. Talipov, *Gromov–Hausdorff distance between vertex sets of regular
polygons inscribed in a given circle* (2023, arXiv:2210.09971). The lower bounds use the following
argument: a correspondence of small distortion yields a function from the vertices of `Pₘ` to those
of `Pₙ` that takes the same value on neighbouring vertices, hence is constant.
-/

@[expose] public section

open Metric Set Real

namespace TopComb

/-- The point at the angle `2πk/n` of the circle of circumference `2π`. -/
noncomputable def polygonVertex (n : ℕ) (k : ℤ) : AddCircle (2 * π) := (2 * π * k / n : ℝ)

/-- The vertex set `Pₙ` of a regular `n`-gon inscribed in the unit circle, as a subset of the circle
with its geodesic metric (arXiv:2210.09971, Section 3). -/
noncomputable def regularPolygon (n : ℕ) : Set (AddCircle (2 * π)) := range (polygonVertex n)

private theorem two_pi_pos' : 0 < 2 * π := by positivity

theorem dist_polygonVertex_le (n : ℕ) (a b : ℤ) :
    dist (polygonVertex n a) (polygonVertex n b) ≤ 2 * π / n * |(a - b : ℝ)| := by
  rw [dist_eq_norm, polygonVertex, polygonVertex, ← AddCircle.coe_sub]
  refine (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (2 * π))).trans_eq ?_
  rw [Real.norm_eq_abs]
  rw [show 2 * π * a / n - 2 * π * b / n = 2 * π / n * (a - b : ℝ) by ring, abs_mul,
    abs_of_nonneg (by positivity)]

theorem dist_polygonVertex_le_pi (n : ℕ) (a b : ℤ) :
    dist (polygonVertex n a) (polygonVertex n b) ≤ π := by
  rw [dist_eq_norm]
  refine (AddCircle.norm_le_half_period _ two_pi_pos'.ne').trans_eq ?_
  rw [abs_of_pos two_pi_pos']
  ring

/-- The distance between two vertices whose indices differ by `j ∈ [0, n]` is
`(2π/n) min {j, n - j}`. -/
theorem dist_polygonVertex_add {n : ℕ} (hn : 0 < n) (a : ℤ) {j : ℤ} (h0 : 0 ≤ j) (hj : j ≤ n) :
    dist (polygonVertex n (a + j)) (polygonVertex n a) = 2 * π / n * min (j : ℝ) (n - j) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h0' : (0 : ℝ) ≤ j := by exact_mod_cast h0
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have hc : 0 < 2 * π / n := by positivity
  have hcn : 2 * π / n * n = 2 * π := by field_simp
  have h1 : polygonVertex n (a + j) - polygonVertex n a =
      ((2 * π / n * j : ℝ) : AddCircle (2 * π)) := by
    rw [polygonVertex, polygonVertex, ← AddCircle.coe_sub]
    congr 1
    push_cast
    ring
  have hhalf : |2 * π| / 2 = 2 * π / n * (n / 2) := by
    rw [abs_of_pos two_pi_pos']
    linear_combination -hcn / 2
  rw [dist_eq_norm, h1]
  rcases le_total (j : ℝ) (n - j) with h | h
  · rw [min_eq_left h, (AddCircle.norm_coe_eq_abs_iff _ two_pi_pos'.ne').2,
      abs_of_nonneg (by positivity)]
    rw [abs_of_nonneg (by positivity), hhalf]
    gcongr
    linarith
  · have h2 : ((2 * π / n * j : ℝ) : AddCircle (2 * π)) = ((-(2 * π / n * (n - j)) : ℝ) :) := by
      rw [show -(2 * π / n * (n - j) : ℝ) = 2 * π / n * j - 2 * π by linear_combination -hcn,
        AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    have h3 : 0 ≤ 2 * π / n * (n - j) := mul_nonneg hc.le (by linarith)
    rw [min_eq_right h, h2, (AddCircle.norm_coe_eq_abs_iff _ two_pi_pos'.ne').2, abs_neg,
      abs_of_nonneg h3]
    rw [abs_neg, abs_of_nonneg h3, hhalf]
    gcongr
    linarith

theorem polygonVertex_add_self {n : ℕ} (hn : 0 < n) (a : ℤ) :
    polygonVertex n (a + n) = polygonVertex n a := by
  rw [← dist_eq_zero, dist_polygonVertex_add hn a (by positivity) le_rfl]
  simp

theorem polygonVertex_emod {n : ℕ} (hn : 0 < n) (a : ℤ) :
    polygonVertex n (a % n) = polygonVertex n a := by
  have hper : Function.Periodic (polygonVertex n) (n : ℤ) := polygonVertex_add_self hn
  have h : polygonVertex n (a % n + a / n * n) = _ := hper.int_mul (a / n) (a % n)
  have h' : a % n + a / n * n = a := by rw [mul_comm, Int.emod_add_mul_ediv]
  simpa only [h'] using h.symm

/-- Every vertex has an index in `[0, n)`. -/
theorem exists_polygonVertex_eq {n : ℕ} (hn : 0 < n) {x : AddCircle (2 * π)}
    (hx : x ∈ regularPolygon n) : ∃ j : ℤ, 0 ≤ j ∧ j < n ∧ polygonVertex n j = x := by
  obtain ⟨a, rfl⟩ := hx
  have : (0 : ℤ) < n := by exact_mod_cast hn
  exact ⟨a % n, Int.emod_nonneg _ this.ne', Int.emod_lt_of_pos _ this, polygonVertex_emod hn a⟩

/-- Distinct vertices of a regular `n`-gon have distance at least `2π/n`. -/
theorem le_dist_of_mem_regularPolygon {n : ℕ} (hn : 0 < n) {x y : AddCircle (2 * π)}
    (hx : x ∈ regularPolygon n) (hy : y ∈ regularPolygon n) (hxy : x ≠ y) :
    2 * π / n ≤ dist x y := by
  obtain ⟨a, ha0, han, rfl⟩ := exists_polygonVertex_eq hn hx
  obtain ⟨b, hb0, hbn, rfl⟩ := exists_polygonVertex_eq hn hy
  wlog hab : b ≤ a generalizing a b
  · rw [dist_comm]
    exact this b hb0 hbn hy a ha0 han hx hxy.symm (le_of_not_ge hab)
  have hne : b ≠ a := fun h ↦ hxy (by rw [h])
  have h := dist_polygonVertex_add hn b (j := a - b) (by omega) (by omega)
  rw [add_sub_cancel] at h
  rw [h]
  have hc : (0 : ℝ) ≤ 2 * π / n := by positivity
  refine le_mul_of_one_le_right hc (le_min ?_ ?_)
  · exact_mod_cast (by omega : 1 ≤ a - b)
  · have : (1 : ℤ) ≤ n - (a - b) := by omega
    exact_mod_cast this

section Distance

/-- Characterization of a Gromov–Hausdorff distance by the distortions of correspondences. -/
private theorem correspondenceEGHDist_eq_ofReal {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {c : ℝ}
    (hle : ∃ R : Set (X × Y), IsCorrespondence R ∧
      ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * c)
    (hge : ∀ R : Set (X × Y), IsCorrespondence R → ∀ δ : ℝ, 0 ≤ δ →
      (∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ δ) → 2 * c ≤ δ) :
    correspondenceEGHDist X Y = ENNReal.ofReal c := by
  have h2 : ENNReal.ofReal c = ENNReal.ofReal (2 * c) / 2 := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm,
      ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  rw [correspondenceEGHDist_def, h2]
  congr 1
  apply le_antisymm
  · obtain ⟨R, hR, h⟩ := hle
    refine (iInf₂_le R hR).trans (edistortion_le_iff.2 fun p hp q hq ↦ ?_)
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (h p hp q hq)
  · refine le_iInf₂ fun R hR ↦ ?_
    by_cases h : edistortion R = ⊤
    · exact h ▸ le_top
    rw [← ofReal_distortion h]
    exact ENNReal.ofReal_le_ofReal (hge R hR _ (distortion_nonneg R) fun p hp q hq ↦
      abs_dist_sub_le_distortion h hp hq)

/-- A correspondence between `Pₙ` and `Pₘ` yields a function from the indices of vertices of `Pₘ` to
`Pₙ`, compatible with the periodicity, and every point of `Pₙ` corresponds to a vertex. -/
private theorem exists_selection {n m : ℕ} (hm : 0 < m)
    {R : Set (regularPolygon n × regularPolygon m)} (hR : IsCorrespondence R) {δ : ℝ}
    (hδ : ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ δ) :
    ∃ f : ℤ → AddCircle (2 * π), (∀ a, f a ∈ regularPolygon n) ∧ (∀ a, f (a + m) = f a) ∧
      (∀ a b, |dist (f a) (f b) - dist (polygonVertex m a) (polygonVertex m b)| ≤ δ) ∧
      ∀ y ∈ regularPolygon n, ∃ a, dist y (f a) ≤ δ := by
  choose g hg using hR.2
  let v (a : ℤ) : regularPolygon m := ⟨polygonVertex m a, a, rfl⟩
  have hv (a : ℤ) : v (a + m) = v a := Subtype.ext (polygonVertex_add_self hm a)
  have hvs (x : regularPolygon m) : ∃ a, x = v a := by
    obtain ⟨x, a, ha⟩ := x
    exact ⟨a, Subtype.ext ha.symm⟩
  refine ⟨fun a ↦ g (v a), fun a ↦ (g (v a)).2, fun a ↦ congrArg (fun x ↦ (g x).1) (hv a),
    fun a b ↦ hδ (g (v a), v a) (hg (v a)) (g (v b), v b) (hg (v b)), fun y hy ↦ ?_⟩
  obtain ⟨x, hx⟩ := hR.1 ⟨y, hy⟩
  obtain ⟨a, rfl⟩ := hvs x
  refine ⟨a, ?_⟩
  have h : |dist (⟨y, hy⟩ : regularPolygon n) (g (v a)) - dist (v a) (v a)| ≤ δ :=
    hδ (⟨y, hy⟩, v a) hx (g (v a), v a) (hg (v a))
  rw [dist_self, sub_zero, abs_of_nonneg dist_nonneg] at h
  exact h

/-- If the selected function is constant, the distortion is at least the least distance `2π/n` of
`Pₙ`. -/
private theorem two_pi_div_le_of_constant {n : ℕ} (hn : 2 ≤ n) {f : ℤ → AddCircle (2 * π)} {δ : ℝ}
    (hf : ∀ a, f a ∈ regularPolygon n) (hy : ∀ y ∈ regularPolygon n, ∃ a, dist y (f a) ≤ δ)
    (hconst : ∀ a, f (a + 1) = f a) : 2 * π / n ≤ δ := by
  have hall (a : ℤ) : f a = f 0 := by
    have hper : Function.Periodic f 1 := hconst
    simpa using hper.int_mul a 0
  have hn0 : 0 < n := by omega
  have h01 : polygonVertex n 0 ≠ polygonVertex n 1 := by
    have h := dist_polygonVertex_add hn0 0 (j := 1) (by omega) (by omega)
    intro he
    rw [zero_add, ← he, dist_self] at h
    have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : 0 < 2 * π / n * min ((1 : ℤ) : ℝ) (n - (1 : ℤ)) :=
      mul_pos (by positivity) (lt_min (by norm_num) (by push_cast; linarith))
    exact h2.ne h
  have key (y) (hyn : y ∈ regularPolygon n) (hne : y ≠ f 0) : 2 * π / n ≤ δ := by
    obtain ⟨a, ha⟩ := hy y hyn
    rw [hall a] at ha
    exact (le_dist_of_mem_regularPolygon hn0 hyn (hf 0) hne).trans ha
  by_cases h : polygonVertex n 0 = f 0
  · exact key _ ⟨1, rfl⟩ fun h' ↦ h01 (h.trans h'.symm)
  · exact key _ ⟨0, rfl⟩ h

/-- For `2 ≤ n ≤ m`, `d_GH(Pₙ, Pₘ) ≥ π/n - π/m`, stated for the distortion of a correspondence. -/
private theorem two_mul_le_of_correspondence {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    {R : Set (regularPolygon n × regularPolygon m)} (hR : IsCorrespondence R) {δ : ℝ}
    (hδ : ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ δ) :
    2 * (π / n - π / m) ≤ δ := by
  by_contra! hlt
  obtain ⟨f, hf, -, hd, hy⟩ := exists_selection hm hR hδ
  have hmpos : 0 < π / m := by positivity
  refine absurd (two_pi_div_le_of_constant hn hf hy fun a ↦ ?_) (not_le.2 ?_)
  · by_contra hne
    have h1 := le_dist_of_mem_regularPolygon (by omega) (hf (a + 1)) (hf a) hne
    have h2 := (abs_le.1 (hd (a + 1) a)).2
    have h3 := dist_polygonVertex_le m (a + 1) a
    rw [show ((a + 1 : ℤ) : ℝ) - a = 1 by push_cast; ring, abs_one, mul_one] at h3
    have h4 : 2 * (π / n - π / m) = 2 * π / n - 2 * π / m := by ring
    linarith
  · have h4 : 2 * (π / n - π / m) = 2 * π / n - 2 * (π / m) := by ring
    linarith

/-- Theorem 3.1 of T. Talipov (arXiv:2210.09971): if `2 ≤ n ≤ m` and `n` divides `m`, then
`d_GH(Pₙ, Pₘ) = π/n - π/m`. -/
theorem correspondenceEGHDist_regularPolygon_of_dvd {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m)
    (hdvd : n ∣ m) :
    correspondenceEGHDist (regularPolygon n) (regularPolygon m) =
      ENNReal.ofReal (π / n - π / m) := by
  have hm : 0 < m := by omega
  refine correspondenceEGHDist_eq_ofReal ?_ fun R hR δ _ hδ ↦
    two_mul_le_of_correspondence hn hm hR hδ
  obtain ⟨p, rfl⟩ := hdvd
  have hp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hn' : (0 : ℝ) < n := by positivity
  have hp' : (0 : ℝ) < p := by positivity
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  -- The vertex `i` of `Pₙ` corresponds to the vertices `pi, …, pi + p - 1` of `Pₘ`.
  refine ⟨{q | ∃ i k : ℤ, 0 ≤ k ∧ k < p ∧ polygonVertex n i = q.1 ∧
    polygonVertex (n * p) (p * i + k) = q.2}, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨_, i, rfl⟩
    exact ⟨⟨_, p * i + 0, rfl⟩, i, 0, le_rfl, hpZ, rfl, rfl⟩
  · rintro ⟨_, a, rfl⟩
    refine ⟨⟨_, a / p, rfl⟩, a / p, a % p, Int.emod_nonneg _ hpZ.ne', Int.emod_lt_of_pos _ hpZ, rfl,
      ?_⟩
    rw [Int.mul_ediv_add_emod]
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨i, k, hk0, hkp, h1, h2⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩
      ⟨i', k', hk0', hkp', h1', h2'⟩
    dsimp only at h1 h2 h1' h2'
    subst h1 h2 h1' h2'
    change |dist (polygonVertex n i) (polygonVertex n i') -
      dist (polygonVertex (n * p) (p * i + k)) (polygonVertex (n * p) (p * i' + k'))| ≤ _
    have hv (i k : ℤ) : polygonVertex (n * p) (p * i + k) =
        polygonVertex n i + polygonVertex (n * p) k := by
      rw [polygonVertex, polygonVertex, polygonVertex, ← AddCircle.coe_add]
      congr 1
      push_cast
      field_simp
    rw [hv, hv, dist_eq_norm, dist_eq_norm, add_sub_add_comm]
    have h3 := abs_norm_sub_norm_le (polygonVertex n i - polygonVertex n i')
      (polygonVertex n i - polygonVertex n i' +
        (polygonVertex (n * p) k - polygonVertex (n * p) k'))
    rw [sub_add_cancel_left, norm_neg, ← dist_eq_norm (polygonVertex (n * p) k)] at h3
    refine h3.trans ((dist_polygonVertex_le _ _ _).trans ?_)
    have h4 : |((k : ℝ) - k')| ≤ p - 1 := by
      have : |k - k'| ≤ p - 1 := by rw [abs_le]; constructor <;> omega
      exact_mod_cast this
    calc 2 * π / (n * p : ℕ) * |((k : ℝ) - k')| ≤ 2 * π / (n * p : ℕ) * (p - 1) := by gcongr
      _ = _ := by push_cast; field_simp

/-- Vertices of a triangle: three pairwise distinct ones exhaust all vertices. -/
private theorem eq_of_ne_three {a b c d : AddCircle (2 * π)} (ha : a ∈ regularPolygon 3)
    (hb : b ∈ regularPolygon 3) (hc : c ∈ regularPolygon 3) (hd : d ∈ regularPolygon 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) (hbd : b ≠ d) : c = d := by
  obtain ⟨i, hi0, hi, rfl⟩ := exists_polygonVertex_eq (by omega) ha
  obtain ⟨j, hj0, hj, rfl⟩ := exists_polygonVertex_eq (by omega) hb
  obtain ⟨k, hk0, hk, rfl⟩ := exists_polygonVertex_eq (by omega) hc
  obtain ⟨l, hl0, hl, rfl⟩ := exists_polygonVertex_eq (by omega) hd
  have h (x y : ℤ) (h : polygonVertex 3 x ≠ polygonVertex 3 y) : x ≠ y := fun e ↦ h (by rw [e])
  have := h _ _ hab
  have := h _ _ hac
  have := h _ _ hbc
  have := h _ _ had
  have := h _ _ hbd
  push_cast at hi hj hk hl
  congr 1
  omega

private theorem eq_of_ne_two {a b c : AddCircle (2 * π)} (ha : a ∈ regularPolygon 2)
    (hb : b ∈ regularPolygon 2) (hc : c ∈ regularPolygon 2) (hab : a ≠ b) (hbc : b ≠ c) :
    a = c := by
  obtain ⟨i, hi0, hi, rfl⟩ := exists_polygonVertex_eq (by omega) ha
  obtain ⟨j, hj0, hj, rfl⟩ := exists_polygonVertex_eq (by omega) hb
  obtain ⟨k, hk0, hk, rfl⟩ := exists_polygonVertex_eq (by omega) hc
  have h (x y : ℤ) (h : polygonVertex 2 x ≠ polygonVertex 2 y) : x ≠ y := fun e ↦ h (by rw [e])
  have := h _ _ hab
  have := h _ _ hbc
  push_cast at hi hj hk
  congr 1
  omega

/-- A map from the vertices of `Pₘ`, given by a function `c` of the indices `0, …, m - 1`, to the
vertices of an `n`-gon with `n ∈ {2, 3}`, as a correspondence: its distortion is at most `δ` if the
fibres have diameter at most `δ` and `2π/n - 2π/m ≤ δ`, `π - 2π/n ≤ δ`. -/
private theorem exists_correspondence_of_map {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hdist : ∀ i j : ℤ, 0 ≤ i → i < n → 0 ≤ j → j < n → i ≠ j →
      dist (polygonVertex n i) (polygonVertex n j) = 2 * π / n) {δ : ℝ}
    (h1 : 2 * π / n - 2 * π / m ≤ δ) (h2 : π - 2 * π / n ≤ δ) (c : ℤ → ℤ)
    (hc : ∀ j : ℤ, 0 ≤ j → j < m → 0 ≤ c j ∧ c j < n)
    (hsurj : ∀ i : ℤ, 0 ≤ i → i < n → ∃ j : ℤ, 0 ≤ j ∧ j < m ∧ c j = i)
    (hfib : ∀ j k : ℤ, 0 ≤ j → j < m → 0 ≤ k → k < m → c j = c k →
      dist (polygonVertex m j) (polygonVertex m k) ≤ δ) :
    ∃ R : Set (regularPolygon n × regularPolygon m), IsCorrespondence R ∧
      ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ δ := by
  refine ⟨{q | ∃ j : ℤ, 0 ≤ j ∧ j < m ∧ polygonVertex n (c j) = q.1 ∧ polygonVertex m j = q.2},
    ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨i, hi0, hi, rfl⟩ := exists_polygonVertex_eq hn hy
    obtain ⟨j, hj0, hj, rfl⟩ := hsurj i hi0 hi
    exact ⟨⟨_, j, rfl⟩, j, hj0, hj, rfl, rfl⟩
  · rintro ⟨x, hx⟩
    obtain ⟨j, hj0, hj, rfl⟩ := exists_polygonVertex_eq hm hx
    exact ⟨⟨_, c j, rfl⟩, j, hj0, hj, rfl, rfl⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨j, hj0, hj, e1, e2⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ ⟨k, hk0, hk, e1', e2'⟩
    dsimp only at e1 e2 e1' e2'
    subst e1 e2 e1' e2'
    change |dist (polygonVertex n (c j)) (polygonVertex n (c k)) -
      dist (polygonVertex m j) (polygonVertex m k)| ≤ δ
    by_cases h : c j = c k
    · rw [h, dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
      exact hfib j k hj0 hj hk0 hk h
    · rw [hdist _ _ (hc j hj0 hj).1 (hc j hj0 hj).2 (hc k hk0 hk).1 (hc k hk0 hk).2 h, abs_le]
      have hne : polygonVertex m j ≠ polygonVertex m k := by
        intro he
        have hjk : j ≠ k := fun h' ↦ h (by rw [h'])
        have key (a b : ℤ) (ha : 0 ≤ a) (hb : b < m) (hab : a < b) :
            polygonVertex m b ≠ polygonVertex m a := by
          intro he
          have h := dist_polygonVertex_add hm a (j := b - a) (by omega) (by omega)
          rw [add_sub_cancel, he, dist_self] at h
          have h3 : (1 : ℝ) ≤ ((b - a : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ b - a)
          have h4 : (1 : ℝ) ≤ m - ((b - a : ℤ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ m - (b - a))
          have h5 : 0 < 2 * π / m * min ((b - a : ℤ) : ℝ) (m - ((b - a : ℤ) : ℝ)) :=
            mul_pos (by positivity) (lt_min (by linarith) (by linarith))
          exact h5.ne h
        rcases lt_or_gt_of_ne hjk with h' | h'
        · exact key j k hj0 hk h' he.symm
        · exact key k j hk0 hj h' he
      constructor
      · linarith [dist_polygonVertex_le_pi m j k]
      · linarith [le_dist_of_mem_regularPolygon hm ⟨j, rfl⟩ ⟨k, rfl⟩ hne]

private theorem dist_vertices_two (i j : ℤ) (hi0 : 0 ≤ i) (hi : i < (2 : ℕ)) (hj0 : 0 ≤ j)
    (hj : j < (2 : ℕ)) (hij : i ≠ j) :
    dist (polygonVertex 2 i) (polygonVertex 2 j) = 2 * π / (2 : ℕ) := by
  push_cast at hi hj
  wlog h : j < i generalizing i j
  · rw [dist_comm]
    exact this j i hj0 hj hi0 hi hij.symm (by omega)
  obtain ⟨rfl, rfl⟩ : i = 0 + 1 ∧ j = 0 := by omega
  rw [dist_polygonVertex_add (by omega) 0 (by omega) (by simp)]
  norm_num

private theorem dist_vertices_three (i j : ℤ) (hi0 : 0 ≤ i) (hi : i < (3 : ℕ)) (hj0 : 0 ≤ j)
    (hj : j < (3 : ℕ)) (hij : i ≠ j) :
    dist (polygonVertex 3 i) (polygonVertex 3 j) = 2 * π / (3 : ℕ) := by
  push_cast at hi hj
  wlog h : j < i generalizing i j
  · rw [dist_comm]
    exact this j i hj0 hj hi0 hi hij.symm (by omega)
  have h1 := dist_polygonVertex_add (n := 3) (by omega) j (j := i - j) (by omega) (by omega)
  rw [add_sub_cancel] at h1
  rw [h1]
  rcases (by omega : i - j = 1 ∨ i - j = 2) with h2 | h2 <;> rw [h2] <;> norm_num

/-- Theorem 3.2 of T. Talipov (arXiv:2210.09971): for `m ≥ 2`, `d_GH(P₂, Pₘ)` is
`π/2 - π/(2m)` if `m` is odd and `π/2 - π/m` if `m` is even. -/
theorem correspondenceEGHDist_regularPolygon_two {m : ℕ} (hm : 2 ≤ m) :
    correspondenceEGHDist (regularPolygon 2) (regularPolygon m) =
      ENNReal.ofReal (if Odd m then π / 2 - π / (2 * m) else π / 2 - π / m) := by
  split_ifs with hodd
  swap
  · simpa using correspondenceEGHDist_regularPolygon_of_dvd le_rfl hm
      (even_iff_two_dvd.1 (Nat.not_odd_iff_even.1 hodd))
  obtain ⟨h, rfl⟩ := hodd
  have hm0 : 0 < 2 * h + 1 := by omega
  have hh : 1 ≤ h := by omega
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  -- The greatest distance in `Pₘ` for `m = 2h + 1` is `(2π/m) h`.
  have hval : 2 * (π / 2 - π / (2 * (2 * h + 1 : ℕ))) = 2 * π / (2 * h + 1 : ℕ) * h := by
    push_cast
    field_simp
    ring
  have hc : (0 : ℝ) < 2 * π / (2 * h + 1 : ℕ) := by positivity
  have hcm : 2 * π / (2 * h + 1 : ℕ) * (2 * h + 1) = 2 * π := by push_cast; field_simp
  refine correspondenceEGHDist_eq_ofReal ?_ fun R hR δ _ hδ ↦ ?_
  · refine exists_correspondence_of_map (by omega) hm0 dist_vertices_two ?_ ?_
      (fun j ↦ if j = 0 then 0 else 1) (fun j _ _ ↦ by split_ifs <;> simp)
      (fun i hi0 hi ↦ ?_) fun j k hj0 hj hk0 hk hjk0 ↦ ?_
    · rw [hval]
      push_cast at hcm hc ⊢
      nlinarith
    · rw [hval]
      push_cast at hc ⊢
      nlinarith
    · push_cast at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact ⟨0, le_rfl, by omega, by simp⟩
      · exact ⟨1, by omega, by omega, by simp⟩
    · rw [hval]
      wlog hjk : k ≤ j generalizing j k
      · rw [dist_comm]
        exact this k j hk0 hk hj0 hj hjk0.symm (le_of_not_ge hjk)
      have h1 := dist_polygonVertex_add hm0 k (j := j - k) (by omega) (by omega)
      rw [add_sub_cancel] at h1
      rw [h1]
      gcongr
      rcases le_or_gt (j - k) h with h2 | h2
      · exact min_le_of_left_le (by exact_mod_cast h2)
      · refine min_le_of_right_le ?_
        have : ((2 * h + 1 : ℕ) : ℤ) - (j - k) ≤ h := by push_cast; omega
        exact_mod_cast this
  · by_contra! hlt
    obtain ⟨f, hf, hper, hd, hy⟩ := exists_selection hm0 hR hδ
    have hstep (a : ℤ) : f (a + h) ≠ f a := by
      intro he
      have h1 := (abs_le.1 (hd (a + h) a)).1
      rw [he, dist_self, dist_polygonVertex_add hm0 a (by positivity) (by push_cast; omega),
        min_eq_left (by push_cast; linarith)] at h1
      rw [hval] at hlt
      push_cast at h1 hlt
      linarith
    have h2 := two_pi_div_le_of_constant le_rfl hf hy fun a ↦ ?_
    · rw [hval] at hlt
      push_cast at h2 hcm hlt hc
      nlinarith
    · -- `f a = f (a + 2h)`, and `a + 1 + 2h` and `a` are indices of the same vertex.
      have h3 := eq_of_ne_two (hf (a + 1 + h + h)) (hf (a + 1 + h)) (hf (a + 1)) (hstep _) (hstep _)
      rw [← h3, show a + 1 + h + h = a + ((2 * h + 1 : ℕ) : ℤ) by push_cast; ring, hper]

/-- Theorem 3.3 of T. Talipov (arXiv:2210.09971): for `m ≥ 3` and the remainder `r` of `m` modulo
`3`, `d_GH(P₃, Pₘ)` is `π/3 - π/m` if `r = 0` and `π/3 - rπ/(3m)` if `r ≠ 0`. -/
theorem correspondenceEGHDist_regularPolygon_three {m : ℕ} (hm : 3 ≤ m) :
    correspondenceEGHDist (regularPolygon 3) (regularPolygon m) =
      ENNReal.ofReal (if m % 3 = 0 then π / 3 - π / m else π / 3 - (m % 3 : ℕ) * π / (3 * m)) := by
  split_ifs with hr0
  · simpa using correspondenceEGHDist_regularPolygon_of_dvd (by omega) hm
      (Nat.dvd_of_mod_eq_zero hr0)
  obtain ⟨q, r, hqr, hr, hr1, hr2⟩ : ∃ q r : ℕ, m = 3 * q + r ∧ m % 3 = r ∧ 1 ≤ r ∧ r ≤ 2 :=
    ⟨m / 3, m % 3, by omega, rfl, by omega, by omega⟩
  rw [hr]
  have hq : 1 ≤ q := by omega
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hr2' : (r : ℝ) ≤ 2 := by exact_mod_cast hr2
  have hm0 : 0 < m := by omega
  have hmR : (m : ℝ) = 3 * q + r := by exact_mod_cast hqr
  have hm' : (0 : ℝ) < m := by positivity
  have hc : (0 : ℝ) < 2 * π / m := by positivity
  have hcm : 2 * π / m * (3 * q + r) = 2 * π := by rw [← hmR]; field_simp
  have hval : 2 * (π / 3 - r * π / (3 * m)) = 2 * π / m * q := by
    field_simp
    rw [hmR]
    ring
  refine correspondenceEGHDist_eq_ofReal ?_ fun R hR δ _ hδ ↦ ?_
  · rw [hval]
    -- The three classes consist of `q + 1`, `q + r - 1` and `q` consecutive vertices.
    refine exists_correspondence_of_map (by omega) hm0 dist_vertices_three ?_ ?_
      (fun j ↦ if j ≤ q then 0 else if j ≤ 2 * q + r - 1 then 1 else 2)
      (fun j _ _ ↦ by split_ifs <;> simp) (fun i hi0 hi ↦ ?_)
      fun j k hj0 hj hk0 hk hjk ↦ ?_
    · push_cast
      nlinarith
    · push_cast
      nlinarith
    · push_cast at hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact ⟨0, le_rfl, by omega, by simp⟩
      · exact ⟨q + 1, by omega, by omega, by
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]⟩
      · exact ⟨2 * q + r, by omega, by omega, by
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
    · refine (dist_polygonVertex_le _ _ _).trans ?_
      gcongr
      have : |j - k| ≤ q := by
        rw [abs_le]
        split_ifs at hjk <;> omega
      exact_mod_cast this
  · rw [hval]
    by_contra! hlt
    obtain ⟨f, hf, hper, hd, hy⟩ := exists_selection hm0 hR hδ
    -- Vertices whose indices differ by a number between `q` and `2q + r` have different images.
    have hstep (a j : ℤ) (h1 : q ≤ j) (h2 : j ≤ 2 * q + r) : f a ≠ f (a + j) := by
      intro he
      have h3 := (abs_le.1 (hd (a + j) a)).1
      rw [he, dist_self, dist_polygonVertex_add hm0 a (by omega) (by omega)] at h3
      have h4 : (q : ℝ) ≤ min (j : ℝ) (m - j) := by
        refine le_min (by exact_mod_cast h1) ?_
        have : (q : ℤ) ≤ m - j := by omega
        exact_mod_cast this
      nlinarith
    have h2 := two_pi_div_le_of_constant (by omega) hf hy fun a ↦ ?_
    · push_cast at h2
      nlinarith
    · have e1 := hstep (a - 2 * q) q le_rfl (by omega)
      have e2 := hstep (a - 2 * q) (2 * q) (by omega) (by omega)
      have e3 := hstep (a - 2 * q + q) q le_rfl (by omega)
      have e4 := hstep (a - 2 * q) (2 * q + 1) (by omega) (by omega)
      have e5 := hstep (a - 2 * q + q) (q + 1) (by omega) (by omega)
      rw [show a - 2 * q + q + q = a by ring] at e3
      rw [show a - 2 * q + q + (q + 1) = a + 1 by ring] at e5
      rw [show a - 2 * q + 2 * q = a by ring] at e2
      rw [show a - 2 * q + (2 * q + 1) = a + 1 by ring] at e4
      exact (eq_of_ne_three (hf _) (hf _) (hf _) (hf _) e1 e2 e3 e4 e5).symm

end Distance

end TopComb
