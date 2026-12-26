module

public import TopComb.Strainers.Overview

/-!
# Chapter 10, Section 8: strainers

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 378 and 381–390: Theorems
10.8.1–10.8.3 and the items 10.8.9–10.8.24 of Section 10.8.2.

Alexandrov spaces are the spaces with `IsAlexandrov κ X`: complete spaces with shortest paths
between all points and curvature at least `κ` in the large. They need not be locally compact. For
complete locally compact length spaces this means curvature at least `κ` together with the
convention on p. 351, see `MetricGeometry.definition_alexandrov_space_local`.

The comparison angle at `p` in the plane of curvature `κ` is `pointAngle κ p a b`, see
`comparison_angle`. The `m` pairs of a strainer are indexed by `Fin m`, and `ℝ^m` is
`EuclideanSpace ℝ (Fin m)`. The Hausdorff dimension has values in `[0, ∞]`, and an `n`-dimensional
space is one with `dimH univ = n`. The strainer numbers have values in `ℕ∞`.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces TopComb.Strainers
  TopComb.AlexandrovVolume MeasureTheory Measure
open scoped Topology ENNReal NNReal

namespace MetricGeometry

variable {X : Type*} [MetricSpace X] {κ ε : ℝ} {m n : ℕ} {p : X}

/-! ### Definitions (p. 381) -/

/-- The angle at `p` of the triangle in the plane of curvature `κ` with the sides `dist p a`,
`dist p b` and `dist a b`. -/
theorem comparison_angle (p a b : X) :
    pointAngle κ p a b = compAngle κ (dist p a) (dist p b) (dist a b) := rfl

/-- **Definition 10.8.9** (p. 381): `p` is an `(m, ε)`-strained point if there are `m` pairs of
points `(a i, b i)`, an `(m, ε)`-strainer for `p`, such that the comparison angles for `a i`, `b i`
are larger than `π - ε` and the mixed comparison angles larger than `π / 2 - 10 ε`. -/
theorem definition_10_8_9 : IsStrained κ m ε p ↔ ∃ a b : Fin m → X,
    (∀ i, π - ε < pointAngle κ p (a i) (b i)) ∧
      ∀ i j, i ≠ j → π / 2 - 10 * ε < pointAngle κ p (a i) (a j) ∧
        π / 2 - 10 * ε < pointAngle κ p (a i) (b j) ∧
        π / 2 - 10 * ε < pointAngle κ p (b i) (b j) := by
  simp_rw [← isStrainer_iff]
  rfl

/-- The definition of an `m`-strained point (p. 381): `ε = 1 / (100 m)`. The condition with some
`ε < 1 / (100 m)` is the same. -/
theorem definition_strained_point : (IsStrainedPoint κ m p ↔ IsStrained κ m (1 / (100 * m)) p) ∧
    (IsStrainedPoint κ m p ↔ ∃ ε < 1 / (100 * (m : ℝ)), IsStrained κ m ε p) :=
  ⟨Iff.rfl, isStrained_iff_exists_lt⟩

/-- The set of `(m, ε)`-strained points is open (p. 381). More precisely, a strainer for `p` is a
strainer for all points near `p`. -/
theorem strained_points_isOpen (κ : ℝ) (m : ℕ) (ε : ℝ) :
    IsOpen {p : X | IsStrained κ m ε p} ∧
      ∀ a b : Fin m → X, IsOpen {p : X | IsStrainer κ ε p a b} :=
  ⟨isOpen_setOf_isStrained κ m ε, isOpen_setOf_isStrainer κ ε⟩

/-- **Remark 10.8.10** (p. 381): the mixed comparison angles of an `(m, ε)`-strainer are smaller
than `π / 2 + 11 ε`. -/
theorem remark_10_8_10 [IsAlexandrov κ X] {a b : Fin m → X} (h : IsStrainer κ ε p a b)
    {i j : Fin m} (hij : i ≠ j) :
    pointAngle κ p (a i) (a j) < π / 2 + 11 * ε ∧ pointAngle κ p (a i) (b j) < π / 2 + 11 * ε ∧
      pointAngle κ p (b i) (b j) < π / 2 + 11 * ε :=
  h.lt_pi_div_two_add hij

/-- **Definition 10.8.11** (p. 381): the strainer number of a space and at a point `x`. -/
theorem definition_10_8_11 (x : X) :
    strainerNumber κ X = sSup {k : ℕ∞ | ∃ m : ℕ, k = m ∧ ∃ p : X, IsStrainedPoint κ m p} ∧
      localStrainerNumber κ x =
        sSup {k : ℕ∞ | ∃ m : ℕ, k = m ∧ ∀ U ∈ 𝓝 x, ∃ p ∈ U, IsStrainedPoint κ m p} := by
  constructor
  · refine le_antisymm (iSup₂_le fun m hm => le_sSup ⟨m, rfl, hm⟩) (sSup_le ?_)
    rintro _ ⟨m, rfl, hm⟩
    exact le_iSup₂ (f := fun (m : ℕ) (_ : ∃ p : X, IsStrainedPoint κ m p) => (m : ℕ∞)) m hm
  · refine le_antisymm (iSup₂_le fun m hm => le_sSup ⟨m, rfl, hm⟩) (sSup_le ?_)
    rintro _ ⟨m, rfl, hm⟩
    exact le_iSup₂ (f := fun (m : ℕ)
      (_ : ∀ U ∈ 𝓝 x, ∃ p ∈ U, IsStrainedPoint κ m p) => (m : ℕ∞)) m hm

/-- After Definition 10.8.11 (p. 381): an Alexandrov space that is not a single point has a `(1,
ε)`-strainer for every `ε > 0`, for a point of any given nonempty open set. -/
theorem exists_one_strainer [IsAlexandrov κ X] [Nontrivial X] (hε : 0 < ε) {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) : ∃ p ∈ U, IsStrained κ 1 ε p :=
  let ⟨x, hx⟩ := hne
  exists_isStrained_one x hε (hU.mem_nhds hx)

/-! ### Strainers and directions (pp. 381–383) -/

/-- **Proposition 10.8.12** (1) (p. 381): the points of an `(m, ε)`-strainer for `p` can be replaced
by other points, different from `p`, of shortest paths to `p`. -/
theorem proposition_10_8_12_one [IsAlexandrov κ X] {a b a' b' : Fin m → X}
    (h : IsStrainer κ ε p a b) (ha : ∀ i, dist p (a' i) + dist (a' i) (a i) = dist p (a i))
    (hb : ∀ i, dist p (b' i) + dist (b' i) (b i) = dist p (b i)) (ha' : ∀ i, a' i ≠ p)
    (hb' : ∀ i, b' i ≠ p) : IsStrainer κ ε p a' b' :=
  h.of_between ha hb ha' hb'

/-- **Proposition 10.8.12** (1), last part (p. 381): an `(m, ε)`-strained point has `(m,
ε)`-strainers at arbitrarily small distances; all points can have the same distance from `p`. -/
theorem proposition_10_8_12_one_small [IsAlexandrov κ X] (h : IsStrained κ m ε p) (hε : ε ≤ π) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ a b : Fin m → X, IsStrainer κ ε p a b ∧
      (∀ i, dist p (a i) = r) ∧ ∀ i, dist p (b i) = r := by
  obtain ⟨a, b, h⟩ := h
  have hp := h.pos_and_lt hε
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun i => Ioo_mem_nhdsGT (hp i).1.1,
    eventually_all.2 fun i => Ioo_mem_nhdsGT (hp i).2.1] with r (hr : 0 < r) h1 h2
  exact h.exists_dist_eq_radius hr (fun i => (h1 i).2.le) fun i => (h2 i).2.le

/-- **Proposition 10.8.12** (2) (p. 382): the angles between shortest paths `α i`, `β i` from `p` to
the points of an `(m, ε)`-strainer satisfy the inequalities of the comparison angles. -/
theorem proposition_10_8_12_two [IsAlexandrov κ X] {a b : Fin m → X} (h : IsStrainer κ ε p a b)
    {α β : Fin m → ℝ → X} (hα : ∀ i, IsShortestOn (α i) (Icc 0 (dist p (a i))))
    (hβ : ∀ i, IsShortestOn (β i) (Icc 0 (dist p (b i)))) (hα0 : ∀ i, α i 0 = p)
    (hβ0 : ∀ i, β i 0 = p) (hαa : ∀ i, α i (dist p (a i)) = a i)
    (hβb : ∀ i, β i (dist p (b i)) = b i) :
    (∀ i, π - ε < upperAngle (α i) (β i)) ∧ ∀ i j, i ≠ j →
      π / 2 - 10 * ε < upperAngle (α i) (α j) ∧ π / 2 - 10 * ε < upperAngle (α i) (β j) ∧
        π / 2 - 10 * ε < upperAngle (β i) (β j) :=
  h.lt_upperAngle hα hβ hα0 hβ0 hαa hβb

/-- **Proposition 10.8.12** (3) (p. 382): if the angles between shortest paths `α i`, `β i` from `p`
satisfy the inequalities in the definition of a strainer, then `p` is an `(m, ε)`-strained point;
the points at any small distance from `p` on the shortest paths form a strainer. -/
theorem proposition_10_8_12_three [IsAlexandrov κ X] {α β : Fin m → ℝ → X} {A B : Fin m → ℝ}
    (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i) (hα : ∀ i, IsShortestOn (α i) (Icc 0 (A i)))
    (hβ : ∀ i, IsShortestOn (β i) (Icc 0 (B i))) (hα0 : ∀ i, α i 0 = p) (hβ0 : ∀ i, β i 0 = p)
    (hopp : ∀ i, π - ε < upperAngle (α i) (β i))
    (hc : ∀ i j, i ≠ j → π / 2 - 10 * ε < upperAngle (α i) (α j) ∧
      π / 2 - 10 * ε < upperAngle (α i) (β j) ∧ π / 2 - 10 * ε < upperAngle (β i) (β j)) :
    IsStrained κ m ε p ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), IsStrainer κ ε p (fun i => α i t) (fun i => β i t) :=
  have h := eventually_isStrainer_of_lt_upperAngle hA hB hα hβ hα0 hβ0 hopp hc
  ⟨let ⟨_, ht⟩ := h.exists; ⟨_, _, ht⟩, h⟩

/-! ### Two lemmas on `1`-strainers (pp. 382–385) -/

/-- **Lemma 10.8.13** (p. 382) for curvature at least `0`: if `(a, b)` is a `(1, ε)`-strainer for
`p`, and `0 < |pq| < (ε / 4) min (|pa|, |pb|)`, then the comparison angles at `p` for `a`, `q` and
for `b`, `q` have a sum that differs from `π` by less than `ε`. -/
theorem lemma_10_8_13 [IsAlexandrov 0 X] {a b q : X} (h : π - ε < pointAngle 0 p a b) (hq : q ≠ p)
    (hd : dist p q < ε / 4 * min (dist p a) (dist p b)) :
    |pointAngle 0 p a q + pointAngle 0 p b q - π| < ε :=
  abs_pointAngle_add_sub_pi_lt h hq hd

/-- **Lemma 10.8.13**, last statement (p. 382), for curvature at least `0`: the angle between
shortest paths from `p` to `a` and to `q` is at least the comparison angle, and exceeds it by less
than `2 ε`. -/
theorem lemma_10_8_13_angle [IsAlexandrov 0 X] {a b q : X} (h : π - ε < pointAngle 0 p a b)
    (hq : q ≠ p) (hd : dist p q < ε / 4 * min (dist p a) (dist p b)) {α σ : ℝ → X}
    (hα : IsShortestOn α (Icc 0 (dist p a))) (hσ : IsShortestOn σ (Icc 0 (dist p q)))
    (hα0 : α 0 = p) (hσ0 : σ 0 = p) (hαa : α (dist p a) = a) (hσq : σ (dist p q) = q) :
    0 ≤ upperAngle α σ - pointAngle 0 p a q ∧ upperAngle α σ - pointAngle 0 p a q < 2 * ε := by
  have := IsAlexandrov.isGeodesicSpace (κ := 0) (X := X)
  have h0 := dist_pos.2 hq.symm
  have hε : 0 < ε := by linarith [compAngle_le_pi 0 (dist p a) (dist p b) (dist a b)]
  have hm : 0 < min (dist p a) (dist p b) :=
    (mul_pos_iff_of_pos_left (by positivity : 0 < ε / 4)).1 (h0.trans hd)
  obtain ⟨s, hs⟩ := IsGeodesicSpace.exists_isGeodesicSegment p b
  obtain ⟨β, hβ, hβ0, hβb, -⟩ := exists_isShortestOn hs
  have h1 := (abs_lt.1 (lemma_10_8_13 h hq hd)).1
  exact upperAngle_sub_pointAngle_lt h (by linarith)
    (dist_pos.1 (hm.trans_le (min_le_left _ _))).symm
    (dist_pos.1 (hm.trans_le (min_le_right _ _))).symm hq hα hβ hσ hα0 hβ0 hσ0 hαa hβb hσq

/-- **Lemma 10.8.13** near a point, for all curvature bounds `κ`: if `(a, b)` is a `(1,
ε)`-strainer for `p`, then the inequality of the lemma holds at every point `x` near `p` and for all
points `y ≠ x` near `p`. -/
theorem lemma_10_8_13_locally [IsAlexandrov κ X] {a b : X} (hε : ε ≤ π)
    (h : π - ε < pointAngle κ p a b) :
    ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U, x ≠ y → |pointAngle κ x a y + pointAngle κ x b y - π| < ε :=
  let ⟨_, hr, hr0⟩ :=
    ((eventually_abs_pointAngle_add_sub_pi_lt_of_lt hε h).and self_mem_nhdsWithin).exists
  ⟨_, Metric.ball_mem_nhds p (mem_Ioi.1 hr0), hr⟩

/-- **Formula (10.7)** (p. 384): in a plane triangle with the angle `θ` at `y` one has
`|xz| ≥ |xy| + |yz| sin (θ - π / 2)`. -/
theorem formula_10_7 (x y z : EuclideanSpace ℝ (Fin 2)) :
    dist x y + dist y z * sin (pointAngle 0 y x z - π / 2) ≤ dist x z := by
  rw [sin_sub_pi_div_two, dist_comm x y]
  linarith [sub_mul_cos_le_dist y x z]

/-- **Lemma 10.8.14** (p. 383) for curvature at least `0`: if `(a₁, b₁)` and `(a₂, b₂)` are `(1,
ε)`-strainers for `p` with `|a₂b₂| < (ε / 4) min (|pa₁|, |pb₁|)` and `||a₁a₂| - |a₁b₂|| < ε |a₂b₂|`,
then the two pairs form a `(2, ε)`-strainer for `p`. -/
theorem lemma_10_8_14 [IsAlexandrov 0 X] {a₁ b₁ a₂ b₂ : X} (h₁ : π - ε < pointAngle 0 p a₁ b₁)
    (h₂ : π - ε < pointAngle 0 p a₂ b₂)
    (hd : dist a₂ b₂ < ε / 4 * min (dist p a₁) (dist p b₁))
    (h : |dist a₁ a₂ - dist a₁ b₂| < ε * dist a₂ b₂) :
    IsStrainer 0 ε p ![a₁, a₂] ![b₁, b₂] :=
  isStrainer_pair_of_dist_lt h₁ h₂ hd h

/-- **Lemma 10.8.14** near a point, for all curvature bounds `κ` and `ε ≤ 1 / 20`: if `(a₁, b₁)` is
a `(1, ε)`-strainer for `p`, then the lemma holds at every point `x` near `p` and for all points
`a₂`, `b₂` near `p`. -/
theorem lemma_10_8_14_locally [IsAlexandrov κ X] {a₁ b₁ : X} (hε : ε ≤ 1 / 20)
    (h₁ : π - ε < pointAngle κ p a₁ b₁) : ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ a₂ ∈ U, ∀ b₂ ∈ U,
      π - ε < pointAngle κ x a₂ b₂ → |dist a₁ a₂ - dist a₁ b₂| < ε * dist a₂ b₂ →
        IsStrainer κ ε x ![a₁, a₂] ![b₁, b₂] := by
  have hε0 : 0 < ε := by linarith [compAngle_le_pi κ (dist p a₁) (dist p b₁) (dist a₁ b₁)]
  obtain ⟨r, hr, (hr0 : 0 < r)⟩ :=
    ((eventually_isCross hε0 hε h₁).and self_mem_nhdsWithin).exists
  refine ⟨_, inter_mem (Metric.ball_mem_nhds p hr0)
    ((isOpen_setOf_lt_pointAngle κ (π - ε) a₁ b₁).mem_nhds h₁), ?_⟩
  intro x hx a₂ ha b₂ hb h₂ hd
  have hc := hr x hx.1 a₂ ha.1 b₂ hb.1 h₂ (by
    rw [dist_comm a₂, dist_comm b₂]
    have := mul_nonneg hε0.le (dist_nonneg (x := a₂) (y := b₂))
    linarith)
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact hx.2
    · exact h₂
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hc
    · exact hc.symm
    · exact (hij rfl).elim

/-! ### Distance coordinates (pp. 385–388) -/

/-- The **distance coordinates** of a strainer (p. 385). -/
theorem distance_coordinates (a : Fin m → X) (x : X) (i : Fin m) :
    distCoord a x i = dist x (a i) := distCoord_apply a x i

/-- **Proposition 10.8.15** (p. 385): if `(a, b)` is an `m`-strainer for `p`, then `p` has a
neighbourhood `U` on which the distance coordinates are an open map to `ℝ^m`. -/
theorem proposition_10_8_15 [IsAlexandrov κ X] {a b : Fin m → X}
    (h : IsStrainer κ (1 / (100 * m)) p a b) :
    ∃ U ∈ 𝓝 p, IsOpen U ∧ ∀ V ⊆ U, IsOpen V → IsOpen (distCoord a '' V) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · refine ⟨univ, univ_mem, isOpen_univ, fun V _ _ => ?_⟩
    exact isOpen_discrete _
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨r, hr, (hr0 : 0 < r)⟩ := ((h.eventually_isOpen (by positivity) (by
    rw [Fintype.card_fin]; field_simp; norm_num)).and self_mem_nhdsWithin).exists
  exact ⟨_, Metric.ball_mem_nhds p hr0, Metric.isOpen_ball, hr⟩

/-- **Corollary 10.8.16** (p. 386): the strainer number is at most the Hausdorff dimension. -/
theorem corollary_10_8_16 (κ : ℝ) (X : Type*) [MetricSpace X] [IsAlexandrov κ X] :
    (strainerNumber κ X : ℝ≥0∞) ≤ dimH (univ : Set X) :=
  IsAlexandrov.strainerNumber_le_dimH X κ

/-- **Proposition 10.8.17** (improving a strainer, p. 387): if `p` is an `(m, ε)`-strained point
with `ε ≤ 1 / (100 m)`, then every neighbourhood of `p` contains an `(m, ε')`-strained point, for
every `ε' > 0`. -/
theorem proposition_10_8_17 [IsAlexandrov κ X] (h : IsStrained κ m ε p) (hε : ε ≤ 1 / (100 * m))
    {ε' : ℝ} (hε' : 0 < ε') {U : Set X} (hU : U ∈ 𝓝 p) : ∃ q ∈ U, IsStrained κ m ε' q :=
  IsStrainedPoint.improve (h.mono hε) hε' hU

/-- **Theorem 10.8.18** (p. 387): let `m` be the strainer number at `p`, and let `(a, b)` be an
`m`-strainer for `p`. Then the distance coordinates are a bi-Lipschitz homeomorphism from a
neighbourhood of `p` onto an open subset of `ℝ^m`. The Lipschitz constants of the map and of its
inverse are at most `√m` and `50 m`. -/
theorem theorem_10_8_18 [IsAlexandrov κ X] {a b : Fin m → X}
    (h : IsStrainer κ (1 / (100 * m)) p a b) (hm : localStrainerNumber κ p = m) :
    ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m)), p ∈ φ.source ∧ ⇑φ = distCoord a ∧
      ∀ x ∈ φ.source, ∀ y ∈ φ.source, dist (φ x) (φ y) ≤ √m * dist x y ∧
        dist x y ≤ 50 * m * dist (φ x) (φ y) := by
  have h1 : ∀ᶠ q in 𝓝 p, ¬ IsStrainedPoint κ (m + 1) q :=
    eventually_not_isStrainedPoint (by rw [hm]; exact_mod_cast Nat.lt_succ_self m)
  obtain ⟨r, ⟨φ, h2, h3, h4⟩, (hr : 0 < r)⟩ :=
    ((h.eventually_chart_of_fin h1).and self_mem_nhdsWithin).exists
  refine ⟨φ, by rw [h2]; exact Metric.mem_ball_self hr, h3, fun x hx y hy => ?_⟩
  have := biLipschitzOnWith_iff_dist.1 h4 x hx y hy
  exact ⟨by simpa using this.2, by simpa using this.1⟩

/-- **Theorem 10.8.18** (p. 387) with the constant `500 m` for the map and for its inverse. -/
theorem theorem_10_8_18_constant [IsAlexandrov κ X] {a b : Fin m → X}
    (h : IsStrainer κ (1 / (100 * m)) p a b) (hm : localStrainerNumber κ p = m) :
    ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m)), p ∈ φ.source ∧ ⇑φ = distCoord a ∧
      ∀ x ∈ φ.source, ∀ y ∈ φ.source, dist (φ x) (φ y) ≤ 500 * m * dist x y ∧
        dist x y ≤ 500 * m * dist (φ x) (φ y) := by
  obtain ⟨φ, h1, h2, h3⟩ := theorem_10_8_18 h hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hs : √(m : ℝ) ≤ 500 * m := by
    rcases m.eq_zero_or_pos with rfl | hm'
    · simp
    · have h5 : (1 : ℝ) ≤ m := by exact_mod_cast hm'
      rw [sqrt_le_left (by positivity)]
      nlinarith
  exact ⟨φ, h1, h2, fun x hx y hy => ⟨(h3 x hx y hy).1.trans (by gcongr),
    (h3 x hx y hy).2.trans (by gcongr; norm_num)⟩⟩

/-- **Remark 10.8.19** (p. 388): for every `m` and `η > 0` there is an `ε > 0`, which depends on no
space, such that the following holds. If `(a, b)` is an `(m, ε)`-strainer for `p`, and `m` is the
strainer number at `p`, then the distance coordinates are a homeomorphism from a neighbourhood of
`p` onto an open subset of `ℝ^m` that changes distances at most by the factor `1 + η`, and so does
its inverse. -/
theorem remark_10_8_19 (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ (κ : ℝ) (X : Type*) [MetricSpace X] [IsAlexandrov κ X] (p : X) (a b : Fin m → X),
      IsStrainer κ ε p a b → localStrainerNumber κ p = m →
        ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m)), p ∈ φ.source ∧
          ⇑φ = distCoord a ∧ ∀ x ∈ φ.source, ∀ y ∈ φ.source,
            dist (φ x) (φ y) ≤ (1 + η) * dist x y ∧ dist x y ≤ (1 + η) * dist (φ x) (φ y) := by
  have hm0 : (0 : ℝ) < m + 1 := by positivity
  refine ⟨min (1 / (24 * (m + 1))) (η / (100 * (m + 1) ^ 3)), by positivity, ?_⟩
  intro κ X _ _ p a b h hm
  set ε := min (1 / (24 * ((m : ℝ) + 1))) (η / (100 * (m + 1) ^ 3)) with hε
  have hε0 : 0 < ε := by positivity
  have h1 : ∀ᶠ q in 𝓝 p, ¬ IsStrainedPoint κ (m + 1) q :=
    eventually_not_isStrainedPoint (by rw [hm]; exact_mod_cast Nat.lt_succ_self m)
  have h2 : 24 * ((m : ℝ) + 1) * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (by field_simp)
  have h3 : 100 * ((m : ℝ) + 1) ^ 3 * ε ≤ η :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
  obtain ⟨r, ⟨φ, h4, h5, h6⟩, (hr : 0 < r)⟩ := ((h.eventually_chart_near_one hε0
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])).and self_mem_nhdsWithin).exists
  refine ⟨φ, by rw [h4]; exact Metric.mem_ball_self hr, h5, fun x hx y hy => ?_⟩
  have h7 := biLipschitzOnWith_iff_dist.1 h6 x hx y hy
  rw [Fintype.card_fin, Real.coe_toNNReal _ (by positivity)] at h7
  exact ⟨h7.2.trans (by gcongr), h7.1.trans (by gcongr)⟩

/-! ### Dimension and strainer number (pp. 388–390) -/

/-- **Corollary 10.8.20** (p. 388) and **Theorem 10.8.1** (p. 378): Alexandrov spaces of finite
Hausdorff dimension are locally compact, and bounded closed sets are compact. -/
theorem corollary_10_8_20 (κ : ℝ) (X : Type*) [MetricSpace X] [IsAlexandrov κ X]
    (h : dimH (univ : Set X) ≠ ⊤) : LocallyCompactSpace X ∧ ProperSpace X :=
  have := IsAlexandrov.properSpace_of_dimH_ne_top X κ h
  ⟨inferInstance, this⟩

/-- **Corollary 10.8.21** and **Exercise 10.8.22** (p. 389): the Hausdorff dimension of an
Alexandrov space is its strainer number. The space need not be locally compact. -/
theorem corollary_10_8_21 (κ : ℝ) (X : Type*) [MetricSpace X] [IsAlexandrov κ X] :
    dimH (univ : Set X) = strainerNumber κ X :=
  (IsAlexandrov.strainerNumber_eq_dimH X κ).symm

/-- **Corollary 10.8.21**, last part (p. 389), and **Theorem 10.8.2** (p. 378): the Hausdorff
dimension of an Alexandrov space is an integer or infinite. -/
theorem theorem_10_8_2 (κ : ℝ) (X : Type*) [MetricSpace X] [IsAlexandrov κ X] :
    dimH (univ : Set X) = ⊤ ∨ ∃ n : ℕ, dimH (univ : Set X) = n :=
  IsAlexandrov.exists_dimH_eq X κ

/-- The strainer number at every point is the Hausdorff dimension (p. 389, proof of Corollary
10.8.23). -/
theorem localStrainerNumber_eq_dimH [H : IsAlexandrov κ X] (x : X) :
    (localStrainerNumber κ x : ℝ≥0∞) = dimH (univ : Set X) :=
  H.localStrainerNumber_eq_dimH x

/-- **Corollary 10.8.23** (p. 389): in an `n`-dimensional Alexandrov space the set of `n`-strained
points is open and dense. It is an `n`-dimensional manifold: it has an atlas of charts with values
in `ℝⁿ`, it is a Hausdorff space, and its topology has a countable base. The charts are
bi-Lipschitz. -/
theorem corollary_10_8_23 [H : IsAlexandrov κ X] (hn : dimH (univ : Set X) = n) :
    IsOpen {p : X | IsStrainedPoint κ n p} ∧ Dense {p : X | IsStrainedPoint κ n p} ∧
      T2Space {p : X // IsStrainedPoint κ n p} ∧
      SecondCountableTopology {p : X // IsStrainedPoint κ n p} ∧
      ∃ c : ChartedSpace (EuclideanSpace ℝ (Fin n)) {p : X // IsStrainedPoint κ n p},
        ∀ φ ∈ c.atlas, ∀ x ∈ φ.source, ∀ y ∈ φ.source, dist (φ x) (φ y) ≤ √n * dist x y ∧
          dist x y ≤ 50 * n * dist (φ x) (φ y) := by
  have := IsAlexandrov.properSpace_of_dimH_ne_top X κ (by rw [hn]; exact ENNReal.natCast_ne_top n)
  have h1 : IsOpen {p : X | IsStrainedPoint κ n p} ∧ Dense {p : X | IsStrainedPoint κ n p} := by
    rcases n.eq_zero_or_pos with rfl | h0
    · have h2 : {p : X | IsStrainedPoint κ 0 p} = univ :=
        eq_univ_of_forall fun p => isStrained_zero _ _ _
      rw [h2]
      exact ⟨isOpen_univ, dense_univ⟩
    · have : (0 : ℝ) < n := by exact_mod_cast h0
      exact H.isOpen_and_dense_isStrained hn (by positivity)
  obtain ⟨c, hc⟩ := H.exists_chartedSpace κ hn
  refine ⟨h1.1, h1.2, inferInstance, inferInstance, c, fun φ hφ x hx y hy => ?_⟩
  have := biLipschitzOnWith_iff_dist.1 (hc φ hφ) x hx y hy
  exact ⟨by simpa using this.2, by simpa using this.1⟩

/-- **Theorem 10.8.3** (p. 378): an `n`-dimensional Alexandrov space contains an open dense set
which is an `n`-dimensional manifold, and an open dense set of points with a neighbourhood that is
bi-Lipschitz homeomorphic to an open subset of `ℝⁿ`. One set `S` has both properties. -/
theorem theorem_10_8_3 [IsAlexandrov κ X] (hn : dimH (univ : Set X) = n) :
    ∃ S : Set X, IsOpen S ∧ Dense S ∧
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) S) ∧
      ∀ p ∈ S, ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), p ∈ φ.source ∧
        ∃ L : ℝ, ∀ x ∈ φ.source, ∀ y ∈ φ.source,
          dist (φ x) (φ y) ≤ L * dist x y ∧ dist x y ≤ L * dist (φ x) (φ y) := by
  obtain ⟨h1, h2, -, -, c, -⟩ := corollary_10_8_23 (κ := κ) hn
  refine ⟨_, h1, h2, ⟨c⟩, fun p hp => ?_⟩
  obtain ⟨φ, h3, -, h4⟩ := IsAlexandrov.exists_chart hn hp univ_mem
  refine ⟨φ, h3, max √n (50 * n), fun x hx y hy => ?_⟩
  have h5 := biLipschitzOnWith_iff_dist.1 h4 x hx y hy
  exact ⟨(by simpa using h5.2 : _ ≤ √n * dist x y).trans (by gcongr; exact le_max_left _ _),
    (by simpa using h5.1 : _ ≤ 50 * (n : ℝ) * dist (φ x) (φ y)).trans
      (by gcongr; exact le_max_right _ _)⟩

/-- **Corollary 10.8.24** (p. 390): in an `n`-dimensional Alexandrov space the set of `(n,
ε)`-strained points is open and dense for every `ε > 0`. -/
theorem corollary_10_8_24 [H : IsAlexandrov κ X] (hn : dimH (univ : Set X) = n) (hε : 0 < ε) :
    IsOpen {p : X | IsStrained κ n ε p} ∧ Dense {p : X | IsStrained κ n ε p} :=
  H.isOpen_and_dense_isStrained hn hε

/-- The `n`-dimensional volume of balls in an `n`-dimensional Alexandrov space is positive and
finite, as used in Section 10.6.2 and stated for bounded spaces on p. 377. -/
theorem volume_ball_pos_and_finite [H : IsAlexandrov κ X] [MeasurableSpace X] [BorelSpace X]
    (hn : dimH (univ : Set X) = n) (p : X) {r : ℝ} (hr : 0 < r) :
    0 < μHE[n] (Metric.ball p r) ∧ μHE[n] (Metric.ball p r) < ∞ :=
  ⟨H.measure_ball_pos κ hn p hr, H.measure_ball_lt_top κ hn p r⟩

end MetricGeometry
