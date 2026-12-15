module

public import MetricReconstruction.GromovHausdorff
public import TopComb.MetricThickening.WeightMoves

@[expose] public section

/-!
# An example for Lemma A.3 of arXiv:1706.04876

Lemma A.3 states `d_GH(VR^m(X; ∞), VR^m(Y; ∞)) = d_GH(X, Y)`; the inequality `≤` is
`lemma_A_3_le`. For `X = {0, 1}` and `Y = {0, 1/3, 2/3, 1}` in `ℝ` the two sides differ:
`d_GH(X, Y) = 1/3`, while `d_GH(VR^m(X; ∞), VR^m(Y; ∞)) ≤ 1/4` (`lemma_A_3_example`).

* `d_GH(X, Y) = 1/3`: the correspondence pairing `0` with `0, 1/3` and `1` with `2/3, 1` has
  distortion `2/3`. Conversely, if a correspondence has distortion `< 2/3`, points of `Y` at
  distance at most `1/3` are paired with the same point of `X`, so all of `Y`, and hence both
  points of `X`, would be paired with one point.
* `d_GH(VR^m(X; ∞), VR^m(Y; ∞)) ≤ 1/4`: pair each law on `X` with every law on `Y` of the same
  mean `Σ λᵢ xᵢ`. Both distances are at least the difference of the means. A law on `Y` is
  determined by its distribution function `(F₀, F₁, F₂)` at `0, 1/3, 2/3`; moving mass between
  neighbours (`TopComb.FiniteProbability.dist_le_of_weights_eq`) through the componentwise
  minimum gives `W₁(μ, ν) ≤ Σ |Fₖ − Gₖ| / 3`, while the means differ by `|Σ (Fₖ − Gₖ)| / 3`, and
  for monotone `F`, `G` with values in `[0, 1]` the difference of the two is at most `1/2`. Laws on `X` are
  laws on `Y` by push-forward, so the distortion is at most `1/2`.
-/

noncomputable section

open TopComb Metric
open scoped ENNReal

namespace MetricReconstruction

/-- On any subset of `ℝ`, the means of two laws differ by at most their distance. -/
theorem abs_positionMean_sub_le_dist {S : Set ℝ} (μ ν : FiniteProbability S) :
    |positionMean μ - positionMean ν| ≤ dist μ ν := by
  have hlip : LipschitzWith 1 fun y : S => (y : ℝ) :=
    LipschitzWith.of_dist_le_mul fun x y => by simp [Subtype.dist_eq]
  exact abs_sub_le_iff.mpr ⟨FiniteProbability.linearExt_sub_le_dist hlip μ ν,
    by rw [dist_comm]; exact FiniteProbability.linearExt_sub_le_dist hlip ν μ⟩

/-- The space `X = {0, 1} ⊆ ℝ` of the example for Lemma A.3. -/
def lemmaA3X : Set ℝ := {0, 1}

/-- The space `Y = {0, 1/3, 2/3, 1} ⊆ ℝ` of the example for Lemma A.3. -/
def lemmaA3Y : Set ℝ := {0, 1 / 3, 2 / 3, 1}

namespace lemmaA3X

/-- The point `0` of `X`. -/
def p0 : lemmaA3X := ⟨0, by simp [lemmaA3X]⟩

/-- The point `1` of `X`. -/
def p1 : lemmaA3X := ⟨1, by simp [lemmaA3X]⟩

theorem val_cases (x : lemmaA3X) : (x : ℝ) = 0 ∨ (x : ℝ) = 1 := by
  simpa [lemmaA3X] using x.2

theorem p0_ne_p1 : p0 ≠ p1 := fun h => by
  have := congrArg Subtype.val h
  norm_num [p0, p1] at this

theorem dist_eq_one {x x' : lemmaA3X} (h : x ≠ x') : dist x x' = 1 := by
  rw [Subtype.dist_eq, Real.dist_eq]
  rcases val_cases x with hx | hx <;> rcases val_cases x' with hx' | hx'
  · exact absurd (Subtype.ext (hx.trans hx'.symm)) h
  · rw [hx, hx']; norm_num
  · rw [hx, hx']; norm_num
  · exact absurd (Subtype.ext (hx.trans hx'.symm)) h

end lemmaA3X

namespace lemmaA3Y

/-- The point `0` of `Y`. -/
def p0 : lemmaA3Y := ⟨0, by simp [lemmaA3Y]⟩

/-- The point `1/3` of `Y`. -/
def p1 : lemmaA3Y := ⟨1 / 3, by simp [lemmaA3Y]⟩

/-- The point `2/3` of `Y`. -/
def p2 : lemmaA3Y := ⟨2 / 3, by simp [lemmaA3Y]⟩

/-- The point `1` of `Y`. -/
def p3 : lemmaA3Y := ⟨1, by simp [lemmaA3Y]⟩

theorem val_cases (y : lemmaA3Y) :
    (y : ℝ) = 0 ∨ (y : ℝ) = 1 / 3 ∨ (y : ℝ) = 2 / 3 ∨ (y : ℝ) = 1 := by
  simpa [lemmaA3Y] using y.2

theorem cases (y : lemmaA3Y) : y = p0 ∨ y = p1 ∨ y = p2 ∨ y = p3 := by
  rcases val_cases y with h | h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))

theorem dist_p0_p1 : dist p0 p1 = 1 / 3 := by
  rw [Subtype.dist_eq, Real.dist_eq]; norm_num [p0, p1]

theorem dist_p1_p2 : dist p1 p2 = 1 / 3 := by
  rw [Subtype.dist_eq, Real.dist_eq]; norm_num [p1, p2]

theorem dist_p2_p3 : dist p2 p3 = 1 / 3 := by
  rw [Subtype.dist_eq, Real.dist_eq]; norm_num [p2, p3]

theorem p0_ne_p1 : p0 ≠ p1 := fun e => by norm_num [p0, p1, Subtype.ext_iff] at e
theorem p0_ne_p2 : p0 ≠ p2 := fun e => by norm_num [p0, p2, Subtype.ext_iff] at e
theorem p0_ne_p3 : p0 ≠ p3 := fun e => by norm_num [p0, p3, Subtype.ext_iff] at e
theorem p1_ne_p2 : p1 ≠ p2 := fun e => by norm_num [p1, p2, Subtype.ext_iff] at e
theorem p1_ne_p3 : p1 ≠ p3 := fun e => by norm_num [p1, p3, Subtype.ext_iff] at e
theorem p2_ne_p3 : p2 ≠ p3 := fun e => by norm_num [p2, p3, Subtype.ext_iff] at e

theorem val_mem_Icc (y : lemmaA3Y) : (y : ℝ) ∈ Set.Icc 0 1 := by
  rcases val_cases y with h | h | h | h <;> rw [h] <;> norm_num

/-- The inclusion `X ⊆ Y`. -/
def incl (x : lemmaA3X) : lemmaA3Y :=
  ⟨x, by rcases lemmaA3X.val_cases x with h | h <;> simp [lemmaA3Y, h]⟩

theorem isometry_incl : Isometry incl := Isometry.of_dist_eq fun _ _ => rfl

end lemmaA3Y

open lemmaA3Y

/-- The law on `Y` with distribution function `a, b, c` at `0, 1/3, 2/3`, that is, with masses
`a, b − a, c − b, 1 − c` at `0, 1/3, 2/3, 1`. -/
def cumLaw (a b c : ℝ) (h : 0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ 1) : FiniteProbability lemmaA3Y :=
  ⟨{ weights := Finsupp.single p0 a + Finsupp.single p1 (b - a) + Finsupp.single p2 (c - b) +
        Finsupp.single p3 (1 - c)
     nonneg := add_nonneg (add_nonneg (add_nonneg (Finsupp.single_nonneg.mpr h.1)
        (Finsupp.single_nonneg.mpr (by linarith))) (Finsupp.single_nonneg.mpr (by linarith)))
        (Finsupp.single_nonneg.mpr (by linarith))
     total := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
        simp only [Finsupp.sum_single_index]
        ring }⟩

theorem weights_cumLaw (a b c : ℝ) (h : 0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ 1) :
    (cumLaw a b c h).weights = Finsupp.single p0 a + Finsupp.single p1 (b - a) +
      Finsupp.single p2 (c - b) + Finsupp.single p3 (1 - c) := rfl

theorem positionMean_cumLaw (a b c : ℝ) (h : 0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ 1) :
    positionMean (cumLaw a b c h) = 1 - (a + b + c) / 3 := by
  rw [positionMean, FiniteProbability.linearExt, weights_cumLaw,
    Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  simp only [Finsupp.sum_single_index, zero_mul]
  simp only [p0, p1, p2, p3]
  ring

/-- Every law on `Y` is the law of its distribution function. -/
theorem exists_cumLaw (ν : FiniteProbability lemmaA3Y) :
    ∃ a b c h, ν = cumLaw a b c h := by
  classical
  have h01 := p0_ne_p1
  have h02 := p0_ne_p2
  have h03 := p0_ne_p3
  have h12 := p1_ne_p2
  have h13 := p1_ne_p3
  have h23 := p2_ne_p3
  have htot := ν.total
  rw [Finsupp.sum_of_support_subset ν.weights (s := {p0, p1, p2, p3})
    (fun y _ => by rcases cases y with rfl | rfl | rfl | rfl <;> simp) _ (fun _ _ => rfl)] at htot
  rw [Finset.sum_insert (by simp [h01, h02, h03]), Finset.sum_insert (by simp [h12, h13]),
    Finset.sum_insert (by simp [h23]), Finset.sum_singleton] at htot
  have n0 := ν.nonneg p0
  have n1 := ν.nonneg p1
  have n2 := ν.nonneg p2
  have n3 := ν.nonneg p3
  refine ⟨ν.weights p0, ν.weights p0 + ν.weights p1, ν.weights p0 + ν.weights p1 + ν.weights p2,
    ⟨n0, by linarith, by linarith, by linarith⟩, ?_⟩
  ext y
  rw [weights_cumLaw]
  rcases cases y with rfl | rfl | rfl | rfl <;>
    simp [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm,
      h23.symm]
  linarith

/-- Lowering the distribution function at `0` by `d` moves mass `d` from `0` to `1/3`. -/
theorem dist_cumLaw_move₀ {a b c a' : ℝ} (h : 0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ 1)
    (h' : 0 ≤ a' ∧ a' ≤ b ∧ b ≤ c ∧ c ≤ 1) (ha : a' ≤ a) :
    dist (cumLaw a b c h) (cumLaw a' b c h') ≤ (a - a') / 3 := by
  refine (FiniteProbability.dist_le_of_weights_eq (a := p0) (b := p1) (c := a - a') (by linarith)
    ?_ ?_).trans (by rw [dist_p0_p1]; linarith)
  · rw [weights_cumLaw]; simp [p0_ne_p1.symm, p0_ne_p2.symm, p0_ne_p3.symm]
    linarith [h'.1]
  · have e1 : Finsupp.single p0 a' = Finsupp.single p0 a - Finsupp.single p0 (a - a') := by
      rw [← Finsupp.single_sub]; congr 1; ring
    have e2 : Finsupp.single p1 (b - a') =
        Finsupp.single p1 (b - a) + Finsupp.single p1 (a - a') := by
      rw [← Finsupp.single_add]; congr 1; ring
    rw [weights_cumLaw, weights_cumLaw, e1, e2]
    abel

/-- Lowering the distribution function at `1/3` by `d` moves mass `d` from `1/3` to `2/3`. -/
theorem dist_cumLaw_move₁ {a b c b' : ℝ} (h : 0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ 1)
    (h' : 0 ≤ a ∧ a ≤ b' ∧ b' ≤ c ∧ c ≤ 1) (hb : b' ≤ b) :
    dist (cumLaw a b c h) (cumLaw a b' c h') ≤ (b - b') / 3 := by
  refine (FiniteProbability.dist_le_of_weights_eq (a := p1) (b := p2) (c := b - b') (by linarith)
    ?_ ?_).trans (by rw [dist_p1_p2]; linarith)
  · rw [weights_cumLaw]; simp [p0_ne_p1, p1_ne_p2.symm, p1_ne_p3.symm]
    linarith [h'.2.1]
  · have e1 : Finsupp.single p1 (b' - a) =
        Finsupp.single p1 (b - a) - Finsupp.single p1 (b - b') := by
      rw [← Finsupp.single_sub]; congr 1; ring
    have e2 : Finsupp.single p2 (c - b') =
        Finsupp.single p2 (c - b) + Finsupp.single p2 (b - b') := by
      rw [← Finsupp.single_add]; congr 1; ring
    rw [weights_cumLaw, weights_cumLaw, e1, e2]
    abel

/-- Lowering the distribution function at `2/3` by `d` moves mass `d` from `2/3` to `1`. -/
theorem dist_cumLaw_move₂ {a b c c' : ℝ} (h : 0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ 1)
    (h' : 0 ≤ a ∧ a ≤ b ∧ b ≤ c' ∧ c' ≤ 1) (hc : c' ≤ c) :
    dist (cumLaw a b c h) (cumLaw a b c' h') ≤ (c - c') / 3 := by
  refine (FiniteProbability.dist_le_of_weights_eq (a := p2) (b := p3) (c := c - c') (by linarith)
    ?_ ?_).trans (by rw [dist_p2_p3]; linarith)
  · rw [weights_cumLaw]; simp [p0_ne_p2, p1_ne_p2, p2_ne_p3.symm]
    linarith [h'.2.2.1]
  · have e1 : Finsupp.single p2 (c' - b) =
        Finsupp.single p2 (c - b) - Finsupp.single p2 (c - c') := by
      rw [← Finsupp.single_sub]; congr 1; ring
    have e2 : Finsupp.single p3 (1 - c') =
        Finsupp.single p3 (1 - c) + Finsupp.single p3 (c - c') := by
      rw [← Finsupp.single_add]; congr 1; ring
    rw [weights_cumLaw, weights_cumLaw, e1, e2]
    abel

/-- If one distribution function lies below the other, the distance is at most the area between
them. -/
theorem dist_cumLaw_le_of_le {a b c a' b' c' : ℝ} (h : 0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ 1)
    (h' : 0 ≤ a' ∧ a' ≤ b' ∧ b' ≤ c' ∧ c' ≤ 1) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) :
    dist (cumLaw a b c h) (cumLaw a' b' c' h') ≤ ((a - a') + (b - b') + (c - c')) / 3 := by
  have k1 : 0 ≤ a' ∧ a' ≤ b ∧ b ≤ c ∧ c ≤ 1 := ⟨h'.1, by linarith [h.2.1], h.2.2⟩
  have k2 : 0 ≤ a' ∧ a' ≤ b' ∧ b' ≤ c ∧ c ≤ 1 := ⟨h'.1, h'.2.1, by linarith [h.2.2.1], h.2.2.2⟩
  calc dist (cumLaw a b c h) (cumLaw a' b' c' h')
      ≤ dist (cumLaw a b c h) (cumLaw a' b c k1) + dist (cumLaw a' b c k1) (cumLaw a' b' c k2) +
          dist (cumLaw a' b' c k2) (cumLaw a' b' c' h') := dist_triangle4 _ _ _ _
    _ ≤ (a - a') / 3 + (b - b') / 3 + (c - c') / 3 := by
        gcongr
        · exact dist_cumLaw_move₀ h k1 ha
        · exact dist_cumLaw_move₁ k1 k2 hb
        · exact dist_cumLaw_move₂ k2 h' hc
    _ = _ := by ring

/-- `W₁(μ, ν) ≤ Σₖ |Fₖ − Gₖ| / 3` for the distribution functions `F`, `G` of two laws on `Y`. -/
theorem dist_cumLaw_le {a b c a' b' c' : ℝ} (h : 0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ 1)
    (h' : 0 ≤ a' ∧ a' ≤ b' ∧ b' ≤ c' ∧ c' ≤ 1) :
    dist (cumLaw a b c h) (cumLaw a' b' c' h') ≤ (|a - a'| + |b - b'| + |c - c'|) / 3 := by
  have hm : 0 ≤ min a a' ∧ min a a' ≤ min b b' ∧ min b b' ≤ min c c' ∧ min c c' ≤ 1 :=
    ⟨le_min h.1 h'.1, min_le_min h.2.1 h'.2.1, min_le_min h.2.2.1 h'.2.2.1,
      (min_le_left _ _).trans h.2.2.2⟩
  have e (x y : ℝ) : (x - min x y) + (y - min x y) = |x - y| := by
    rcases le_total x y with hxy | hxy
    · rw [min_eq_left hxy, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right hxy, abs_of_nonneg (by linarith)]; ring
  calc dist (cumLaw a b c h) (cumLaw a' b' c' h')
      ≤ dist (cumLaw a b c h) (cumLaw _ _ _ hm) + dist (cumLaw a' b' c' h') (cumLaw _ _ _ hm) :=
        dist_triangle_right _ _ _
    _ ≤ ((a - min a a') + (b - min b b') + (c - min c c')) / 3 +
          ((a' - min a a') + (b' - min b b') + (c' - min c c')) / 3 :=
        add_le_add (dist_cumLaw_le_of_le h hm (min_le_left _ _) (min_le_left _ _)
          (min_le_left _ _)) (dist_cumLaw_le_of_le h' hm (min_le_right _ _) (min_le_right _ _)
          (min_le_right _ _))
    _ = _ := by rw [← e a a', ← e b b', ← e c c']; ring

/-- On `Y`, the distance of two laws exceeds the difference of their means by at most `1/2`. -/
theorem dist_le_abs_positionMean_sub_add (ν ν' : FiniteProbability lemmaA3Y) :
    dist ν ν' ≤ |positionMean ν - positionMean ν'| + 1 / 2 := by
  obtain ⟨a, b, c, h, rfl⟩ := exists_cumLaw ν
  obtain ⟨a', b', c', h', rfl⟩ := exists_cumLaw ν'
  refine (dist_cumLaw_le h h').trans ?_
  rw [positionMean_cumLaw, positionMean_cumLaw]
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨h0', h1', h2', h3'⟩ := h'
  rcases abs_cases (a - a') with ⟨ea, sa⟩ | ⟨ea, sa⟩ <;>
    rcases abs_cases (b - b') with ⟨eb, sb⟩ | ⟨eb, sb⟩ <;>
    rcases abs_cases (c - c') with ⟨ec, sc⟩ | ⟨ec, sc⟩ <;>
    rcases abs_cases (1 - (a + b + c) / 3 - (1 - (a' + b' + c') / 3)) with ⟨em, sm⟩ | ⟨em, sm⟩ <;>
    rw [ea, eb, ec, em] <;> linarith

/-- The law `(1 − t) δ₀ + t δ₁` on `X` has mean `t`. -/
theorem positionMean_mix_lemmaA3X (t : unitInterval) :
    positionMean (FiniteProbability.mix t (FiniteProbability.dirac lemmaA3X.p0)
      (FiniteProbability.dirac lemmaA3X.p1)) = t := by
  rw [positionMean, FiniteProbability.linearExt_mix, FiniteProbability.linearExt_dirac,
    FiniteProbability.linearExt_dirac]
  change (1 - (t : ℝ)) * 0 + t * 1 = _
  ring

theorem positionMean_map_incl (μ : FiniteProbability lemmaA3X) :
    positionMean (FiniteProbability.map incl μ) = positionMean μ := by
  rw [positionMean, FiniteProbability.linearExt_map]
  rfl

/-- `d_GH(X, Y) = 1/3` for `X = {0, 1}` and `Y = {0, 1/3, 2/3, 1}`. -/
theorem correspondenceEGHDist_lemmaA3X_lemmaA3Y :
    correspondenceEGHDist lemmaA3X lemmaA3Y = ENNReal.ofReal (1 / 3) := by
  have hc : (2 / 3 : ℝ) / 2 = 1 / 3 := by norm_num
  rw [← hc]
  refine le_antisymm (correspondenceEGHDist_le_of_forall
    (R := {pq : lemmaA3X × lemmaA3Y |
      ((pq.1 : ℝ) = 0 ∧ (pq.2 : ℝ) ≤ 1 / 2) ∨ ((pq.1 : ℝ) = 1 ∧ 1 / 2 ≤ (pq.2 : ℝ))})
    ?_ ?_) (le_correspondenceEGHDist_of_forall fun R hR η hη => ?_)
  · constructor
    · intro x
      rcases lemmaA3X.val_cases x with h | h
      · exact ⟨p0, Or.inl ⟨h, by norm_num [p0]⟩⟩
      · exact ⟨p3, Or.inr ⟨h, by norm_num [p3]⟩⟩
    · intro y
      rcases le_total (y : ℝ) (1 / 2) with h | h
      · exact ⟨lemmaA3X.p0, Or.inl ⟨rfl, h⟩⟩
      · exact ⟨lemmaA3X.p1, Or.inr ⟨rfl, h⟩⟩
  · rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy'
    simp only [Set.mem_ofPred_eq] at hxy hxy'
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    rcases val_cases y with hy | hy | hy | hy <;> rcases val_cases y' with hy' | hy' | hy' | hy' <;>
      rcases hxy with ⟨hx, h⟩ | ⟨hx, h⟩ <;> rcases hxy' with ⟨hx', h'⟩ | ⟨hx', h'⟩ <;>
      rw [hx, hx', hy, hy'] <;> rw [hy] at h <;> rw [hy'] at h' <;> revert h h' <;> norm_num
  · by_contra hcon
    push Not at hcon
    have same : ∀ p ∈ R, ∀ q ∈ R, dist p.2 q.2 ≤ 1 / 3 → p.1 = q.1 := by
      intro p hp q hq hd
      by_contra hne
      have h := (abs_lt.mp (hcon p hp q hq)).2
      rw [lemmaA3X.dist_eq_one hne] at h
      linarith
    obtain ⟨x0, h0⟩ := hR.exists_left p0
    obtain ⟨x1, h1⟩ := hR.exists_left p1
    obtain ⟨x2, h2⟩ := hR.exists_left p2
    obtain ⟨x3, h3⟩ := hR.exists_left p3
    have e01 : x0 = x1 := same (x0, p0) h0 (x1, p1) h1 (by rw [dist_p0_p1])
    have e12 : x1 = x2 := same (x1, p1) h1 (x2, p2) h2 (by rw [dist_p1_p2])
    have e23 : x2 = x3 := same (x2, p2) h2 (x3, p3) h3 (by rw [dist_p2_p3])
    have key : ∀ x y, (x, y) ∈ R → x = x0 := by
      intro x y hxy
      have hz : ∀ (x' : lemmaA3X) (y' : lemmaA3Y), (x', y') ∈ R → y = y' → x = x' :=
        fun x' y' h' e => same (x, y) hxy (x', y') h' (by rw [e, dist_self]; norm_num)
      rcases cases y with rfl | rfl | rfl | rfl
      · exact hz x0 _ h0 rfl
      · exact (hz x1 _ h1 rfl).trans e01.symm
      · exact (hz x2 _ h2 rfl).trans (e01.trans e12).symm
      · exact (hz x3 _ h3 rfl).trans (e01.trans (e12.trans e23)).symm
    obtain ⟨u, hu⟩ := hR.exists_right lemmaA3X.p0
    obtain ⟨v, hv⟩ := hR.exists_right lemmaA3X.p1
    exact lemmaA3X.p0_ne_p1 ((key _ _ hu).trans (key _ _ hv).symm)

/-- `d_GH(VR^m(X; ∞), VR^m(Y; ∞)) ≤ 1/4` for `X = {0, 1}` and `Y = {0, 1/3, 2/3, 1}`: pair each
law on `X` with the laws on `Y` of the same mean. -/
theorem correspondenceEGHDist_finiteProbability_lemmaA3X_lemmaA3Y_le :
    correspondenceEGHDist (FiniteProbability lemmaA3X) (FiniteProbability lemmaA3Y) ≤
      ENNReal.ofReal (1 / 4) := by
  have hc : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
  rw [← hc]
  refine correspondenceEGHDist_le_of_forall
    (R := {pq : FiniteProbability lemmaA3X × FiniteProbability lemmaA3Y |
      positionMean pq.1 = positionMean pq.2}) ⟨fun μ => ?_, fun ν => ?_⟩ ?_
  · exact ⟨FiniteProbability.map incl μ, (positionMean_map_incl μ).symm⟩
  · have h0 : 0 ≤ positionMean ν := by
      rw [positionMean, ← FiniteProbability.linearExt_const 0 ν]
      exact FiniteProbability.linearExt_mono ν fun y _ => (val_mem_Icc y).1
    have h1 : positionMean ν ≤ 1 := by
      rw [positionMean, ← FiniteProbability.linearExt_const 1 ν]
      exact FiniteProbability.linearExt_mono ν fun y _ => (val_mem_Icc y).2
    exact ⟨_, positionMean_mix_lemmaA3X ⟨positionMean ν, h0, h1⟩⟩
  · rintro ⟨μ, ν⟩ hμν ⟨μ', ν'⟩ hμν'
    simp only [Set.mem_ofPred_eq] at hμν hμν'
    have hX : dist μ μ' ≤ |positionMean μ - positionMean μ'| + 1 / 2 := by
      rw [← (FiniteProbability.isometry_map incl isometry_incl).dist_eq μ μ',
        ← positionMean_map_incl μ, ← positionMean_map_incl μ']
      exact dist_le_abs_positionMean_sub_add _ _
    have hY := dist_le_abs_positionMean_sub_add ν ν'
    have lX := abs_positionMean_sub_le_dist μ μ'
    have lY := abs_positionMean_sub_le_dist ν ν'
    rw [hμν, hμν'] at hX lX
    dsimp only
    rw [abs_le]
    constructor <;> linarith

/-- **Example for Lemma A.3** of arXiv:1706.04876: for `X = {0, 1}` and `Y = {0, 1/3, 2/3, 1}` in
`ℝ`, `d_GH(X, Y) = 1/3` and `d_GH(VR^m(X; ∞), VR^m(Y; ∞)) ≤ 1/4`. -/
theorem lemma_A_3_example :
    correspondenceEGHDist lemmaA3X lemmaA3Y = ENNReal.ofReal (1 / 3) ∧
      correspondenceEGHDist (FiniteProbability lemmaA3X) (FiniteProbability lemmaA3Y) ≤
        ENNReal.ofReal (1 / 4) :=
  ⟨correspondenceEGHDist_lemmaA3X_lemmaA3Y,
    correspondenceEGHDist_finiteProbability_lemmaA3X_lemmaA3Y_le⟩

/-- For `X = {0, 1}` and `Y = {0, 1/3, 2/3, 1}`,
`d_GH(VR^m(X; ∞), VR^m(Y; ∞)) < d_GH(X, Y)`. -/
theorem lemma_A_3_example_lt :
    correspondenceEGHDist (FiniteProbability lemmaA3X) (FiniteProbability lemmaA3Y) <
      correspondenceEGHDist lemmaA3X lemmaA3Y := by
  rw [correspondenceEGHDist_lemmaA3X_lemmaA3Y]
  exact correspondenceEGHDist_finiteProbability_lemmaA3X_lemmaA3Y_le.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))

/-- The inequality `d_GH(X, Y) ≤ d_GH(VR^m(X; ∞), VR^m(Y; ∞))` does not hold for all pairs of
metric spaces. -/
theorem not_forall_correspondenceEGHDist_le_finiteProbability :
    ¬ ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y],
      correspondenceEGHDist X Y ≤
        correspondenceEGHDist (FiniteProbability X) (FiniteProbability Y) :=
  fun h => (h lemmaA3X lemmaA3Y).not_gt lemma_A_3_example_lt

end MetricReconstruction
