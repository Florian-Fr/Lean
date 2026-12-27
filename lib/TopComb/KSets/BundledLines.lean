module

public import TopComb.KSets.LinePerturbation
import TopComb.KSets.ParallelCopies

/-!
# Bundles with auxiliary lines near a vertex of the middle level

The lines `l i` of an arrangement in general position are divided into tight and wide lines. For
small `ε > 0` every line is replaced by a bundle of `a` parallel lines, with the distance `ε ^ 2`
for the tight lines and `ε` for the wide lines, and by `D` pairs of auxiliary lines. For some of the
vertices in which a tight line `l i` meets a wide line `l j`, one of the pairs that belong to `l i`
is assigned to the vertex. Its two lines are nearly parallel to `l i`. Near the vertex the first of
them passes diagonally through the grid of the two bundles, from one side of the bundle of `l i` to
the other, and the second one crosses the bundle of `l i` in the opposite direction, outside of the
grid. Away from the vertex the two lines are on different sides of the bundle of `l i`. The other
pairs are parallel to `l i`, on different sides of the bundle. So every line is replaced by
`a + 2 D` lines, which contribute to the balance of a point that is not close to the line like
`a + 2 D` copies of the line.

The coordinates near the vertex over the abscissa `x₀` are `K` and `H`, where the point `(x, y)` has
`(a_j - a_i) (x - x₀) = ε K` and lies by `ε ^ 2 H` above `l i`, and therefore by `ε (ε H - K)` above
`l j`. The first auxiliary line is `K - H + a - 1 / 2 = 0`.

## Main definitions

* `TopComb.KSets.bundleGap b ε`: the distance of the lines in a bundle.
* `TopComb.KSets.bundledLines l T g a ε`: the lines that replace the lines `l i`.

## Main results

* `TopComb.KSets.eventually_lineBalance_bundledLines`: the balance of a point near a vertex.
* `TopComb.KSets.eventually_isMiddleVertex_wide`, `TopComb.KSets.eventually_isMiddleVertex_tight`:
  **the first auxiliary line meets each of the `2 a` lines of the two bundles in the middle level**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.2.
* G. Tóth, *Point sets with many k-sets*, Discrete Comput. Geom. 26 (2001), 187–194.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace TopComb.KSets

variable {ι : Type*} {l : ι → ℝ × ℝ} {T : ι → Bool} {D a : ℕ} {g : ι → Fin D → Option ι}
  {i j k : ι} {ε x : ℝ}

/-- The distance of the lines in a bundle: `ε ^ 2` for the tight lines and `ε` for the others. -/
def bundleGap (b : Bool) (ε : ℝ) : ℝ := if b then ε ^ 2 else ε

theorem bundleGap_pos (b : Bool) (hε : 0 < ε) : 0 < bundleGap b ε := by
  cases b
  · exact hε
  · exact pow_pos hε 2

/-- **Bundles with auxiliary lines.** The line `l i` is replaced by `a` parallel lines, with the
distance `ε ^ 2` if `T i` is true and `ε` otherwise, and by `D` pairs of lines. If `g i q = some j`,
then the pair with the index `q` belongs to the common point of `l i` and `l j`; its lines have the
slopes `a_i ± ε (a_j - a_i)`. If `g i q = none`, then the two lines are parallel to `l i`. -/
def bundledLines (l : ι → ℝ × ℝ) (T : ι → Bool) (g : ι → Fin D → Option ι) (a : ℕ) (ε : ℝ) :
    ι × (Fin a ⊕ Fin D × Bool) → ℝ × ℝ
  | (i, .inl s) => ((l i).1, (l i).2 + bundleGap (T i) ε * (s : ℕ))
  | (i, .inr (q, b)) => (g i q).elim
      ((l i).1, (l i).2 + bundleGap (T i) ε * ((if b then 1 else -1) * (2 * a)))
      fun j => ((l i).1 + (if b then 1 else -1) * (ε * ((l j).1 - (l i).1)),
        (l i).2 - (if b then 1 else -1) * (ε * ((l j).1 - (l i).1)) * crossingAbscissa (l i) (l j) +
          ε ^ 2 * (a - if b then 1 / 2 else 0))

/-! ### Heights -/

theorem lineHeight_bundledLines_inl (i : ι) (s : Fin a) (ε x : ℝ) :
    lineHeight (bundledLines l T g a ε (i, .inl s)) x =
      lineHeight (l i) x + bundleGap (T i) ε * (s : ℕ) := by
  simp only [bundledLines, lineHeight]
  ring

theorem lineHeight_bundledLines_none {q : Fin D} (h : g i q = none) (b : Bool) (ε x : ℝ) :
    lineHeight (bundledLines l T g a ε (i, .inr (q, b))) x =
      lineHeight (l i) x + bundleGap (T i) ε * ((if b then 1 else -1) * (2 * a)) := by
  simp only [bundledLines, h, Option.elim_none, lineHeight]
  ring

theorem lineHeight_bundledLines_some {q : Fin D} (h : g i q = some j) (b : Bool) (ε x : ℝ) :
    lineHeight (bundledLines l T g a ε (i, .inr (q, b))) x = lineHeight (l i) x +
      (if b then 1 else -1) * (ε * (((l j).1 - (l i).1) * (x - crossingAbscissa (l i) (l j)))) +
        ε ^ 2 * (a - if b then 1 / 2 else 0) := by
  simp only [bundledLines, h, Option.elim_some, lineHeight]
  ring

/-- The lines of the bundles converge to the lines that they replace. -/
theorem tendsto_bundledLines (l : ι → ℝ × ℝ) (T : ι → Bool) (g : ι → Fin D → Option ι) (a : ℕ)
    (t : ι × (Fin a ⊕ Fin D × Bool)) :
    Tendsto (fun ε => bundledLines l T g a ε t) (𝓝[>] 0) (𝓝 (l t.1)) := by
  have hgap : ∀ b, Continuous (bundleGap b) := fun b => by
    cases b
    · exact continuous_id
    · exact continuous_pow 2
  have hgap0 : ∀ b, bundleGap b 0 = 0 := fun b => by cases b <;> simp [bundleGap]
  have h : Continuous (fun ε => bundledLines l T g a ε t) ∧ bundledLines l T g a 0 t = l t.1 := by
    obtain ⟨i, s | ⟨q, b⟩⟩ := t
    · have := hgap (T i)
      simp only [bundledLines]
      exact ⟨by fun_prop, by simp [hgap0]⟩
    · have := hgap (T i)
      rcases hq : g i q with _ | j
      · simp only [bundledLines, hq, Option.elim_none]
        exact ⟨by fun_prop, by simp [hgap0]⟩
      · simp only [bundledLines, hq, Option.elim_some]
        exact ⟨by fun_prop, by simp⟩
  have h1 := h.1.tendsto 0
  rw [h.2] at h1
  exact h1.mono_left nhdsWithin_le_nhds

/-! ### Pairs of auxiliary lines away from their vertex -/

/-- **A pair of auxiliary lines away from its vertex**: near a point of `l i`, in the distance of
the order of the width of the bundle, the two lines of a pair are on different sides, if the pair
is parallel to `l i` or belongs to a different point. -/
private theorem eventually_opposite {q : Fin D} {X R : ℝ → ℝ} {x₀ r : ℝ}
    (hX : Tendsto X (𝓝[>] 0) (𝓝 x₀)) (hR : Tendsto R (𝓝[>] 0) (𝓝 r)) (hr : |r| < 2 * a)
    (hq : ∀ m, g k q = some m → T k = true ∧ (l k).1 ≠ (l m).1 ∧
      crossingAbscissa (l k) (l m) ≠ x₀) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y, y = lineHeight (l k) (X ε) + bundleGap (T k) ε * R ε →
      (∑ b, (SignType.sign (lineHeight (bundledLines l T g a ε (k, .inr (q, b))) (X ε) - y) : ℤ)) =
        0 ∧ ∀ b, lineHeight (bundledLines l T g a ε (k, .inr (q, b))) (X ε) ≠ y := by
  have hr' := abs_lt.1 hr
  -- it is enough to have two factors with different signs
  have key : ∀ {ε y c u v : ℝ}, 0 < c → u * v < 0 →
      lineHeight (bundledLines l T g a ε (k, .inr (q, true))) (X ε) - y = c * u →
      lineHeight (bundledLines l T g a ε (k, .inr (q, false))) (X ε) - y = c * v →
      (∑ b, (SignType.sign (lineHeight (bundledLines l T g a ε (k, .inr (q, b))) (X ε) - y) : ℤ)) =
        0 ∧ ∀ b, lineHeight (bundledLines l T g a ε (k, .inr (q, b))) (X ε) ≠ y := by
    intro ε y c u v hc huv h1 h2
    have hu : u ≠ 0 := left_ne_zero_of_mul huv.ne
    have hv : v ≠ 0 := right_ne_zero_of_mul huv.ne
    refine ⟨?_, fun b => sub_ne_zero.1 ?_⟩
    · rw [Fintype.sum_bool, h1, h2, sign_mul, sign_mul, sign_pos hc, one_mul, one_mul]
      rcases mul_neg_iff.1 huv with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp [sign_pos, sign_neg, h3, h4]
    · cases b
      · rw [h2]
        exact mul_ne_zero hc.ne' hv
      · rw [h1]
        exact mul_ne_zero hc.ne' hu
  rcases h : g k q with _ | m
  · filter_upwards [hR.eventually (lt_mem_nhds hr'.1), hR.eventually (gt_mem_nhds hr'.2),
      self_mem_nhdsWithin] with ε h1 h2 hε y hy
    refine key (bundleGap_pos (T k) hε) (u := 2 * a - R ε) (v := -(2 * a) - R ε)
      (mul_neg_of_pos_of_neg (by linarith) (by linarith)) ?_ ?_
    · rw [lineHeight_bundledLines_none h, hy, ite_eq_left rfl]
      ring
    · rw [lineHeight_bundledLines_none h, hy, ite_eq_right (by simp)]
      ring
  · obtain ⟨hT, h1, h2⟩ := hq m h
    set w := ((l m).1 - (l k).1) * (x₀ - crossingAbscissa (l k) (l m)) with hw
    have hw0 : w ≠ 0 := mul_ne_zero (sub_ne_zero.2 h1.symm) (sub_ne_zero.2 h2.symm)
    have hε0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun ε => ((l m).1 - (l k).1) * (X ε - crossingAbscissa (l k) (l m)))
        (𝓝[>] 0) (𝓝 w) := (hX.sub_const _).const_mul _
    have h4 := (h3.add (hε0.mul (hR.const_sub ((a : ℝ) - 1 / 2)))).mul
      (h3.neg.add (hε0.mul (hR.const_sub (a : ℝ))))
    rw [zero_mul, zero_mul, add_zero, add_zero] at h4
    have h5 : w * -w < 0 := by
      have := mul_self_pos.2 hw0
      linarith
    filter_upwards [h4.eventually (gt_mem_nhds h5), self_mem_nhdsWithin] with ε h6 hε y hy
    have hε : 0 < ε := hε
    refine key hε h6 ?_ ?_
    · rw [lineHeight_bundledLines_some h, hy, hT, ite_eq_left rfl, ite_eq_left rfl, bundleGap,
        ite_eq_left rfl]
      ring
    · rw [lineHeight_bundledLines_some h, hy, hT, ite_eq_right (by simp), ite_eq_right (by simp),
        bundleGap, ite_eq_left rfl]
      ring

/-! ### The balance near a vertex -/

variable [Fintype ι]

/-- **The balance of a point near a vertex.** Let the tight line `l i` and the wide line `l j` meet
in the middle level over the abscissa `x₀`, and let the pair `q` be assigned to this vertex. The
point with the coordinates `K` and `H` has the balance of the lines `0, …, a - 1` with respect to
`H`, plus the same for `ε H - K`, plus the contributions of the two lines of the pair `q`, where the
second line is above the point. The lines through the point are among the lines of the two bundles
and the first line of the pair. -/
theorem eventually_lineBalance_bundledLines (hl : LinesInGeneralPosition l)
    (h : MeetInMiddle l i j) (hi : T i = true) (hj : T j = false)
    (hg : ∀ k q m, g k q = some m → T k = true ∧ MeetInMiddle l k m) {q : Fin D}
    (hq : g i q = some j) (hq' : ∀ q', g i q' = some j → q' = q) {K H : ℝ → ℝ} {κ η : ℝ}
    (hK : Tendsto K (𝓝[>] 0) (𝓝 κ)) (hH : Tendsto H (𝓝[>] 0) (𝓝 η)) (hκ : |κ| < 2 * a)
    (hη : |η| < 2 * a) (hpos : κ + η < a) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x y,
      x = crossingAbscissa (l i) (l j) + ε * K ε / ((l j).1 - (l i).1) →
      y = lineHeight (l i) x + ε ^ 2 * H ε →
      lineBalance (bundledLines l T g a ε) x y =
        ∑ s : Fin a, (SignType.sign (((s : ℕ) : ℝ) - H ε) : ℤ) +
        ∑ s : Fin a, (SignType.sign (((s : ℕ) : ℝ) - (ε * H ε - K ε)) : ℤ) +
          (SignType.sign (K ε + (a - 1 / 2) - H ε) : ℤ) + 1 ∧
      ∀ t, lineHeight (bundledLines l T g a ε t) x = y →
        (∃ s : Fin a, t = (i, .inl s) ∧ ((s : ℕ) : ℝ) = H ε) ∨
        (∃ s : Fin a, t = (j, .inl s) ∧ ((s : ℕ) : ℝ) = ε * H ε - K ε) ∨
          t = (i, .inr (q, true)) := by
  classical
  set x₀ := crossingAbscissa (l i) (l j) with hx₀
  set σ := (l j).1 - (l i).1 with hσ
  have hσ0 : σ ≠ 0 := sub_ne_zero.2 h.1.symm
  have h1 : lineHeight (l i) x₀ = lineHeight (l j) x₀ := (lineHeight_eq_iff h.1).2 rfl
  have h2 := (meetInMiddle_iff h.1).1 h
  have hε0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  let X : ℝ → ℝ := fun ε => x₀ + ε * K ε / σ
  have hX : Tendsto X (𝓝[>] 0) (𝓝 x₀) := by
    have h3 := ((hε0.mul hK).div_const σ).const_add x₀
    rwa [zero_mul, zero_div, add_zero] at h3
  let Y : ℝ → ℝ := fun ε => lineHeight (l i) (X ε) + ε ^ 2 * H ε
  have hY : Tendsto Y (𝓝[>] 0) (𝓝 (lineHeight (l i) x₀)) := by
    have h3 := (tendsto_lineHeight (tendsto_const_nhds (x := l i)) hX).add ((hε0.pow 2).mul hH)
    rwa [zero_pow two_ne_zero, zero_mul, add_zero] at h3
  have hYj : ∀ ε, Y ε = lineHeight (l j) (X ε) + ε * (ε * H ε - K ε) := fun ε => by
    have h3 : σ * (X ε - x₀) = ε * K ε := by
      change σ * (x₀ + ε * K ε / σ - x₀) = _
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hσ0]
    change lineHeight (l i) (X ε) + _ = _
    simp only [lineHeight] at h1 ⊢
    linear_combination -h3 + h1
  have hN : ∀ k : ι, #{t : ι × (Fin a ⊕ Fin D × Bool) | t.1 = k} = a + D * 2 := fun k => by
    have : ({t : ι × (Fin a ⊕ Fin D × Bool) | t.1 = k} : Finset _) = {k} ×ˢ univ := by
      ext ⟨k', s⟩
      simp [-univ_product_univ, eq_comm]
    rw [this, card_product, card_singleton, card_univ, one_mul, Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
  have hoff : ∀ k, lineHeight (l k) x₀ = lineHeight (l i) x₀ → k = i ∨ k = j := fun k hk => by
    by_contra! hne
    exact hl.2 i j k h.ne hne.1.symm hne.2.symm x₀ h1 hk.symm
  have hfil : ({t : ι × (Fin a ⊕ Fin D × Bool) | lineHeight (l t.1) x₀ = lineHeight (l i) x₀} :
      Finset _) = {i, j} ×ˢ univ := by
    ext t
    simp only [mem_filter_univ, mem_product, mem_insert, mem_singleton, mem_univ, and_true]
    refine ⟨hoff t.1, ?_⟩
    rintro (h | h)
    exacts [by rw [h], by rw [h, h1]]
  -- lines that do not pass near the vertex
  have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t : ι × (Fin a ⊕ Fin D × Bool), t.1 ≠ i → t.1 ≠ j →
      lineHeight (bundledLines l T g a ε t) (X ε) ≠ Y ε := by
    refine eventually_all.2 fun t => ?_
    by_cases ht : t.1 = i ∨ t.1 = j
    · exact .of_forall fun _ h h' => (ht.elim h h').elim
    · have h4 := (tendsto_lineHeight (tendsto_bundledLines l T g a t) hX).sub hY
      filter_upwards [h4.eventually_ne (sub_ne_zero.2 (mt (hoff t.1) ht))] with ε hε _ _
      exact sub_ne_zero.1 hε
  -- the other pairs of `l i`
  have h4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q', q' ≠ q → (∑ b, (SignType.sign
      (lineHeight (bundledLines l T g a ε (i, .inr (q', b))) (X ε) - Y ε) : ℤ)) = 0 ∧
        ∀ b, lineHeight (bundledLines l T g a ε (i, .inr (q', b))) (X ε) ≠ Y ε := by
    refine eventually_all.2 fun q' => ?_
    by_cases hqq : q' = q
    · exact .of_forall fun _ h => absurd hqq h
    have hcr : ∀ m, g i q' = some m → T i = true ∧ (l i).1 ≠ (l m).1 ∧
        crossingAbscissa (l i) (l m) ≠ x₀ := fun m hm => by
      refine ⟨hi, (hg i q' m hm).2.1, fun h5 => ?_⟩
      have hmj : m ≠ j := fun h => hqq (hq' q' (h ▸ hm))
      have h6 := (lineHeight_eq_iff (hg i q' m hm).2.1).2 h5.symm
      exact (hoff m h6.symm).elim (hg i q' m hm).2.ne.symm hmj
    filter_upwards [eventually_opposite (l := l) (T := T) (g := g) (k := i) (q := q') hX hH hη
      hcr] with ε hε _
    exact hε _ (by rw [hi]; rfl)
  -- the pairs of `l j`
  have h5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q', (∑ b, (SignType.sign
      (lineHeight (bundledLines l T g a ε (j, .inr (q', b))) (X ε) - Y ε) : ℤ)) = 0 ∧
        ∀ b, lineHeight (bundledLines l T g a ε (j, .inr (q', b))) (X ε) ≠ Y ε := by
    refine eventually_all.2 fun q' => ?_
    have h6 := (hε0.mul hH).sub hK
    rw [zero_mul, zero_sub] at h6
    filter_upwards [eventually_opposite (l := l) (T := T) (g := g) (k := j) (q := q') hX h6
      (by rwa [abs_neg]) fun m hm => absurd (hg j q' m hm).1 (by simp [hj])] with ε hε
    exact hε _ (by rw [hYj, hj]; rfl)
  -- the second line of the pair `q`
  have h6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a - K ε - H ε := by
    have h7 := (hK.const_sub (a : ℝ)).sub hH
    exact h7.eventually (lt_mem_nhds (by linarith))
  filter_upwards [eventually_lineBalance_eq_sum hN (tendsto_bundledLines l T g a) hX hY h2, h3, h4,
    h5, h6, self_mem_nhdsWithin] with ε h2 h3 h4 h5 h6 hε x y hx hy
  have hε : 0 < ε := hε
  obtain rfl : x = X ε := hx
  obtain rfl : y = Y ε := hy
  have hσX : σ * (X ε - x₀) = ε * K ε := by
    change σ * (x₀ + ε * K ε / σ - x₀) = _
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hσ0]
  have hbi : ∀ s : Fin a, lineHeight (bundledLines l T g a ε (i, .inl s)) (X ε) - Y ε =
      ε ^ 2 * ((s : ℕ) - H ε) := fun s => by
    rw [lineHeight_bundledLines_inl, hi]
    change _ + ε ^ 2 * _ - (_ + _) = _
    ring
  have hbj : ∀ s : Fin a, lineHeight (bundledLines l T g a ε (j, .inl s)) (X ε) - Y ε =
      ε * ((s : ℕ) - (ε * H ε - K ε)) := fun s => by
    rw [lineHeight_bundledLines_inl, hj, hYj]
    change _ + ε * _ - (_ + _) = _
    ring
  have hμ : lineHeight (bundledLines l T g a ε (i, .inr (q, true))) (X ε) - Y ε =
      ε ^ 2 * (K ε + (a - 1 / 2) - H ε) := by
    rw [lineHeight_bundledLines_some hq, ← hx₀, ← hσ, hσX, ite_eq_left rfl, ite_eq_left rfl]
    change _ + _ + _ - (_ + _) = _
    ring
  have hν : lineHeight (bundledLines l T g a ε (i, .inr (q, false))) (X ε) - Y ε =
      ε ^ 2 * (a - K ε - H ε) := by
    rw [lineHeight_bundledLines_some hq, ← hx₀, ← hσ, hσX, ite_eq_right (by simp),
      ite_eq_right (by simp)]
    change _ + _ + _ - (_ + _) = _
    ring
  have hν0 : 0 < ε ^ 2 * (a - K ε - H ε) := mul_pos (pow_pos hε 2) h6
  constructor
  · rw [h2, hfil, sum_product, sum_pair h.ne]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [sum_eq_zero fun q' _ => (h5 q').1, add_zero,
      sum_eq_single q (fun q' _ hq' => (h4 q' hq').1) fun h => absurd (mem_univ _) h,
      Fintype.sum_bool, hμ, hν, sign_pos hν0]
    simp only [hbi, hbj, sign_mul, sign_pos (pow_pos hε 2), sign_pos hε, one_mul, SignType.coe_one]
    ring
  · rintro ⟨k, s | ⟨q', b⟩⟩ ht
    · by_cases hki : k = i
      · subst hki
        refine .inl ⟨s, rfl, ?_⟩
        have h7 := hbi s
        rw [ht, sub_self, zero_eq_mul, or_iff_right (pow_pos hε 2).ne'] at h7
        exact sub_eq_zero.1 h7
      by_cases hkj : k = j
      · subst hkj
        refine .inr (.inl ⟨s, rfl, ?_⟩)
        have h7 := hbj s
        rw [ht, sub_self, zero_eq_mul, or_iff_right hε.ne'] at h7
        exact sub_eq_zero.1 h7
      exact absurd ht (h3 _ hki hkj)
    · by_cases hki : k = i
      · subst hki
        by_cases hqq : q' = q
        · subst hqq
          cases b
          · rw [ht, sub_self] at hν
            exact absurd hν hν0.ne
          · exact .inr (.inr rfl)
        · exact absurd ht ((h4 q' hqq).2 b)
      by_cases hkj : k = j
      · subst hkj
        exact absurd ht ((h5 q').2 b)
      exact absurd ht (h3 _ hki hkj)

/-! ### The vertices on the first auxiliary line -/

/-- **The first auxiliary line and the bundle of the wide line** `l j`: for small `ε > 0` they meet
in simple vertices of the middle level. -/
theorem eventually_isMiddleVertex_wide (hl : LinesInGeneralPosition l)
    (h : MeetInMiddle l i j) (hi : T i = true) (hj : T j = false)
    (hg : ∀ k q m, g k q = some m → T k = true ∧ MeetInMiddle l k m) {q : Fin D}
    (hq : g i q = some j) (hq' : ∀ q', g i q' = some j → q' = q) (t : Fin a) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsMiddleVertex (bundledLines l T g a ε) (i, .inr (q, true)) (j, .inl t) := by
  have hε0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hta : ((t : ℕ) : ℝ) + 1 ≤ a := by exact_mod_cast t.2
  have ht0 : (0 : ℝ) ≤ (t : ℕ) := Nat.cast_nonneg _
  let K : ℝ → ℝ := fun ε => (ε * (a - 1 / 2) - (t : ℕ)) / (1 - ε)
  let H : ℝ → ℝ := fun ε => (a - 1 / 2 - (t : ℕ)) / (1 - ε)
  have h1 : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝 1) := by simpa using hε0.const_sub 1
  have hK : Tendsto K (𝓝[>] 0) (𝓝 (-(t : ℕ))) := by
    have h2 := ((hε0.mul_const ((a : ℝ) - 1 / 2)).sub_const ((t : ℕ) : ℝ)).div h1 one_ne_zero
    rwa [zero_mul, zero_sub, div_one] at h2
  have hH : Tendsto H (𝓝[>] 0) (𝓝 (a - 1 / 2 - (t : ℕ))) := by
    have h2 := (tendsto_const_nhds (x := (a : ℝ) - 1 / 2 - (t : ℕ))).div h1 one_ne_zero
    rwa [div_one] at h2
  have hr : a - 1 - (t : ℕ) < a := by have := t.2; omega
  have hr' : ((a - 1 - (t : ℕ) : ℕ) : ℝ) = a - 1 - (t : ℕ) := by
    have := t.2
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hr1 : ((a - 1 - (t : ℕ) : ℕ) : ℝ) < a - 1 / 2 - (t : ℕ) := by
    rw [hr']
    linarith
  have hr2 : (a : ℝ) - 1 / 2 - (t : ℕ) < ((a - 1 - (t : ℕ) : ℕ) : ℝ) + 1 := by
    rw [hr']
    linarith
  filter_upwards [eventually_lineBalance_bundledLines (a := a) hl h hi hj hg hq hq' hK hH
    (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith),
    self_mem_nhdsWithin, h1.eventually (lt_mem_nhds one_pos),
    hH.eventually (lt_mem_nhds hr1), hH.eventually (gt_mem_nhds hr2)]
    with ε h2 hε h3 h4 h5
  have hε : 0 < ε := hε
  have h6 : ε * H ε - K ε = (t : ℕ) := by
    simp only [H, K]
    field_simp
    ring
  have h7 : K ε + (a - 1 / 2) - H ε = 0 := by
    simp only [H, K]
    field_simp
    ring
  obtain ⟨h8, h9⟩ := h2 _ _ rfl rfl
  set x := crossingAbscissa (l i) (l j) + ε * K ε / ((l j).1 - (l i).1) with hx
  have hσ0 : (l j).1 - (l i).1 ≠ 0 := sub_ne_zero.2 h.1.symm
  have hσX : ((l j).1 - (l i).1) * (x - crossingAbscissa (l i) (l j)) = ε * K ε := by
    rw [hx, add_sub_cancel_left, mul_div_cancel₀ _ hσ0]
  have h10 : lineHeight (bundledLines l T g a ε (i, .inr (q, true))) x =
      lineHeight (l i) x + ε ^ 2 * H ε := by
    rw [lineHeight_bundledLines_some hq, hσX, ite_eq_left rfl, ite_eq_left rfl]
    linear_combination ε ^ 2 * h7
  have h11 : lineHeight (bundledLines l T g a ε (j, .inl t)) x =
      lineHeight (l i) x + ε ^ 2 * H ε := by
    rw [lineHeight_bundledLines_inl, hj, ← h6]
    change _ + ε * _ = _
    have h12 : lineHeight (l i) _ = lineHeight (l j) _ := (lineHeight_eq_iff h.1).2 rfl
    simp only [lineHeight] at h12 ⊢
    linear_combination hσX - h12
  refine ⟨?_, x, h10.trans h11.symm, ?_, fun t' ht' => ?_⟩
  · simp only [bundledLines, hq, Option.elim_some, ite_true, one_mul]
    intro h12
    have h13 : ((l j).1 - (l i).1) * (1 - ε) = 0 := by linear_combination -h12
    exact mul_ne_zero hσ0 h3.ne' h13
  · rw [h10, h8, h6, h7, sum_sign_sub_natCast t.2, sum_sign_sub_of_lt hr h4 h5, sign_zero,
      SignType.coe_zero]
    have := t.2
    push_cast [Nat.cast_sub (show (t : ℕ) ≤ a - 1 by omega), Nat.cast_sub (show 1 ≤ a by omega)]
    ring
  · rcases h9 t' (ht'.trans h10) with ⟨s, -, hs⟩ | ⟨s, rfl, hs⟩ | rfl
    · rw [← hs] at h4 h5
      have h12 := Nat.cast_lt.1 h4
      have h13 : (s : ℕ) < a - 1 - (t : ℕ) + 1 := by exact_mod_cast h5
      omega
    · rw [h6, Nat.cast_inj] at hs
      rw [Fin.ext hs]
      exact .inr rfl
    · exact .inl rfl

/-- **The first auxiliary line and the bundle of the tight line** `l i`: for small `ε > 0` they meet
in simple vertices of the middle level. -/
theorem eventually_isMiddleVertex_tight (hl : LinesInGeneralPosition l)
    (h : MeetInMiddle l i j) (hi : T i = true) (hj : T j = false)
    (hg : ∀ k q m, g k q = some m → T k = true ∧ MeetInMiddle l k m) {q : Fin D}
    (hq : g i q = some j) (hq' : ∀ q', g i q' = some j → q' = q) (s : Fin a) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsMiddleVertex (bundledLines l T g a ε) (i, .inr (q, true)) (i, .inl s) := by
  have hε0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsa : ((s : ℕ) : ℝ) + 1 ≤ a := by exact_mod_cast s.2
  have hs0 : (0 : ℝ) ≤ (s : ℕ) := Nat.cast_nonneg _
  have hr : a - 1 - (s : ℕ) < a := by have := s.2; omega
  have hr' : ((a - 1 - (s : ℕ) : ℕ) : ℝ) = a - 1 - (s : ℕ) := by
    have := s.2
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hr1 : ((a - 1 - (s : ℕ) : ℕ) : ℝ) < a - 1 / 2 - (s : ℕ) := by
    rw [hr']
    linarith
  have hr2 : (a : ℝ) - 1 / 2 - (s : ℕ) < ((a - 1 - (s : ℕ) : ℕ) : ℝ) + 1 := by
    rw [hr']
    linarith
  have h1 : Tendsto (fun ε : ℝ => ε * (s : ℕ) - -(a - 1 / 2 - (s : ℕ))) (𝓝[>] 0)
      (𝓝 (a - 1 / 2 - (s : ℕ))) := by
    have h2 := (hε0.mul_const ((s : ℕ) : ℝ)).sub_const (-((a : ℝ) - 1 / 2 - (s : ℕ)))
    rwa [zero_mul, zero_sub, neg_neg] at h2
  filter_upwards [eventually_lineBalance_bundledLines (a := a) hl h hi hj hg hq hq'
    (K := fun _ => -(a - 1 / 2 - (s : ℕ))) (H := fun _ => (s : ℕ)) tendsto_const_nhds
    tendsto_const_nhds (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
    (by linarith), self_mem_nhdsWithin,
    h1.eventually (lt_mem_nhds hr1), h1.eventually (gt_mem_nhds hr2)]
    with ε h2 hε h4 h5
  have hε : 0 < ε := hε
  obtain ⟨h8, h9⟩ := h2 _ _ rfl rfl
  set x := crossingAbscissa (l i) (l j) +
    ε * -(a - 1 / 2 - ((s : ℕ) : ℝ)) / ((l j).1 - (l i).1) with hx
  have hσ0 : (l j).1 - (l i).1 ≠ 0 := sub_ne_zero.2 h.1.symm
  have hσX : ((l j).1 - (l i).1) * (x - crossingAbscissa (l i) (l j)) =
      ε * -(a - 1 / 2 - (s : ℕ)) := by
    rw [hx, add_sub_cancel_left, mul_div_cancel₀ _ hσ0]
  have h10 : lineHeight (bundledLines l T g a ε (i, .inr (q, true))) x =
      lineHeight (l i) x + ε ^ 2 * (s : ℕ) := by
    rw [lineHeight_bundledLines_some hq, hσX, ite_eq_left rfl, ite_eq_left rfl]
    ring
  have h11 : lineHeight (bundledLines l T g a ε (i, .inl s)) x =
      lineHeight (l i) x + ε ^ 2 * (s : ℕ) := by
    rw [lineHeight_bundledLines_inl, hi]
    rfl
  refine ⟨?_, x, h10.trans h11.symm, ?_, fun t' ht' => ?_⟩
  · simp only [bundledLines, hq, Option.elim_some, ite_true, one_mul]
    simp [hε.ne', hσ0]
  · rw [h10, h8, sum_sign_sub_natCast s.2, sum_sign_sub_of_lt hr h4 h5,
      show -((a : ℝ) - 1 / 2 - (s : ℕ)) + (a - 1 / 2) - (s : ℕ) = 0 by ring, sign_zero,
      SignType.coe_zero]
    have := s.2
    push_cast [Nat.cast_sub (show (s : ℕ) ≤ a - 1 by omega), Nat.cast_sub (show 1 ≤ a by omega)]
    ring
  · rcases h9 t' (ht'.trans h10) with ⟨s', rfl, hs⟩ | ⟨s', -, hs⟩ | rfl
    · rw [Nat.cast_inj] at hs
      rw [Fin.ext hs]
      exact .inr rfl
    · rw [← hs] at h4 h5
      have h12 := Nat.cast_lt.1 h4
      have h13 : (s' : ℕ) < a - 1 - (s : ℕ) + 1 := by exact_mod_cast h5
      omega
    · exact .inl rfl

end TopComb.KSets
