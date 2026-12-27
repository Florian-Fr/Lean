module

public import TopComb.KSets.PlanarLines

/-!
# Pairs of nearly parallel lines and the middle level

Every line `l i` of an arrangement in general position is replaced by two lines that meet in the
point of `l i` over the abscissa `c i` and have the slopes `a i + ε` and `a i - ε`. For small
`ε > 0` every vertex of the middle level is replaced by at least two vertices of the middle level,
and if the two lines that replace `l i` meet in a vertex of the middle level of the original
arrangement, then this point is a further vertex of the middle level. For an even number `n` of
lines, at least `n / 2` of the lines can be assigned to different vertices of the middle level on
them. So the number of vertices is at least doubled, up to the additional term `n / 2`.

## Main definitions

* `TopComb.KSets.doubledLines l c ε`: the lines that replace the lines `l i`.

## Main results

* `TopComb.KSets.eventually_linesInGeneralPosition_doubledLines`: general position for small `ε`.
* `TopComb.KSets.eventually_exists_two_meetInMiddle`: **two vertices of the middle level near every
  vertex of the middle level**.
* `TopComb.KSets.eventually_meetInMiddle_pair`: the third vertex.
* `TopComb.KSets.exists_finset_selection`: the selection of half of the lines.
* `TopComb.KSets.exists_doubledLines`: **the step from `n` lines to `2 n` lines**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.2.
* P. Erdős, L. Lovász, A. Simmons, E. G. Straus, *Dissection graphs of planar point sets*, in: A
  Survey of Combinatorial Theory, North-Holland, 1973.
-/

public section

noncomputable section

open Finset TopComb.Incidences Filter Topology

namespace TopComb.KSets

variable {ι : Type*} {l : ι → ℝ × ℝ} {c : ι → ℝ} {ε x : ℝ} {i j : ι}

/-- The sign `1` or `-1` of a truth value. -/
private def sgn (b : Bool) : ℝ := if b then 1 else -1

private theorem sgn_true : sgn true = 1 := rfl

private theorem sgn_false : sgn false = -1 := rfl

private theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

/-- **The doubled lines**: the line `l i` is replaced by the two lines through its point over the
abscissa `c i` whose slopes differ from the slope of `l i` by `ε` and by `-ε`. -/
def doubledLines (l : ι → ℝ × ℝ) (c : ι → ℝ) (ε : ℝ) (t : ι × Bool) : ℝ × ℝ :=
  ((l t.1).1 + (if t.2 then 1 else -1) * ε,
    (l t.1).2 - (if t.2 then 1 else -1) * ε * c t.1)

private theorem fst_doubledLines (l : ι → ℝ × ℝ) (c : ι → ℝ) (ε : ℝ) (t : ι × Bool) :
    (doubledLines l c ε t).1 = (l t.1).1 + sgn t.2 * ε := rfl

private theorem lineHeight_doubledLines (l : ι → ℝ × ℝ) (c : ι → ℝ) (ε : ℝ) (t : ι × Bool)
    (x : ℝ) : lineHeight (doubledLines l c ε t) x =
      lineHeight (l t.1) x + sgn t.2 * ε * (x - c t.1) := by
  change ((l t.1).1 + sgn t.2 * ε) * x + ((l t.1).2 - sgn t.2 * ε * c t.1) = _ * x + _ + _
  ring

/-- The doubled lines converge to the original lines for `ε → 0`. -/
theorem tendsto_doubledLines (l : ι → ℝ × ℝ) (c : ι → ℝ) (t : ι × Bool) :
    Tendsto (fun ε => doubledLines l c ε t) (𝓝[>] 0) (𝓝 (l t.1)) := by
  have h : Continuous fun ε => doubledLines l c ε t := by
    unfold doubledLines
    fun_prop
  have h1 := h.tendsto 0
  have h2 : doubledLines l c 0 t = l t.1 := by simp [doubledLines]
  rw [h2] at h1
  exact h1.mono_left nhdsWithin_le_nhds

/-! ### General position -/

private theorem lineHeight_pair_eq_iff (hε : 0 < ε) {b b' : Bool} (hb : b ≠ b') :
    lineHeight (doubledLines l c ε (i, b)) x = lineHeight (doubledLines l c ε (i, b')) x ↔
      x = c i := by
  rw [lineHeight_doubledLines, lineHeight_doubledLines, add_right_inj]
  have h : sgn b' = -sgn b := by cases b <;> cases b' <;> simp_all [sgn]
  have h1 : sgn b ≠ 0 := by cases b <;> simp [sgn]
  simp only [h]
  constructor
  · intro h2
    have h3 : 2 * sgn b * ε * (x - c i) = 0 := by linear_combination h2
    have h4 : 2 * sgn b * ε ≠ 0 := by positivity
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left h4)
  · rintro rfl
    simp

/-- **General position**: if no two of the original lines with a common point over `c i` have the
same abscissa `c i = c j`, then the doubled lines are in general position for small `ε > 0`. -/
theorem eventually_linesInGeneralPosition_doubledLines [Finite ι] (hl : LinesInGeneralPosition l)
    (hc : ∀ i j, i ≠ j → lineHeight (l i) (c i) = lineHeight (l j) (c i) → c j ≠ c i) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), LinesInGeneralPosition (doubledLines l c ε) := by
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t u : ι × Bool, t.1 ≠ u.1 →
      (doubledLines l c ε t).1 ≠ (doubledLines l c ε u).1 := by
    refine eventually_all.2 fun t => eventually_all.2 fun u => ?_
    by_cases htu : t.1 = u.1
    · exact .of_forall fun _ h => absurd htu h
    · have h2 := ((continuous_fst.tendsto _).comp (tendsto_doubledLines l c t)).sub
        ((continuous_fst.tendsto _).comp (tendsto_doubledLines l c u))
      filter_upwards [h2.eventually_ne (sub_ne_zero.2 (hl.1.ne htu))] with ε hε _
      exact sub_ne_zero.1 hε
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t u v : ι × Bool, t.1 ≠ u.1 → t.1 ≠ v.1 → u.1 ≠ v.1 →
      signedArea (pointOfLine (doubledLines l c ε t)) (pointOfLine (doubledLines l c ε u))
        (pointOfLine (doubledLines l c ε v)) ≠ 0 := by
    refine eventually_all.2 fun t => eventually_all.2 fun u => eventually_all.2 fun v => ?_
    by_cases htu : t.1 = u.1
    · exact .of_forall fun _ h => absurd htu h
    by_cases htv : t.1 = v.1
    · exact .of_forall fun _ _ h => absurd htv h
    by_cases huv : u.1 = v.1
    · exact .of_forall fun _ _ _ h => absurd huv h
    have h3 : signedArea (pointOfLine (l t.1)) (pointOfLine (l u.1)) (pointOfLine (l v.1)) ≠ 0 := by
      rw [Ne, signedArea_pointOfLine_eq_zero_iff (hl.1.ne htu)]
      rintro ⟨x, h4, h5⟩
      exact hl.2 _ _ _ htu htv huv x h4 h5
    have h4 : Tendsto (fun ε => signedArea (pointOfLine (doubledLines l c ε t))
        (pointOfLine (doubledLines l c ε u)) (pointOfLine (doubledLines l c ε v))) (𝓝[>] 0)
        (𝓝 (signedArea (pointOfLine (l t.1)) (pointOfLine (l u.1)) (pointOfLine (l v.1)))) := by
      simp only [signedArea_pointOfLine]
      have ha := fun t => (continuous_fst.tendsto _).comp (tendsto_doubledLines l c t)
      have hb := fun t => (continuous_snd.tendsto _).comp (tendsto_doubledLines l c t)
      exact (((ha v).sub (ha t)).mul ((hb u).sub (hb t))).sub
        (((ha u).sub (ha t)).mul ((hb v).sub (hb t)))
    filter_upwards [h4.eventually_ne h3] with ε hε _ _ _ using hε
  have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (i : ι) (u : ι × Bool),
      lineHeight (l i) (c i) ≠ lineHeight (l u.1) (c i) →
        lineHeight (l i) (c i) ≠ lineHeight (doubledLines l c ε u) (c i) := by
    refine eventually_all.2 fun i => eventually_all.2 fun u => ?_
    by_cases hiu : lineHeight (l i) (c i) = lineHeight (l u.1) (c i)
    · exact .of_forall fun _ h => absurd hiu h
    · filter_upwards [(tendsto_lineHeight (tendsto_doubledLines l c u)
        (tendsto_const_nhds (x := c i))).eventually_ne (Ne.symm hiu)] with ε hε _ using hε.symm
  filter_upwards [h1, h2, h3, self_mem_nhdsWithin] with ε h1 h2 h3 hε
  have hε : 0 < ε := hε
  -- the common point of a pair is on no other line
  have key : ∀ (i : ι) (b b' : Bool) (u : ι × Bool) (x : ℝ), b ≠ b' → i ≠ u.1 →
      lineHeight (doubledLines l c ε (i, b)) x = lineHeight (doubledLines l c ε (i, b')) x →
        lineHeight (doubledLines l c ε (i, b)) x ≠ lineHeight (doubledLines l c ε u) x := by
    intro i b b' u x hb hiu hx
    obtain rfl := (lineHeight_pair_eq_iff hε hb).1 hx
    have h4 : lineHeight (doubledLines l c ε (i, b)) (c i) = lineHeight (l i) (c i) := by
      rw [lineHeight_doubledLines, sub_self, mul_zero, add_zero]
    rw [h4]
    by_cases h5 : lineHeight (l i) (c i) = lineHeight (l u.1) (c i)
    · rw [lineHeight_doubledLines, ← h5]
      have h6 : c i - c u.1 ≠ 0 := sub_ne_zero.2 (hc i u.1 hiu h5).symm
      have h7 : sgn u.2 ≠ 0 := by cases u.2 <;> simp [sgn]
      simp [h6, h7, hε.ne']
    · exact h3 i u h5
  have hthird : ∀ {b b' b'' : Bool}, b ≠ b' → b ≠ b'' → b' ≠ b'' → False := by decide
  refine ⟨fun t u htu => ?_, fun t u v htu htv huv x h4 h5 => ?_⟩
  · by_contra hne
    by_cases h : t.1 = u.1
    · obtain ⟨i, b⟩ := t
      obtain ⟨j, b'⟩ := u
      obtain rfl : i = j := h
      have hb : b ≠ b' := fun h => hne (by rw [h])
      simp only [fst_doubledLines, add_right_inj, mul_eq_mul_right_iff, or_iff_left hε.ne'] at htu
      cases b <;> cases b' <;> simp_all [sgn] <;> linarith
    · exact h1 t u h htu
  · obtain ⟨i, b⟩ := t
    obtain ⟨j, b'⟩ := u
    obtain ⟨k, b''⟩ := v
    by_cases hij : i = j
    · obtain rfl := hij
      have hb : b ≠ b' := fun h => htu (by rw [h])
      by_cases hik : i = k
      · obtain rfl := hik
        exact hthird hb (fun h => htv (by rw [h])) fun h => huv (by rw [h])
      · exact key i b b' (k, b'') x hb hik h4 h5
    by_cases hik : i = k
    · obtain rfl := hik
      exact key i b b'' (j, b') x (fun h => htv (by rw [h])) hij h5 h4
    by_cases hjk : j = k
    · obtain rfl := hjk
      exact key j b' b'' (i, b) x (fun h => huv (by rw [h])) (Ne.symm hij) (h4.symm.trans h5)
        h4.symm
    · exact h2 _ _ _ hij hik hjk
        ((signedArea_pointOfLine_eq_zero_iff (h1 (i, b) (j, b') hij)).2 ⟨x, h4, h5⟩)

/-! ### Vertices of the middle level -/

section Middle

variable [Fintype ι]

/-- Near a vertex of the middle level the balance is determined by the four lines that replace the
two lines through the vertex. -/
private theorem eventually_lineBalance_eq (hl : LinesInGeneralPosition l) (hij : i ≠ j) {x₀ : ℝ}
    (h1 : lineHeight (l i) x₀ = lineHeight (l j) x₀)
    (h2 : lineBalance l x₀ (lineHeight (l i) x₀) = 0) {x y : ℝ → ℝ}
    (hx : Tendsto x (𝓝[>] 0) (𝓝 x₀)) (hy : Tendsto y (𝓝[>] 0) (𝓝 (lineHeight (l i) x₀))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), lineBalance (doubledLines l c ε) (x ε) (y ε) =
      ∑ b, (SignType.sign (lineHeight (doubledLines l c ε (i, b)) (x ε) - y ε) : ℤ) +
      ∑ b, (SignType.sign (lineHeight (doubledLines l c ε (j, b)) (x ε) - y ε) : ℤ) := by
  classical
  have h3 : ∀ k : ι, #{t : ι × Bool | t.1 = k} = 2 := fun k => by
    have : ({t : ι × Bool | t.1 = k} : Finset (ι × Bool)) = {k} ×ˢ univ := by
      ext ⟨a, b⟩
      simp [-Fintype.univ_bool, eq_comm]
    rw [this, card_product, card_singleton, card_univ, Fintype.card_bool]
  have h4 : ({t : ι × Bool | lineHeight (l t.1) x₀ = lineHeight (l i) x₀} : Finset (ι × Bool)) =
      {i, j} ×ˢ univ := by
    ext ⟨a, b⟩
    simp only [mem_filter_univ, mem_product, mem_insert, mem_singleton, mem_univ, and_true]
    constructor
    · intro h
      by_contra! hne
      exact hl.2 i j a hij (Ne.symm hne.1) (Ne.symm hne.2) x₀ h1 h.symm
    · rintro (rfl | rfl)
      exacts [rfl, h1.symm]
  filter_upwards [eventually_lineBalance_eq_sum h3 (tendsto_doubledLines l c) hx hy h2] with ε hε
  rw [hε, h4, sum_product, sum_pair hij]

omit [Fintype ι] in
private theorem sum_sign_pair (b : Bool) :
    ∑ b', (SignType.sign (lineHeight (doubledLines l c ε (i, b')) x -
      lineHeight (doubledLines l c ε (i, b)) x) : ℤ) =
        -(SignType.sign (sgn b * ε * (x - c i)) : ℤ) := by
  have h1 : ∀ b b', lineHeight (doubledLines l c ε (i, b')) x -
      lineHeight (doubledLines l c ε (i, b)) x = (sgn b' - sgn b) * ε * (x - c i) := fun b b' => by
    rw [lineHeight_doubledLines, lineHeight_doubledLines]
    ring
  have h2 : ∀ z : ℝ, SignType.sign (2 * z) = SignType.sign z := fun z => by
    rw [sign_mul, sign_pos two_pos, one_mul]
  simp only [h1, Fintype.sum_bool]
  cases b
  · rw [sub_self, zero_mul, zero_mul, sign_zero, SignType.coe_zero, add_zero, sgn_true, sgn_false,
      show (1 - -1 : ℝ) * ε * (x - c i) = 2 * -(-1 * ε * (x - c i)) by ring, h2, Left.sign_neg,
      SignType.coe_neg]
  · rw [sub_self, zero_mul, zero_mul, sign_zero, SignType.coe_zero, zero_add, sgn_true, sgn_false,
      show (-1 - 1 : ℝ) * ε * (x - c i) = 2 * -(1 * ε * (x - c i)) by ring, h2, Left.sign_neg,
      SignType.coe_neg]

omit [Fintype ι] in
private theorem tendsto_crossingAbscissa (hij : (l i).1 ≠ (l j).1) (b b' : Bool) :
    Tendsto (fun ε => crossingAbscissa (doubledLines l c ε (i, b)) (doubledLines l c ε (j, b')))
      (𝓝[>] 0) (𝓝 (crossingAbscissa (l i) (l j))) := by
  have ha := fun t => (continuous_fst.tendsto _).comp (tendsto_doubledLines l c t)
  have hb := fun t => (continuous_snd.tendsto _).comp (tendsto_doubledLines l c t)
  exact ((hb (j, b')).sub (hb (i, b))).div ((ha (i, b)).sub (ha (j, b'))) (sub_ne_zero.2 hij)

/-- The common point of a line that replaces `l i` and a line that replaces `l j` is a vertex of the
middle level if one of the two other lines passes above it and the other one below it. -/
private theorem eventually_meetInMiddle_of_mul_neg (hl : LinesInGeneralPosition l)
    (h : MeetInMiddle l i j) (b b' : Bool) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      sgn b * (crossingAbscissa (doubledLines l c ε (i, b)) (doubledLines l c ε (j, b')) - c i) *
        (sgn b' * (crossingAbscissa (doubledLines l c ε (i, b)) (doubledLines l c ε (j, b')) -
          c j)) < 0 → MeetInMiddle (doubledLines l c ε) (i, b) (j, b') := by
  have h1 := (lineHeight_eq_iff h.1).2 rfl
  have h2 := (meetInMiddle_iff h.1).1 h
  have h3 := tendsto_crossingAbscissa (c := c) h.1 b b'
  have ha := fun t => (continuous_fst.tendsto _).comp (tendsto_doubledLines l c t)
  filter_upwards [eventually_lineBalance_eq hl h.ne h1 h2 h3
    (tendsto_lineHeight (tendsto_doubledLines l c (i, b)) h3), self_mem_nhdsWithin,
    ((ha (i, b)).sub (ha (j, b'))).eventually_ne (sub_ne_zero.2 h.1)] with ε h4 hε h5 h6
  have hε : 0 < ε := hε
  have h7 : (doubledLines l c ε (i, b)).1 ≠ (doubledLines l c ε (j, b')).1 := sub_ne_zero.1 h5
  rw [meetInMiddle_iff h7, h4, sum_sign_pair]
  rw [(lineHeight_eq_iff h7).2 rfl, sum_sign_pair]
  set X := crossingAbscissa (doubledLines l c ε (i, b)) (doubledLines l c ε (j, b'))
  have h8 : ∀ (b : Bool) (k : ι), SignType.sign (sgn b * ε * (X - c k)) =
      SignType.sign (sgn b * (X - c k)) := fun b k => by
    rw [mul_right_comm, sign_mul, sign_pos hε, mul_one]
  rw [h8, h8]
  rcases mul_neg_iff.1 h6 with ⟨h9, h10⟩ | ⟨h9, h10⟩ <;> simp [sign_pos, sign_neg, h9, h10]

/-- The case in which the two lines that replace `l i` meet in the vertex. -/
private theorem eventually_meetInMiddle_of_eq (hl : LinesInGeneralPosition l)
    (hc : ∀ i j, i ≠ j → lineHeight (l i) (c i) = lineHeight (l j) (c i) → c j ≠ c i)
    (h : MeetInMiddle l i j) (hi : crossingAbscissa (l i) (l j) = c i) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ b, ∀ b', MeetInMiddle (doubledLines l c ε) (i, b) (j, b') := by
  have h1 : lineHeight (l i) (c i) = lineHeight (l j) (c i) := (lineHeight_eq_iff h.1).2 hi.symm
  have h2 : c i - c j ≠ 0 := sub_ne_zero.2 (hc i j h.ne h1).symm
  obtain ⟨b, hb⟩ : ∃ b, sgn b * ((l i).1 - (l j).1) < 0 := by
    rcases (sub_ne_zero.2 h.1).lt_or_gt with h3 | h3
    · exact ⟨true, by rwa [sgn_true, one_mul]⟩
    · exact ⟨false, by rw [sgn_false]; linarith⟩
  have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ b', MeetInMiddle (doubledLines l c ε) (i, b) (j, b') := by
    refine eventually_all.2 fun b' => ?_
    have ha := fun t => (continuous_fst.tendsto _).comp (tendsto_doubledLines l c t)
    have h4 := ((ha (i, b)).sub (ha (j, b'))).const_mul (sgn b)
    have h5 := ((tendsto_crossingAbscissa (c := c) h.1 b b').sub_const (c j)).const_mul (c i - c j)
    rw [hi] at h5
    filter_upwards [eventually_meetInMiddle_of_mul_neg hl h b b', self_mem_nhdsWithin,
      h4.eventually (gt_mem_nhds hb), h5.eventually (lt_mem_nhds (mul_self_pos.2 h2))]
      with ε h6 hε h7 h8
    have hε : 0 < ε := hε
    refine h6 ?_
    simp only [Function.comp_apply] at h7
    have h9 : (doubledLines l c ε (i, b)).1 ≠ (doubledLines l c ε (j, b')).1 := fun h9 => by
      rw [h9, sub_self, mul_zero] at h7
      exact lt_irrefl _ h7
    have h10 := (lineHeight_eq_iff h9).2 rfl
    set X := crossingAbscissa (doubledLines l c ε (i, b)) (doubledLines l c ε (j, b'))
    set A := (doubledLines l c ε (i, b)).1 - (doubledLines l c ε (j, b')).1 with hA
    have hA' : A = (l i).1 - (l j).1 + sgn b * ε - sgn b' * ε := by
      rw [hA, fst_doubledLines, fst_doubledLines]
      ring
    have h11 : A * (X - c i) = sgn b' * ε * (c i - c j) := by
      rw [lineHeight_doubledLines, lineHeight_doubledLines] at h10
      simp only [lineHeight] at h1 h10
      rw [hA']
      linear_combination h10 - h1
    have h12 : A ^ 2 * (sgn b * (X - c i) * (sgn b' * (X - c j))) =
        sgn b * A * (ε * ((c i - c j) * (X - c j))) := by
      linear_combination sgn b * A * sgn b' * (X - c j) * h11 +
        sgn b * A * ε * (c i - c j) * (X - c j) * sgn_mul_self b'
    have h13 : A ^ 2 * (sgn b * (X - c i) * (sgn b' * (X - c j))) < 0 := by
      rw [h12]
      exact mul_neg_of_neg_of_pos h7 (mul_pos hε h8)
    exact (pos_iff_neg_of_mul_neg h13).1 (by
      have : A ≠ 0 := sub_ne_zero.2 h9
      positivity)
  exact h3.mono fun ε hε => ⟨b, hε⟩

/-- **Two vertices of the middle level near every vertex of the middle level**: if `l i` and `l j`
meet in the middle level, then for small `ε > 0` at least two of the four common points of a line
that replaces `l i` and a line that replaces `l j` are vertices of the middle level. -/
theorem eventually_exists_two_meetInMiddle (hl : LinesInGeneralPosition l)
    (hc : ∀ i j, i ≠ j → lineHeight (l i) (c i) = lineHeight (l j) (c i) → c j ≠ c i)
    (h : MeetInMiddle l i j) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ a b : Bool × Bool, a ≠ b ∧
      MeetInMiddle (doubledLines l c ε) (i, a.1) (j, a.2) ∧
        MeetInMiddle (doubledLines l c ε) (i, b.1) (j, b.2) := by
  by_cases hi : crossingAbscissa (l i) (l j) = c i
  · filter_upwards [eventually_meetInMiddle_of_eq hl hc h hi] with ε ⟨b, hb⟩
    exact ⟨(b, true), (b, false), by simp, hb _, hb _⟩
  by_cases hj : crossingAbscissa (l i) (l j) = c j
  · rw [crossingAbscissa_comm] at hj
    filter_upwards [eventually_meetInMiddle_of_eq hl hc h.symm hj] with ε ⟨b, hb⟩
    exact ⟨(true, b), (false, b), by simp, (hb _).symm, (hb _).symm⟩
  set D := (crossingAbscissa (l i) (l j) - c i) * (crossingAbscissa (l i) (l j) - c j) with hD
  have hD0 : D ≠ 0 := mul_ne_zero (sub_ne_zero.2 hi) (sub_ne_zero.2 hj)
  have h1 : ∀ b, ∃ b', sgn b * sgn b' * D < 0 := fun b => by
    rcases (show sgn b * D ≠ 0 from mul_ne_zero (by cases b <;> simp [sgn]) hD0).lt_or_gt
      with h | h
    · exact ⟨true, by rwa [sgn_true, mul_one]⟩
    · exact ⟨false, by rw [sgn_false]; linarith⟩
  choose f hf using h1
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ b, MeetInMiddle (doubledLines l c ε) (i, b) (j, f b) := by
    refine eventually_all.2 fun b => ?_
    have h3 := tendsto_crossingAbscissa (c := c) h.1 b (f b)
    have h4 := ((h3.sub_const (c i)).const_mul (sgn b)).mul
      ((h3.sub_const (c j)).const_mul (sgn (f b)))
    have h5 : sgn b * (crossingAbscissa (l i) (l j) - c i) *
        (sgn (f b) * (crossingAbscissa (l i) (l j) - c j)) < 0 := by
      rw [mul_mul_mul_comm]
      exact hf b
    filter_upwards [eventually_meetInMiddle_of_mul_neg hl h b (f b),
      h4.eventually (gt_mem_nhds h5)] with ε h6 h7 using h6 h7
  filter_upwards [h2] with ε hε
  exact ⟨(true, f true), (false, f false), by simp, hε _, hε _⟩

/-- **The third vertex**: if the two lines that replace `l i` meet in a vertex of the middle level
on `l i`, then this point is a vertex of the middle level for small `ε > 0`. -/
theorem eventually_meetInMiddle_pair (hl : LinesInGeneralPosition l) (h : MeetInMiddle l i j)
    (hi : crossingAbscissa (l i) (l j) = c i) (b : Bool) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), MeetInMiddle (doubledLines l c ε) (i, b) (i, !b) := by
  have h1 : lineHeight (l i) (c i) = lineHeight (l j) (c i) := (lineHeight_eq_iff h.1).2 hi.symm
  have h2 : lineBalance l (c i) (lineHeight (l i) (c i)) = 0 := by
    rw [← hi]
    exact (meetInMiddle_iff h.1).1 h
  filter_upwards [eventually_lineBalance_eq (c := c) hl h.ne h1 h2 tendsto_const_nhds
    tendsto_const_nhds, self_mem_nhdsWithin] with ε h3 hε
  have hε : 0 < ε := hε
  have hb : b ≠ !b := by cases b <;> simp
  have h4 : ∀ b, lineHeight (doubledLines l c ε (i, b)) (c i) = lineHeight (l i) (c i) := by
    intro b
    rw [lineHeight_doubledLines, sub_self, mul_zero, add_zero]
  refine ⟨?_, c i, (lineHeight_pair_eq_iff hε hb).2 rfl, ?_⟩
  · rw [fst_doubledLines, fst_doubledLines, Ne, add_right_inj]
    cases b
    · change ¬(-1 * ε = 1 * ε)
      linarith
    · change ¬(1 * ε = -1 * ε)
      linarith
  · rw [h4, h3]
    simp only [h4, sub_self, sign_zero, SignType.coe_zero, sum_const_zero, zero_add,
      Fintype.sum_bool]
    rw [lineHeight_doubledLines, lineHeight_doubledLines, h1, add_sub_cancel_left,
      add_sub_cancel_left]
    change ((SignType.sign (1 * ε * (c i - c j)) : SignType) : ℤ) +
      (SignType.sign (-1 * ε * (c i - c j)) : SignType) = 0
    rw [show -1 * ε * (c i - c j) = -(1 * ε * (c i - c j)) by ring, Left.sign_neg,
      SignType.coe_neg, add_neg_cancel]

end Middle

/-! ### The selection of half of the lines -/

/-- **Selection of half of the lines**: if every index `i` has a partner `w i ≠ i`, then at least
half of the indices can be selected such that the pairs `{i, w i}` are different. -/
theorem exists_finset_selection [Fintype ι] {w : ι → ι} (hw : ∀ i, w i ≠ i) :
    ∃ M : Finset ι, Fintype.card ι ≤ 2 * #M ∧ ∀ i ∈ M, w i ∈ M → w (w i) ≠ i := by
  classical
  let e : ι → Sym2 ι := fun i => s(i, w i)
  let E := univ.image e
  have h1 : ∀ s : E, ∃ i, e i = s := fun s => by
    obtain ⟨i, -, hi⟩ := mem_image.1 s.2
    exact ⟨i, hi⟩
  choose r hr using h1
  refine ⟨univ.image r, ?_, fun i hi hi' h => ?_⟩
  · have h2 : #(univ.image r) = #E := by
      rw [card_image_of_injective, card_univ, Fintype.card_coe]
      intro s t hst
      exact Subtype.ext (by rw [← hr, ← hr, hst])
    rw [h2, ← card_univ]
    refine card_le_mul_card_image univ 2 fun s hs => ?_
    obtain ⟨i, -, rfl⟩ := mem_image.1 hs
    refine (card_le_card (t := {i, w i}) fun j hj => ?_).trans card_le_two
    have h3 : s(j, w j) = s(i, w i) := (mem_filter.1 hj).2
    rcases Sym2.eq_iff.1 h3 with ⟨h4, -⟩ | ⟨h4, -⟩ <;> simp [h4]
  · obtain ⟨s, -, rfl⟩ := mem_image.1 hi
    obtain ⟨t, -, ht⟩ := mem_image.1 hi'
    have h2 : e (r s) = e (r t) := by
      change s(_, _) = s(_, _)
      rw [ht, h, Sym2.eq_swap]
    rw [hr, hr] at h2
    rw [← Subtype.ext h2] at ht
    exact hw _ ht.symm

/-! ### The step of the construction -/

/-- **The step from `n` lines to `2 n` lines**: for an even number `n` of lines in general position
there are `2 n` lines in general position with at least `2 f + n / 2` vertices of the middle level,
where `f` is the number for the given lines. The pairs `(i, j)` count every vertex twice. -/
theorem exists_doubledLines [Fintype ι] (hl : LinesInGeneralPosition l)
    (hn : Even (Fintype.card ι)) : ∃ l' : ι × Bool → ℝ × ℝ, LinesInGeneralPosition l' ∧
      2 * {p : ι × ι | MeetInMiddle l p.1 p.2}.ncard + Fintype.card ι ≤
        {p : (ι × Bool) × ι × Bool | MeetInMiddle l' p.1 p.2}.ncard := by
  classical
  choose w hw using hl.exists_meetInMiddle hn
  obtain ⟨M, hM, hM'⟩ := exists_finset_selection fun i => (hw i).ne.symm
  -- an abscissa that is different from the abscissas of all vertices
  obtain ⟨C, hC⟩ := (Set.finite_range fun p : ι × ι =>
    crossingAbscissa (l p.1) (l p.2)).exists_notMem
  have hC : ∀ i j, C ≠ crossingAbscissa (l i) (l j) := fun i j h => hC ⟨(i, j), h.symm⟩
  let c : ι → ℝ := fun i => if i ∈ M then crossingAbscissa (l i) (l (w i)) else C
  have hcM : ∀ i ∈ M, c i = crossingAbscissa (l i) (l (w i)) := fun i hi => ite_eq_left hi
  have hcM' : ∀ i ∉ M, c i = C := fun i hi => ite_eq_right hi
  have hc : ∀ i j, i ≠ j → lineHeight (l i) (c i) = lineHeight (l j) (c i) → c j ≠ c i := by
    intro i j hij h hcij
    have h1 := (lineHeight_eq_iff (hl.1.ne hij)).1 h
    have h2 : ∀ {i j}, i ≠ j → lineHeight (l i) (c i) = lineHeight (l j) (c i) → i ∈ M →
        w i = j := fun {i j} hij h hi => by
      by_contra hne
      refine hl.2 i (w i) j (hw i).ne hij hne (c i) ?_ h
      exact (lineHeight_eq_iff (hw i).1).2 (hcM i hi)
    have hi : i ∈ M := by
      by_contra hi
      exact hC _ _ ((hcM' i hi).symm.trans h1)
    have hj : j ∈ M := by
      by_contra hj
      exact hC _ _ ((hcM' j hj).symm.trans (hcij.trans h1))
    have h3 := h2 hij h hi
    have h4 := h2 hij.symm (by rw [hcij]; exact h.symm) hj
    exact hM' i hi (h3 ▸ hj) (by rw [h3, h4])
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p : ι × ι, MeetInMiddle l p.1 p.2 →
      ∃ a b : Bool × Bool, a ≠ b ∧ MeetInMiddle (doubledLines l c ε) (p.1, a.1) (p.2, a.2) ∧
        MeetInMiddle (doubledLines l c ε) (p.1, b.1) (p.2, b.2) := by
    refine eventually_all.2 fun p => ?_
    by_cases hp : MeetInMiddle l p.1 p.2
    · filter_upwards [eventually_exists_two_meetInMiddle hl hc hp] with ε hε _ using hε
    · exact .of_forall fun _ h => absurd h hp
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ∈ M, ∀ b,
      MeetInMiddle (doubledLines l c ε) (i, b) (i, !b) := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : i ∈ M
    · filter_upwards [eventually_all.2 fun b =>
        eventually_meetInMiddle_pair hl (hw i) (hcM i hi).symm b] with ε hε _ using hε
    · exact .of_forall fun _ h => absurd h hi
  obtain ⟨ε, h3, h4, h5⟩ :=
    ((eventually_linesInGeneralPosition_doubledLines hl hc).and (h1.and h2)).exists
  refine ⟨doubledLines l c ε, h3, ?_⟩
  -- the vertices are counted by the pairs of original lines
  let S : Finset ((ι × Bool) × ι × Bool) := {p | MeetInMiddle (doubledLines l c ε) p.1 p.2}
  let f : (ι × Bool) × ι × Bool → ι × ι := fun p => (p.1.1, p.2.1)
  let A : Finset (ι × ι) := {p | MeetInMiddle l p.1 p.2}
  have hA : ∀ {p}, p ∈ A → MeetInMiddle l p.1 p.2 := fun hp => (mem_filter.1 hp).2
  let B : Finset (ι × ι) := M.map ⟨fun i => (i, i), fun i j h => (Prod.ext_iff.1 h).1⟩
  have hAB : Disjoint A B := disjoint_left.2 fun p hp hp' => by
    obtain ⟨i, -, rfl⟩ := mem_map.1 hp'
    exact (hA hp).ne rfl
  have h6 : ∀ p ∈ A ∪ B, 2 ≤ #{q ∈ S | f q = p} := by
    intro p hp
    refine Nat.succ_le_of_lt (one_lt_card.2 ?_)
    rcases mem_union.1 hp with hp | hp
    · obtain ⟨a, b, hab, ha, hb⟩ := h4 p (hA hp)
      refine ⟨((p.1, a.1), p.2, a.2), mem_filter.2 ⟨(mem_filter_univ _).2 ha, rfl⟩,
        ((p.1, b.1), p.2, b.2), mem_filter.2 ⟨(mem_filter_univ _).2 hb, rfl⟩, fun h => hab ?_⟩
      simp only [Prod.mk.injEq, true_and] at h
      exact Prod.ext h.1 h.2
    · obtain ⟨i, hi, rfl⟩ := mem_map.1 hp
      exact ⟨((i, true), i, !true), mem_filter.2 ⟨(mem_filter_univ _).2 (h5 i hi true), rfl⟩,
        ((i, false), i, !false), mem_filter.2 ⟨(mem_filter_univ _).2 (h5 i hi false), rfl⟩,
        by simp⟩
  have h7 : ∑ p ∈ A ∪ B, #{q ∈ S | f q = p} ≤ #S := by
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  have h8 := (card_nsmul_le_sum _ _ _ h6).trans h7
  rw [card_union_of_disjoint hAB, card_map, smul_eq_mul] at h8
  have h9 : {p : ι × ι | MeetInMiddle l p.1 p.2}.ncard = #A := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [A]
  have h10 : {p : (ι × Bool) × ι × Bool | MeetInMiddle (doubledLines l c ε) p.1 p.2}.ncard =
      #S := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [S]
  rw [h9, h10]
  omega

end TopComb.KSets
