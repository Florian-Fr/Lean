module

public import TopComb.KSets.LinePerturbation
public import TopComb.KSets.Maxima
import TopComb.KSets.LevelBounds

/-!
# Bundles of parallel lines and the middle level

Every line of an arrangement in general position is replaced by a bundle of `b` parallel lines with
a small distance `ε`. If two lines meet in the middle level, then the two bundles have `b²` common
points close to the vertex, and `b` of them, on the diagonal of the grid, are in the middle level.
After a perturbation this gives `b n` lines in general position with at least `b` times as many
vertices of the middle level. So `b n` points in the plane can have at least `b` times as many
halving edges as `n` points.

## Main results

* `TopComb.KSets.sum_sign_sub_natCast`, `TopComb.KSets.sum_sign_sub_of_lt`: the balance of a bundle.
* `TopComb.KSets.exists_parallelCopies`: **the lines**.
* `TopComb.KSets.exists_lines_ncard_eq`: lines with the largest number of halving edges.
* `TopComb.KSets.mul_maxHalvingFacets_le`: **`b` times the largest number of halving edges of `n`
  points is at most the largest number for `b n` points**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.2.
-/

public section

open Finset EuclideanSpace Filter Topology

namespace TopComb.KSets

/-! ### The balance of a bundle -/

private theorem sum_ite_lt {a r : ℕ} (hr : r ≤ a) :
    ∑ s : Fin a, (if (s : ℕ) < r then (1 : ℤ) else 0) = r := by
  rw [Fin.sum_univ_eq_sum_range (fun s => if s < r then (1 : ℤ) else 0) a, sum_boole]
  have h : (range a).filter (· < r) = range r := by
    ext s
    simp only [mem_filter, mem_range]
    omega
  rw [h, card_range]

/-- The numbers `0, …, a - 1` have `a - 1 - r` elements above `r` and `r` elements below `r`. -/
theorem sum_sign_sub_natCast {a r : ℕ} (hr : r < a) :
    ∑ s : Fin a, (SignType.sign (((s : ℕ) : ℝ) - r) : ℤ) = a - 1 - 2 * r := by
  have h : ∀ s : Fin a, (SignType.sign (((s : ℕ) : ℝ) - r) : ℤ) =
      1 - (if (s : ℕ) < r then 1 else 0) - if (s : ℕ) < r + 1 then 1 else 0 := fun s => by
    rcases lt_trichotomy (s : ℕ) r with h | h | h
    · rw [sign_neg (sub_neg.2 (Nat.cast_lt.2 h)), ite_eq_left h, ite_eq_left (by omega)]
      rfl
    · rw [h, sub_self, sign_zero, ite_eq_right (lt_irrefl r), ite_eq_left (Nat.lt_succ_self r)]
      rfl
    · rw [sign_pos (sub_pos.2 (Nat.cast_lt.2 h)), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      rfl
  simp only [h, sum_sub_distrib]
  rw [sum_ite_lt hr.le, sum_ite_lt hr, sum_const, card_univ, Fintype.card_fin]
  simp
  ring

/-- For `r < h < r + 1` the numbers `0, …, a - 1` have `a - 1 - r` elements above `h` and `r + 1`
elements below `h`. -/
theorem sum_sign_sub_of_lt {a r : ℕ} (hr : r < a) {h : ℝ} (h1 : (r : ℝ) < h) (h2 : h < r + 1) :
    ∑ s : Fin a, (SignType.sign (((s : ℕ) : ℝ) - h) : ℤ) = a - 2 - 2 * r := by
  have h : ∀ s : Fin a, (SignType.sign (((s : ℕ) : ℝ) - h) : ℤ) =
      1 - (if (s : ℕ) < r + 1 then 1 else 0) - if (s : ℕ) < r + 1 then 1 else 0 := fun s => by
    rcases Nat.lt_or_ge (s : ℕ) (r + 1) with h3 | h3
    · have h4 : ((s : ℕ) : ℝ) ≤ r := Nat.cast_le.2 (Nat.le_of_lt_succ h3)
      rw [sign_neg (by linarith), ite_eq_left h3]
      rfl
    · have h4 : (r : ℝ) + 1 ≤ ((s : ℕ) : ℝ) := by exact_mod_cast h3
      rw [sign_pos (by linarith), ite_eq_right (by omega)]
      rfl
  simp only [h, sum_sub_distrib]
  rw [sum_ite_lt hr, sum_const, card_univ, Fintype.card_fin]
  simp
  ring

/-! ### Bundles -/

variable {ι : Type*} [Fintype ι] {l : ι → ℝ × ℝ}

/-- **Bundles of `b` parallel lines**: for lines in general position there are `b` times as many
lines in general position with at least `b` times as many vertices of the middle level. The pairs
`(i, j)` count every vertex twice. -/
theorem exists_parallelCopies (hl : LinesInGeneralPosition l) (b : ℕ) :
    ∃ l' : ι × Fin b → ℝ × ℝ, LinesInGeneralPosition l' ∧
      b * {p : ι × ι | MeetInMiddle l p.1 p.2}.ncard ≤
        {p : (ι × Fin b) × ι × Fin b | MeetInMiddle l' p.1 p.2}.ncard := by
  classical
  let L : ℝ → ι × Fin b → ℝ × ℝ := fun ε t => ((l t.1).1, (l t.1).2 + ε * (t.2 : ℕ))
  have hval : ∀ ε t x, lineHeight (L ε t) x = lineHeight (l t.1) x + ε * (t.2 : ℕ) :=
    fun ε t x => by
      change _ * x + (_ + _) = _ * x + _ + _
      ring
  have hL : ∀ t, Tendsto (fun ε => L ε t) (𝓝[>] 0) (𝓝 (l t.1)) := fun t => by
    have h : Continuous fun ε => L ε t := by
      unfold L
      fun_prop
    have h1 := h.tendsto 0
    have h2 : L 0 t = l t.1 := by simp [L]
    rw [h2] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hN : ∀ k : ι, #{t : ι × Fin b | t.1 = k} = b := fun k => by
    have : ({t : ι × Fin b | t.1 = k} : Finset (ι × Fin b)) = {k} ×ˢ univ := by
      ext ⟨a, s⟩
      simp [eq_comm]
    rw [this, card_product, card_singleton, card_univ, Fintype.card_fin, one_mul]
  -- the vertices on the diagonal
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (p : ι × ι) (s : Fin b), MeetInMiddle l p.1 p.2 →
      IsMiddleVertex (L ε) (p.1, s) (p.2, s.rev) := by
    refine eventually_all.2 fun ⟨i, j⟩ => eventually_all.2 fun s => ?_
    by_cases h : MeetInMiddle l i j
    swap
    · exact .of_forall fun _ h' => absurd h' h
    have h1 := (lineHeight_eq_iff h.1).2 rfl
    have h2 := (meetInMiddle_iff h.1).1 h
    set x₀ := crossingAbscissa (l i) (l j)
    have hX : Tendsto (fun ε => crossingAbscissa (L ε (i, s)) (L ε (j, s.rev))) (𝓝[>] 0)
        (𝓝 x₀) := by
      have ha := fun t => (continuous_fst.tendsto _).comp (hL t)
      have hb := fun t => (continuous_snd.tendsto _).comp (hL t)
      exact ((hb (j, s.rev)).sub (hb (i, s))).div ((ha (i, s)).sub (ha (j, s.rev)))
        (sub_ne_zero.2 h.1)
    have hY := tendsto_lineHeight (hL (i, s)) hX
    have hoff : ∀ t : ι × Fin b, lineHeight (l t.1) x₀ = lineHeight (l i) x₀ →
        t.1 = i ∨ t.1 = j := fun t ht => by
      by_contra! hne
      exact hl.2 i j t.1 h.ne hne.1.symm hne.2.symm x₀ h1 ht.symm
    have hfil : ({t : ι × Fin b | lineHeight (l t.1) x₀ = lineHeight (l i) x₀} :
        Finset (ι × Fin b)) = {i, j} ×ˢ univ := by
      ext t
      simp only [mem_filter_univ, mem_product, mem_insert, mem_singleton, mem_univ, and_true]
      refine ⟨hoff t, ?_⟩
      rintro (h | h)
      exacts [by rw [h], by rw [h, h1]]
    have hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t : ι × Fin b, t.1 ≠ i → t.1 ≠ j →
        lineHeight (L ε t) (crossingAbscissa (L ε (i, s)) (L ε (j, s.rev))) ≠
          lineHeight (L ε (i, s)) (crossingAbscissa (L ε (i, s)) (L ε (j, s.rev))) := by
      refine eventually_all.2 fun t => ?_
      by_cases ht : t.1 = i ∨ t.1 = j
      · exact .of_forall fun _ h h' => (ht.elim h h').elim
      · filter_upwards [((tendsto_lineHeight (hL t) hX).sub hY).eventually_ne
          (sub_ne_zero.2 (mt (hoff t) ht))] with ε hε _ _ using sub_ne_zero.1 hε
    filter_upwards [eventually_lineBalance_eq_sum hN hL hX hY h2, hne, self_mem_nhdsWithin]
      with ε h3 h4 hε _
    have hε : 0 < ε := hε
    have h5 : (L ε (i, s)).1 ≠ (L ε (j, s.rev)).1 := h.1
    have h6 := (lineHeight_eq_iff h5).2 rfl
    set X := crossingAbscissa (L ε (i, s)) (L ε (j, s.rev))
    have h7 : ∀ k (t t' : Fin b), lineHeight (L ε (k, t)) X - lineHeight (L ε (k, t')) X =
        ε * (((t : ℕ) : ℝ) - (t' : ℕ)) := fun k t t' => by
      rw [hval, hval]
      ring
    have h8 : ∀ k (t' : Fin b), ∑ t, (SignType.sign (lineHeight (L ε (k, t)) X -
        lineHeight (L ε (k, t')) X) : ℤ) = b - 1 - 2 * (t' : ℕ) := fun k t' => by
      rw [← sum_sign_sub_natCast t'.2]
      refine sum_congr rfl fun t _ => ?_
      rw [h7, sign_mul, sign_pos hε, one_mul]
    refine ⟨h5, X, h6, ?_, fun t ht => ?_⟩
    · rw [h3, hfil, sum_product, sum_pair h.ne, h8, h6, h8, Fin.val_rev]
      have := s.2
      push_cast [Nat.cast_sub (Nat.succ_le_of_lt this)]
      ring
    · obtain ⟨k, t⟩ := t
      by_cases hki : k = i
      · subst hki
        left
        have h9 := h7 k t s
        rw [ht, sub_self, zero_eq_mul, or_iff_right hε.ne', sub_eq_zero, Nat.cast_inj] at h9
        rw [Fin.ext h9]
      by_cases hkj : k = j
      · subst hkj
        right
        have h9 := h7 k t s.rev
        rw [ht, h6, sub_self, zero_eq_mul, or_iff_right hε.ne', sub_eq_zero, Nat.cast_inj] at h9
        rw [Fin.ext h9]
      exact absurd ht (h4 (k, t) hki hkj)
  obtain ⟨ε, hε⟩ := key.exists
  obtain ⟨l', hl', h'⟩ := exists_linesInGeneralPosition_of_isMiddleVertex (L ε)
  refine ⟨l', hl', ?_⟩
  have h1 : {p : ι × ι | MeetInMiddle l p.1 p.2}.ncard * b =
      ({p : ι × ι | MeetInMiddle l p.1 p.2} ×ˢ (Set.univ : Set (Fin b))).ncard := by
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_fin]
  rw [mul_comm, h1]
  refine Set.ncard_le_ncard_of_injOn (fun q => ((q.1.1, q.2), q.1.2, q.2.rev))
    (fun q hq => h' _ _ (hε q.1 q.2 hq.1)) (fun q _ q' _ h => ?_) (Set.toFinite _)
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext h.1.1 h.2.1) h.1.2

/-- **Lines with the largest number of halving edges**: for every `n` there are `n` lines in general
position in the plane whose dual points have the largest number of halving edges. -/
theorem exists_lines_ncard_eq (n : ℕ) : ∃ l : Fin n → ℝ × ℝ, LinesInGeneralPosition l ∧
    {p : Fin n × Fin n | MeetInMiddle l p.1 p.2}.ncard = 2 * maxHalvingFacets 2 n := by
  obtain ⟨p, hp, h⟩ := exists_ncard_halvingFacets_eq 2 n
  obtain ⟨A, h1, h2⟩ := exists_linearEquiv_inGeneralPosition (d := 1) hp
  let l : Fin n → ℝ × ℝ := fun i => (A (p i) 0, -A (p i) 1)
  have hl : (fun i => pointOfLine (l i)) = fun i => A (p i) := by
    funext i
    ext a
    fin_cases a <;> simp [l, pointOfLine]
  have hinj : Function.Injective fun i => (l i).1 := fun i j hij => by
    refine h2.injective one_pos ?_
    ext a
    fin_cases a
    exact hij
  refine ⟨l, linesInGeneralPosition_iff.2 ⟨hinj, hl ▸ h1⟩, ?_⟩
  rw [ncard_meetInMiddle hinj, hl]
  congr 1
  by_cases hn : ∃ k, n = 2 * k + 2
  · obtain ⟨k, hk⟩ := hn
    have h3 := ncard_kFacets_affineEquiv A.toAffineEquiv p k
    have h4 := two_mul_ncard_halvingFacets hp (k := k) (by rw [Nat.card_fin, hk])
    have h5 := two_mul_ncard_halvingFacets h1 (k := k) (by rw [Nat.card_fin, hk])
    change (kFacets (fun i => A (p i)) k).ncard = _ at h3
    omega
  · rw [maxHalvingFacets_eq_zero fun k hk => hn ⟨k, hk⟩]
    refine (Set.ncard_eq_zero (Set.toFinite _)).2 (Set.eq_empty_iff_forall_notMem.2 fun T hT => ?_)
    obtain ⟨k, hk⟩ := exists_of_mem_halvingFacets h1 hT
    exact hn ⟨k, by simpa using hk⟩

/-- **Copies**: the largest number of halving edges of `b n` points in general position in the plane
is at least `b` times the largest number for `n` points. -/
theorem mul_maxHalvingFacets_le (b n : ℕ) :
    b * maxHalvingFacets 2 n ≤ maxHalvingFacets 2 (b * n) := by
  obtain ⟨l, hl, h⟩ := exists_lines_ncard_eq n
  obtain ⟨l', hl', h'⟩ := exists_parallelCopies hl b
  rw [h, ncard_meetInMiddle hl'.1] at h'
  have h1 := ncard_halvingFacets_le_maxHalvingFacets hl'.inGeneralPosition
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_comm n b] at h1
  refine le_trans ?_ h1
  linarith

end TopComb.KSets
