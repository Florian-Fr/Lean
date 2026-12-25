module

public import TopComb.Combinatorics.WideColoring
public import TopComb.Index.PrescribedBipartition
public import TopComb.Index.Use

@[expose] public section

/-!
# The coindex of the graphs `U(t + 1, ⌊(t + 3)/2⌋)`

The graph `U(n, r)` of P. Erdős, Z. Füredi, A. Hajnal, P. Komjáth, V. Rödl and Á. Seress classifies
the proper colorings with `n` colors for which every closed neighborhood has at most `r` colors
(`TopComb.localColoringGraph n r`). For `t ≥ 2` and `r = ⌊(t + 3)/2⌋` the graph `U(t + 1, r)` has
chromatic number `t`, and there is an odd map from `S^{t-1}` to its box complex `B₀`
(`TopComb.BoxComplex.coindexGE_localColoringGraph`,
`TopComb.chromaticNumber_localColoringGraph`). G. Simonyi and G. Tardos obtained the odd map for odd
`t` from colorings of other graphs with few colors in every neighborhood. For even `t` it is due to
G. Simonyi, G. Tardos and S. T. Vrećica (*Local chromatic number and distinguishing the strength of
topological obstructions*).

The odd map given here treats both parities at once. For a vector `x ∈ ℝⁿ` with `n = t + 1` let
`m(x)` be the median of the coordinates. This is a continuous odd function of `x`, and at most
`⌊n/2⌋` coordinates of `x` are larger than `m(x)`, and at most `⌊n/2⌋` are smaller. With `ε` half of
the largest value of `|xᵢ - m(x)|`, the vertex `(i, A)` of `U(n, ⌊n/2⌋ + 1)` has positive weight if
`xᵢ - m(x) > ε` and `xₖ - m(x) > -ε` for all `k ∉ A`. If `(i, A)` has positive weight at `x` and
`(j, B)` at `-x`, then `i ∈ B` and `j ∈ A`. The weights are not all zero at `x` and `-x` unless the
coordinates of `x` are equal, so they define an odd map on a sphere of dimension `n - 2 = t - 1`.

## References

* G. Simonyi, G. Tardos, *Colorful subgraphs in Kneser-like graphs*, European J. Combin. 28 (2007),
  2188–2200, arXiv:math/0512019, Section 3.2.4 and Corollary 5(iv).
* G. Simonyi, G. Tardos, S. T. Vrećica, *Local chromatic number and distinguishing the strength of
  topological obstructions*, Trans. Amer. Math. Soc. 361 (2009), 889–908, arXiv:math/0502452.
-/

open Finset

namespace TopComb

open Examples

/-! ### The median -/

namespace Median

variable {n a : ℕ}

theorem embedding_nonempty (h : a + 1 ≤ n) : Nonempty (Fin (a + 1) ↪ Fin n) :=
  ⟨Fin.castLEEmb h⟩

/-- The value in place `a + 1` in the order of the `n` coordinates of `x`, as the least value of the
maximum over `a + 1` coordinates. -/
noncomputable def low (h : a + 1 ≤ n) (x : Fin n → ℝ) : ℝ :=
  haveI := embedding_nonempty h
  (univ : Finset (Fin (a + 1) ↪ Fin n)).inf' univ_nonempty fun f =>
    univ.sup' univ_nonempty fun k => x (f k)

theorem continuous_low (h : a + 1 ≤ n) : Continuous (low h) :=
  Continuous.finset_inf'_apply _ fun f _ =>
    Continuous.finset_sup'_apply _ fun k _ => continuous_apply (f k)

/-- At most `a` coordinates are less than `low x`. -/
theorem card_lt_low_le (h : a + 1 ≤ n) (x : Fin n → ℝ) :
    (univ.filter fun i => x i < low h x).card ≤ a := by
  by_contra! hcon
  obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hcon)
  let f : Fin (a + 1) ↪ Fin n := (T.orderEmbOfFin hcard).toEmbedding
  have h1 : low h x ≤ univ.sup' univ_nonempty fun k => x (f k) := inf'_le _ (mem_univ f)
  have h2 : (univ.sup' univ_nonempty fun k => x (f k)) < low h x := by
    rw [sup'_lt_iff]
    intro k _
    exact (mem_filter.1 (hT (T.orderEmbOfFin_mem hcard k))).2
  exact h2.not_ge h1

/-- At least `a + 1` coordinates are at most `low x`. -/
theorem lt_card_le_low (h : a + 1 ≤ n) (x : Fin n → ℝ) :
    a < (univ.filter fun i => x i ≤ low h x).card := by
  have := embedding_nonempty h
  obtain ⟨f, -, hf⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin (a + 1) ↪ Fin n))
    fun f => univ.sup' univ_nonempty fun k => x (f k)
  have h1 : (univ.map f : Finset (Fin n)) ⊆ univ.filter fun i => x i ≤ low h x := by
    intro i hi
    obtain ⟨k, -, rfl⟩ := mem_map.1 hi
    exact mem_filter.2 ⟨mem_univ _, (le_sup' (fun k => x (f k)) (mem_univ k)).trans_eq hf.symm⟩
  have := card_le_card h1
  rw [card_map, card_univ, Fintype.card_fin] at this
  omega

/-- The median of `x ∈ ℝⁿ`: the mean of the values in the places `a + 1` from below and from
above. -/
noncomputable def median (h : a + 1 ≤ n) (x : Fin n → ℝ) : ℝ := (low h x - low h (-x)) / 2

theorem continuous_median (h : a + 1 ≤ n) : Continuous (median h) :=
  ((continuous_low h).sub ((continuous_low h).comp continuous_neg)).div_const 2

theorem median_neg (h : a + 1 ≤ n) (x : Fin n → ℝ) : median h (-x) = -median h x := by
  unfold median
  rw [neg_neg]
  ring

/-- If `n ≤ 2a + 1`, at most `a` coordinates are less than the median. -/
theorem card_lt_median_le (h : a + 1 ≤ n) (hn : n ≤ 2 * a + 1) (x : Fin n → ℝ) :
    (univ.filter fun i => x i < median h x).card ≤ a := by
  refine (card_le_card fun i hi => ?_).trans (card_lt_low_le h x)
  -- some coordinate is counted from both sides
  obtain ⟨k, hk1, hk2⟩ : ∃ k, x k ≤ low h x ∧ (-x) k ≤ low h (-x) := by
    by_contra! hcon
    have h1 := lt_card_le_low h x
    have h2 := lt_card_le_low h (-x)
    have hd : Disjoint (univ.filter fun i => x i ≤ low h x)
        (univ.filter fun i => (-x) i ≤ low h (-x)) :=
      disjoint_filter.2 fun i _ h3 h4 => (hcon i h3).not_ge h4
    have := card_le_univ ((univ.filter fun i => x i ≤ low h x) ∪
      univ.filter fun i => (-x) i ≤ low h (-x))
    rw [card_union_of_disjoint hd, Fintype.card_fin] at this
    omega
  rw [Pi.neg_apply] at hk2
  have h3 := (mem_filter.1 hi).2
  unfold median at h3
  exact mem_filter.2 ⟨mem_univ _, by linarith⟩

end Median

open Median in
/-- **The coindex of `U(t + 1, ⌊(t + 3)/2⌋)`** (Simonyi and Tardos): `coind B₀ ≥ t - 1`, stated for
`t = d + 1`. -/
theorem BoxComplex.coindexGE_localColoringGraph (d : ℕ) :
    CoindexGE (involution (localColoringGraph (d + 2) ((d + 2) / 2 + 1))) d := by
  set a := (d + 2) / 2 with ha
  have h : a + 1 ≤ d + 2 := by omega
  have hn : d + 2 ≤ 2 * a + 1 := by omega
  -- the vector of a point of the sphere, with a further coordinate `0`
  let X (x : Sphere d) : Fin (d + 2) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun i => x.val i) 0
  have hXc : Continuous X := by
    refine continuous_pi fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [X, Fin.snoc_last]
      exact continuous_const
    · simp only [X, Fin.snoc_castSucc]
      fun_prop
  have hXn (x) : X (-x) = -X x := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [X]
  let z (x : Sphere d) (i : Fin (d + 2)) : ℝ := X x i - median h (X x)
  have hzc (i) : Continuous fun x => z x i :=
    ((continuous_apply i).comp hXc).sub ((continuous_median h).comp hXc)
  have hzn (x i) : z (-x) i = -z x i := by
    simp only [z, hXn, median_neg, Pi.neg_apply]
    ring
  let ε (x : Sphere d) : ℝ := (univ.sup' univ_nonempty fun i => |z x i|) / 2
  have hεc : Continuous ε :=
    (Continuous.finset_sup'_apply _ fun i _ => (hzc i).abs).div_const 2
  have hεn (x) : ε (-x) = ε x := by simp only [ε, hzn, abs_neg]
  have hε (x) : 0 < ε x := by
    have hx : ∃ i, z x i ≠ 0 := by
      by_contra! hcon
      have h1 : median h (X x) = 0 := by
        have := hcon (Fin.last _)
        simp only [z, X, Fin.snoc_last] at this
        linarith
      have h2 : x.val = 0 := by
        ext i
        have := hcon i.castSucc
        simp only [z, h1, X, Fin.snoc_castSucc, sub_zero] at this
        exact this
      simpa [h2] using x.property
    obtain ⟨i, hi⟩ := hx
    exact half_pos ((abs_pos.2 hi).trans_le (le_sup' (fun i => |z x i|) (mem_univ i)))
  have hz (x) : (univ.filter fun i => z x i < 0).card ≤ a := by
    refine (card_le_card fun i hi => ?_).trans (card_lt_median_le h hn (X x))
    exact mem_filter.2 ⟨mem_univ _, sub_neg.1 (mem_filter.1 hi).2⟩
  -- the weights
  let w (p : {p : Fin (d + 2) × Finset (Fin (d + 2)) // p.1 ∉ p.2 ∧ p.2.card + 1 = a + 1})
      (x : Sphere d) : ℝ :=
    max 0 (z x p.val.1 - ε x) * ∏ k ∈ p.val.2ᶜ, max 0 (z x k + ε x)
  have hw {p x} (hp : w p x ≠ 0) : ε x < z x p.val.1 ∧ ∀ k ∉ p.val.2, -ε x < z x k := by
    constructor
    · by_contra! hle
      exact left_ne_zero_of_mul hp (max_eq_left (by linarith))
    · intro k hk
      by_contra! hle
      exact right_ne_zero_of_mul hp
        (prod_eq_zero (mem_compl.2 hk) (max_eq_left (by linarith)))
  refine coindexGE_of_weights w (fun p => ?_) (fun p x => ?_) (fun p q x hp hq => ?_) fun x => ?_
  · exact (continuous_const.max ((hzc _).sub hεc)).mul
      (continuous_finsetProd _ fun k _ => continuous_const.max ((hzc k).add hεc))
  · exact mul_nonneg (le_max_left _ _) (prod_nonneg fun _ _ => le_max_left _ _)
  · have h1 := hw hp
    have h2 := hw hq
    rw [hεn] at h2
    constructor
    · by_contra hcon
      have := h2.2 _ hcon
      rw [hzn] at this
      linarith [h1.1]
    · by_contra hcon
      have := h1.2 _ hcon
      have := h2.1
      rw [hzn] at this
      linarith
  · -- the coordinate with the largest distance from the median
    have side (x) (i) (hi : ε x < z x i) : ∃ p, w p x ≠ 0 := by
      obtain ⟨A, hA1, hA2, hA3⟩ := exists_subsuperset_card_eq
        (s := univ.filter fun k => z x k < 0) (t := univ.erase i) (n := a)
        (fun k hk => mem_erase.2 ⟨fun h0 => by
          have h1 := (mem_filter.1 hk).2
          rw [h0] at h1
          linarith [hε x], mem_univ _⟩) (hz x)
        (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
      refine ⟨⟨(i, A), fun h0 => (mem_erase.1 (hA2 h0)).1 rfl, by rw [hA3]⟩, mul_ne_zero ?_ ?_⟩
      · exact ne_of_gt (lt_max_of_lt_right (sub_pos.2 hi))
      · refine prod_ne_zero_iff.2 fun k hk => ne_of_gt (lt_max_of_lt_right ?_)
        have h1 : ¬ z x k < 0 := fun h0 =>
          mem_compl.1 hk (hA1 (mem_filter.2 ⟨mem_univ _, h0⟩))
        linarith [hε x]
    obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin (d + 2))) fun i => |z x i|
    have h1 : ε x < |z x i| := by
      have h2 : ε x = |z x i| / 2 := congrArg (· / 2) hi
      have := hε x
      linarith
    rcases lt_abs.1 h1 with h2 | h2
    · exact (side x i h2).imp fun p hp => Or.inl hp
    · exact (side (-x) i (by rwa [hεn, hzn])).imp fun p hp => Or.inr hp

/-- `U(t + 1, ⌊(t + 3)/2⌋)` has chromatic number `t` for `t ≥ 2`. -/
theorem chromaticNumber_localColoringGraph {t : ℕ} (ht : 2 ≤ t) :
    (localColoringGraph (t + 1) ((t + 3) / 2)).chromaticNumber = t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
  have h := BoxComplex.coindexGE_localColoringGraph d
  rw [show (d + 2) / 2 + 1 = (d + 1 + 3) / 2 by omega] at h
  exact le_antisymm (colorable_localColoringGraph (by omega)).chromaticNumber_le
    (BoxComplex.coindexGE_succ_le_chromaticNumber _ h)

/-- Corollary 5(iv) of arXiv:math/0512019: the graphs `U(t + 1, ⌊(t + 3)/2⌋)` for `t ≥ 2`. The
statement holds for `t = 1` as well. -/
theorem hasPrescribedBipartitions_localColoringGraph {t : ℕ} (ht : 1 ≤ t) :
    HasPrescribedBipartitions (localColoringGraph (t + 1) ((t + 3) / 2)) t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have h := BoxComplex.coindexGE_localColoringGraph d
  rw [show (d + 2) / 2 + 1 = (d + 1 + 3) / 2 by omega] at h
  exact hasPrescribedBipartitions_of_coindexGE h

end TopComb
