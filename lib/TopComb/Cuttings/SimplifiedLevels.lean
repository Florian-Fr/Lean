module

public import TopComb.Cuttings.LevelSimplification

@[expose] public section

/-!
# The vertical decomposition for simplified levels

Let `n` lines in general position be given and let `q ≥ 2`. The levels are divided into `q` groups
by the residue of their number modulo `q`. For a residue `i` the levels `i, q + i, 2 q + i, …` are
replaced by simplifications with at most `q` turns between consecutive nodes. These polygonal lines
are disjoint, and the interior of each trapezoid of their vertical decomposition meets at most
`4 q + 2` lines. Since all levels together have at most `n (n - 1)` turns, for some residue there
are at most `2 n² / q² + 5 n / q + 6` trapezoids.

## Main definitions

* `numChains n q i`: the number of the levels `j q + i < n`.
* `simplifiedChains`: **the system of the simplified levels** `j q + i`.

## Main results

* `card_meeting_le`: **a trapezoid meets at most `4 q + 2` lines in its interior**.
* `exists_residue`, `ncard_simplifiedChains_le`: **the number of trapezoids**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  pp. 74–75.
-/

noncomputable section

open Module Set Filter Topology TopComb.KSets

namespace TopComb.Cuttings

variable {ι : Type*} [Fintype ι] {l : ι → ℝ × ℝ} {q i₀ : ℕ} {N : ℕ → Finset ℝ}

/-- The number of the integers `j ≥ 0` with `j q + i < n`, for `i < q`. -/
def numChains (n q i : ℕ) : ℕ := (n + q - 1 - i) / q

theorem lt_numChains_iff {n i j : ℕ} (hi : i < q) : j < numChains n q i ↔ j * q + i < n := by
  rw [numChains, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), Nat.add_mul, one_mul]
  omega

/-- **The system of the simplified levels** `i, q + i, 2 q + i, …`, where the level `k` is replaced
by the polygonal line with the nodes `N k`. -/
def simplifiedChains (hl : LinesInGeneralPosition l) (hq : 2 ≤ q) (hi : i₀ < q)
    (hN : ∀ k < Fintype.card ι, IsNodeSet (turns l k) (N k) q) : ChainSystem where
  m := numChains (Fintype.card ι) q i₀
  φ j := inscribed (lineLevel l (j * q + i₀)) (N (j * q + i₀))
  N j := N (j * q + i₀)
  mono i j hij hj x := by
    have hj := (lt_numChains_iff hi).1 hj
    rcases hij.eq_or_lt with rfl | h
    · exact le_rfl
    · have h1 : (i + 1) * q ≤ j * q := Nat.mul_le_mul_right q h
      rw [Nat.add_mul, one_mul] at h1
      exact (inscribed_lt_inscribed hl hq (by omega) hj (hN _ (by omega)) (hN _ hj) x).le
  continuous j hj := continuous_inscribed_lineLevel ((lt_numChains_iff hi).1 hj) _
  exists_line j hj _ hx :=
    exists_eventuallyEq_inscribed_lineLevel (hN _ ((lt_numChains_iff hi).1 hj)) hx

/-- The simplified levels are disjoint. -/
theorem simplifiedChains_lt (hl : LinesInGeneralPosition l) (hq : 2 ≤ q) (hi : i₀ < q)
    (hN : ∀ k < Fintype.card ι, IsNodeSet (turns l k) (N k) q) (i j : ℕ) (h : i < j)
    (hj : j < (simplifiedChains hl hq hi hN).m) (x : ℝ) :
    (simplifiedChains hl hq hi hN).φ i x < (simplifiedChains hl hq hi hN).φ j x := by
  have hj := (lt_numChains_iff hi).1 hj
  have h1 : (i + 1) * q ≤ j * q := Nat.mul_le_mul_right q h
  rw [Nat.add_mul, one_mul] at h1
  exact inscribed_lt_inscribed hl hq (by omega) hj (hN _ (by omega)) (hN _ hj) x

/-- **The number of the lines that meet a trapezoid** (J. Matoušek, *Lectures on Discrete Geometry*,
p. 75): the interior of each trapezoid in the vertical decomposition for the simplified levels meets
at most `4 q + 2` lines. At most `q + 1` lines meet the lower side, at most `q + 1` meet the upper
side, and at most `2 q` lines pass between the two chains without meeting them. -/
theorem card_meeting_le (hl : LinesInGeneralPosition l) (hq : 2 ≤ q) (hi : i₀ < q)
    (hN : ∀ k < Fintype.card ι, IsNodeSet (turns l k) (N k) q) {Δ : Set (ℝ × ℝ)}
    (hΔ : Δ ∈ (simplifiedChains hl hq hi hN).decomposition) :
    {i | ∃ p ∈ interior Δ, lineHeight (l i) p.1 = p.2}.ncard ≤ 4 * q + 2 := by
  classical
  obtain ⟨s, hs, L, R, g, h, -, hint, hne, hstrip, -, -, hcut, -⟩ :=
    ChainSystem.exists_eq_trapezoid hΔ
  have hs : s ≤ numChains (Fintype.card ι) q i₀ := hs
  let P : ℕ → ℝ → ℝ := fun k => inscribed (lineLevel l k) (N k)
  have hP : ∀ j, (simplifiedChains hl hq hi hN).φ j = P (j * q + i₀) := fun j => rfl
  let J := ChainSystem.between L R
  have hJ : ∀ p ∈ interior Δ, p.1 ∈ J := fun p hp => by
    rw [hint] at hp
    exact ⟨hp.1, hp.2.1⟩
  have hJc : J.OrdConnected := ChainSystem.ordConnected_between L R
  obtain ⟨p₀, hp₀⟩ := hne
  rw [← hint] at hp₀
  -- the lines that meet a chain over `J`
  let T : ℕ → Finset ι := fun k => Finset.univ.filter fun i => ∃ x ∈ J, lineHeight (l i) x = P k x
  have hT : ∀ k < Fintype.card ι, (∀ x ∈ J, x ∉ N k) → (T k).card ≤ q + 1 := fun k hk hd => by
    have h1 := card_touching_inscribed_le hl hk (hN k hk) hJc hd
    rwa [← Set.ncard_coe_finset, Finset.coe_filter_univ]
  -- the lines that pass between the chains at `p₀`
  let M : Finset ι := Finset.univ.filter fun i =>
    (∀ j, j + 1 = s → P (j * q + i₀) p₀.1 < lineHeight (l i) p₀.1) ∧
      (s < numChains (Fintype.card ι) q i₀ → lineHeight (l i) p₀.1 < P (s * q + i₀) p₀.1)
  have hcont : ∀ k < Fintype.card ι, ContinuousOn (P k) J := fun k hk =>
    (continuous_inscribed_lineLevel hk (N k)).continuousOn
  have hcover : ∀ i, (∃ p ∈ interior Δ, lineHeight (l i) p.1 = p.2) →
      (∃ j, j + 1 = s ∧ i ∈ T (j * q + i₀)) ∨
        (s < numChains (Fintype.card ι) q i₀ ∧ i ∈ T (s * q + i₀)) ∨ i ∈ M := by
    rintro i ⟨p, hp, hip⟩
    by_contra! h1
    obtain ⟨h1, h2, h3⟩ := h1
    refine h3 (Finset.mem_filter.2 ⟨Finset.mem_univ i, fun j hj => ?_, fun hsm => ?_⟩)
    · have hk : j * q + i₀ < Fintype.card ι := (lt_numChains_iff hi).1 (by omega)
      by_contra! h4
      have h5 : P (j * q + i₀) p.1 < p.2 := (hstrip p hp).1 j hj
      obtain ⟨x, hx, h6⟩ := hJc.isPreconnected.intermediate_value₂ (hJ p₀ hp₀) (hJ p hp)
        (continuous_lineHeight (l i)).continuousOn (hcont _ hk) h4 (hip ▸ h5.le)
      exact h1 j hj (Finset.mem_filter.2 ⟨Finset.mem_univ i, x, hx, h6⟩)
    · have hk : s * q + i₀ < Fintype.card ι := (lt_numChains_iff hi).1 hsm
      by_contra! h4
      have h5 : p.2 < P (s * q + i₀) p.1 := (hstrip p hp).2 hsm
      obtain ⟨x, hx, h6⟩ := hJc.isPreconnected.intermediate_value₂ (hJ p hp) (hJ p₀ hp₀)
        (continuous_lineHeight (l i)).continuousOn (hcont _ hk) (hip ▸ h5.le) h4
      exact h2 hsm (Finset.mem_filter.2 ⟨Finset.mem_univ i, x, hx, h6⟩)
  -- bounds for the three sets
  let A : Finset ι := if s = 0 then ∅ else T ((s - 1) * q + i₀)
  let B : Finset ι := if s < numChains (Fintype.card ι) q i₀ then T (s * q + i₀) else ∅
  have hA : A.card ≤ q + 1 := by
    simp only [A]
    split
    · simp
    · have h1 : s - 1 < numChains (Fintype.card ι) q i₀ := by omega
      refine hT _ ((lt_numChains_iff hi).1 h1) fun x hx hx' => hcut x hx ?_
      have h2 := ChainSystem.mem_cuts_succ (C := simplifiedChains hl hq hi hN) h1 hx'
      rwa [Nat.sub_add_cancel (by omega)] at h2
  have hB : B.card ≤ q + 1 := by
    simp only [B]
    split
    · rename_i h1
      exact hT _ ((lt_numChains_iff hi).1 h1) fun x hx hx' => hcut x hx
        (ChainSystem.mem_cuts_of_lt (C := simplifiedChains hl hq hi hN) h1 hx')
    · simp
  have hM : M.card ≤ 2 * q := by
    -- the lines on or below the lower chain
    have hlow : ∀ j, j + 1 = s → M.card + (Finset.univ.filter fun i =>
        lineHeight (l i) p₀.1 ≤ P (j * q + i₀) p₀.1).card ≤ Fintype.card ι ∧
        j * q + i₀ < (Finset.univ.filter fun i =>
          lineHeight (l i) p₀.1 ≤ P (j * q + i₀) p₀.1).card + (q + 1) / 2 := fun j hj => by
      have hk : j * q + i₀ < Fintype.card ι := (lt_numChains_iff hi).1 (by omega)
      refine ⟨?_, lt_card_inscribed hl hk (hN _ hk) p₀.1⟩
      rw [← Finset.card_union_of_disjoint]
      · exact Finset.card_le_univ _
      · rw [Finset.disjoint_left]
        intro i hi hi'
        exact ((Finset.mem_filter.1 hi).2.1 j hj).not_ge (Finset.mem_filter.1 hi').2
    have hup : s < numChains (Fintype.card ι) q i₀ →
        M.card ≤ (Finset.univ.filter fun i => lineHeight (l i) p₀.1 < P (s * q + i₀) p₀.1).card ∧
        (Finset.univ.filter fun i => lineHeight (l i) p₀.1 < P (s * q + i₀) p₀.1).card ≤
          s * q + i₀ + (q + 1) / 2 := fun h1 => by
      have hk : s * q + i₀ < Fintype.card ι := (lt_numChains_iff hi).1 h1
      exact ⟨Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i,
        (Finset.mem_filter.1 hi).2.2 h1⟩, card_below_inscribed_le hl hk (hN _ hk) p₀.1⟩
    have hboth : ∀ j, j + 1 = s → s < numChains (Fintype.card ι) q i₀ → M.card +
        (Finset.univ.filter fun i => lineHeight (l i) p₀.1 ≤ P (j * q + i₀) p₀.1).card ≤
        (Finset.univ.filter fun i => lineHeight (l i) p₀.1 < P (s * q + i₀) p₀.1).card := by
      intro j hj h1
      rw [← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩
        rcases Finset.mem_union.1 hi with hi | hi
        · exact (Finset.mem_filter.1 hi).2.2 h1
        · exact (Finset.mem_filter.1 hi).2.trans_lt
            (((hstrip p₀ hp₀).1 j hj).trans ((hstrip p₀ hp₀).2 h1))
      · rw [Finset.disjoint_left]
        intro i hi hi'
        exact ((Finset.mem_filter.1 hi).2.1 j hj).not_ge (Finset.mem_filter.1 hi').2
    by_cases h1 : s < numChains (Fintype.card ι) q i₀
    · obtain ⟨h2, h3⟩ := hup h1
      rcases s with _ | j
      · omega
      · obtain ⟨-, h4⟩ := hlow j rfl
        have h5 := hboth j rfl h1
        have h6 : (j + 1) * q = j * q + q := by ring
        omega
    · have h2 : Fintype.card ι ≤ s * q + i₀ := not_lt.1 fun h => h1 ((lt_numChains_iff hi).2 h)
      rcases s with _ | j
      · have h3 := Finset.card_le_univ M
        omega
      · obtain ⟨h3, h4⟩ := hlow j rfl
        have h6 : (j + 1) * q = j * q + q := by ring
        omega
  have hsub : {i | ∃ p ∈ interior Δ, lineHeight (l i) p.1 = p.2} ⊆
      ((A ∪ (B ∪ M) : Finset ι) : Set ι) := by
    intro i hi'
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union]
    rcases hcover i hi' with ⟨j, hj, h1⟩ | ⟨h1, h2⟩ | h1
    · left
      subst hj
      simpa [A] using h1
    · right
      left
      simpa [B, h1] using h2
    · exact .inr (.inr h1)
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  have h1 := Finset.card_union_le A (B ∪ M)
  have h2 := Finset.card_union_le B M
  omega

/-- **A residue with few turns**: for some `i < q` the levels `i, q + i, 2 q + i, …` have together
at most `n (n - 1) / q` turns. -/
theorem exists_residue (hl : Function.Injective l) (hq : 0 < q) : ∃ i < q,
    q * ∑ j ∈ Finset.range (numChains (Fintype.card ι) q i), (turns l (j * q + i)).card ≤
      Fintype.card ι * (Fintype.card ι - 1) := by
  classical
  let S : ℕ → ℕ := fun i => ∑ k ∈ Finset.range (Fintype.card ι) with k % q = i, (turns l k).card
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.range q) S ⟨0, Finset.mem_range.2 hq⟩
  have hi := Finset.mem_range.1 hi
  refine ⟨i, hi, ?_⟩
  have h1 : ∑ j ∈ Finset.range (numChains (Fintype.card ι) q i), (turns l (j * q + i)).card ≤
      S i := by
    have h2 : Set.InjOn (fun j => j * q + i) (Finset.range (numChains (Fintype.card ι) q i)) :=
      fun j _ j' _ h => Nat.eq_of_mul_eq_mul_right hq (Nat.add_right_cancel h)
    rw [← Finset.sum_image (f := fun k => (turns l k).card) h2]
    refine Finset.sum_le_sum_of_subset fun k hk => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2
      ((lt_numChains_iff hi).1 (Finset.mem_range.1 hj)), ?_⟩
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have h3 : q * S i ≤ ∑ i ∈ Finset.range q, S i := by
    have h4 := Finset.card_nsmul_le_sum (Finset.range q) S (S i) hmin
    rwa [Finset.card_range, smul_eq_mul] at h4
  have h5 : ∑ i ∈ Finset.range q, S i = ∑ k ∈ Finset.range (Fintype.card ι), (turns l k).card :=
    Finset.sum_fiberwise_of_maps_to (fun k _ => Finset.mem_range.2 (Nat.mod_lt k hq)) _
  exact (Nat.mul_le_mul_left q h1).trans (h3.trans (h5.trans_le (sum_card_turns_le hl)))

/-- **The number of the trapezoids** (J. Matoušek, *Lectures on Discrete Geometry*, p. 75): if the
levels `j q + i` have together at most `n (n - 1) / q` turns, and if the nodes of a level with `t`
turns are at most `⌈t / q⌉ + 1`, then the vertical decomposition for the simplified levels has at
most `2 (n / q)² + 5 n / q + 6` trapezoids. -/
theorem ncard_simplifiedChains_le (hl : LinesInGeneralPosition l) (hq : 2 ≤ q) (hi : i₀ < q)
    (hN : ∀ k < Fintype.card ι, IsNodeSet (turns l k) (N k) q)
    (hcard : ∀ k < Fintype.card ι, (N k).card ≤ ((turns l k).card + q - 1) / q + 1)
    (hres : q * ∑ j ∈ Finset.range (numChains (Fintype.card ι) q i₀),
      (turns l (j * q + i₀)).card ≤ Fintype.card ι * (Fintype.card ι - 1)) :
    ((simplifiedChains hl hq hi hN).decomposition.ncard : ℝ) ≤
      2 * ((Fintype.card ι : ℝ) / q) ^ 2 + 5 * ((Fintype.card ι : ℝ) / q) + 6 := by
  set n := Fintype.card ι
  set m := numChains n q i₀
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h1 := (simplifiedChains hl hq hi hN).ncard_decomposition_le_of_lt
    (simplifiedChains_lt hl hq hi hN)
  change _ ≤ 2 * ∑ j ∈ Finset.range m, (N (j * q + i₀)).card + m + 1 at h1
  -- the nodes of one chain
  have h2 : ∀ j ∈ Finset.range m, ((N (j * q + i₀)).card : ℝ) ≤
      (turns l (j * q + i₀)).card / q + 2 := by
    intro j hj
    have hk := (lt_numChains_iff hi).1 (Finset.mem_range.1 hj)
    have h3 : ((N (j * q + i₀)).card : ℝ) ≤
        ((((turns l (j * q + i₀)).card + q - 1) / q : ℕ) : ℝ) + 1 := by exact_mod_cast hcard _ hk
    have h4 : ((((turns l (j * q + i₀)).card + q - 1) / q : ℕ) : ℝ) ≤
        (((turns l (j * q + i₀)).card + q - 1 : ℕ) : ℝ) / q := Nat.cast_div_le
    have h5 : (((turns l (j * q + i₀)).card + q - 1 : ℕ) : ℝ) ≤
        (turns l (j * q + i₀)).card + q := by
      exact_mod_cast Nat.sub_le _ _
    have h6 := div_le_div_of_nonneg_right h5 hq0.le
    rw [add_div, div_self hq0.ne'] at h6
    linarith
  have h3 := Finset.sum_le_sum h2
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h3
  have h4 : (∑ j ∈ Finset.range m, ((turns l (j * q + i₀)).card : ℝ)) / q ≤ ((n : ℝ) / q) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hq0 (by positivity)]
    have h5 : (q : ℝ) * ∑ j ∈ Finset.range m, ((turns l (j * q + i₀)).card : ℝ) ≤ n * n := by
      exact_mod_cast hres.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    nlinarith
  have h5 : (m : ℝ) ≤ n / q + 1 := by
    have h6 : (m : ℝ) ≤ ((n + q - 1 - i₀ : ℕ) : ℝ) / q := Nat.cast_div_le
    have h7 : ((n + q - 1 - i₀ : ℕ) : ℝ) ≤ n + q := by exact_mod_cast by omega
    have h8 := div_le_div_of_nonneg_right h7 hq0.le
    rw [add_div, div_self hq0.ne'] at h8
    linarith
  have h6 : ((simplifiedChains hl hq hi hN).decomposition.ncard : ℝ) ≤
      2 * ∑ j ∈ Finset.range m, ((N (j * q + i₀)).card : ℝ) + m + 1 := by exact_mod_cast h1
  linarith

end TopComb.Cuttings
