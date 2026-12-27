module

public import TopComb.Cuttings.SimplexCuttings
public import TopComb.Probability.LongRuns

/-!
# Chapter 6: Random samples and cuttings

J. Matoušek, *Lectures on Discrete Geometry*, Section 6.5, pp. 153–163.

A random sample `S` of a finite set `V` contains each element independently with probability `p`.
Expectations and probabilities are the finite sums `bernoulliMean p V` and `bernoulliProb p V` over
all subsets `S ⊆ V` with the weights `p ^ |S| (1 - p) ^ (|V| - |S|)`.

The sampling theorem is stated in the abstract form of p. 161. A `RegionScheme` assigns to each
finite set `S` a finite set `𝒯(S)` of regions, and to each region a defining set and a conflict
list, with the axioms (C1) and (C2). The axioms (C0) and (C3) are the hypotheses
`𝒯.DefinedByAtMost m`, that is `|D(Δ)| ≤ m`, and `𝒯.SizeAtMost A k`, that is
`|𝒯(S)| ≤ A (|S| ^ k + 1)`. The second part of (C0), a bound for the number of regions with a given
defining set, is not needed.

A `d`-dimensional simplex is the convex hull of an `AffineBasis`, and `meetingInterior H V X` is the
set of the indices `i ∈ V` for which the hyperplane `H i` meets the interior of `X`.
-/

public section

open Set Module Real TopComb TopComb.FiniteSample TopComb.Cuttings
open scoped Nat

universe u v w

namespace LecturesOnDiscreteGeometry

/-! ### Runs of tails -/

/-- **Blocks of tails** (p. 154): among `n` tosses of a coin that shows heads with probability `p`
there are no `k` consecutive tails with probability at most `(1 - (1 - p) ^ k) ^ ⌊n / k⌋`. The set
`S` consists of the tosses with heads. -/
theorem page_154_blocks {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    bernoulliProb p (Finset.range n)
      (fun S => ¬ ∃ i, i + k ≤ n ∧ Disjoint (Finset.Ico i (i + k)) S) ≤
        (1 - (1 - p) ^ k) ^ (n / k) :=
  bernoulliProb_not_hasGapOfLength_le hp hp1 n k

/-- **Exercise 6.5.1** (p. 163), the longest run of tails among `n` tosses of a fair coin: the
probability of `k` consecutive tails is at least `1/2` if `k 2 ^ k ≤ n`, and less than `1/2` if
`k ≥ 1` and `2 ^ k > 2 n`; so the largest `k` with probability at least `1/2` is
`log₂ n - O(log log n)` and at most `log₂ n + 1`. For `k = ⌊(log₂ n) / 2⌋` and `n ≥ 4` there are no
`k` consecutive tails with probability at most `exp (- √n / log₂ n)`. -/
theorem exercise_6_5_1 (n : ℕ) :
    (∀ k, k * 2 ^ k ≤ n → 1 / 2 ≤ bernoulliProb (1 / 2) (Finset.range n)
        (fun S => ∃ i, i + k ≤ n ∧ Disjoint (Finset.Ico i (i + k)) S)) ∧
      (∀ k, 1 ≤ k → 2 * n < 2 ^ k → bernoulliProb (1 / 2) (Finset.range n)
        (fun S => ∃ i, i + k ≤ n ∧ Disjoint (Finset.Ico i (i + k)) S) < 1 / 2) ∧
      (4 ≤ n → bernoulliProb (1 / 2) (Finset.range n)
        (fun S => ¬ ∃ i, i + ⌊logb 2 n / 2⌋₊ ≤ n ∧
          Disjoint (Finset.Ico i (i + ⌊logb 2 n / 2⌋₊)) S) ≤ exp (-(√n / logb 2 n))) :=
  ⟨fun _ h => half_le_bernoulliProb_hasGapOfLength h,
    fun _ hk h => bernoulliProb_hasGapOfLength_lt_half hk h,
    fun h => bernoulliProb_not_hasGapOfLength_log_le h⟩

/-! ### The size of a sample -/

/-- **Exercise 6.5.2(a)** (p. 163): `E |S|² = p² n (n - 1) + p n`; for `p = r / n` this is at most
`r² + r`. -/
theorem exercise_6_5_2a {α : Type*} (p : ℝ) (V : Finset α) :
    bernoulliMean p V (fun S => (S.card : ℝ) ^ 2) =
        p ^ 2 * (V.card * (V.card - 1)) + p * V.card ∧
      bernoulliMean p V (fun S => (S.card : ℝ) ^ 2) ≤ (p * V.card) ^ 2 + p * V.card := by
  refine ⟨bernoulliMean_card_sq p V, ?_⟩
  rw [bernoulliMean_card_sq]
  nlinarith [mul_nonneg (sq_nonneg p) (Nat.cast_nonneg V.card : (0 : ℝ) ≤ V.card)]

/-- **Exercise 6.5.2(b)** (p. 163): `E (|S| + a) ^ d ≤ (n p + d + a) ^ d` for `a ≥ 0`, and in
particular `E |S| ^ d ≤ (n p + d) ^ d`. -/
theorem exercise_6_5_2b {α : Type*} {p : ℝ} (hp : 0 ≤ p) (V : Finset α) (d : ℕ) :
    (∀ a : ℝ, 0 ≤ a →
      bernoulliMean p V (fun S => (S.card + a) ^ d) ≤ (p * V.card + d + a) ^ d) ∧
      bernoulliMean p V (fun S => (S.card : ℝ) ^ d) ≤ (p * V.card + d) ^ d :=
  ⟨fun _ ha => bernoulliMean_card_add_pow_le hp V d ha, bernoulliMean_card_pow_le hp V d⟩

/-- **Exercise 6.5.3** (p. 163): `E C(|S|, d) = p ^ d C(n, d)`, and `E |S| ^ d ≤ 2 ^ d (n p) ^ d`
for `n p ≥ d`. -/
theorem exercise_6_5_3 {α : Type*} (p : ℝ) (V : Finset α) (d : ℕ) :
    bernoulliMean p V (fun S => (S.card.choose d : ℝ)) = p ^ d * V.card.choose d ∧
      (0 ≤ p → d ≤ p * V.card →
        bernoulliMean p V (fun S => (S.card : ℝ) ^ d) ≤ 2 ^ d * (p * V.card) ^ d) :=
  ⟨bernoulliMean_card_choose p V d, fun hp hd => bernoulliMean_card_pow_le_two_pow_mul hp V hd⟩

/-! ### Refinement by excess -/

/-- **The two-level decomposition** (pp. 154–155), in dimension `d`. A finite family `𝒯` of
simplices and a family of hyperplanes `H i`, `i ∈ V`, are given, and `r > 0`. The excess of `Δ ∈ 𝒯`
is `t_Δ = |I(Δ)| r / |V|`, where `I(Δ)` is the list of the hyperplanes that meet the interior of
`Δ`. If each `Δ` with `t_Δ > 1` is covered by a family `𝒢 Δ` of simplices whose interiors meet at
most `|I(Δ)| / t_Δ` of the hyperplanes in `I(Δ)`, then the union of `𝒯` is a union of simplices
whose interiors meet at most `|V| / r` hyperplanes. A simplex with `t_Δ ≤ 1` contributes one
simplex, a simplex with `t_Δ > 1` at most `N(d) |𝒢 Δ|`, where `N(d) = C(4 ^ (d + 1), d + 1)`. -/
theorem page_154_refinement {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {α : Type*} (H : α → Set E) (V : Finset α) {r : ℝ} (hr : 0 < r)
    (𝒯 : Finset (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E))
    (t : AffineBasis (Fin (finrank ℝ E + 1)) ℝ E → ℝ)
    (ht : ∀ Δ ∈ 𝒯, t Δ = (meetingInterior H V (convexHull ℝ (range Δ))).card * (r / V.card))
    (𝒢 : AffineBasis (Fin (finrank ℝ E + 1)) ℝ E →
      Finset (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E))
    (hcov : ∀ Δ ∈ 𝒯, 1 < t Δ → convexHull ℝ (range Δ) ⊆ ⋃ Γ ∈ 𝒢 Δ, convexHull ℝ (range Γ))
    (hcut : ∀ Δ ∈ 𝒯, 1 < t Δ → ∀ Γ ∈ 𝒢 Δ,
      ((meetingInterior H (meetingInterior H V (convexHull ℝ (range Δ)))
        (convexHull ℝ (range Γ))).card : ℝ) ≤
          (meetingInterior H V (convexHull ℝ (range Δ))).card / t Δ) :
    ∃ ℱ : Finset (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E),
      ℱ.card ≤ ∑ Δ ∈ 𝒯, (if t Δ ≤ 1 then 1 else
        (4 ^ (finrank ℝ E + 1)).choose (finrank ℝ E + 1) * (𝒢 Δ).card) ∧
      ⋃ f ∈ ℱ, convexHull ℝ (range f) = ⋃ Δ ∈ 𝒯, convexHull ℝ (range Δ) ∧
      ∀ f ∈ ℱ, ((meetingInterior H V (convexHull ℝ (range f))).card : ℝ) ≤ V.card / r :=
  exists_refinement_of_excess H V hr 𝒯 t ht 𝒢 hcov hcut

/-! ### The sampling theorem -/

variable {α : Type u} {R : Type v} [DecidableEq α] {𝒯 : RegionScheme α R} {m k : ℕ} {A : ℝ}

/-- **The suboptimal cutting lemma 6.5.1** (p. 155), in abstract form: under (C0)–(C3) there is a
constant `K` that depends only on `m`, `A` and `k` such that for every finite set `V` and `u ≥ 1`
some `S ⊆ V` has at most `K (u log (u + 1)) ^ k` regions, each with at most `|V| / u` conflicts in
`V`. For lines in the plane `k = 2`. -/
theorem lemma_6_5_1_abstract (m k : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {α : Type u} {R : Type v} [DecidableEq α] (𝒯 : RegionScheme α R),
      𝒯.DefinedByAtMost m → 𝒯.SizeAtMost A k → ∀ (V : Finset α) (u : ℝ), 1 ≤ u →
        ∃ S ⊆ V, ((𝒯.regions S).card : ℝ) ≤ K * (u * log (u + 1)) ^ k ∧
          ∀ Δ ∈ 𝒯.regions S, ((𝒯.conflict Δ ∩ V).card : ℝ) ≤ V.card / u :=
  RegionScheme.exists_sample_forall_card_conflict_le m k hA

/-- **Regions with large excess are rare, Proposition 6.5.2** (p. 156), in the abstract form of p.
161: under (C0)–(C3), for `|V| = n`, `1 ≤ r ≤ n / 2`, `p = r / n` and `t ≥ 0`, the expected number
of regions `Δ ∈ 𝒯(S)` with `|I(Δ)| ≥ t n / r` is at most `C 2 ^ (-t) r ^ k`, with the constant
`C = 8 m! 4 ^ m A ((k + 1) ^ k + 1)`. -/
theorem proposition_6_5_2_abstract (h0 : 𝒯.DefinedByAtMost m) (h3 : 𝒯.SizeAtMost A k)
    (V : Finset α) {r t : ℝ} (hr : 1 ≤ r) (hrV : r ≤ V.card / 2) (ht : 0 ≤ t) :
    bernoulliMean (r / V.card) V (fun S =>
        (({Δ ∈ 𝒯.regions S | t * (V.card / r) ≤ (𝒯.conflict Δ ∩ V).card} : Finset R).card : ℝ)) ≤
      8 * m ! * 4 ^ m * (A * ((k + 1) ^ k + 1)) * (2 : ℝ) ^ (-t) * r ^ k :=
  RegionScheme.bernoulliMean_card_conflict_le h0 h3 hr hrV ht

omit [DecidableEq α] in
/-- **The expected number of regions**, inequality (6.4) (p. 158): it is at most
`A ((k + 1) ^ k + 1) r ^ k` for `r ≥ 1` and `p = r / n ≤ 1`. -/
theorem page_158_expected_size (h3 : 𝒯.SizeAtMost A k) (V : Finset α) {r : ℝ} (hr : 1 ≤ r)
    (hrV : r ≤ V.card) :
    bernoulliMean (r / V.card) V (fun S => ((𝒯.regions S).card : ℝ)) ≤
      A * ((k + 1) ^ k + 1) * r ^ k := by
  have hV : (0 : ℝ) < V.card := by linarith
  exact RegionScheme.bernoulliMean_card_regions_le h3 (by positivity) ((div_le_one hV).2 hrV) hr
    (div_mul_cancel₀ _ hV.ne').le

/-- **The probability of a region** (p. 159): a region `Δ` of a subset of `V` belongs to `𝒯(S)` with
probability `p ^ |D(Δ)| (1 - p) ^ |I(Δ)|`, where `I(Δ)` is the conflict list in `V`. -/
theorem page_159_probability (V : Finset α) {S₀ : Finset α} (hS₀ : S₀ ⊆ V) {Δ : R}
    (hΔ : Δ ∈ 𝒯.regions S₀) (p : ℝ) :
    bernoulliProb p V (fun S => Δ ∈ 𝒯.regions S) =
      p ^ (𝒯.defining Δ).card * (1 - p) ^ (𝒯.conflict Δ ∩ V).card :=
  RegionScheme.bernoulliProb_mem_regions (RegionScheme.mem_allRegions.2 ⟨S₀, hS₀, hΔ⟩) p

/-- **The averages of the powers of the excess are bounded** (p. 157): under (C0)–(C3), for
`1 ≤ r ≤ n / 2` and `p = r / n`, the expected sum of `max (1, t_Δ ^ c)` over the regions `Δ ∈ 𝒯(S)`,
where `t_Δ = |I(Δ)| r / n`, is at most a constant times `r ^ k`; the constant depends only on
`m`, `A`, `k` and `c`. -/
theorem page_157_excess_average (h0 : 𝒯.DefinedByAtMost m) (h3 : 𝒯.SizeAtMost A k)
    (V : Finset α) {r : ℝ} (hr : 1 ≤ r) (hrV : r ≤ V.card / 2) (c : ℕ) :
    bernoulliMean (r / V.card) V (fun S =>
        ∑ Δ ∈ 𝒯.regions S, max 1 ((r / V.card * (𝒯.conflict Δ ∩ V).card) ^ c)) ≤
      80 * m ! * 4 ^ m * (2 ^ c * c !) * (A * ((k + 1) ^ k + 1)) * r ^ k :=
  RegionScheme.bernoulliMean_sum_excess_pow_le h0 h3 hr hrV c

/-- **A bound for the expected size instead of (C3)** (pp. 161–162), with a real exponent `κ ≥ 0`:
if the expected number of regions is at most `B max (1, q n) ^ κ` for every probability `q ≤ 1/2`,
then for `1 ≤ r ≤ n / 2` and `p = r / n` the expected number of regions with `|I(Δ)| ≥ t n / r` is
at most `8 m! 4 ^ m B 2 ^ (-t) r ^ κ`. -/
theorem page_161_expected_size (h0 : 𝒯.DefinedByAtMost m) (V : Finset α) {B κ : ℝ} (hB : 0 ≤ B)
    (hκ : 0 ≤ κ)
    (h3 : ∀ q : ℝ, 0 ≤ q → q ≤ 1 / 2 →
      bernoulliMean q V (fun S => ((𝒯.regions S).card : ℝ)) ≤ B * max 1 (q * V.card) ^ κ)
    {r t : ℝ} (hr : 1 ≤ r) (hrV : r ≤ V.card / 2) (ht : 0 ≤ t) :
    bernoulliMean (r / V.card) V (fun S =>
        (({Δ ∈ 𝒯.regions S | t * (V.card / r) ≤ (𝒯.conflict Δ ∩ V).card} : Finset R).card : ℝ)) ≤
      8 * m ! * 4 ^ m * B * (2 : ℝ) ^ (-t) * r ^ κ := by
  have hV : (0 : ℝ) < V.card := by linarith
  have hp2 : r / V.card ≤ 1 / 2 := (div_le_iff₀ hV).2 (by linarith)
  have h1 : ∀ Δ, t * (V.card / r) ≤ ((𝒯.conflict Δ ∩ V).card : ℝ) ↔
      t ≤ 𝒯.excess (r / V.card) V Δ := fun Δ => by
    rw [RegionScheme.excess, ← mul_div_assoc, div_le_iff₀ (by linarith), div_mul_eq_mul_div,
      le_div_iff₀ hV, mul_comm r]
  simp only [h1]
  refine (RegionScheme.bernoulliMean_card_excess_le h0 (by positivity) hp2 (B := B * r ^ κ)
    (fun q hq hqp => (h3 q hq (hqp.trans hp2)).trans ?_) ht).trans (le_of_eq (by ring))
  have h2 : q * V.card ≤ r := by
    calc q * V.card ≤ r / V.card * V.card := mul_le_mul_of_nonneg_right hqp hV.le
      _ = r := div_mul_cancel₀ _ hV.ne'
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (max_le hr h2) hκ) hB

/-- **Optimal cuttings from (C0)–(C3)** (p. 161). For each `S ⊆ V` let the regions of `𝒯(S)` be
`d`-dimensional simplices that cover a set `Y ⊆ closure (interior Y)`, and let every hyperplane
`H i` that meets the interior of a simplex be in conflict with it. Then for `r ≥ 1` the set `Y` is
covered by at most `K r ^ k` simplices, the interior of each of which is met by at most `|V| / r` of
the hyperplanes. The constant `K` depends only on `d`, `m`, `A` and `k`. -/
theorem page_161_optimal_cuttings (d m k : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E], finrank ℝ E = d → ∀ {α : Type v} {R : Type w} [DecidableEq α]
      (𝒯 : RegionScheme α R), 𝒯.DefinedByAtMost m → 𝒯.SizeAtMost A k →
      ∀ (H : α → Set E) (V : Finset α) (β : R → AffineBasis (Fin (finrank ℝ E + 1)) ℝ E)
        (Y : Set E), Y ⊆ closure (interior Y) →
      (∀ S ⊆ V, Y ⊆ ⋃ Δ ∈ 𝒯.regions S, convexHull ℝ (range (β Δ))) →
      (∀ S ⊆ V, ∀ Δ ∈ 𝒯.regions S, ∀ i ∈ V,
        (H i ∩ interior (convexHull ℝ (range (β Δ)))).Nonempty → i ∈ 𝒯.conflict Δ) →
      ∀ r : ℝ, 1 ≤ r → ∃ ℱ : Finset (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E),
        (ℱ.card : ℝ) ≤ K * r ^ k ∧ Y ⊆ ⋃ f ∈ ℱ, convexHull ℝ (range f) ∧
        ∀ f ∈ ℱ, ((meetingInterior H V (convexHull ℝ (range f))).card : ℝ) ≤ V.card / r := by
  obtain ⟨K, hK, h⟩ := exists_simplices_card_le_of_scheme.{u, v, w} d m k hA
  refine ⟨K, hK, ?_⟩
  intro E _ _ _ hd α R _ 𝒯 h0 h3 H V β Y hY hcov hconf r hr
  obtain ⟨ℱ, h1, h2, h4, -⟩ := h hd 𝒯 h0 h3 H V β Y hY hcov (fun Δ hΔ => by
    obtain ⟨S, hS, hΔ⟩ := RegionScheme.mem_allRegions.1 hΔ
    exact hconf S hS Δ hΔ) r hr
  exact ⟨ℱ, h1, h2, h4⟩

end LecturesOnDiscreteGeometry
