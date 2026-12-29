module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Cuttings.SampledTrapezoids

/-!
# Chapter 4: A weaker cutting lemma by random draws

J. Matoušek, *Lectures on Discrete Geometry*, Section 4.6, pp. 71–72.

A family of `n` nonvertical lines is given by the pairs `l i = (a, b)`; the line `l i` is the graph
of `lineHeight (l i) x = a x + b`. A sequence of `s` independent random draws with replacement is a
function `ω : Fin s → Fin n`, all `n ^ s` functions are equally likely, and `drawn ω` is the set of
the lines that are drawn. The cells of the arrangement of the drawn lines are divided into
generalized trapezoids by the vertical decomposition `lineDecomposition l (drawn ω)`, and a
trapezoid with four sides is divided into two triangles by a diagonal.
-/

public section

open Module TopComb.KSets TopComb.Cuttings

namespace LecturesOnDiscreteGeometry

variable {n : ℕ}

/-- **The probability of missing a large set** (p. 71): if `|I| > n / r` and `s ≥ 6 r ln n`, then
`s` random draws from `n` elements all miss the set `I` with probability at most `n ^ (-6)`. -/
theorem page_71_missed_lines {r : ℝ} (hr : 0 < r) (hn : 1 ≤ n) {s : ℕ}
    (hs : 6 * r * Real.log n ≤ s) {I : Finset (Fin n)} (hI : (n : ℝ) / r < I.card) :
    ({ω : Fin s → Fin n | ∀ a, ω a ∉ I}.ncard : ℝ) / (n : ℝ) ^ s ≤ 1 / (n : ℝ) ^ 6 := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := card_draws_disjoint_le (ι := Fin n) hr (by rwa [Fintype.card_fin]) (s := s)
    (by rwa [Fintype.card_fin]) (I := I) (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin, ← Set.ncard_coe_finset, Finset.coe_filter_univ] at h1
  have h2 : {ω : Fin s → Fin n | Disjoint I (drawn ω)} = {ω | ∀ a, ω a ∉ I} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.disjoint_right, mem_drawn, forall_exists_index,
      forall_apply_eq_imp_iff]
  rw [h2] at h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- **The number of the interesting trapezoids** (p. 72): the trapezoids that occur in the vertical
decomposition for some subset of `n` lines are at most `n (n - 1) (2 n - 1)² + 2 n³ + 1`, and for
`n ≥ 2` this is less than `n ^ 6`. -/
theorem page_72_interesting_trapezoids (l : Fin n → ℝ × ℝ) :
    {Δ | ∃ S, Δ ∈ lineDecomposition l S}.Finite ∧
    ({Δ | ∃ S, Δ ∈ lineDecomposition l S}.ncard : ℝ) ≤
      n * (n - 1) * (2 * n - 1) ^ 2 + 2 * n ^ 3 + 1 ∧
    (2 ≤ n → ({Δ | ∃ S, Δ ∈ lineDecomposition l S}.ncard : ℝ) < (n : ℝ) ^ 6) := by
  have h1 : {Δ | ∃ S, Δ ∈ lineDecomposition l S} ⊆ possibleTrapezoids l := by
    rintro Δ ⟨S, hS⟩
    exact mem_possibleTrapezoids hS
  have h2 : ({Δ | ∃ S, Δ ∈ lineDecomposition l S}.ncard : ℝ) ≤ (possibleTrapezoids l).card := by
    rw [← Set.ncard_coe_finset]
    exact_mod_cast Set.ncard_le_ncard h1 (Finset.finite_toSet _)
  refine ⟨(Finset.finite_toSet _).subset h1, h2.trans ?_, fun hn => h2.trans_lt ?_⟩
  · have h3 := card_possibleTrapezoids_le l
    rwa [Fintype.card_fin] at h3
  · have h3 := card_possibleTrapezoids_lt l (by rwa [Fintype.card_fin])
    rwa [Fintype.card_fin] at h3

/-- **Lemma 4.6.1** (p. 71). Let `n ≥ 2` nonvertical lines be given, `r > 0`, and let `S` be the set
of the lines that occur in `s ≥ 6 r ln n` random draws. With positive probability the interior of no
trapezoid of the vertical decomposition for `S` meets more than `n / r` lines: fewer than all `n ^
s` sequences of draws do not have this property. -/
theorem lemma_4_6_1 (l : Fin n → ℝ × ℝ) (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) {s : ℕ}
    (hs : 6 * r * Real.log n ≤ s) :
    {ω : Fin s → Fin n | ¬ ∀ Δ ∈ lineDecomposition l (drawn ω),
      ({i | ∃ p ∈ interior Δ, lineHeight (l i) p.1 = p.2}.ncard : ℝ) ≤ n / r}.ncard < n ^ s ∧
    ∃ ω : Fin s → Fin n, ∀ Δ ∈ lineDecomposition l (drawn ω),
      ({i | ∃ p ∈ interior Δ, lineHeight (l i) p.1 = p.2}.ncard : ℝ) ≤ n / r := by
  classical
  have hcard : ∀ Δ, {i | ∃ p ∈ interior Δ, lineHeight (l i) p.1 = p.2}.ncard =
      (lineConflicts l Δ).card := fun Δ => by
    rw [← Set.ncard_coe_finset, coe_lineConflicts]
  have hn' : 2 ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  have hs' : 6 * r * Real.log (Fintype.card (Fin n)) ≤ s := by rwa [Fintype.card_fin]
  constructor
  · have h1 := card_draws_lt l hn' hr hs'
    rw [Fintype.card_fin, ← Set.ncard_coe_finset, Finset.coe_filter_univ] at h1
    refine lt_of_eq_of_lt ?_ h1
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, hcard]
    push Not
    rfl
  · obtain ⟨ω, hω⟩ := exists_draws l hn' hr hs'
    refine ⟨ω, fun Δ hΔ => ?_⟩
    have h1 := hω Δ hΔ
    rwa [Fintype.card_fin, ← hcard] at h1

/-- **The weaker cutting lemma** (pp. 71–72): for every set of `n ≥ 2` lines in the plane and every
`r ≥ 1` there is a `1/r`-cutting with at most `200 r² ln² n` generalized triangles, whose interiors
are disjoint. The lines need not be in general position. -/
theorem page_71_weaker_cutting_lemma
    (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hL : ∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) (hn : 2 ≤ L.card) {r : ℝ} (hr : 1 ≤ r) :
    ∃ 𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2))),
      IsCutting (fun ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) =>
        (ℓ : Set (EuclideanSpace ℝ (Fin 2)))) L r 𝒞 ∧
      (𝒞.card : ℝ) ≤ 200 * r ^ 2 * Real.log L.card ^ 2 ∧
      (𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint interior := by
  obtain ⟨g, hg⟩ := exists_forms_of_lines finrank_euclideanSpace_fin L hL
  obtain ⟨𝒞, h1, h2⟩ := exists_isCutting_log finrank_euclideanSpace_fin g L
    (fun ℓ hℓ => (hg ℓ hℓ).1) hn hr
  exact ⟨𝒞, h1.congr_sets fun ℓ hℓ => (hg ℓ hℓ).2, h2⟩

end LecturesOnDiscreteGeometry
