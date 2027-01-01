module

public import TopComb.FacetTransversals.PatchedBounds
public import TopComb.FacetTransversals.Eleven

/-!
# The two series of spheres in dimensions three and five

The full blocks are indexed from zero and a final partial block is allowed,
so the limits concern all vertex counts. Each full block being replaced is
required to be a proper subinterval, as in Section 5.1 of arXiv:2407.19693.
-/

@[expose] public section

open Finset Filter Topology

namespace TopComb.FacetTransversals

noncomputable section

variable {b k d : ℕ} {L : List (Finset (Fin b))} {z : Fin b → ℚ}

/-- The set of `n` vertices, ordered in blocks of length `b`. -/
def vertices (n b : ℕ) := ground (n / b) b (n % b)

theorem card_vertices (n : ℕ) (hb : 0 < b) : #(vertices n b) = n := by
  rw [vertices, card_ground _ (Nat.mod_lt n hb), Nat.div_add_mod']

/-- A fixed separation of the blocks satisfying the divided-difference bound. -/
def spacing (d : ℕ) (z : Fin b → ℚ) := (exists_spaced d z).choose

theorem spacing_spec (d : ℕ) (z : Fin b → ℚ) : Spaced (spacing d z) d z :=
  (exists_spaced d z).choose_spec

/-- The original cyclic facets outside the full blocks and one copy of `L`
inside each full block. -/
def series (d : ℕ) (z : Fin b → ℚ) (L : List (Finset (Fin b))) (n : ℕ) :=
  replacements (n / b) (n % b) d (spacing d z) L

/-- Transversal ratio of the modified family. -/
def seriesRatio (d : ℕ) (z : Fin b → ℚ) (L : List (Finset (Fin b))) (n : ℕ) : ℝ :=
  (transversalNumber (vertices n b) (series d z L n) : ℝ) / n

theorem series_realized (hl : LowerList (d + 1) z L) (hd : 2 ≤ d)
    (he : Even (d + 1)) (hb : d + 1 ≤ b) {n : ℕ} (hn : b < n) :
    ∃ p : Fin (n / b + 1) × Fin b → EuclideanSpace ℝ (Fin (d + 1)),
      BoundaryRealization (vertices n b) (series (d + 1) z L n) p := by
  have h : b < #(vertices n b) := by rw [card_vertices n (by omega : 0 < b)]; exact hn
  exact ⟨_, replacements_realization (spacing_spec _ _) hl he hd (hb.trans_lt h) h⟩

private theorem ratio_bounds (hb : b + 1 = 2 * (2 * k)) (hk : 2 ≤ k) (hl : evenSites b ∈ L)
    (z : Fin b → ℚ) (n : ℕ) :
    let t : ℝ := transversalNumber (vertices n b) (series (2 * k) z L n)
    (n : ℝ) / b * ↑(2 * k) - ↑(k * (2 * k)) ≤ t ∧
      t ≤ (n : ℝ) / b * ↑(2 * k) + ↑(2 * k) + b := by
  let m := n / b
  let t := transversalNumber (vertices n b) (series (2 * k) z L n)
  have hb' : 0 < b := by omega
  have hp : (0 : ℝ) < b := by positivity
  have he : m * b + n % b = n := Nat.div_add_mod' n b
  have hr := Nat.mod_lt n hb'
  have hlo : (m : ℝ) ≤ n / (b : ℝ) := by
    rw [le_div_iff₀ hp]
    exact_mod_cast (by omega : m * b ≤ n)
  have hhi : (n : ℝ) / b ≤ m + 1 := by
    rw [div_le_iff₀ hp]
    exact_mod_cast (show n ≤ (m + 1) * b by rw [Nat.add_mul]; omega)
  have h : (m + 1) * (2 * k) - k * (2 * k) ≤ t ∧ t ≤ (m + 1) * (2 * k) + b :=
    replacement_bounds hb hk (spacing_spec _ z).large hl
  have h₁ : ((m : ℝ) + 1) * ↑(2 * k) ≤ (t : ℝ) + ↑(k * (2 * k)) := by
    exact_mod_cast (Nat.sub_le_iff_le_add.1 h.1)
  have h₂ : (t : ℝ) ≤ ((m : ℝ) + 1) * ↑(2 * k) + b := by exact_mod_cast h.2
  constructor
  · exact sub_le_iff_le_add.2 ((mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg _)).trans h₁)
  refine h₂.trans (add_le_add_left ?_ _)
  rw [add_mul, one_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg _)) _

/-- The limit of the transversal ratios in the presence of the alternating
facet, with all vertex counts and arbitrary valid local lists. -/
theorem tendsto_seriesRatio (hb : b + 1 = 2 * (2 * k)) (hk : 2 ≤ k)
    (hl : evenSites b ∈ L) (z : Fin b → ℚ) :
    Tendsto (seriesRatio (2 * k) z L) atTop (𝓝 ((↑(2 * k) : ℝ) / b)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C := k * (2 * k) + 2 * k + b
  obtain ⟨N, hN⟩ := exists_nat_gt ((C : ℝ) / ε)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hp : 0 < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hC : (C : ℝ) < ε * n := by
    rw [mul_comm, ← div_lt_iff₀ hε]
    exact hN.trans_le (Nat.cast_le.2 (by omega))
  have h₁ : (↑(k * (2 * k)) : ℝ) ≤ C := by
    exact_mod_cast (show k * (2 * k) ≤ C by dsimp [C]; omega)
  have h₂ : (↑(2 * k) : ℝ) + b ≤ C := by
    exact_mod_cast (show 2 * k + b ≤ C by dsimp [C]; omega)
  obtain ⟨hlo, hhi⟩ := ratio_bounds hb hk hl z n
  have he : (↑(2 * k) : ℝ) / b * n = n / (b : ℝ) * ↑(2 * k) := by ring
  rw [seriesRatio, Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hp, add_mul, he, neg_mul]
    linarith
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hp, add_mul, he]
  linarith

/-- The facets of `Λₙ`, with zero-based vertex labels. -/
def lambdaFamily (n : ℕ) := series 4 sevenHeight sevenList n

/-- The facets of `Πₙ`, with zero-based vertex labels. -/
def piFamily (n : ℕ) := series 6 elevenHeight elevenList n

/-- **Theorem 5.5** of arXiv:2407.19693. The family `Λₙ` realizes a PL
three-sphere, in fact the boundary of a simplicial four-polytope. -/
theorem lambda_sphere {n : ℕ} (hn : 7 < n) :
    ∃ p : Fin (n / 7 + 1) × Fin 7 → EuclideanSpace ℝ (Fin 4),
      BoundaryRealization (vertices n 7) (lambdaFamily n) p :=
  series_realized seven_lower (by decide) (by decide) (by decide) hn

/-- **Theorem 5.5** of arXiv:2407.19693. The limiting ratio for `Λₙ`. -/
theorem lambda_limit :
    Tendsto (fun n => (transversalNumber (vertices n 7) (lambdaFamily n) : ℝ) / n)
      atTop (𝓝 (4 / 7)) := by
  have h := tendsto_seriesRatio (L := sevenList) (k := 2) (by decide) (by decide)
    (by decide +kernel) sevenHeight
  norm_num at h
  exact h

/-- **Theorem 5.6** of arXiv:2407.19693. The family `Πₙ` realizes a PL
five-sphere, in fact the boundary of a simplicial six-polytope. -/
theorem pi_sphere {n : ℕ} (hn : 11 < n) :
    ∃ p : Fin (n / 11 + 1) × Fin 11 → EuclideanSpace ℝ (Fin 6),
      BoundaryRealization (vertices n 11) (piFamily n) p :=
  series_realized eleven_lower (by decide) (by decide) (by decide) hn

/-- **Theorem 5.6** of arXiv:2407.19693. The limiting ratio for `Πₙ`. -/
theorem pi_limit :
    Tendsto (fun n => (transversalNumber (vertices n 11) (piFamily n) : ℝ) / n)
      atTop (𝓝 (6 / 11)) := by
  have h := tendsto_seriesRatio (L := elevenList) (k := 3) (by decide) (by decide)
    (by decide +kernel) elevenHeight
  norm_num at h
  exact h

end

end TopComb.FacetTransversals
