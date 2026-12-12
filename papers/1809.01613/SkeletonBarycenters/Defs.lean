module

public import TopComb.Polytope.Simplex

@[expose] public section

/-!
# The predicate `𝒫(d; k₁, …, kₙ)`, the coefficient sets `Λ(n, k)`, and two points of `Δ^d`

Definitions for M. G. Dobbins, F. Frick, *Barycenters of points in polytope skeleta*
(arXiv:1809.01613).

* `BarycenterProp d κ`: the predicate `𝒫(d; k₁, …, kₙ)` of Section 2: for every polytope `P` of
  dimension at most `d` and every target point `p ∈ P` there are `xᵢ ∈ P^{(kᵢ)}` with barycenter
  `p`.
* `Lambda n k`: the set `Λ(n, k)` of Section 3 of positive, sorted coefficient vectors with sum `1`
  that are realized in the `k`-skeleton of every `nk`-polytope `P ⊂ ℝ^{nk}` with `0 ∈ P`.
* `ctr d`: the barycenter of `Δ^d`; `lemma24Point n d`: the target point of Lemma 2.4.

The simplex `Δ^d ⊂ ℝ^{d+1}` is `TopComb.Simplex d`, and `P^{(k)}` is
`TopComb.Polytope.skeleton P k`.
-/

noncomputable section

open TopComb TopComb.Polytope

namespace SkeletonBarycenters

/-- The predicate `𝒫(d; k₁, …, kₙ)` of arXiv:1809.01613, Section 2: for every polytope `P` of
dimension at most `d` and every target point `p ∈ P` there are points `xᵢ ∈ P^{(kᵢ)}` whose
barycenter is `p`. -/
def BarycenterProp (d : ℕ) {n : ℕ} (κ : Fin n → ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (P : Set E),
    Convex.IsPolytope P → Convex.affineDim P ≤ d → ∀ p ∈ P,
      ∃ x : Fin n → E, (∀ i, x i ∈ skeleton P (κ i)) ∧ (n : ℝ)⁻¹ • ∑ i, x i = p

/-- The set `Λ(n, k)` of arXiv:1809.01613, Section 3: the coefficient vectors `λ` with
`λᵢ > 0`, `∑ λᵢ = 1` and `λ₁ ≥ ⋯ ≥ λₙ` such that for every `nk`-polytope `P ⊂ ℝ^{nk}` with
`0 ∈ P` there are `x₁, …, xₙ ∈ P^{(k)}` with `∑ λᵢ xᵢ = 0`. -/
def Lambda (n k : ℕ) : Set (Fin n → ℝ) :=
  {w | (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ Antitone w ∧
    ∀ P : Set (Fin (n * k) → ℝ), Convex.IsPolytope P → Convex.affineDim P = n * k → 0 ∈ P →
      ∃ x : Fin n → Fin (n * k) → ℝ, (∀ i, x i ∈ skeleton P k) ∧ ∑ i, w i • x i = 0}

/-- The barycenter `(1/(d+1), …, 1/(d+1))` of `Δ^d`. -/
def ctr (d : ℕ) : Fin (d + 1) → ℝ := fun _ => ((d : ℝ) + 1)⁻¹

/-- The target point of arXiv:1809.01613, Lemma 2.4: `d` coordinates `(d − 1/2)/(dn)` and the
last coordinate `(n − d + 1/2)/n`. -/
def lemma24Point (n d : ℕ) : Fin (d + 1) → ℝ :=
  fun j => if j = Fin.last d then ((n : ℝ) - d + 1 / 2) / n else ((d : ℝ) - 1 / 2) / (d * n)

theorem ctr_mem (d : ℕ) : ctr d ∈ Simplex d := by
  refine ⟨fun _ => by unfold ctr; positivity, ?_⟩
  simp only [ctr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-- The point of Lemma 2.4 lies in `Δ^d` for `1 ≤ d ≤ n`. -/
theorem lemma24Point_mem {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) : lemma24Point n d ∈ Simplex d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdn' : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hn : (0 : ℝ) < n := by linarith
  refine ⟨fun j => ?_, ?_⟩
  · unfold lemma24Point
    split_ifs
    · exact div_nonneg (by linarith) hn.le
    · exact div_nonneg (by linarith) (by positivity)
  · rw [Fin.sum_univ_castSucc]
    simp only [lemma24Point, Fin.castSucc_ne_last, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

end SkeletonBarycenters
