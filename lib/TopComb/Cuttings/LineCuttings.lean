module

public import TopComb.Cuttings.LimitCuttings
public import TopComb.Cuttings.TrapezoidCuttings
public import TopComb.KSets.LinePerturbation

@[expose] public section

/-!
# The cutting lemma for lines with an explicit constant

A finite family of lines in a plane is the limit of families of non-vertical lines in general
position. So a bound for the size of `1/r`-cuttings in general position holds for all families. With
the cuttings from simplified levels this gives the cutting lemma with the constant `512`.

## Main results

* `exists_isCutting_of_forall_linesInGeneralPosition`: **the reduction to general position**.
* `exists_isCutting_lines`: **the cutting lemma for lines**: at most `512 r²` generalized triangles.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Lemma 4.5.3 and p. 73.
-/

noncomputable section

open Module Set Filter Topology TopComb.KSets

namespace TopComb.Cuttings

variable {ι : Type*}

/-- An affine form on `ℝ × ℝ` in coordinates. -/
theorem exists_eq_planeForm (g : ℝ × ℝ →ᵃ[ℝ] ℝ) : ∃ a b c : ℝ, g = planeForm a b c := by
  refine ⟨g.linear (1, 0), g.linear (0, 1), g 0, ?_⟩
  ext p
  have h1 := g.linear_apply_vsub p 0
  have h2 : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [vsub_eq_sub, sub_zero, vsub_eq_sub] at h1
  rw [planeForm_apply]
  have h3 : g.linear p = p.1 * g.linear (1, 0) + p.2 * g.linear (0, 1) := by
    conv_lhs => rw [h2]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linarith

/-- **Perturbation to general position**: finitely many affine forms on `ℝ × ℝ` are pointwise limits
of forms whose zero sets are non-vertical lines in general position. -/
theorem exists_tendsto_linesInGeneralPosition [Finite ι] (a b c : ι → ℝ) :
    ∃ (l : ℕ → ι → ℝ × ℝ) (k : ℕ → ι → ℝ × ℝ →ᵃ[ℝ] ℝ), (∀ n, LinesInGeneralPosition (l n)) ∧
      (∀ n i, {p | k n i p = 0} = lineSet (l n) i) ∧
      ∀ i p, Tendsto (fun n => k n i p) atTop (𝓝 (planeForm (a i) (b i) (c i) p)) := by
  classical
  have := Fintype.ofFinite ι
  -- the coefficients of `y`
  let β : ℕ → ι → ℝ := fun n i => if b i = 0 then 1 / ((n : ℝ) + 1) else b i
  have hβ : ∀ n i, β n i ≠ 0 := fun n i => by
    simp only [β]
    split_ifs with h
    exacts [by positivity, h]
  have hβlim : ∀ i, Tendsto (fun n => β n i) atTop (𝓝 (b i)) := fun i => by
    by_cases h : b i = 0
    · simp only [β, h, ite_true]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    · simp only [β, h, ite_false]
      exact tendsto_const_nhds
  let ℓ : ℕ → ι → ℝ × ℝ := fun n i => (-(a i) / β n i, -(c i) / β n i)
  let ε : ℕ → ι → ℝ := fun n i => 1 / ((n : ℝ) + 1) / |β n i|
  have hε : ∀ n i, 0 < ε n i := fun n i => div_pos (by positivity) (abs_pos.2 (hβ n i))
  have h1 : ∀ n, ∃ l' ∈ Set.pi univ fun i => Metric.ball (ℓ n i) (ε n i),
      LinesInGeneralPosition l' := fun n =>
    exists_linesInGeneralPosition_mem (set_pi_mem_nhds Set.finite_univ fun i _ =>
      Metric.ball_mem_nhds _ (hε n i))
  choose l hl hgen using h1
  have hdist : ∀ n i, |β n i| * dist (l n i) (ℓ n i) ≤ 1 / ((n : ℝ) + 1) := fun n i => by
    have h2 : dist (l n i) (ℓ n i) < ε n i := hl n i (mem_univ i)
    have h3 := abs_pos.2 (hβ n i)
    rw [mul_comm]
    exact ((lt_div_iff₀ h3).1 h2).le
  refine ⟨l, fun n i => planeForm (-(β n i * (l n i).1)) (β n i) (-(β n i * (l n i).2)), hgen,
    fun n i => ?_, fun i p => ?_⟩
  · ext p
    simp only [mem_ofPred_eq, planeForm_apply, lineSet, lineHeight]
    constructor
    · intro h
      have h2 : β n i * (p.2 - ((l n i).1 * p.1 + (l n i).2)) = 0 := by linear_combination h
      linarith [(mul_eq_zero.1 h2).resolve_left (hβ n i)]
    · intro h
      rw [← h]
      ring
  · have hz : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n => -(β n i * (l n i).1)) atTop (𝓝 (a i)) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hz)
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
        (le_max_left (dist (l n i).1 (ℓ n i).1) (dist (l n i).2 (ℓ n i).2)) (abs_nonneg _)).trans
        (hdist n i))
      rw [Real.dist_eq, Real.dist_eq, ← abs_mul, ← abs_neg]
      congr 1
      simp only [ℓ]
      field_simp [hβ n i]
      ring
    have h3 : Tendsto (fun n => -(β n i * (l n i).2)) atTop (𝓝 (c i)) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hz)
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
        (le_max_right (dist (l n i).1 (ℓ n i).1) (dist (l n i).2 (ℓ n i).2)) (abs_nonneg _)).trans
        (hdist n i))
      rw [Real.dist_eq, Real.dist_eq, ← abs_mul, ← abs_neg]
      congr 1
      simp only [ℓ]
      field_simp [hβ n i]
      ring
    simp only [planeForm_apply]
    exact ((h2.mul_const _).add ((hβlim i).mul_const _)).add h3

/-- **The reduction to general position** (J. Matoušek, *Lectures on Discrete Geometry*, p. 73): if
all families of non-vertical lines in general position with the index set `ι` have `1/r`-cuttings
with at most `N` members and disjoint interiors, then so have all families of lines `h i = 0`,
`i ∈ ι`, in a plane. The lines may be vertical, parallel, concurrent or repeated. -/
theorem exists_isCutting_of_forall_linesInGeneralPosition [Fintype ι] {r : ℝ} {N : ℕ}
    (H : ∀ l : ι → ℝ × ℝ, LinesInGeneralPosition l → ∃ 𝒞 : Finset (Set (ℝ × ℝ)),
      IsCutting (lineSet l) Finset.univ r 𝒞 ∧ 𝒞.card ≤ N ∧
        (𝒞 : Set (Set (ℝ × ℝ))).PairwiseDisjoint interior)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : finrank ℝ E = 2) (h : ι → E →ᵃ[ℝ] ℝ) (hh : ∀ i, ∃ x, h i x ≠ 0) :
    ∃ 𝒞 : Finset (Set E), IsCutting (fun i => {x | h i x = 0}) Finset.univ r 𝒞 ∧ 𝒞.card ≤ N ∧
      (𝒞 : Set (Set E)).PairwiseDisjoint interior := by
  classical
  let e : E ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  let g : ι → ℝ × ℝ →ᵃ[ℝ] ℝ := fun i =>
    (h i).comp e.symm.toLinearEquiv.toLinearMap.toAffineMap
  have hg : ∀ i x, g i (e x) = h i x := fun i x => by
    change h i (e.symm (e x)) = h i x
    rw [e.symm_apply_apply]
  choose a b c habc using fun i => exists_eq_planeForm (g i)
  obtain ⟨l, k, h1, h2, h3⟩ := exists_tendsto_linesInGeneralPosition a b c
  obtain ⟨𝒞, h4, h5, h6⟩ := exists_isCutting_of_tendsto (h := g) (V := Finset.univ) (r := r)
    (N := N)
    (fun i _ => by
      obtain ⟨x, hx⟩ := hh i
      exact ⟨e x, by rwa [hg]⟩) (h' := k) (fun i _ x => by
      rw [habc]
      exact h3 i x) fun n => by
      simp only [h2]
      exact H (l n) (h1 n)
  refine ⟨𝒞.image (e ⁻¹' ·), ?_, Finset.card_image_le.trans h5,
    pairwiseDisjoint_interior_preimage e h6⟩
  convert h4.preimage e using 2 with i
  ext x
  exact (by rw [hg] : h i x = 0 ↔ g i (e x) = 0)

/-- **The cutting lemma for lines with an explicit constant** (J. Matoušek, *Lectures on Discrete
Geometry*, Lemma 4.5.3): for every finite family of lines `h i = 0`, `i ∈ V`, in a plane and every
`r ≥ 1` there is a `1/r`-cutting with at most `512 r²` generalized triangles, whose interiors are
disjoint. The lines may be parallel, concurrent or repeated. -/
theorem exists_isCutting_lines {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 2) (h : ι → E →ᵃ[ℝ] ℝ) (V : Finset ι)
    (hh : ∀ i ∈ V, ∃ x, h i x ≠ 0) {r : ℝ} (hr : 1 ≤ r) :
    ∃ 𝒞 : Finset (Set E), IsCutting (fun i => {x | h i x = 0}) V r 𝒞 ∧
      (𝒞.card : ℝ) ≤ 512 * r ^ 2 ∧ (𝒞 : Set (Set E)).PairwiseDisjoint interior := by
  obtain ⟨𝒞, h1, h2, h3⟩ := exists_isCutting_of_forall_linesInGeneralPosition (ι := V)
    (r := r) (N := ⌊512 * r ^ 2⌋₊) (fun l hl => by
      obtain ⟨𝒞, h1, h2, h3⟩ := exists_isCutting_of_linesInGeneralPosition hl hr
      exact ⟨𝒞, h1, Nat.le_floor h2, h3⟩) hE (fun i => h i) fun i => hh i i.2
  exact ⟨𝒞, h1.of_subtype, (Nat.le_floor_iff (by positivity)).1 h2, h3⟩

/-- A cutting depends only on the sets `H i` with `i ∈ V`. -/
theorem IsCutting.congr_sets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H H' : ι → Set E}
    {V : Finset ι} {r : ℝ} {𝒞 : Finset (Set E)} (h : IsCutting H V r 𝒞)
    (hH : ∀ i ∈ V, H i = H' i) : IsCutting H' V r 𝒞 := by
  refine ⟨h.1, h.2, h.3, fun Δ hΔ => ?_⟩
  have h1 : meetingInterior H' V Δ = meetingInterior H V Δ := by
    ext i
    simp only [mem_meetingInterior]
    exact and_congr_right fun hi => by rw [hH i hi]
  rw [h1]
  exact h.4 Δ hΔ

/-- The lines of a finite set of one-dimensional affine subspaces of a plane are zero sets of affine
forms. -/
theorem exists_forms_of_lines {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 2) (L : Finset (AffineSubspace ℝ E))
    (hL : ∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) : ∃ h : AffineSubspace ℝ E → E →ᵃ[ℝ] ℝ,
      ∀ ℓ ∈ L, (∃ x, h ℓ x ≠ 0) ∧ {x | h ℓ x = 0} = (ℓ : Set E) := by
  have h1 : ∀ ℓ : AffineSubspace ℝ E, ∃ g : E →ᵃ[ℝ] ℝ,
      ℓ ∈ L → (∃ x, g x ≠ 0) ∧ {x | g x = 0} = (ℓ : Set E) := by
    intro ℓ
    by_cases hℓ : ℓ ∈ L
    · have h2 : (ℓ : Set E).Nonempty := by
        by_contra h0
        rw [Set.not_nonempty_iff_eq_empty, AffineSubspace.coe_eq_bot_iff] at h0
        have h3 := hL ℓ hℓ
        rw [h0, AffineSubspace.direction_bot, finrank_bot] at h3
        exact zero_ne_one h3
      obtain ⟨g, h3, h4⟩ := exists_eq_setOf_eq_zero ℓ h2 (by rw [hL ℓ hℓ, hE])
      exact ⟨g, fun _ => ⟨h3, h4.symm⟩⟩
    · exact ⟨0, fun h => absurd h hℓ⟩
  choose h hh using h1
  exact ⟨h, hh⟩

end TopComb.Cuttings
