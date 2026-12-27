module

public import TopComb.MultiNecklace.Cells
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

/-!
# Splitting multidimensional necklaces

The higher-dimensional necklace theorem of M. de Longueville and R. T. Živaljević, *Splitting
multidimensional necklaces* (arXiv:math/0610800): let `n` continuous probability measures on the
cube `[0, 1]^ι` and numbers `m i ≥ 0` with `∑ i, m i = n (k - 1)` be given. Then the cube can be cut
by `m i` hyperplanes perpendicular to `e_i`, for all `i`, and the cells can be distributed among `k`
persons such that every person gets exactly `1 / k` of every measure.

* `exists_fair_division`: the theorem for probability measures for which the hyperplanes
  perpendicular to the axes are null sets.
* `exists_fair_division_of_absolutelyContinuous`: the case of measures with densities.
* `exists_fair_division_square`: two persons and a square.
* `exists_fair_division_signedMeasure`: signed measures.
* `exists_fair_division_integral`: the common generalization, for the integrals of `n` functions
  with respect to a finite measure.

For a prime power `k` the proof uses divisions into successive slabs, which are parametrized by
the join of `n (k - 1) + 1` copies of `Fin k` (`TopComb.MultiNecklace.SlabRegions`). The
configuration space `Ω(m; G)` of all labelled divisions, its topological shelling and its
connectivity are in `TopComb.MultiNecklace.Connectivity`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace TopComb.MultiNecklace

variable {ι : Type*} [Fintype ι] {n k : ℕ}

omit [Fintype ι] in
/-- Cuts can be added such that there are exactly `m i` of them in direction `i`. -/
theorem exists_superset_card_eq {S : ι → Finset ℝ} {m : ι → ℕ} (hS : ∀ i, (S i).card ≤ m i)
    (hS' : ∀ i, ∀ s ∈ S i, 0 < s ∧ s < 1) :
    ∃ T : ι → Finset ℝ, (∀ i, S i ⊆ T i) ∧ (∀ i, (T i).card = m i) ∧
      ∀ i, (T i : Set ℝ) ⊆ Ioo 0 1 := by
  classical
  have h (i : ι) : ∃ T : Finset ℝ, S i ⊆ T ∧ T.card = m i ∧ (T : Set ℝ) ⊆ Ioo 0 1 := by
    obtain ⟨t, ht, hcard⟩ := ((Ioo_infinite (zero_lt_one (α := ℝ))).sdiff
      (S i).finite_toSet).exists_subset_card_eq (m i - (S i).card)
    refine ⟨S i ∪ t, Finset.subset_union_left, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun s hs hst => (ht hst).2 hs),
        hcard, Nat.add_sub_cancel' (hS i)]
    · intro s hs
      rcases Finset.mem_union.1 hs with hs | hs
      · exact hS' i s hs
      · exact (ht hs).1
  choose T h1 h2 h3 using h
  exact ⟨T, h1, h2, h3⟩

/-- **The higher-dimensional necklace theorem for integrals.** Let `μ` be a finite measure on the
cube `[0, 1]^ι` that vanishes on all hyperplanes perpendicular to the axes, let `f 1, …, f n` be
integrable functions, and let `∑ i, m i = n (k - 1)`. The cube can be cut by exactly `m i`
hyperplanes perpendicular to `e_i`, for all `i`, and the cells can be distributed among `k` persons
such that every person gets the share `1 / k` of the integral of every `f l`. -/
theorem exists_fair_division_integral (hk : 1 ≤ k) (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ]
    (hcube : μ (Icc 0 1)ᶜ = 0) (hμ : ∀ i a, μ {x | x i = a} = 0) (f : Fin n → (ι → ℝ) → ℝ)
    (hf : ∀ l, Integrable (f l) μ) (m : ι → ℕ) (hm : ∑ i, m i = n * (k - 1)) :
    ∃ S : ι → Finset ℝ, (∀ i, (S i).card = m i) ∧ (∀ i, (S i : Set ℝ) ⊆ Ioo 0 1) ∧
      ∃ ω : cells S → Fin k, ∀ l j, ∫ x in share S ω j, f l x ∂μ = (∫ x, f l x ∂μ) / k := by
  have hne : ∀ a : ℝ, ∀ᵐ x ∂μ, ∀ i, x i ≠ a := fun a =>
    ae_all_iff.2 fun i => by simpa [ae_iff] using hμ i a
  have hIcc : ∀ᵐ x ∂μ, x ∈ Icc (0 : ι → ℝ) 1 := by rwa [ae_iff]
  have hopen : ∀ᵐ x ∂μ, x ∈ openCube ι := by
    filter_upwards [hIcc, hne 0, hne 1] with x hx h0 h1 i
    exact ⟨(hx.1 i).lt_of_ne' (h0 i), (hx.2 i).lt_of_ne (h1 i)⟩
  obtain ⟨S₀, hS₀, hS₀', c, -, hc, h⟩ := hasFairDivisions n hk μ hopen hμ f hf m hm
  obtain ⟨S, hsub, hcard, hS⟩ := exists_superset_card_eq hS₀ hS₀'
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨ω, hω⟩ := exists_labelling_of_isBoxColoring (hc.mono hsub)
  refine ⟨S, hcard, hS, ω, fun l j => ?_⟩
  rw [← h l j]
  refine setIntegral_congr_set ?_
  have hcut : ∀ᵐ x ∂μ, ∀ i, ∀ s ∈ S i, x i ≠ s := ae_all_iff.2 fun i =>
    (ae_ball_iff (S i).countable_toSet).2 fun s _ => (hne s).mono fun x hx => hx i
  filter_upwards [hIcc, hopen, hcut] with x hx hxo hxs
  exact hω x hxo (mem_cutCube.2 ⟨hx, fun i hi => hxs i _ hi rfl⟩) j

/-- **The higher-dimensional necklace theorem** (Theorem 7 of arXiv:math/0610800, M. de Longueville
and R. T. Živaljević). Let `μ 1, …, μ n` be probability measures on the cube `[0, 1]^ι` that vanish
on all hyperplanes perpendicular to the axes, let `k ≥ 1`, and let `m i ≥ 0` be numbers with
`∑ i, m i = n (k - 1)`. There are sets `S i ⊆ (0, 1)` with exactly `m i` elements and a labelling of
the cells into which the hyperplanes `{x | x i = s}`, for `s ∈ S i`, dissect the cube by the numbers
`1, …, k` such that the union of the cells with label `j` has measure `1 / k` with respect to every
`μ l`. For `ι` with one element this is Alon's necklace theorem. -/
theorem exists_fair_division (hk : 1 ≤ k) (μ : Fin n → Measure (ι → ℝ))
    [∀ l, IsProbabilityMeasure (μ l)] (hcube : ∀ l, μ l (Icc 0 1) = 1)
    (hμ : ∀ l i a, μ l {x | x i = a} = 0) (m : ι → ℕ) (hm : ∑ i, m i = n * (k - 1)) :
    ∃ S : ι → Finset ℝ, (∀ i, (S i).card = m i) ∧ (∀ i, (S i : Set ℝ) ⊆ Ioo 0 1) ∧
      ∃ ω : cells S → Fin k, ∀ l j, μ l (share S ω j) = 1 / k := by
  have hac (l : Fin n) : μ l ≪ ∑ l, μ l := Measure.absolutelyContinuous_of_le
    (Finset.single_le_sum (f := μ) (fun _ _ => Measure.zero_le _) (Finset.mem_univ l))
  have hsum {A : Set (ι → ℝ)} (hA : ∀ l, μ l A = 0) : (∑ l, μ l) A = 0 := by
    rw [sum_apply]
    exact Finset.sum_eq_zero fun l _ => hA l
  obtain ⟨S, hS, hS', ω, h⟩ := exists_fair_division_integral hk (∑ l, μ l)
    (hsum fun l => (prob_compl_eq_zero_iff measurableSet_Icc).2 (hcube l))
    (fun i a => hsum fun l => hμ l i a) (fun l x => ((μ l).rnDeriv (∑ l, μ l) x).toReal)
    (fun l => Measure.integrable_toReal_rnDeriv) m hm
  refine ⟨S, hS, hS', ω, fun l j => ?_⟩
  have h1 := h l j
  rw [Measure.setIntegral_toReal_rnDeriv (hac l), ← setIntegral_univ,
    Measure.setIntegral_toReal_rnDeriv (hac l), probReal_univ] at h1
  have hk' : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp [hk']), ← measureReal_def, h1]
  simp

/-- **The higher-dimensional necklace theorem for measures with densities** (Theorem 7 of
arXiv:math/0610800). -/
theorem exists_fair_division_of_absolutelyContinuous (hk : 1 ≤ k) (μ : Fin n → Measure (ι → ℝ))
    [∀ l, IsProbabilityMeasure (μ l)] (hcube : ∀ l, μ l (Icc 0 1) = 1)
    (hμ : ∀ l, μ l ≪ volume) (m : ι → ℕ) (hm : ∑ i, m i = n * (k - 1)) :
    ∃ S : ι → Finset ℝ, (∀ i, (S i).card = m i) ∧ (∀ i, (S i : Set ℝ) ⊆ Ioo 0 1) ∧
      ∃ ω : cells S → Fin k, ∀ l j, μ l (share S ω j) = 1 / k :=
  exists_fair_division hk μ hcube
    (fun l i a => hμ l (Measure.pi_hyperplane (fun _ : ι => (volume : Measure ℝ)) i a)) m hm

/-- **The two-dimensional necklace theorem for two persons** (Theorem 4 of arXiv:math/0610800). Let
`n` probability measures on the square `[0, 1]²` be given that vanish on all vertical and horizontal
lines. For `m₁ + m₂ = n` there are `m₁` vertical and `m₂` horizontal cuts and a coloring of the
rectangles by two colors such that both colors get half of every measure. -/
theorem exists_fair_division_square (μ : Fin n → Measure (Fin 2 → ℝ))
    [∀ l, IsProbabilityMeasure (μ l)] (hcube : ∀ l, μ l (Icc 0 1) = 1)
    (hμ : ∀ l i a, μ l {x | x i = a} = 0) {m₁ m₂ : ℕ} (hm : m₁ + m₂ = n) :
    ∃ S : Fin 2 → Finset ℝ, (S 0).card = m₁ ∧ (S 1).card = m₂ ∧
      (∀ i, (S i : Set ℝ) ⊆ Ioo 0 1) ∧
      ∃ ω : cells S → Fin 2, ∀ l, μ l (share S ω 0) = 1 / 2 ∧ μ l (share S ω 1) = 1 / 2 := by
  obtain ⟨S, hS, hS', ω, h⟩ := exists_fair_division one_le_two μ hcube hμ ![m₁, m₂] (by simp [hm])
  exact ⟨S, hS 0, hS 1, hS', ω, fun l => ⟨by simpa using h l 0, by simpa using h l 1⟩⟩

/-- **The higher-dimensional necklace theorem for signed measures**, after the remark in Section 6
of arXiv:math/0610800: the measures need not be positive. The total variation of every `ν l` is
assumed to vanish outside of the cube and on all hyperplanes perpendicular to the axes. -/
theorem exists_fair_division_signedMeasure (hk : 1 ≤ k) (ν : Fin n → SignedMeasure (ι → ℝ))
    (hcube : ∀ l, (ν l).totalVariation (Icc 0 1)ᶜ = 0)
    (hν : ∀ l i a, (ν l).totalVariation {x | x i = a} = 0) (m : ι → ℕ)
    (hm : ∑ i, m i = n * (k - 1)) :
    ∃ S : ι → Finset ℝ, (∀ i, (S i).card = m i) ∧ (∀ i, (S i : Set ℝ) ⊆ Ioo 0 1) ∧
      ∃ ω : cells S → Fin k, ∀ l j, ν l (share S ω j) = ν l univ / k := by
  set μ := ∑ l, (ν l).totalVariation with hμ
  have hfin (l : Fin n) : IsFiniteMeasure (ν l).totalVariation := by
    unfold SignedMeasure.totalVariation
    infer_instance
  have hac (l : Fin n) : (ν l).totalVariation ≪ μ := Measure.absolutelyContinuous_of_le
    (Finset.single_le_sum (f := fun l => (ν l).totalVariation) (fun _ _ => Measure.zero_le _)
      (Finset.mem_univ l))
  have hsum {A : Set (ι → ℝ)} (hA : ∀ l, (ν l).totalVariation A = 0) : μ A = 0 := by
    rw [hμ, sum_apply]
    exact Finset.sum_eq_zero fun l _ => hA l
  have hint (l : Fin n) := SignedMeasure.integrable_rnDeriv (ν l) μ
  have hdens (l : Fin n) {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
      ν l A = ∫ x in A, (ν l).rnDeriv μ x ∂μ := by
    rw [← withDensityᵥ_apply (hint l) hA, SignedMeasure.withDensityᵥ_rnDeriv_eq]
    rw [SignedMeasure.absolutelyContinuous_ennreal_iff,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
    exact hac l
  obtain ⟨S, hS, hS', ω, h⟩ := exists_fair_division_integral hk μ (hsum hcube)
    (fun i a => hsum fun l => hν l i a) (fun l => (ν l).rnDeriv μ) hint m hm
  refine ⟨S, hS, hS', ω, fun l j => ?_⟩
  rw [hdens l (measurableSet_share ω j), hdens l MeasurableSet.univ, setIntegral_univ]
  exact h l j

end TopComb.MultiNecklace
