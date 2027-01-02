import SphericalRips.RipsUnique
import SphericalRips.RipsGapSimple

/-!
# Proposition `prop:pentstress`: from the stress to the five-cycle structure

Manuscript, Proposition `prop:pentstress`, paragraph "The points off the cycle", and the
remark after (MW2) that every point of a stressed support in the band has at least `d` tight
neighbours. Let `X` be `d + 3 = k + 5` unit vectors of `ℝ^{k+2}` in the no-small-circuit band,
positively stressed at pair bound `-α`. Suppose the five labels `c 0, …, c 4` form a cycle of
non-tight pairs and the balancing polytope `P(X)` varies only in the cycle coordinates (every
coordinate off the cycle is constant on `P(X)`: its polar vector is zero). Then:

* every point off the cycle is tight to every other point (`tight_of_offCycle`), because the
  normalized stress columns lie in `P(X)`;
* every cycle point is tight to every point other than its two cycle neighbours, because it has
  at least `d` tight neighbours among the `d + 2` other points (`stress_tight_degree`);
* hence the non-tight graph is exactly the five-cycle (`fiveCycleTight_of_stress`), and by
  `eq_crit_of_fiveCycleTight` the configuration is `X^*_d` and `α = α*` (`pentstress_final`).

The two hypotheses (a non-tight five-cycle carrying the variations of `P(X)`) are the output of
the steps "A single odd cycle" and "The cycle length is five" of the manuscript, which are the
subject of the parallel `RipsThreshold*` modules.
-/

noncomputable section

open Finset Module Real
open scoped RealInnerProductSpace

namespace SphericalRips

section Rows

variable {m : ℕ} {ι : Type*} [Fintype ι] {x : ι → Eu m} {α : ℝ} {w : ι → ι → ℝ}

/-- The normalized `i`-th row (= column) of the stress matrix `M` (off-diagonal `wᵢⱼ`, diagonal
`α hᵢ`) is a point of `P(X)`. -/
def stressRow (α : ℝ) (w : ι → ι → ℝ) (i : ι) [DecidableEq ι] : ι → ℝ := fun j =>
  (w i j + if j = i then α * ∑ l, w i l else 0) / ((1 + α) * ∑ l, w i l)

theorem stressRow_bal [DecidableEq ι] (hα : 0 < α) (hw : IsStress x α w)
    (hdeg : ∀ i, 0 < ∑ j, w i j) (i : ι) : IsBal x univ (stressRow α w i) := by
  obtain ⟨-, hnn, hsupp, heq⟩ := hw
  have hd := hdeg i
  have hD : 0 < (1 + α) * ∑ l, w i l := by positivity
  refine ⟨fun j => div_nonneg (add_nonneg (hnn i j) (by split_ifs <;> positivity)) hD.le,
    fun j hj => absurd (mem_univ j) hj, ?_, ?_⟩
  · simp only [stressRow, ← sum_div, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [div_eq_one_iff_eq hD.ne']; ring
  · simp only [stressRow, div_eq_inv_mul, ← smul_smul, ← smul_sum, add_smul, sum_add_distrib,
      ite_smul, zero_smul, sum_ite_eq', mem_univ, ↓reduceIte, heq i]
    rw [← add_smul]; simp

theorem stressRow_apply_ne [DecidableEq ι] {i j : ι} (hij : j ≠ i) :
    stressRow α w i j = w i j / ((1 + α) * ∑ l, w i l) := by
  simp [stressRow, hij]

theorem stressRow_self_pos [DecidableEq ι] (hα : 0 < α) (hw : IsStress x α w)
    (hdeg : ∀ i, 0 < ∑ j, w i j) (i : ι) : 0 < stressRow α w i i := by
  have hd := hdeg i
  have hwii : w i i = 0 := by by_contra h; exact (hw.2.2.1 i i h).1 rfl
  simp only [stressRow, ↓reduceIte, hwii, zero_add]
  positivity

/-- In the band every label has at least `m = d` tight neighbours carrying stress. -/
theorem stress_tight_degree [DecidableEq ι] (hx : IsUnit x) (hα : 0 < α)
    (hk : α * ((m : ℝ) - 1) < 1) (hb : PairBound x α) (hw : IsStress x α w)
    (hdeg : ∀ i, 0 < ∑ j, w i j) (i : ι) :
    m ≤ (univ.filter (fun j => j ≠ i ∧ ⟪x i, x j⟫ = -α)).card := by
  have hN : NoSmall x univ := noSmall_of_pairBound (fun i _ => hx i) hα.le hk
    (fun i _ j _ hij => hb i j hij)
  have hsub : spt univ (stressRow α w i) ⊆
      insert i (univ.filter (fun j => j ≠ i ∧ ⟪x i, x j⟫ = -α)) := by
    intro j hj
    by_cases hji : j = i
    · rw [hji]; exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hji, ?_⟩)
      have : w i j ≠ 0 := by
        intro h0; apply (mem_spt.mp hj).2; rw [stressRow_apply_ne hji, h0, zero_div]
      exact (hw.2.2.1 i j this).2
  have h1 := hN _ (stressRow_bal hα hw hdeg i)
  have h2 := card_le_card hsub
  have h3 := card_insert_le i (univ.filter (fun j => j ≠ i ∧ ⟪x i, x j⟫ = -α))
  omega

/-- **The points off the cycle** (Proposition `prop:pentstress`): a label whose coordinate is
constant on `P(X)` is tight to every other label. -/
theorem tight_of_const [DecidableEq ι] (hα : 0 < α) (hw : IsStress x α w)
    (hdeg : ∀ i, 0 < ∑ j, w i j) {i : ι}
    (hconst : ∀ p q, IsBal x univ p → IsBal x univ q → p i = q i) {j : ι} (hji : j ≠ i) :
    ⟪x j, x i⟫ = -α := by
  have e := hconst _ _ (stressRow_bal hα hw hdeg j) (stressRow_bal hα hw hdeg i)
  rw [stressRow_apply_ne (Ne.symm hji)] at e
  have hpos := stressRow_self_pos hα hw hdeg i
  rw [← e] at hpos
  have hwji : w j i ≠ 0 := by
    intro h0; rw [h0, zero_div] at hpos; exact lt_irrefl _ hpos
  exact (hw.2.2.1 j i hwji).2

end Rows

section Final

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → Eu (k + 2)} {α : ℝ}
  {w : ι → ι → ℝ}

/-- **The non-tight graph is the five-cycle** (Proposition `prop:pentstress`). For `k + 5`
unit vectors of `ℝ^{k+2}` in the band, positively stressed at `-α`, with a non-tight five-cycle
`c` such that every coordinate off the cycle is constant on `P(X)`, all pairs other than the
cycle edges are tight. -/
theorem fiveCycleTight_of_stress (hcard : Fintype.card ι = k + 5) (hx : IsUnit x)
    (hα : 0 < α) (hk : α * ((k : ℝ) + 1) < 1) (hb : PairBound x α) (hw : IsStress x α w)
    (hdeg : ∀ i, 0 < ∑ j, w i j) {c : Fin 5 → ι} (hc : Function.Injective c)
    (hnt : ∀ t, -α < ⟪x (c t), x (c (t + 1))⟫)
    (hconst : ∀ p q, IsBal x univ p → IsBal x univ q → ∀ i, i ∉ Set.range c → p i = q i) :
    FiveCycleTight x α c := by
  have hk' : α * (((k + 2 : ℕ) : ℝ) - 1) < 1 := by push_cast; linarith
  refine ⟨fun i j hij hne => ?_, hnt⟩
  by_cases hi : i ∈ Set.range c
  · by_cases hj : j ∈ Set.range c
    · obtain ⟨t, rfl⟩ := hi
      obtain ⟨u, rfl⟩ := hj
      rw [isCycEdge_apply_iff hc] at hne
      push Not at hne
      -- `c t` has at least `k + 2` tight neighbours among the other `k + 4` labels
      have hdegt := stress_tight_degree hx hα hk' hb hw hdeg (c t)
      by_contra hnot
      set N := univ.filter (fun j => j ≠ c t ∧ ⟪x (c t), x j⟫ = -α) with hN
      have hsub : N ⊆ ((univ.erase (c t)).erase (c (t + 1))).erase (c (t + 4)) \ {c u} := by
        intro l hl
        obtain ⟨-, hlt, hl⟩ := mem_filter.mp hl
        have h1 : l ≠ c (t + 1) := by rintro rfl; linarith [hnt t]
        have h4 : l ≠ c (t + 4) := by
          rintro rfl
          have := hnt (t + 4)
          rw [show t + 4 + 1 = t by
            have : ∀ t : Fin 5, t + 4 + 1 = t := by decide
            exact this t, real_inner_comm] at this
          linarith
        have hu : l ≠ c u := by rintro rfl; exact hnot hl
        simp [hlt, h1, h4, hu]
      have hne14 : c (t + 1) ≠ c (t + 4) := fun e => by
        have := hc e
        have h : ∀ t : Fin 5, t + 1 ≠ t + 4 := by decide
        exact h t this
      have hne01 : c (t + 1) ≠ c t := fun e => by
        have h : ∀ t : Fin 5, t + 1 ≠ t := by decide
        exact h t (hc e)
      have hne04 : c (t + 4) ≠ c t := fun e => by
        have h : ∀ t : Fin 5, t + 4 ≠ t := by decide
        exact h t (hc e)
      have hu1 : c u ≠ c (t + 1) := fun e => hne.1 (hc e)
      have hu4 : c u ≠ c (t + 4) := fun e => by
        apply hne.2; rw [hc e]
        have h : ∀ t : Fin 5, t = t + 4 + 1 := by decide
        exact h t
      have hu0 : c u ≠ c t := fun e => hij e.symm
      have hcu : c u ∈ ((univ.erase (c t)).erase (c (t + 1))).erase (c (t + 4)) := by
        simp [hu0, hu1, hu4]
      have hcard' := card_le_card hsub
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hcu), card_singleton,
        card_erase_of_mem (by simp [hne14.symm, hne04]),
        card_erase_of_mem (by simp [hne01]), card_erase_of_mem (mem_univ _),
        card_univ, hcard] at hcard'
      omega
    · exact tight_of_const hα hw hdeg (fun p q hp hq => hconst p q hp hq j hj) hij
  · rw [real_inner_comm]
    exact tight_of_const hα hw hdeg (fun p q hp hq => hconst p q hp hq i hi) (Ne.symm hij)

/-- **Proposition `prop:pentstress`, final steps.** Under the hypotheses of
`fiveCycleTight_of_stress`, `α = α*_{k+1}` and the configuration is the critical pentagon
configuration `X^*_{k+2}` up to a linear isometry and a relabelling. -/
theorem pentstress_final (hcard : Fintype.card ι = k + 5) (hx : IsUnit x)
    (hα : 0 < α) (hk : α * ((k : ℝ) + 1) < 1) (hb : PairBound x α) (hw : IsStress x α w)
    (hdeg : ∀ i, 0 < ∑ j, w i j) {c : Fin 5 → ι} (hc : Function.Injective c)
    (hnt : ∀ t, -α < ⟪x (c t), x (c (t + 1))⟫)
    (hconst : ∀ p q, IsBal x univ p → IsBal x univ q → ∀ i, i ∉ Set.range c → p i = q i) :
    α = alphaStar (k + 1) ∧
      ∃ σ : Idx k ≃ ι, ∃ T : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2), ∀ i, T (crit k i) = x (σ i) := by
  have hF := fiveCycleTight_of_stress hcard hx hα hk hb hw hdeg hc hnt hconst
  have : Nonempty ι := ⟨c 0⟩
  obtain ⟨p, -, hp1, hp0⟩ := exists_dep_of_posStressed hα ⟨w, hw, hdeg⟩
    (ι := ι) (x := x) (a := α) (m := k + 2)
  exact eq_crit_of_fiveCycleTight hcard x hx hα hc hF ⟨p, hp1, hp0⟩

end Final

end SphericalRips
