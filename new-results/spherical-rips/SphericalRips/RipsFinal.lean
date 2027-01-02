import SphericalRips.RipsThresholdBridge
import SphericalRips.RipsGapSpectrum
import SphericalRips.RipsGapPlateau
import SphericalRips.RipsCardinalEq
import SphericalRips.RipsPentagon

/-!
# Headline theorems with the pentagon threshold discharged

Manuscript (`SphericalRips.tex`). The stationary-gap modules state their results with the
two halves of Theorem `thm:pent` as explicit hypotheses `PentagonBound n` and
`PentagonEquality k`; both are theorems (`pentagonBound`, `pentagonEquality`, module
`RipsThresholdBridge`). This module restates the headline theorems with them discharged. The
only named propositions that remain as hypotheses are

* `MWCriterion n` (the gap criterion (MW1) of Mémoli–Wang with (MW2)), used only by
  `first_plateau_inclusion`, and
* `HasPolarPartition` (the polar area partition of Section `sec:s2stat`: Katz's count of tight
  pairs, the facets of `conv X`, the tiling by `4q - 4` spherical triangles with their solid
  angles, and (MW4)), used only by `card_le_of_stressedSet`, `cardinal_eq_partition` and
  `cardinal_eq_five_polar`.

Contents:

* `fiveVertices_crit`, `crit_balancing_ncard`: the balancing polytope `P(X^*_d)` has exactly five
  vertices (the pentagon `P_*` of Section `subsec:lifts`, and the "configurations congruent to
  `X^*_d`" side of Theorem `thm:pent`); `crit_posStressSupport`: `X^*_d` satisfies every
  hypothesis of Proposition `prop:pentstress` (non-vacuity).
* `stationary_gap`, `stressedSupport_congr_crit_of_rStar`, `gap_theorem`: Theorem `thm:gap`.
* `stationary_spectrum`, `stationary_spectrum_supports`: the stationary diameters of `S^n` in
  `(0, r*_n]` are `ζ_n` and `r*_n`, with their stressed supports ((MW3) and `thm:gap`).
* `s2_spectrum_upto_r5`: Theorem `thm:s2spectrum` on `[ζ₂, r₅]`.
* `cardinal_eq_five_s2`: Theorem `thm:cardinal`, equality case `p = 5`, unconditionally;
  `cardinal_eq_five_polar`: the route through `HasPolarPartition`.
* `first_plateau_inclusion`: Theorem `thm:firstplateau`, inclusion part, given `MWCriterion n`.
-/

noncomputable section

open Real Finset TopComb.Rips AbstractSimplicialComplex
open scoped RealInnerProductSpace

namespace SphericalRips

/-! ## The five vertices of the balancing pentagon of `X^*` -/

section FiveVertices

/-- The weight `√5/5` of a pentagon vertex at its ring index. -/
def pentVtxS : ℝ := √5 / 5

/-- The weight `(5 - √5)/10` of a pentagon vertex at its two far ring indices. -/
def pentVtxT : ℝ := (5 - √5) / 10

/-- The five vertices of the balancing pentagon of the regular pentagon `poly 5`: the vertex
`a` vanishes at the two ring neighbours of one ring index. -/
def pentVtx : Fin 5 → Fin 5 → ℝ
  | 0 => ![0, pentVtxS, 0, pentVtxT, pentVtxT]
  | 1 => ![pentVtxT, 0, pentVtxS, 0, pentVtxT]
  | 2 => ![pentVtxT, pentVtxT, 0, pentVtxS, 0]
  | 3 => ![0, pentVtxT, pentVtxT, 0, pentVtxS]
  | 4 => ![pentVtxS, 0, pentVtxT, pentVtxT, 0]

theorem s2_eq_two_mul : s2 = 2 * s1 * c1 := by
  simp only [s2, s1, c1]
  rw [show 4 * π / 5 = 2 * (2 * π / 5) by ring, sin_two_mul]

theorem poly_five_vals (j : Fin 5) : poly 5 j = ![!₂[1, 0], !₂[c1, s1], !₂[c2, s2],
    !₂[c2, -s2], !₂[c1, -s1]] j := by
  fin_cases j
  · exact polyZ5_0
  · exact polyZ5_1
  · exact polyZ5_2
  · exact polyZ5_3
  · exact polyZ5_4

theorem pentVtx_isVertex (a : Fin 5) : IsVertex (poly 5) (pentVtx a) := by
  have h5 := sqrt5_sq; have h2 := two_lt_sqrt5
  have hs : 0 ≤ pentVtxS := by unfold pentVtxS; positivity
  have ht : 0 ≤ pentVtxT := by unfold pentVtxT; nlinarith
  have hc1 := c1_eq; have hc2 := c2_eq; have hs2 := s2_eq_two_mul
  refine ⟨⟨fun i => ?_, ?_, ?_⟩, ?_⟩
  · fin_cases a <;> fin_cases i <;> simp [pentVtx, hs, ht]
  · fin_cases a <;> simp [pentVtx, Fin.sum_univ_five, pentVtxS, pentVtxT] <;> ring
  · ext i
    fin_cases a <;> fin_cases i <;>
      simp [pentVtx, Fin.sum_univ_five, poly_five_vals, pentVtxS, pentVtxT, hc1, hc2, hs2] <;>
      ring_nf <;> simp only [h5] <;> ring_nf
  · fin_cases a
    · exact ⟨0, 2, by decide, by simp [pentVtx], by simp [pentVtx]⟩
    · exact ⟨1, 3, by decide, by simp [pentVtx], by simp [pentVtx]⟩
    · exact ⟨2, 4, by decide, by simp [pentVtx], by simp [pentVtx]⟩
    · exact ⟨3, 0, by decide, by simp [pentVtx], by simp [pentVtx]⟩
    · exact ⟨4, 1, by decide, by simp [pentVtx], by simp [pentVtx]⟩

theorem pentVtx_injective : Function.Injective pentVtx := by
  have hs : 0 < pentVtxS := by unfold pentVtxS; positivity
  have ht : 0 < pentVtxT := by unfold pentVtxT; nlinarith [two_lt_sqrt5, sqrt5_sq]
  intro a b h
  have e := fun i => congrFun h i
  fin_cases a <;> fin_cases b <;> first | rfl |
    (exfalso; first
      | (have := e 0; simp [pentVtx] at this; linarith)
      | (have := e 1; simp [pentVtx] at this; linarith)
      | (have := e 2; simp [pentVtx] at this; linarith)
      | (have := e 3; simp [pentVtx] at this; linarith))

/-- On the ring labels, the lifted weights are a fixed positive multiple of the base weights. -/
theorem critWeights_ringIdx (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ p j, critWeights k p (ringIdx k j) = c * p j := by
  induction k with
  | zero => exact ⟨1, one_pos, fun p j => by simp [critWeights, ringIdx]⟩
  | succ k ih =>
    obtain ⟨c, hc, h⟩ := ih
    have := critA_pos (k + 1)
    refine ⟨c / (1 + critA (k + 1)), by positivity, fun p j => ?_⟩
    simp only [critWeights, ringIdx, liftWeights, h]; ring

/-- **The balancing polytope of `X^*_d` has five distinct vertices** (manuscript,
Section `subsec:lifts`: "Its balancing polytope `P_*` is a pentagon"). The five vertices are the
lifts by `critWeights` of the explicit vertices `pentVtx` of the regular pentagon. -/
theorem fiveVertices_crit (k : ℕ) : FiveVertices (crit k) := by
  obtain ⟨c, hc, hring⟩ := critWeights_ringIdx k
  refine ⟨fun a => critWeights k (pentVtx a), ?_, fun a => ?_⟩
  · intro a b h
    apply pentVtx_injective; funext j
    have := congrFun h (ringIdx k j); simp only [] at this; rw [hring, hring] at this
    exact mul_left_cancel₀ hc.ne' this
  · obtain ⟨hb, i, j, hij, hi, hj⟩ := pentVtx_isVertex a
    refine ⟨(balanced_crit_iff k _).mpr ⟨pentVtx a, hb, rfl⟩, ringIdx k i, ringIdx k j,
      fun e => hij (ringIdx_injective k e), ?_, ?_⟩
    · simp only []; rw [hring, hi, mul_zero]
    · simp only []; rw [hring, hj, mul_zero]

/-- `X^*_d` (`d = k + 2 ≥ 3`) lies in the band of Theorem `thm:pent` at its own scale. -/
theorem crit_bandConfig {k : ℕ} (hk : 1 ≤ k) : BandConfig (crit k) (alphaStar (k + 1)) := by
  have := alphaStar_pos (n := k + 1) (by omega)
  refine ⟨(crit_props k).1, by rw [card_idx], this, ?_, (crit_pairBound k).1⟩
  unfold alphaStar; have := two_lt_sqrt5; push_cast
  rw [one_div, inv_mul_lt_iff₀ (by linarith)]; linarith

/-- **Non-vacuity of Proposition `prop:pentstress`**: `X^*_d` (`d ≥ 3`) carries an equilibrium
stress with positive degree at every point, in the band, at `α = α*_n`; together with
`fiveVertices_crit` it satisfies every hypothesis of `pentstress_uniqueness`. -/
theorem crit_posStressSupport {k : ℕ} (hk : 1 ≤ k) :
    ∃ w, PosStressSupport (crit k) (alphaStar (k + 1)) w := by
  classical
  exact posStress_of_le_rStar (n := k + 1) (by omega) (by rw [card_idx]) (crit k)
    (crit_props k).1 (fun i j hij => (crit_pairBound k).1 i j hij) (fiveVertices_crit k)

/-- **`P(X^*_d)` is a pentagon**: for `d = k + 2 ≥ 3`, the set of extreme points of the
balancing polytope `{p | Balanced (crit k) p}` has exactly five elements. -/
theorem crit_balancing_ncard {k : ℕ} (hk : 1 ≤ k) :
    (Set.extremePoints ℝ {p | Balanced (crit k) p}).ncard = 5 := by
  classical
  have hB := crit_bandConfig hk
  obtain ⟨p, hpinj, hpv⟩ := fiveVertices_crit k
  set E := Set.extremePoints ℝ {p | Balanced (crit k) p} with hE
  have hsub : Set.range p ⊆ E := by
    rintro _ ⟨a, rfl⟩; exact (hB.mem_extremePoints_iff _).mpr (hpv a)
  have hfin : E.Finite := by
    have hv : ∀ q : E, IsVertex (crit k) q.1 := fun q => (hB.mem_extremePoints_iff q.1).mp q.2
    choose f g hfg hf hg using fun q : E => (hv q).2
    have : Finite E := Finite.of_injective (fun q => (f q, g q)) (by
      intro q r h
      simp only [Prod.mk.injEq] at h
      apply Subtype.ext
      exact hB.vertex_unique (hv q).1 (hv r).1 (hfg q) (hf q) (hg q)
        (h.1 ▸ hf r) (h.2 ▸ hg r))
    exact Set.toFinite E
  have h5 : 5 ≤ E.ncard := by
    calc 5 = (Set.range p).ncard := by rw [Set.ncard_range_of_injective hpinj]; simp
      _ ≤ _ := Set.ncard_le_ncard hsub hfin
  have hb : ∀ i j, i ≠ j → -1 / ((k + 1 : ℕ) : ℝ) < ⟪crit k i, crit k j⟫ := by
    intro i j hij
    have h1 := (crit_pairBound k).1 i j hij
    have : -1 / ((k + 1 : ℕ) : ℝ) < -alphaStar (k + 1) := by
      unfold alphaStar; have := two_lt_sqrt5; push_cast
      have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
      rw [neg_div, neg_lt_neg_iff, div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
    linarith
  exact (pent_threshold (n := k + 1) (by omega) (by rw [card_idx]) (crit k) (crit_props k).1
    hb h5).1

end FiveVertices

/-! ## Theorem `thm:gap` -/

/-- **Theorem `thm:gap`, first part** (unconditional): for `n ≥ 2` no diameter in the open
interval `(ζ_n, r*_n)` is stationary on `S^n`. -/
theorem stationary_gap {n : ℕ} (hn : 2 ≤ n) {D : ℝ} (h1 : zeta n < D) (h2 : D < rStar n) :
    ¬ StationaryDiam n D :=
  not_stationaryDiam_of_lt_rStar hn (pentagonBound hn) h1 h2

/-- **Theorem `thm:gap`, second part, for positively stressed sets** (unconditional): a
positively stressed set of `ℝ^{k+2}` (`k ≥ 1`) at pair bound `-α*_{k+1}` is congruent to
`X^*_{k+2}`. -/
theorem IsStressedSet.congr_crit_of_rStar {k : ℕ} (hk : 1 ≤ k) {S : Finset (Eu (k + 2))}
    (hS : IsStressedSet S (alphaStar (k + 1))) :
    ∃ e : Idx k ≃ S, ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2), ∀ i, L (crit k i) = e i :=
  hS.congr_crit (pentagonEquality hk)

/-- **Theorem `thm:gap`, second part** (unconditional): for `n = k + 1 ≥ 2`, the stressed
support of every stationary configuration of diameter `r*_n` is congruent to `X^*_d`. -/
theorem stressedSupport_congr_crit_of_rStar {k : ℕ} (hk : 1 ≤ k) {ι : Type*} [Fintype ι]
    (x : ι → Eu (k + 2)) (hx : IsUnit x) (hb : PairBound x (alphaStar (k + 1)))
    {w : ι → ι → ℝ} (hw : IsStress x (alphaStar (k + 1)) w) (hw0 : w ≠ 0) :
    ∃ e : Idx k ≃ stressedSupport x w, ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2),
      ∀ i, L (crit k i) = e i :=
  stressedSupport_congr_crit (pentagonEquality hk) x hx hb hw hw0

/-- **Theorem `thm:gap`** (unconditional), for `n = k + 1 ≥ 2`: no stationary diameter in
`(ζ_n, r*_n)`; the stressed support of every stationary configuration of diameter `r*_n` is
congruent to `X^*_d`; and `r*_n` is a stationary diameter, realized by `X^*_d`. -/
theorem gap_theorem {k : ℕ} (hk : 1 ≤ k) :
    (∀ D, zeta (k + 1) < D → D < rStar (k + 1) → ¬ StationaryDiam (k + 1) D) ∧
    (∀ {ι : Type} [Fintype ι] (x : ι → Eu (k + 2)), IsUnit x →
      PairBound x (alphaStar (k + 1)) → ∀ w, IsStress x (alphaStar (k + 1)) w → w ≠ 0 →
        ∃ e : Idx k ≃ stressedSupport x w, ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2),
          ∀ i, L (crit k i) = e i) ∧
    StationaryDiam (k + 1) (rStar (k + 1)) :=
  ⟨fun _ h1 h2 => stationary_gap (by omega) h1 h2,
    fun x hx hb _ hw hw0 => stressedSupport_congr_crit_of_rStar hk x hx hb hw hw0,
    stationary_rStar k⟩

/-! ## The stationary spectrum up to `r*_n` -/

/-- **The stationary diameters of `S^n` up to `r*_n`** (unconditional, `n ≥ 2`): a value
`D ≤ r*_n` is a stationary diameter iff `D = ζ_n` or `D = r*_n` ((MW3) and `thm:gap`). -/
theorem stationary_spectrum {n : ℕ} (hn : 2 ≤ n) {D : ℝ} (h1 : D ≤ rStar n) :
    StationaryDiam n D ↔ D = zeta n ∨ D = rStar n := by
  by_cases h0 : 0 < D
  · exact stationary_spectrum_upto_rStar hn (pentagonBound hn) h0 h1
  · refine ⟨fun h => absurd h.pos h0, ?_⟩
    rintro (rfl | rfl)
    · exact absurd (zeta_pos n) h0
    · exact absurd (rStar_pos n) h0

/-- **The stationary spectrum of `S^n` up to `r*_n`, with supports** (unconditional,
`n = k + 1 ≥ 2`): the stationary diameters `D ≤ r*_n` are exactly `ζ_n` and `r*_n`; the
stressed supports at `ζ_n` are regular simplices, and those at `r*_n` are congruent to
`X^*_d`. -/
theorem stationary_spectrum_supports {k : ℕ} (hk : 1 ≤ k) :
    (∀ D, D ≤ rStar (k + 1) →
      (StationaryDiam (k + 1) D ↔ D = zeta (k + 1) ∨ D = rStar (k + 1))) ∧
    (∀ {ι : Type} [Fintype ι] (x : ι → Eu (k + 2)), IsUnit x →
      PairBound x (-cos (zeta (k + 1))) → ∀ w, IsStress x (-cos (zeta (k + 1))) w → w ≠ 0 →
        (stressedSupport x w).card = k + 3 ∧ ∀ v ∈ stressedSupport x w,
          ∀ u ∈ stressedSupport x w, v ≠ u → ⟪v, u⟫ = -1 / ((k : ℝ) + 2)) ∧
    (∀ {ι : Type} [Fintype ι] (x : ι → Eu (k + 2)), IsUnit x →
      PairBound x (alphaStar (k + 1)) → ∀ w, IsStress x (alphaStar (k + 1)) w → w ≠ 0 →
        ∃ e : Idx k ≃ stressedSupport x w, ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2),
          ∀ i, L (crit k i) = e i) :=
  ⟨fun _ h1 => stationary_spectrum (by omega) h1,
    (stationary_spectrum_with_supports hk (pentagonBound (by omega))
      (pentagonEquality hk)).2⟩

/-! ## The two-sphere up to `r₅` -/

/-- **Theorem `thm:s2spectrum` on `[ζ₂, r₅]`** (unconditional): `r₃ = ζ₂` and `r₅ = r*₂` are
stationary diameters of `S²`, no diameter strictly between them is stationary, and at `r₅`
every stressed support is the regular pentagonal pyramid. -/
theorem s2_spectrum_upto_r5 :
    (StationaryDiam 2 (rP 3) ∧ StationaryDiam 2 (rP 5)) ∧
      (∀ D, rP 3 < D → D < rP 5 → ¬ StationaryDiam 2 D) ∧
      ∀ {ι : Type} [Fintype ι] (x : ι → Eu 3), IsUnit x → PairBound x (aP 5) →
        ∀ w, IsStress x (aP 5) w → w ≠ 0 →
          ∃ e : Option (Fin 5) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ i, L (pyramid 5 i) = e i :=
  s2_stationary_upto_r5 (pentagonBound le_rfl) (pentagonEquality le_rfl)

/-! ## Theorem `thm:cardinal`, equality case `p = 5` -/

/-- **Theorem `thm:cardinal`, equality case, `p = 5`** (unconditional): a positively stressed
set of six points on `S²` at `1/3 ≤ a ≤ a_5` (diameter in `[ζ₂, r₅]`) has `a = a_5` and is the
regular pentagonal pyramid. (At `a = 1/3` a positively stressed set is a regular tetrahedron, of
four points; for `a > 1/3` this is `stressedSet_six_s2`.) -/
theorem cardinal_eq_five_s2 {S : Finset (Eu 3)} {a : ℝ} (h13 : 1 / 3 ≤ a) (ha : a ≤ aP 5)
    (hS : IsStressedSet S a) (hcard : S.card = 6) :
    a = aP 5 ∧ ∃ e : Option (Fin 5) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 5 i) = e i := by
  rcases h13.lt_or_eq with h13 | h13
  · obtain ⟨-, ha5, e, L, hL⟩ :=
      stressedSet_six_s2 hS h13 (ha.trans_lt (aP_lt_half (by norm_num))) hcard.le
    exact ⟨ha5, e, L, hL⟩
  · subst h13
    have hS' : IsStressedSet S (1 / ((3 : ℕ) : ℝ)) := by norm_num; exact hS
    have := (hS'.regular_of_zeta (m := 3) (by norm_num)).1
    omega

/-- **Theorem `thm:cardinal`, equality case, `p = 5`**, by the route of the manuscript
(the polar partition gives `a = a_5`, then Theorem `thm:gap`), conditional only on
`HasPolarPartition`. -/
theorem cardinal_eq_five_polar (hP : HasPolarPartition) {S : Finset (Eu 3)} {a : ℝ}
    (h13 : 1 / 3 ≤ a) (ha : a ≤ aP 5) (hS : IsStressedSet S a) (hcard : S.card = 6) :
    a = aP 5 ∧ ∃ e : Option (Fin 5) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 5 i) = e i :=
  cardinal_eq_five hP (pentagonEquality le_rfl) h13 ha hS hcard

/-! ## Theorem `thm:firstplateau`, inclusion part -/

/-- **Theorem `thm:firstplateau`, inclusion part**, conditional only on the gap criterion
`MWCriterion n` ((MW1) with (MW2)): for `n ≥ 2` and `ζ_n < r ≤ s ≤ r*_n`, the inclusion of strict
Vietoris–Rips complexes `VR(S^n; r) ↪ VR(S^n; s)` (weak realizations) is a homotopy
equivalence. -/
theorem first_plateau_inclusion {n : ℕ} (hn : 2 ≤ n) (hMW : MWCriterion n) {r s : ℝ}
    (hr : zeta n < r) (hrs : r ≤ s) (hs : s ≤ rStar n) :
    ∃ (h0 : 0 < r),
      ∃ e : ContinuousMap.HomotopyEquiv (vietorisRipsComplex (GeoSphere n) r h0).Realization
          (vietorisRipsComplex (GeoSphere n) s (h0.trans_le hrs)).Realization,
        ⇑e.toFun = realizationMap (vietorisRipsComplex_mono _ h0 (h0.trans_le hrs) hrs) :=
  firstPlateau_inclusion hn hMW (pentagonBound hn) hr hrs hs

end SphericalRips
