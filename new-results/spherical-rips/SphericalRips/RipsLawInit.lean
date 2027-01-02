import SphericalRips.RipsLawInitMove
import SphericalRips.RipsSymCircle
import SphericalRips.RipsThresholdBridge

/-!
# Proposition `prop:initial` in the non-merging balanced law spaces

Manuscript, Section `sec:initial`, Proposition `prop:initial`, in the following form: there is
`ε_d > 0` such that for every closed bound `b` with `ζ_n ≤ b ≤ ζ_n + ε_d` and every `N ≥ d + 1`
the inclusion `Q_d ↪ B'_N(b)` of the uniform laws on inscribed regular simplices is a homotopy
equivalence, compatibly with the inclusions for increasing `b` and `N`. Here `B'_N(b)` is the
non-merging balanced law space (`BLaw`), `Q_d` is the library's space of inscribed regular
simplices (`SimplexSpace n`, the uniform laws on their vertices), and the inclusion is
`simplexIncl`.

Only this homotopy-equivalence form is formalized. The manuscript's proposition says more:
`B'_N(b)` deformation retracts onto `Q_d`, the deformations and the recovery `R : B'_N(b) → Q_d`
are compatible with the inclusions, and the same formulas deform the strict metric laws `Z^m_s`
onto `Q_d`. The deformation retraction, the compatibility of the recovery and the `Z^m_s` clause
are not formalized.

The proof combines four steps.

* At `b = ζ_n` every law of `B'_N(ζ_n)` is a regular simplex with split vertex masses
  (Lemma 2.3 of Lim–Mémoli–Wang), and the splitting concentration retracts `B'_N(ζ_n)` onto `Q_d`
  (`simplexHEquivCrit`, module `RipsLawInitConc`).
* For `b` slightly above `ζ_n` the recovery of Lim–Mémoli–Wang, the cluster estimate and the
  straight-line motion move `B'_N(b)` into `B'_N(ζ_n)` inside a slightly larger level `b'`
  (module `RipsLawInitMove`).
* No stationary diameter lies in `(ζ_n, ζ_n + g)` (`exists_gap_right_zeta`: Theorem `thm:gap`
  for `n ≥ 2`, Lemma `lem:circle` for `n = 1`), so `B'_N(b) ↪ B'_N(b')` is a homotopy equivalence
  by Proposition `prop:descent` (`bLaw_descent_true`).
* The sandwich criterion turns these into `B'_N(ζ_n) ≃ B'_N(b)`.

Main statements: `bLaw_initial` (the proposition), `mono_comp_simplexIncl` and
`pad_comp_simplexIncl` (compatibility), `exists_hequiv_of_leftInverse` (a retraction of
`simplexIncl`, such as the pentagon-free recovery `R⁰` of Section `sec:second`, is a homotopy inverse).
-/

noncomputable section

open Finset Topology Real
open scoped RealInnerProductSpace unitInterval
open TopComb TopComb.CriticalSphere TopComb.Discontinuity TopComb.Rips.Plateau

namespace SphericalRips.Law

variable {n : ℕ}

/-! ## No stationary diameter just above `ζ_n` -/

theorem two_pi_div_three_eq_zeta_one : 2 * π / 3 = zeta 1 := by
  have h : cos (2 * π / 3) = -1 / ((1 : ℕ) + 1 : ℝ) := by
    have e : 2 * π / 3 = π - π / 3 := by ring
    rw [e, cos_pi_sub, cos_pi_div_three]; norm_num
  unfold zeta
  rw [← h, arccos_cos (by positivity) (by linarith [pi_pos])]

/-- The level `b` has the band parameter when `ζ_n ≤ b ≤ c` and `c` has it. -/
theorem bandParam_of_le {b c : ℝ} (hb : zeta n ≤ b) (hbc : b ≤ c) (hcπ : c ≤ π)
    (hc : -cos c * (n : ℝ) < 1) : BandParam (n + 1) (-cos b) := by
  have h1 : -cos (zeta n) ≤ -cos b := neg_cos_le_of_le (zeta_nonneg n) hb (hbc.trans hcπ)
  have h2 : -cos b ≤ -cos c := neg_cos_le_of_le ((zeta_nonneg n).trans hb) hbc hcπ
  rw [neg_cos_zeta] at h1
  refine ⟨le_trans (by positivity) h1, ?_⟩
  push_cast
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have : -cos b * ((n : ℝ) + 1 - 1) ≤ -cos c * n := by
    rw [add_sub_cancel_right]; exact mul_le_mul_of_nonneg_right h2 hn
  linarith

/-- **No stationary diameter just above `ζ_n`**, with room in the no-small-circuit band:
Theorem `thm:gap` (`n ≥ 2`) and Lemma `lem:circle` (`n = 1`). -/
theorem exists_gap_right_zeta (hn : 1 ≤ n) :
    ∃ g > 0, zeta n + g < π ∧ -cos (zeta n + g) * (n : ℝ) < 1 ∧
      ∀ D, zeta n < D → D < zeta n + g → ¬ StationaryDiam n D := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    refine ⟨π / 10, by positivity, ?_, ?_, fun D h1 h2 hD => ?_⟩
    · rw [← two_pi_div_three_eq_zeta_one]; linarith [pi_pos]
    · rw [← two_pi_div_three_eq_zeta_one]
      have : -1 < cos (2 * π / 3 + π / 10) := by
        rw [← cos_pi]
        exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) le_rfl (by linarith [pi_pos])
      push_cast; linarith
    · obtain ⟨p, hp, hp3, rfl⟩ := stationaryDiam_one_iff.mp hD
      rw [← two_pi_div_three_eq_zeta_one] at h1 h2
      rcases Nat.lt_or_ge p 5 with hp5 | hp5
      · obtain rfl : p = 3 := by
          obtain ⟨k, rfl⟩ := hp; omega
        norm_num at h1; nlinarith [pi_pos]
      · have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
        have h3 : π / p ≤ π / 5 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) this
        have e : π * (1 - 1 / (p : ℝ)) = π - π / p := by ring
        rw [e] at h2
        linarith
  · have h1 : 1 ≤ n := by omega
    refine ⟨rStar n - zeta n, sub_pos.mpr (zeta_lt_rStar h1), ?_, ?_, fun D hD1 hD2 =>
      not_stationaryDiam_of_lt_rStar h (pentagonBound h) hD1 (by linarith)⟩
    · rw [add_sub_cancel]; exact rStar_lt_pi h1
    · rw [add_sub_cancel, cos_rStar h1, neg_neg]
      unfold alphaStar
      have hs := two_lt_sqrt5
      have hpos : 0 < (n : ℝ) - 2 + √5 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast h1
        linarith
      rw [div_mul_eq_mul_div, one_mul, div_lt_one hpos]
      linarith

/-! ## The proposition -/

/-- The level of a closed bound `b ≥ ζ_n` is at least `1/d`. -/
theorem one_div_le_neg_cos {b : ℝ} (hb : zeta n ≤ b) (hbπ : b ≤ π) :
    1 / ((n : ℝ) + 1) ≤ -cos b := by
  rw [← neg_cos_zeta]; exact neg_cos_le_of_le (zeta_nonneg n) hb hbπ

/-- **Proposition `prop:initial`** in the non-merging balanced law spaces. For `n ≥ 1` there is
`ε > 0` (with `ζ_n + ε < π`) such that for every closed bound `b` with `ζ_n ≤ b ≤ ζ_n + ε` and
every `N ≥ d + 1` the inclusion `simplexIncl : Q_d ↪ B'_N(b)` of the uniform laws on inscribed
regular simplices is a homotopy equivalence. The number `ε` does not depend on `N`, and the
inclusions commute with the level inclusions and the padding maps (`mono_comp_simplexIncl`,
`pad_comp_simplexIncl`). -/
theorem bLaw_initial (hn : 1 ≤ n) :
    ∃ ε > 0, zeta n + ε < π ∧ ∀ b (hb : zeta n ≤ b), b ≤ zeta n + ε → ∀ (hbπ : b ≤ π) (N : ℕ)
      (hN : n + 2 ≤ N),
      ∃ e : ContinuousMap.HomotopyEquiv (SimplexSpace n) (BLaw (n + 1) N (-cos b) fun _ => True),
        e.toFun = simplexIncl hN (one_div_le_neg_cos hb hbπ) := by
  obtain ⟨g, hg, hgπ, hgband, hgst⟩ := exists_gap_right_zeta hn
  have hζ0 := zeta_nonneg n
  set b' := zeta n + g / 2 with hb'
  set bm := zeta n + g / 4 with hbm
  have hb'π : b' ≤ π := by linarith
  have hlt : -cos bm < -cos b' :=
    neg_lt_neg (cos_lt_cos_of_nonneg_of_le_pi (by linarith) hb'π (by linarith))
  have hα'1 : -cos b' ≤ 1 := by linarith [neg_one_le_cos b']
  have hα'0 : 0 ≤ -cos b' :=
    le_trans (by positivity) (one_div_le_neg_cos (n := n) (by linarith) hb'π)
  set δ := min (1 / 3) ((-cos b' - -cos bm) / 5) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ13 : δ ≤ 1 / 3 := min_le_left _ _
  have hδ5 : 5 * δ ≤ -cos b' - -cos bm := by
    have := min_le_right (1 / 3 : ℝ) ((-cos b' - -cos bm) / 5); linarith
  set η := δ ^ 2 / (4 * ((n : ℝ) + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨εR, ⟨hε0, hεt⟩, R, hR⟩ := exists_lawRecovery hn hη0 (lt_min (by linarith) hη0 :
    0 < min (g / 4) η)
  have hεg : εR ≤ g / 4 := hεt.trans (min_le_left _ _)
  have hεη : εR ≤ η := hεt.trans (min_le_right _ _)
  refine ⟨εR, hε0, by linarith, fun b hb hbε hbπ N hN => ?_⟩
  rcases hb.eq_or_lt with heq | hlt'
  · subst heq
    exact ⟨simplexHEquivCrit hN, rfl⟩
  · have hbm' : b ≤ bm := by linarith
    have hαb : -cos b ≤ -cos bm := neg_cos_le_of_le (by linarith) hbm' (by linarith)
    have hκ : -cos b - 1 / ((n : ℝ) + 1) ≤ η := by
      rw [← neg_cos_zeta]
      have h1 := abs_cos_sub_cos_le (zeta n) b
      have h2 : |zeta n - b| = b - zeta n := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
      rw [h2] at h1
      have := (abs_le.mp h1).2
      linarith
    have hband' : BandParam (n + 1) (-cos b') :=
      bandParam_of_le (by linarith) (by linarith) hgπ.le hgband
    have hM : MoveParams n R εR η b b' δ :=
      { hrec := hR
        η_nonneg := hη0.le
        εR_nonneg := hε0.le
        near := ⟨hb, hbε, hbπ⟩
        δ_nonneg := hδ0.le
        δ_le := hδ13
        κ_le := by
          have h4 : 2 * ((n : ℝ) + 1) * (2 * η) = δ ^ 2 := by rw [hη]; field_simp; ring
          have hn0 : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
          calc 2 * ((n : ℝ) + 1) * ((-cos b - 1 / ((n : ℝ) + 1)) + η)
              ≤ 2 * ((n : ℝ) + 1) * (2 * η) := by
                exact mul_le_mul_of_nonneg_left (by linarith) hn0.le
            _ = δ ^ 2 := h4
        α'_nonneg := hα'0
        room := by nlinarith
        band' := hband' }
    have hbandb : BandParam (n + 1) (-cos b) :=
      bandParam_of_le hb (by linarith) hgπ.le hgband
    obtain ⟨e0, he0⟩ := bLaw_descent_true (n := n) (a := b) (b := b') (N := N)
      ((zeta_pos n).trans hlt') (by linarith) (by linarith) hbandb hband'
      (fun D h1 h2 => hgst D (by linarith) (by linarith))
    refine ⟨(simplexHEquivCrit hN).trans (hequivCritOfMove hM e0 he0), ?_⟩
    exact mono_comp_simplexIncl hN (le_neg_cos_zeta n) (zeta_le_of_near hM)

/-- **A retraction of a homotopy equivalence is a homotopy inverse.** If `e : X ≃ Y` and
`r : Y → X` satisfies `r ∘ e ≃ id`, then `r` is a homotopy equivalence. (For instance, a map
`R : B'_N(b) → Q_d` with `R ∘ simplexIncl = id`, such as the pentagon-free recovery `R⁰` of
Proposition `prop:nopent`, is a homotopy equivalence wherever `simplexIncl` is one.) -/
theorem exists_hequiv_of_leftInverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (r : C(Y, X))
    (hr : (r.comp e.toFun).Homotopic (ContinuousMap.id X)) :
    ∃ e' : ContinuousMap.HomotopyEquiv Y X, e'.toFun = r := by
  refine ⟨⟨r, e.toFun, ?_, hr⟩, rfl⟩
  -- `e ∘ r ≃ e ∘ r ∘ e ∘ e⁻¹ ≃ e ∘ e⁻¹ ≃ id`
  have h1 : (e.toFun.comp r).Homotopic ((e.toFun.comp r).comp (e.toFun.comp e.invFun)) := by
    simpa using (ContinuousMap.Homotopic.refl (e.toFun.comp r)).comp e.right_inv.symm
  have h2 : ((e.toFun.comp r).comp (e.toFun.comp e.invFun)).Homotopic
      (e.toFun.comp e.invFun) := by
    have : (e.toFun.comp r).comp (e.toFun.comp e.invFun) =
        (e.toFun.comp (r.comp e.toFun)).comp e.invFun := by
      simp [ContinuousMap.comp_assoc]
    rw [this]
    simpa [ContinuousMap.comp_assoc] using
      ((ContinuousMap.Homotopic.refl e.toFun).comp hr).comp
        (ContinuousMap.Homotopic.refl e.invFun)
  exact h1.trans (h2.trans e.right_inv)

/-- **Proposition `prop:initial`, form used downstream**: a continuous retraction
`r : B'_N(b) → Q_d` of the inclusion (`r ∘ simplexIncl = id`) is a homotopy equivalence, for
`ζ_n ≤ b ≤ ζ_n + ε`. -/
theorem bLaw_initial_retract (hn : 1 ≤ n) :
    ∃ ε > 0, zeta n + ε < π ∧ ∀ b (hb : zeta n ≤ b), b ≤ zeta n + ε → ∀ (hbπ : b ≤ π) (N : ℕ)
      (hN : n + 2 ≤ N) (r : C(BLaw (n + 1) N (-cos b) (fun _ => True), SimplexSpace n)),
      (∀ P, r (simplexIncl hN (one_div_le_neg_cos hb hbπ) P) = P) →
      ∃ e : ContinuousMap.HomotopyEquiv (BLaw (n + 1) N (-cos b) fun _ => True) (SimplexSpace n),
        e.toFun = r := by
  obtain ⟨ε, hε, hεπ, h⟩ := bLaw_initial hn
  refine ⟨ε, hε, hεπ, fun b hb hbε hbπ N hN r hr => ?_⟩
  obtain ⟨e, he⟩ := h b hb hbε hbπ N hN
  refine exists_hequiv_of_leftInverse e r ?_
  rw [he, show r.comp (simplexIncl hN (one_div_le_neg_cos hb hbπ)) = ContinuousMap.id _ from
    ContinuousMap.ext hr]

end SphericalRips.Law
