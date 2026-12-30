module

public import TopComb.GromovHausdorff.SphereThresholds
public import TopComb.Rips.Plateau.Cutoff
public import TopComb.Rips.Plateau.ThickeningToJoin

/-!
# The exact cutoff of the first plateau

Main Theorem A (Theorem 2.9) and Remark 2.10 of arXiv:2612.10355 (S. Lim, F. Mémoli, Q. Wang, *The
First Plateau for the Vietoris–Rips Coindex of Spheres*). Let `m ≥ 1`, let `ζ_m` be the diameter
`simplexAngle m = arccos (-1 / (m + 1))` of an inscribed regular `(m + 1)`-simplex, and let
`q_m = cutoff m` be the largest `n` with `c_{m,n} = ζ_m`.

* `coind_simplexJoin`: `q_m = coind (J_m)` is finite, where `J_m = S^m ∗ F_m`.
* `threshold_eq_simplexAngle_iff`: `c_{m,n} = ζ_m` if and only if `m + 1 ≤ n ≤ q_m`.
* `first_plateau`: there are `ε > 0` with `ζ_m + ε < π` and odd maps
  `J_m → VR^m(S^m; ζ_m) ↪ VR^m(S^m; ζ_m + ε) → J_m`; the coindex of `VR^m(S^m; r)` is `q_m` for
  `ζ_m ≤ r ≤ ζ_m + ε`, and `c_{m,n} ≥ ζ_m + ε` for all `n ≥ q_m + 1`.
* `coind_sphereThickening_of_lt`: the coindex of `VR^m(S^m; r)` is `m` for `0 ≤ r < ζ_m`.
* `first_plateau_complex`: the same statements for the Vietoris–Rips complexes, and
  `d_GH(S^m, Sⁿ) ≥ (ζ_m + ε) / 2` for `n ≥ q_m + 1`.
-/

@[expose] public section

noncomputable section

open TopComb.Discontinuity Real Set GromovHausdorff
open TopComb.Examples

namespace TopComb.Rips.Plateau

open Z2

/-! ### The cutoff -/

/-- `c_{m,n} = ζ_m` if and only if `m + 1 ≤ n ≤ coind (J_m)`, for `m ≥ 1`. -/
theorem threshold_eq_simplexAngle_iff_le_coind {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    threshold m n = simplexAngle m ↔
      m + 1 ≤ n ∧ (n : WithBot ℕ∞) ≤ coind (SimplexJoin m) := by
  obtain ⟨ε, hε, -, Ψ, hΨ⟩ := exists_odd_thickening_to_join hm
  exact threshold_eq_simplexAngle_iff_of_map Ψ hΨ hε n

/-- **`q_m = coind (J_m)`** for `m ≥ 1`. In particular `coind (J_m)` is finite. -/
theorem coind_simplexJoin {m : ℕ} (hm : 1 ≤ m) : coind (SimplexJoin m) = cutoff m := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, coind (SimplexJoin m) = q := by
    have h₁ := coind_simplexJoin_lt_top hm
    have h₂ := succ_le_coind_simplexJoin m
    revert h₁ h₂
    generalize coind (SimplexJoin m) = c
    induction c using WithBot.recBotCoe with
    | bot => exact fun _ h => absurd (le_bot_iff.mp h) (WithBot.natCast_ne_bot _)
    | coe c =>
      induction c using ENat.recTopCoe with
      | top => exact fun h => absurd h (lt_irrefl _)
      | coe q => exact fun _ _ => ⟨q, rfl⟩
  have hmq : m + 1 ≤ q := by
    have := succ_le_coind_simplexJoin m
    rw [hq] at this
    exact_mod_cast this
  have hset : {n | m + 1 ≤ n ∧ threshold m n = simplexAngle m} = Icc (m + 1) q := by
    ext n
    rw [mem_ofPred_eq, threshold_eq_simplexAngle_iff_le_coind hm, hq, mem_Icc, Nat.cast_le]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  rw [hq, cutoff, hset, csSup_Icc hmq]

/-- **`c_{m,n} = ζ_m` if and only if `m + 1 ≤ n ≤ q_m`**, for `m ≥ 1`. -/
theorem threshold_eq_simplexAngle_iff {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    threshold m n = simplexAngle m ↔ m + 1 ≤ n ∧ n ≤ cutoff m := by
  rw [threshold_eq_simplexAngle_iff_le_coind hm, coind_simplexJoin hm, Nat.cast_le]

/-- An odd map `Sⁿ → J_m` exists if and only if `n ≤ q_m`, for `m ≥ 1`. -/
theorem coindexGE_simplexJoin_iff {m : ℕ} (hm : 1 ≤ m) {n : ℕ} :
    Z2.CoindexGE (SimplexJoin m) n ↔ n ≤ cutoff m := by
  rw [← le_coind_iff, coind_simplexJoin hm, Nat.cast_le]

theorem succ_le_cutoff {m : ℕ} (hm : 1 ≤ m) : m + 1 ≤ cutoff m :=
  (coindexGE_simplexJoin_iff hm).mp (le_coind_iff.mp (succ_le_coind_simplexJoin m))

/-- The cutoff `q_m` is the largest `n ≥ m + 1` with `c_{m,n} = ζ_m`, for `m ≥ 1`. -/
theorem isGreatest_cutoff {m : ℕ} (hm : 1 ≤ m) :
    IsGreatest {n | m + 1 ≤ n ∧ threshold m n = simplexAngle m} (cutoff m) :=
  ⟨⟨succ_le_cutoff hm, (threshold_eq_simplexAngle_iff hm _).mpr ⟨succ_le_cutoff hm, le_rfl⟩⟩,
    fun _ h => ((threshold_eq_simplexAngle_iff hm _).mp h.2).2⟩

/-! ### Main Theorem A -/

/-- **Main Theorem A of arXiv:2612.10355.** For every `m ≥ 1` there are `ε > 0` with `ζ_m + ε < π`
and odd maps `Φ : J_m → VR^m(S^m; ζ_m)` and `Ψ : VR^m(S^m; ζ_m + ε) → J_m`. The number `q_m` is
`coind (J_m)`, the thickening `VR^m(S^m; r)` has coindex `q_m` for `ζ_m ≤ r ≤ ζ_m + ε`, one has
`c_{m,n} = ζ_m` if and only if `m + 1 ≤ n ≤ q_m`, and `c_{m,n} ≥ ζ_m + ε` for `n ≥ q_m + 1`. -/
theorem first_plateau {m : ℕ} (hm : 1 ≤ m) :
    ∃ ε > 0, simplexAngle m + ε < π ∧
      (∃ Φ : C(SimplexJoin m, SphereThickening m (simplexAngle m)),
        ∀ (g : ℤˣ) z, Φ (g • z) = g • Φ z) ∧
      (∃ Ψ : C(SphereThickening m (simplexAngle m + ε), SimplexJoin m),
        ∀ (g : ℤˣ) μ, Ψ (g • μ) = g • Ψ μ) ∧
      coind (SimplexJoin m) = cutoff m ∧
      (∀ r ∈ Icc (simplexAngle m) (simplexAngle m + ε),
        coind (SphereThickening m r) = cutoff m) ∧
      (∀ n, threshold m n = simplexAngle m ↔ m + 1 ≤ n ∧ n ≤ cutoff m) ∧
      ∀ n, cutoff m + 1 ≤ n → simplexAngle m + ε ≤ threshold m n := by
  obtain ⟨ε, hε, hπ, Ψ, hΨ⟩ := exists_odd_thickening_to_join hm
  refine ⟨ε, hε, hπ, ⟨_, joinToThickening_smul⟩, ⟨Ψ, hΨ⟩, coind_simplexJoin hm, fun r hr => ?_,
    threshold_eq_simplexAngle_iff hm, fun n hn => le_threshold_of_map Ψ hΨ ?_⟩
  · rw [coind_sphereThickening_of_map Ψ hΨ hr.1 hr.2, coind_simplexJoin hm]
  · rw [coind_simplexJoin hm]
    exact_mod_cast hn

/-- For `0 ≤ r < ζ_m` the thickening `VR^m(S^m; r)` has the coindex `m` of the sphere. -/
theorem coind_sphereThickening_of_lt {m : ℕ} {r : ℝ} (h0 : 0 ≤ r) (hr : r < simplexAngle m) :
    coind (SphereThickening m r) = m := by
  refine le_antisymm (le_of_forall_natCast_le fun n hn => ?_) ?_
  · refine Nat.cast_le.mpr (not_lt.mp fun h => hr.not_ge ?_)
    exact (simplexAngle_le_threshold h).trans (threshold_le h0 (le_coind_iff.mp hn))
  · refine (le_coind_iff.mpr (coindexGE_angSphere m)).trans (coind_le_of_map
      ⟨MetricThickening.dirac h0, (MetricThickening.isometry_dirac h0).continuous⟩ fun g x => ?_)
    exact MetricThickening.toFiniteProbability_injective (FiniteProbability.smul_dirac g x).symm

/-! ### Vietoris–Rips complexes and the Gromov–Hausdorff distance -/

/-- `c_{m,n} ≤ 2 d_GH(S^m, Sⁿ)` for the geodesic metrics. -/
theorem threshold_le_two_mul_ghDist (m n : ℕ) :
    threshold m n ≤ 2 * ghDist (GeoSphere m) (GeoSphere n) :=
  (threshold_eq_cnk m n).trans_le (cnk_le_two_mul_ghDist m n)

/-- The scale `cnk m n` of the Vietoris–Rips complexes is `ζ_m` if and only if `m + 1 ≤ n ≤ q_m`,
for `m ≥ 1`. -/
theorem cnk_eq_simplexAngle_iff {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    cnk m n = simplexAngle m ↔ m + 1 ≤ n ∧ n ≤ cutoff m := by
  rw [← threshold_eq_cnk, threshold_eq_simplexAngle_iff hm]

/-- **Remark 2.10 of arXiv:2612.10355.** For every `m ≥ 1` there is `ε > 0` with `ζ_m + ε < π` and
the following properties. For `ζ_m < r ≤ ζ_m + ε` there is an odd map from `Sⁿ` to the geometric
realization of the Vietoris–Rips complex of `S^m` at the scale `r` if and only if `n ≤ q_m`. For
`n ≥ q_m + 1` the scale of the complexes is at least `ζ_m + ε`, and
`d_GH(S^m, Sⁿ) ≥ (ζ_m + ε) / 2`. -/
theorem first_plateau_complex {m : ℕ} (hm : 1 ≤ m) :
    ∃ ε > 0, simplexAngle m + ε < π ∧
      (∀ (r : ℝ) (h0 : 0 ≤ r) (hπ : r < π), r ∈ Ioc (simplexAngle m) (simplexAngle m + ε) →
        ∀ n, CoindexGE (action (whole m) hπ h0) n ↔ n ≤ cutoff m) ∧
      (∀ n, cutoff m + 1 ≤ n → simplexAngle m + ε ≤ cnk m n) ∧
      ∀ n, cutoff m + 1 ≤ n → (simplexAngle m + ε) / 2 ≤ ghDist (GeoSphere m) (GeoSphere n) := by
  obtain ⟨ε, hε, hεπ, -, -, -, hc, -, hgap⟩ := first_plateau hm
  refine ⟨ε, hε, hεπ, fun r h0 hπ hr n => ⟨fun h => ?_, fun h => ?_⟩,
    fun n hn => (hgap n hn).trans_eq (threshold_eq_cnk m n), fun n hn => ?_⟩
  · have h' := le_coind_iff.mpr (coindexGE_sphereThickening h0 hπ h)
    rwa [hc r ⟨hr.1.le, hr.2⟩, Nat.cast_le] at h'
  · refine coindexGE_action_of_sphereThickening h0 hr.1 hπ (le_coind_iff.mp ?_)
    rw [hc _ ⟨le_rfl, by linarith⟩]
    exact_mod_cast h
  · have := (hgap n hn).trans (threshold_le_two_mul_ghDist m n)
    linarith

end TopComb.Rips.Plateau
