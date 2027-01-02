import SphericalRips.RipsCoindexAction
import TopComb.Rips.Plateau.FirstPlateau
import TopComb.Rips.Plateau.ExactValues
import TopComb.Rips.Plateau.JoinedGap

/-!
# The coindex plateau of the strict Rips complexes and the Gromov–Hausdorff bound

Corollary `cor:coindex` of the manuscript. Write `V_r = VR_<(S^m; r)` (strict Vietoris–Rips
complex of the round sphere, weak realization) with the antipodal involution, `q_m = cutoff m` the
last index of the first plateau of Lim–Mémoli–Wang (arXiv:2612.10355, Main Theorem A; formalized
as `TopComb.Rips.Plateau.*`), and `c_{m,k} = Rips.cnk m k` the odd-map threshold (the infimum of
the scales `r` with an odd map `S^k → VR_≤(S^m; r)`; by their equation (4),
`TopComb.Rips.Plateau.threshold_eq_cnk`, the same number for the metric thickenings). For `m ≥ 2`,
conditional only on the cited gap criterion `MWCriterion m` (proved: `mwCriterion`; hypothesis-free forms `_uncond`) (through the
inclusion part of Theorem `thm:firstplateau`):

* `coind_vietorisRips_eq_cutoff`: `coind V_r = q_m` for `ζ_m < r ≤ r*_m`;
* `rStar_le_cnk`, `rStar_le_threshold`: `c_{m,k} ≥ r*_m` for every `k > q_m`;
* `rStar_div_two_le_ghDist`: `d_GH(S^m, S^k) ≥ r*_m / 2` for every `k > q_m` (geodesic metrics);
* the instances `m = 2, 3, 4, 7` with `q_m = 6, 7, 8, 15`, and `r*_3 = 3π/5` (`rStar_three`).

The lower bound `coind V_r ≥ q_m` holds for every `ζ_m < r ≤ π` and every `m ≥ 1` without the
cited criterion (proved: `mwCriterion`; hypothesis-free forms `_uncond`) (`coindexGE_cutoff`). The proof of the upper bound uses the equivariant plateau
`exists_equivariantHomotopyEquiv_inclusion` (equivariant Whitehead for the free actions) to move
an odd map `S^{q_m+1} → V_r` down to `V_a` with `a` close to `ζ_m`, where LMW's gap
`c_{m,q_m+1} ≥ ζ_m + ε` excludes it.
-/

noncomputable section

open Real Set TopComb TopComb.Rips TopComb.Rips.Plateau AbstractSimplicialComplex GromovHausdorff

namespace SphericalRips

/-- `c_{m,q_m} = ζ_m` (Lim–Mémoli–Wang). -/
theorem cnk_cutoff {m : ℕ} (hm : 1 ≤ m) : cnk m (cutoff m) = zeta m := by
  rw [← threshold_eq_cnk]
  exact (isGreatest_cutoff hm).1.2

/-- **Lower bound.** For `m ≥ 1` and `ζ_m < r ≤ π` there is an odd map `S^{q_m} → VR_<(S^m; r)`.
-/
theorem coindexGE_cutoff {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (h0 : 0 < r) (hr : zeta m < r)
    (hrπ : r ≤ π) :
    Z2.CoindexGE (vietorisRipsComplex (GeoSphere m) r h0).Realization (cutoff m) :=
  coindexGE_of_cnk_lt (n := m) (by rw [cnk_cutoff hm]; exact hr) hrπ

/-- **Upper bound on the first plateau.** For `m ≥ 2`, `MWCriterion m` and `ζ_m < r ≤ r*_m`,
there is no odd map `S^{q_m + 1} → VR_<(S^m; r)`. -/
theorem not_coindexGE_succ_cutoff {m : ℕ} (hm : 2 ≤ m) (hMW : MWCriterion m) {r : ℝ}
    (h0 : 0 < r) (hr : zeta m < r) (hrs : r ≤ rStar m) :
    ¬ Z2.CoindexGE (vietorisRipsComplex (GeoSphere m) r h0).Realization (cutoff m + 1) := by
  intro hc
  obtain ⟨ε, hε, -, -, hgap, -⟩ := first_plateau_complex (m := m) (by omega)
  have ha : zeta m < min r (zeta m + ε / 2) := lt_min hr (by linarith)
  have har : min r (zeta m + ε / 2) ≤ r := min_le_left _ _
  have haε : min r (zeta m + ε / 2) < zeta m + ε := (min_le_right _ _).trans_lt (by linarith)
  have haπ : min r (zeta m + ε / 2) < π := har.trans_lt (hrs.trans_lt (rStar_lt_pi (by omega)))
  obtain ⟨ha0, e, -⟩ := exists_equivariantHomotopyEquiv_inclusion hm hMW ha har hrs
  have hca := cnk_le_of_coindexGE ha0 haπ (Z2.CoindexGE.map hc e.invFun)
  have := hgap (cutoff m + 1) le_rfl
  change zeta m + ε ≤ cnk m (cutoff m + 1) at this
  linarith

theorem eq_of_le_of_lt_succ {c : WithBot ℕ∞} {q : ℕ} (h1 : (q : WithBot ℕ∞) ≤ c)
    (h2 : c < ((q + 1 : ℕ) : WithBot ℕ∞)) : c = q := by
  induction c using WithBot.recBotCoe with
  | bot => exact absurd h1 (by simp)
  | coe c =>
    induction c using ENat.recTopCoe with
    | top => exact absurd h2 (by simp)
    | coe c =>
      have h1' : q ≤ c := by exact_mod_cast h1
      have h2' : c < q + 1 := by exact_mod_cast h2
      have : c = q := by omega
      subst this; rfl

/-- **Coindex plateau.** For `m ≥ 2`, conditional on `MWCriterion m`, the strict complex
`VR_<(S^m; r)` with the antipodal action has an odd map from `S^k` exactly for `k ≤ q_m`, for every
`ζ_m < r ≤ r*_m`. -/
theorem coindexGE_vietorisRips_iff {m : ℕ} (hm : 2 ≤ m) (hMW : MWCriterion m) {r : ℝ}
    (h0 : 0 < r) (hr : zeta m < r) (hrs : r ≤ rStar m) (k : ℕ) :
    Z2.CoindexGE (vietorisRipsComplex (GeoSphere m) r h0).Realization k ↔ k ≤ cutoff m := by
  refine ⟨fun h => ?_, fun h => (coindexGE_cutoff (by omega) h0 hr
    (hrs.trans (rStar_lt_pi (by omega)).le)).mono h⟩
  by_contra hk
  exact not_coindexGE_succ_cutoff hm hMW h0 hr hrs (h.mono (by omega))

/-- **Corollary `cor:coindex`, coindex part.** For `m ≥ 2`, conditional on `MWCriterion m`,
`coind VR_<(S^m; r) = q_m` for `ζ_m < r ≤ r*_m`. -/
theorem coind_vietorisRips_eq_cutoff {m : ℕ} (hm : 2 ≤ m) (hMW : MWCriterion m) {r : ℝ}
    (h0 : 0 < r) (hr : zeta m < r) (hrs : r ≤ rStar m) :
    Z2.coind (vietorisRipsComplex (GeoSphere m) r h0).Realization = (cutoff m : WithBot ℕ∞) :=
  eq_of_le_of_lt_succ (Z2.le_coind_iff.2 ((coindexGE_vietorisRips_iff hm hMW h0 hr hrs _).2 le_rfl))
    (Z2.coind_lt_iff.2 fun h => by
      have := (coindexGE_vietorisRips_iff hm hMW h0 hr hrs _).1 h
      omega)

/-- **Corollary `cor:coindex`, threshold part.** For `m ≥ 2`, conditional on `MWCriterion m`,
`c_{m,k} ≥ r*_m` for every `k > q_m`. -/
theorem rStar_le_cnk {m : ℕ} (hm : 2 ≤ m) (hMW : MWCriterion m) {k : ℕ} (hk : cutoff m < k) :
    rStar m ≤ cnk m k := by
  by_contra h
  push Not at h
  have hc := coindexGE_of_cnk_lt h (rStar_lt_pi (by omega)).le
  exact not_coindexGE_succ_cutoff hm hMW _ (zeta_lt_rStar (by omega)) le_rfl (hc.mono hk)

/-- The same bound for LMW's threshold of the metric thickenings. -/
theorem rStar_le_threshold {m : ℕ} (hm : 2 ≤ m) (hMW : MWCriterion m) {k : ℕ}
    (hk : cutoff m < k) : rStar m ≤ threshold m k :=
  (threshold_eq_cnk m k).symm ▸ rStar_le_cnk hm hMW hk

/-- **Corollary `cor:coindex`, Gromov–Hausdorff part.** For `m ≥ 2`, conditional on
`MWCriterion m`, `d_GH(S^m, S^k) ≥ r*_m / 2` for every `k > q_m` (geodesic metrics). -/
theorem rStar_div_two_le_ghDist {m : ℕ} (hm : 2 ≤ m) (hMW : MWCriterion m) {k : ℕ}
    (hk : cutoff m < k) : rStar m / 2 ≤ ghDist (GeoSphere m) (GeoSphere k) := by
  have := (rStar_le_cnk hm hMW hk).trans (cnk_le_two_mul_ghDist m k)
  linarith

/-- **Corollary `cor:coindex`**, all parts: for `m ≥ 2`, conditional on `MWCriterion m`,
(a) the antipodal action on `VR_<(S^m; r)` is free for `0 < r ≤ π`; (b) the inclusions
`VR_<(S^m; a) ↪ VR_<(S^m; b)`, `ζ_m < a ≤ b ≤ r*_m`, are `ℤ/2`-homotopy equivalences;
(c) `coind VR_<(S^m; r) = q_m` for `ζ_m < r ≤ r*_m`, and `c_{m,k} ≥ r*_m`,
`d_GH(S^m, S^k) ≥ r*_m / 2` for every `k > q_m`. -/
theorem coindex_corollary {m : ℕ} (hm : 2 ≤ m) (hMW : MWCriterion m) :
    (∀ (r : ℝ) (h0 : 0 < r), r ≤ π →
      IsFreeAction ℤˣ (vietorisRipsComplex (GeoSphere m) r h0).Realization) ∧
    (∀ a b : ℝ, zeta m < a → ∀ (hab : a ≤ b), b ≤ rStar m → ∃ (h0 : 0 < a),
      ∃ e : EquivariantHomotopyEquiv ℤˣ (vietorisRipsComplex (GeoSphere m) a h0).Realization
          (vietorisRipsComplex (GeoSphere m) b (h0.trans_le hab)).Realization,
        e.toFun = inclusionEquivariant m h0 hab) ∧
    (∀ (r : ℝ) (h0 : 0 < r), zeta m < r → r ≤ rStar m →
      Z2.coind (vietorisRipsComplex (GeoSphere m) r h0).Realization = (cutoff m : WithBot ℕ∞)) ∧
    ∀ k, cutoff m < k → rStar m ≤ cnk m k ∧ rStar m / 2 ≤ ghDist (GeoSphere m) (GeoSphere k) :=
  ⟨fun _ h0 hπ => isFreeAction_vietorisRips h0 hπ,
    fun _ _ ha hab hb => exists_equivariantHomotopyEquiv_inclusion hm hMW ha hab hb,
    fun _ h0 hr hrs => coind_vietorisRips_eq_cutoff hm hMW h0 hr hrs,
    fun _ hk => ⟨rStar_le_cnk hm hMW hk, rStar_div_two_le_ghDist hm hMW hk⟩⟩

/-! ## The instances `m = 2, 3, 4, 7` -/

/-- `r*_3 = 3π/5`. -/
theorem rStar_three : rStar 3 = 3 * π / 5 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 0 < √5 := by positivity
  have hcos : cos (3 * π / 5) = -((√5 - 1) / 4) := by
    rw [show 3 * π / 5 = π - 2 * (π / 5) by ring, cos_pi_sub, cos_two_mul, cos_pi_div_five]
    linear_combination (-1 / 8 : ℝ) * h5
  have hval : -1 / ((3 : ℕ) - 2 + √5 : ℝ) = cos (3 * π / 5) := by
    rw [hcos, div_eq_iff (by push_cast; linarith)]
    push_cast
    linear_combination (1 / 4 : ℝ) * h5
  rw [rStar, hval, arccos_cos (by positivity) (by linarith [pi_pos])]

/-- The plateau statements for one sphere, with `q = q_m` written out. -/
def PlateauInstance (m q : ℕ) : Prop :=
  (∀ (r : ℝ) (h0 : 0 < r), zeta m < r → r ≤ rStar m →
    Z2.coind (vietorisRipsComplex (GeoSphere m) r h0).Realization = (q : WithBot ℕ∞)) ∧
  ∀ k, q < k → rStar m ≤ cnk m k ∧ rStar m / 2 ≤ ghDist (GeoSphere m) (GeoSphere k)

theorem plateauInstance {m q : ℕ} (hm : 2 ≤ m) (hMW : MWCriterion m) (hq : cutoff m = q) :
    PlateauInstance m q := by
  subst hq
  exact (coindex_corollary hm hMW).2.2

/-- **`m = 2`**: `coind VR_<(S²; r) = 6` on `(ζ_2, r*_2]`, and `c_{2,k} ≥ r*_2`,
`d_GH(S², S^k) ≥ r*_2 / 2` for `k ≥ 7`. -/
theorem plateauInstance_two (hMW : MWCriterion 2) : PlateauInstance 2 6 :=
  plateauInstance le_rfl hMW cutoff_two

/-- **`m = 3`**: `coind VR_<(S³; r) = 7` on `(ζ_3, r*_3]`, and `c_{3,k} ≥ r*_3`,
`d_GH(S³, S^k) ≥ r*_3 / 2` for `k ≥ 8`. -/
theorem plateauInstance_three (hMW : MWCriterion 3) : PlateauInstance 3 7 :=
  plateauInstance (by norm_num) hMW cutoff_three

/-- **`m = 4`**: `coind VR_<(S⁴; r) = 8` on `(ζ_4, r*_4]`, and `c_{4,k} ≥ r*_4`,
`d_GH(S⁴, S^k) ≥ r*_4 / 2` for `k ≥ 9`. -/
theorem plateauInstance_four (hMW : MWCriterion 4) : PlateauInstance 4 8 :=
  plateauInstance (by norm_num) hMW cutoff_four

/-- **`m = 7`**: `coind VR_<(S⁷; r) = 15` on `(ζ_7, r*_7]`, and `c_{7,k} ≥ r*_7`,
`d_GH(S⁷, S^k) ≥ r*_7 / 2` for `k ≥ 16`. -/
theorem plateauInstance_seven (hMW : MWCriterion 7) : PlateauInstance 7 15 :=
  plateauInstance (by norm_num) hMW cutoff_seven

/-- **The `S³` example, explicitly.** Conditional on `MWCriterion 3`: `coind VR_<(S³; r) = 7` for
`arccos(-1/4) < r ≤ 3π/5`; `c_{3,k} ≥ 3π/5` and `d_GH(S³, S^k) ≥ 3π/10` for every `k ≥ 8`. -/
theorem coindex_three (hMW : MWCriterion 3) :
    (∀ (r : ℝ) (h0 : 0 < r), arccos (-1 / 4) < r → r ≤ 3 * π / 5 →
      Z2.coind (vietorisRipsComplex (GeoSphere 3) r h0).Realization = ((7 : ℕ) : WithBot ℕ∞)) ∧
    ∀ k, 8 ≤ k → 3 * π / 5 ≤ cnk 3 k ∧ 3 * π / 10 ≤ ghDist (GeoSphere 3) (GeoSphere k) := by
  obtain ⟨h1, h2⟩ := plateauInstance_three hMW
  have hz : zeta 3 = arccos (-1 / 4) := by norm_num [zeta]
  refine ⟨fun r h0 hr hrs => h1 r h0 (hz ▸ hr) (rStar_three ▸ hrs), fun k hk => ?_⟩
  obtain ⟨h3, h4⟩ := h2 k (by omega)
  rw [rStar_three] at h3 h4
  exact ⟨h3, by linarith⟩

end SphericalRips
