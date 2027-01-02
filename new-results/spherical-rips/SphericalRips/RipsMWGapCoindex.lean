import SphericalRips.RipsCoindex
import SphericalRips.RipsMWGapMain

/-!
# Corollary `cor:coindex` without cited inputs

The gap criterion `MWCriterion m` is a theorem (`mwCriterion`, module `RipsMWGapMain`), so the
coindex plateau, the odd-map thresholds and the Gromov–Hausdorff bounds of Corollary
`cor:coindex` hold unconditionally. The statements are those of `RipsCoindex` and
`RipsCoindexAction` with the hypothesis `MWCriterion m` removed (suffix `_uncond`).
-/

noncomputable section

open Real Set TopComb TopComb.Rips TopComb.Rips.Plateau AbstractSimplicialComplex GromovHausdorff

namespace SphericalRips

/-- **Part (b) of the coindex corollary** (no cited input): for `n ≥ 2` and
`ζ_n < a ≤ b ≤ r*_n`, the inclusion `VR_<(S^n; a) ↪ VR_<(S^n; b)` is a `ℤ/2`-homotopy
equivalence for the antipodal actions. -/
theorem exists_equivariantHomotopyEquiv_inclusion_uncond {n : ℕ} (hn : 2 ≤ n)
    {a b : ℝ} (ha : zeta n < a) (hab : a ≤ b) (hb : b ≤ rStar n) :
    ∃ (h0 : 0 < a),
      ∃ e : EquivariantHomotopyEquiv ℤˣ (vietorisRipsComplex (GeoSphere n) a h0).Realization
          (vietorisRipsComplex (GeoSphere n) b (h0.trans_le hab)).Realization,
        e.toFun = inclusionEquivariant n h0 hab :=
  exists_equivariantHomotopyEquiv_inclusion hn (mwCriterion n) ha hab hb

/-- **Upper bound on the first plateau** (no cited input): for `m ≥ 2` and `ζ_m < r ≤ r*_m`,
there is no odd map `S^{q_m + 1} → VR_<(S^m; r)`. -/
theorem not_coindexGE_succ_cutoff_uncond {m : ℕ} (hm : 2 ≤ m) {r : ℝ}
    (h0 : 0 < r) (hr : zeta m < r) (hrs : r ≤ rStar m) :
    ¬ Z2.CoindexGE (vietorisRipsComplex (GeoSphere m) r h0).Realization (cutoff m + 1) :=
  not_coindexGE_succ_cutoff hm (mwCriterion m) h0 hr hrs

/-- **Coindex plateau** (no cited input): for `m ≥ 2` and `ζ_m < r ≤ r*_m`, there is an odd map
`S^k → VR_<(S^m; r)` exactly for `k ≤ q_m`. -/
theorem coindexGE_vietorisRips_iff_uncond {m : ℕ} (hm : 2 ≤ m) {r : ℝ}
    (h0 : 0 < r) (hr : zeta m < r) (hrs : r ≤ rStar m) (k : ℕ) :
    Z2.CoindexGE (vietorisRipsComplex (GeoSphere m) r h0).Realization k ↔ k ≤ cutoff m :=
  coindexGE_vietorisRips_iff hm (mwCriterion m) h0 hr hrs k

/-- **Corollary `cor:coindex`, coindex part** (no cited input): for `m ≥ 2`,
`coind VR_<(S^m; r) = q_m` for `ζ_m < r ≤ r*_m`. -/
theorem coind_vietorisRips_eq_cutoff_uncond {m : ℕ} (hm : 2 ≤ m) {r : ℝ}
    (h0 : 0 < r) (hr : zeta m < r) (hrs : r ≤ rStar m) :
    Z2.coind (vietorisRipsComplex (GeoSphere m) r h0).Realization = (cutoff m : WithBot ℕ∞) :=
  coind_vietorisRips_eq_cutoff hm (mwCriterion m) h0 hr hrs

/-- **Corollary `cor:coindex`, threshold part** (no cited input): for `m ≥ 2`,
`c_{m,k} ≥ r*_m` for every `k > q_m`. -/
theorem rStar_le_cnk_uncond {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : cutoff m < k) :
    rStar m ≤ cnk m k :=
  rStar_le_cnk hm (mwCriterion m) hk

/-- The same bound for LMW's threshold of the metric thickenings (no cited input). -/
theorem rStar_le_threshold_uncond {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : cutoff m < k) :
    rStar m ≤ threshold m k :=
  rStar_le_threshold hm (mwCriterion m) hk

/-- **Corollary `cor:coindex`, Gromov–Hausdorff part** (no cited input): for `m ≥ 2`,
`d_GH(S^m, S^k) ≥ r*_m / 2` for every `k > q_m` (geodesic metrics). -/
theorem rStar_div_two_le_ghDist_uncond {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : cutoff m < k) :
    rStar m / 2 ≤ ghDist (GeoSphere m) (GeoSphere k) :=
  rStar_div_two_le_ghDist hm (mwCriterion m) hk

/-- **Corollary `cor:coindex`**, all parts, with no cited input (see `coindex_corollary`). -/
theorem coindex_corollary_uncond {m : ℕ} (hm : 2 ≤ m) :
    (∀ (r : ℝ) (h0 : 0 < r), r ≤ π →
      IsFreeAction ℤˣ (vietorisRipsComplex (GeoSphere m) r h0).Realization) ∧
    (∀ a b : ℝ, zeta m < a → ∀ (hab : a ≤ b), b ≤ rStar m → ∃ (h0 : 0 < a),
      ∃ e : EquivariantHomotopyEquiv ℤˣ (vietorisRipsComplex (GeoSphere m) a h0).Realization
          (vietorisRipsComplex (GeoSphere m) b (h0.trans_le hab)).Realization,
        e.toFun = inclusionEquivariant m h0 hab) ∧
    (∀ (r : ℝ) (h0 : 0 < r), zeta m < r → r ≤ rStar m →
      Z2.coind (vietorisRipsComplex (GeoSphere m) r h0).Realization = (cutoff m : WithBot ℕ∞)) ∧
    ∀ k, cutoff m < k → rStar m ≤ cnk m k ∧ rStar m / 2 ≤ ghDist (GeoSphere m) (GeoSphere k) :=
  coindex_corollary hm (mwCriterion m)

/-- The plateau statements for one sphere (no cited input). -/
theorem plateauInstance_uncond {m q : ℕ} (hm : 2 ≤ m) (hq : cutoff m = q) :
    PlateauInstance m q :=
  plateauInstance hm (mwCriterion m) hq

/-- **`m = 2`** (no cited input): `coind VR_<(S²; r) = 6` on `(ζ_2, r*_2]`, and
`c_{2,k} ≥ r*_2`, `d_GH(S², S^k) ≥ r*_2 / 2` for `k ≥ 7`. -/
theorem plateauInstance_two_uncond : PlateauInstance 2 6 := plateauInstance_two (mwCriterion 2)

/-- **`m = 3`** (no cited input): `coind VR_<(S³; r) = 7` on `(ζ_3, r*_3]`, and
`c_{3,k} ≥ r*_3`, `d_GH(S³, S^k) ≥ r*_3 / 2` for `k ≥ 8`. -/
theorem plateauInstance_three_uncond : PlateauInstance 3 7 :=
  plateauInstance_three (mwCriterion 3)

/-- **`m = 4`** (no cited input): `coind VR_<(S⁴; r) = 8` on `(ζ_4, r*_4]`, and
`c_{4,k} ≥ r*_4`, `d_GH(S⁴, S^k) ≥ r*_4 / 2` for `k ≥ 9`. -/
theorem plateauInstance_four_uncond : PlateauInstance 4 8 := plateauInstance_four (mwCriterion 4)

/-- **`m = 7`** (no cited input): `coind VR_<(S⁷; r) = 15` on `(ζ_7, r*_7]`, and
`c_{7,k} ≥ r*_7`, `d_GH(S⁷, S^k) ≥ r*_7 / 2` for `k ≥ 16`. -/
theorem plateauInstance_seven_uncond : PlateauInstance 7 15 :=
  plateauInstance_seven (mwCriterion 7)

/-- **The `S³` example, explicitly** (no cited input): `coind VR_<(S³; r) = 7` for
`arccos(-1/4) < r ≤ 3π/5`; `c_{3,k} ≥ 3π/5` and `d_GH(S³, S^k) ≥ 3π/10` for every `k ≥ 8`. -/
theorem coindex_three_uncond :
    (∀ (r : ℝ) (h0 : 0 < r), arccos (-1 / 4) < r → r ≤ 3 * π / 5 →
      Z2.coind (vietorisRipsComplex (GeoSphere 3) r h0).Realization = ((7 : ℕ) : WithBot ℕ∞)) ∧
    ∀ k, 8 ≤ k → 3 * π / 5 ≤ cnk 3 k ∧ 3 * π / 10 ≤ ghDist (GeoSphere 3) (GeoSphere k) :=
  coindex_three (mwCriterion 3)

end SphericalRips
