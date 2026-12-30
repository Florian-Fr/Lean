module

public import TopComb.Rips.Plateau.Cutoff
public import TopComb.Rips.Plateau.JoinCoindexValues

/-!
# Lower bounds for the width of the first plateau

Let `c_{m,n}` be the infimum of the scales `r` with an odd map from `Sⁿ` to the Vietoris–Rips
thickening, or complex, of `S^m` at the scale `r` (`threshold m n` and `Rips.cnk m n`), let
`ζ_m = arccos (-1/(m+1))`, and let `R_m` be the largest Hurwitz–Radon number of `1, …, m + 1`.

* `threshold_eq_simplexAngle_of_le_radonNumber`: `c_{m,m+ℓ} = ζ_m` for `1 ≤ ℓ ≤ R_m`;
* `tendsto_threshold`: `(m + 1) (c_{m,m+ℓ} - π/2) → 1` as `m → ∞`, for every fixed `ℓ ≥ 1`;
* `threshold_eq_simplexAngle_of_le_four`, `threshold_eq_simplexAngle_of_le_max`: for `m ≥ 2`,
  `c_{m,m+ℓ} = ζ_m` for `1 ≤ ℓ ≤ 4`, and for `1 ≤ ℓ ≤ max 4 R_m`;
* the same statements for `Rips.cnk`.

These are the corollaries on the width of the first plateau in Sections 3 and 4 of S. Lim, F. Mémoli,
Q. Wang, *The First Plateau for the Vietoris–Rips Coindex of Spheres*, arXiv:2612.10355.
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped Topology

namespace TopComb.Rips.Plateau

/-- **Lower bound for the width of the first plateau by Hurwitz–Radon numbers**: `c_{m,m+ℓ} = ζ_m`
for `1 ≤ ℓ ≤ R_m`. -/
theorem threshold_eq_simplexAngle_of_le_radonNumber {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l)
    (h : l ≤ radonNumber m) : threshold m (m + l) = simplexAngle m :=
  threshold_eq_simplexAngle (by omega)
    (Z2.le_coind_iff.2 ((coindexGE_simplexJoin hm).mono (Nat.add_le_add_left h m)))

/-- `c_{m,m+ℓ} = ζ_m` for `1 ≤ ℓ ≤ R_m`, for the Vietoris–Rips complexes. -/
theorem cnk_eq_simplexAngle_of_le_radonNumber {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l)
    (h : l ≤ radonNumber m) : cnk m (m + l) = simplexAngle m := by
  rw [← threshold_eq_cnk, threshold_eq_simplexAngle_of_le_radonNumber hm hl h]

/-- For fixed `ℓ ≥ 1` the equality `c_{m,m+ℓ} = ζ_m` holds for all sufficiently large `m`. -/
theorem eventually_threshold_eq_simplexAngle {l : ℕ} (hl : 1 ≤ l) :
    ∀ᶠ m : ℕ in atTop, threshold m (m + l) = simplexAngle m := by
  filter_upwards [tendsto_radonNumber.eventually_ge_atTop l, eventually_ge_atTop 1] with m h hm
  exact threshold_eq_simplexAngle_of_le_radonNumber hm hl h

/-- **The thresholds at a fixed difference of the dimensions**: for every `ℓ ≥ 1`,
`(m + 1) (c_{m,m+ℓ} - π/2) → 1` as `m → ∞`. -/
theorem tendsto_threshold {l : ℕ} (hl : 1 ≤ l) :
    Tendsto (fun m : ℕ => ((m : ℝ) + 1) * (threshold m (m + l) - π / 2)) atTop (𝓝 1) :=
  tendsto_simplexAngle.congr' <| by
    filter_upwards [eventually_threshold_eq_simplexAngle hl] with m h
    rw [h]

/-- `(m + 1) (c_{m,m+ℓ} - π/2) → 1` for every `ℓ ≥ 1`, for the Vietoris–Rips complexes. -/
theorem tendsto_cnk {l : ℕ} (hl : 1 ≤ l) :
    Tendsto (fun m : ℕ => ((m : ℝ) + 1) * (cnk m (m + l) - π / 2)) atTop (𝓝 1) := by
  simpa only [threshold_eq_cnk] using tendsto_threshold hl

/-- **Homological lower bound for the width of the first plateau**: `c_{m,m+ℓ} = ζ_m` for `m ≥ 2`
and `1 ≤ ℓ ≤ 4`. -/
theorem threshold_eq_simplexAngle_of_le_four {m l : ℕ} (hm : 2 ≤ m) (hl : 1 ≤ l) (h : l ≤ 4) :
    threshold m (m + l) = simplexAngle m :=
  threshold_eq_simplexAngle (by omega)
    (Z2.le_coind_iff.2 ((coindexGE_simplexJoin_add_four hm).mono (Nat.add_le_add_left h m)))

/-- `c_{m,m+ℓ} = ζ_m` for `m ≥ 2` and `1 ≤ ℓ ≤ max 4 R_m`. -/
theorem threshold_eq_simplexAngle_of_le_max {m l : ℕ} (hm : 2 ≤ m) (hl : 1 ≤ l)
    (h : l ≤ max 4 (radonNumber m)) : threshold m (m + l) = simplexAngle m := by
  rcases le_max_iff.1 h with h | h
  · exact threshold_eq_simplexAngle_of_le_four hm hl h
  · exact threshold_eq_simplexAngle_of_le_radonNumber (by omega) hl h

/-- `c_{m,m+ℓ} = ζ_m` for `m ≥ 2` and `1 ≤ ℓ ≤ max 4 R_m`, for the Vietoris–Rips complexes. -/
theorem cnk_eq_simplexAngle_of_le_max {m l : ℕ} (hm : 2 ≤ m) (hl : 1 ≤ l)
    (h : l ≤ max 4 (radonNumber m)) : cnk m (m + l) = simplexAngle m := by
  rw [← threshold_eq_cnk, threshold_eq_simplexAngle_of_le_max hm hl h]

end TopComb.Rips.Plateau
