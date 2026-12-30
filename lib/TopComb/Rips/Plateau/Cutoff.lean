module

public import TopComb.Index.GroupGenusCompact
public import TopComb.Index.GroupGenusZ2
public import TopComb.Index.Relations
public import TopComb.Rips.Critical.RegularSimplexCritical
public import TopComb.Rips.Plateau.JoinToThickening
public import TopComb.Rips.Plateau.SimplexCoindex
public import TopComb.Rips.Plateau.Threshold

/-!
# The coindex of the join and the first plateau

For `m ≥ 1` let `J_m = S^m ∗ F_m` be the join of the sphere with the space of inscribed regular
simplices (`SimplexJoin m`), and `c_{m,n}` the thresholds (`threshold m n`), as in arXiv:2612.10355
(S. Lim, F. Mémoli, Q. Wang).

* `coind_simplexJoin_lt_top`, `succ_le_coind_simplexJoin`: `m + 1 ≤ coind (J_m) < ∞`.
* `threshold_eq_simplexAngle`: `c_{m,n} = ζ_m` for `m < n ≤ coind (J_m)`, from the odd map
  `Φ_m : J_m → VR^m(S^m; ζ_m)`.
* `cutoff m` is the number `q_m = sup {n ≥ m + 1 : c_{m,n} = ζ_m}`.

The lemmas of the section *The map back* deduce the other half of Theorem 2.9 of the paper from an
odd map `Ψ : VR^m(S^m; ζ_m + ε) → J_m`; that map is constructed in
`TopComb.Rips.Plateau.ThickeningToJoin`, and the theorem is in `TopComb.Rips.Plateau.FirstPlateau`.
-/

@[expose] public section

noncomputable section

open TopComb.Discontinuity TopComb.AlexandrovSpaces TopComb.CriticalSphere Real Set
open TopComb.Examples

namespace TopComb

/-- A compact Hausdorff space with a free action of `ℤˣ` has a finite index. -/
theorem Z2.exists_indexLE_of_compactSpace (X : Type*) [TopologicalSpace X] [MulAction ℤˣ X]
    [CompactSpace X] [T2Space X] [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X] :
    ∃ d, Z2.IndexLE X d := by
  obtain ⟨d, hd⟩ := GroupGenus.exists_genusLE_of_free (G := ℤˣ) (X := X)
    fun g x h => IsCancelSMul.eq_one_of_smul h
  exact ⟨d, GroupGenus.genusLE_z2_succ_iff.mp (hd.mono d.le_succ)⟩

/-- An odd map gives an inequality of coindices. -/
theorem Z2.coind_le_of_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction ℤˣ X] [MulAction ℤˣ Y] [ContinuousConstSMul ℤˣ X] [ContinuousConstSMul ℤˣ Y]
    (f : C(X, Y)) (hf : ∀ (g : ℤˣ) x, f (g • x) = g • f x) : Z2.coind X ≤ Z2.coind Y :=
  Z2.coind_le_of_equivariantMap ⟨f, hf⟩

end TopComb

namespace TopComb.Rips.Plateau

open Z2

/-! ### The coindex of the join -/

/-- The identity is an odd map from the sphere with the geodesic metric to the unit sphere. -/
theorem indexLE_angSphere (m : ℕ) : Z2.IndexLE (AngSphere (SphereAmbient m)) m :=
  (indexLE_sphere m).pullback ⟨⟨AngSphere.homeomorph, AngSphere.homeomorph.continuous⟩,
    fun g x => by
      rcases Int.units_eq_one_or g with rfl | rfl
      · rw [one_smul, one_smul]
      · rw [neg_one_units_smul, TauCeti.Sphere.neg_one_smul]
        rfl⟩

/-- The join `J_m` has a finite index for `m ≥ 1`. -/
theorem exists_indexLE_simplexJoin {m : ℕ} (hm : 1 ≤ m) : ∃ d, Z2.IndexLE (SimplexJoin m) d := by
  have := isCancelSMul_simplexSpace hm
  obtain ⟨d, hd⟩ := exists_indexLE_of_compactSpace (SimplexSpace m)
  exact ⟨m + d + 1, indexLE_quotientJoin (indexLE_angSphere m) hd⟩

/-- `coind (J_m) < ∞` for `m ≥ 1`. -/
theorem coind_simplexJoin_lt_top {m : ℕ} (hm : 1 ≤ m) : coind (SimplexJoin m) < ⊤ := by
  obtain ⟨d, hd⟩ := exists_indexLE_simplexJoin hm
  exact (coind_le_ind.trans (ind_le_iff.mpr hd)).trans_lt (lt_top_iff_ne_top.mpr (natCast_ne_top d))

/-- `m + 1 ≤ coind (J_m)`. -/
theorem succ_le_coind_simplexJoin (m : ℕ) :
    ((m + 1 : ℕ) : WithBot ℕ∞) ≤ coind (SimplexJoin m) :=
  le_coind_iff.mpr (coindexGE_simplexJoin_of_simplexSpace (k := 0) coindexGE_zero)

/-! ### The map to the critical thickening -/

/-- `coind (J_m) ≤ coind (VR^m(S^m; r))` for `r ≥ ζ_m`. -/
theorem coind_simplexJoin_le_coind {m : ℕ} {r : ℝ} (hr : simplexAngle m ≤ r) :
    coind (SimplexJoin m) ≤ coind (SphereThickening m r) :=
  (coind_le_of_map _ joinToThickening_smul).trans
    (coind_le_of_map ⟨_, MetricThickening.continuous_inclusion hr⟩
      fun g μ => MetricThickening.inclusion_smul hr g μ)

theorem simplexAngle_nonneg (m : ℕ) : 0 ≤ simplexAngle m := arccos_nonneg _

theorem simplexAngle_pos (m : ℕ) : 0 < simplexAngle m :=
  (half_pos pi_pos).trans_le (half_pi_le_simplexAngle m)

/-- `c_{m,n} ≤ ζ_m` if there is an odd map `Sⁿ → J_m`. -/
theorem threshold_le_simplexAngle {m n : ℕ} (h : Z2.CoindexGE (SimplexJoin m) n) :
    threshold m n ≤ simplexAngle m :=
  threshold_le (simplexAngle_nonneg m) (le_coind_iff.mp
    ((le_coind_iff.mpr h).trans (coind_simplexJoin_le_coind le_rfl)))

/-- `c_{m,n} = ζ_m` for `m < n ≤ coind (J_m)`. -/
theorem threshold_eq_simplexAngle {m n : ℕ} (hn : m < n)
    (h : (n : WithBot ℕ∞) ≤ coind (SimplexJoin m)) : threshold m n = simplexAngle m :=
  le_antisymm (threshold_le_simplexAngle (le_coind_iff.mp h)) (simplexAngle_le_threshold hn)

/-! ### The map back -/

section Back

variable {m : ℕ} {ε : ℝ} (Ψ : C(SphereThickening m (simplexAngle m + ε), SimplexJoin m))
  (hΨ : ∀ (g : ℤˣ) μ, Ψ (g • μ) = g • Ψ μ)

include Ψ hΨ

/-- If there is an odd map `VR^m(S^m; ζ_m + ε) → J_m`, then the thickenings at the scales between
`ζ_m` and `ζ_m + ε` have the coindex of `J_m`. -/
theorem coind_sphereThickening_of_map {r : ℝ} (h₁ : simplexAngle m ≤ r)
    (h₂ : r ≤ simplexAngle m + ε) : coind (SphereThickening m r) = coind (SimplexJoin m) :=
  le_antisymm ((coind_le_of_map ⟨_, MetricThickening.continuous_inclusion h₂⟩
    fun g μ => MetricThickening.inclusion_smul h₂ g μ).trans (coind_le_of_map Ψ hΨ))
    (coind_simplexJoin_le_coind h₁)

/-- If there is an odd map `VR^m(S^m; ζ_m + ε) → J_m`, then `c_{m,n} ≥ ζ_m + ε` for
`n > coind (J_m)`. -/
theorem le_threshold_of_map {n : ℕ} (hn : coind (SimplexJoin m) < n) :
    simplexAngle m + ε ≤ threshold m n :=
  le_threshold fun r _ hc => by
    by_contra! h
    have h' := (le_coind_iff.mpr (coindexGE_mono_scale h.le hc)).trans (coind_le_of_map Ψ hΨ)
    exact hn.not_ge h'

/-- If there is an odd map `VR^m(S^m; ζ_m + ε) → J_m` with `ε > 0`, then `c_{m,n} = ζ_m` exactly for
`m + 1 ≤ n ≤ coind (J_m)`. -/
theorem threshold_eq_simplexAngle_iff_of_map (hε : 0 < ε) (n : ℕ) :
    threshold m n = simplexAngle m ↔
      m + 1 ≤ n ∧ (n : WithBot ℕ∞) ≤ coind (SimplexJoin m) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => threshold_eq_simplexAngle h.1 h.2⟩
  · by_contra! hn
    rw [threshold_eq_zero_of_le (by omega)] at h
    exact (simplexAngle_pos m).ne h
  · by_contra! hn
    have := le_threshold_of_map Ψ hΨ hn
    linarith

end Back

/-- The last index `q_m` of the first plateau of the row `m`,
`q_m = sup {n ≥ m + 1 : c_{m,n} = ζ_m}` (Section 1 of arXiv:2612.10355). -/
def cutoff (m : ℕ) : ℕ := sSup {n | m + 1 ≤ n ∧ threshold m n = simplexAngle m}

end TopComb.Rips.Plateau
