module

public import AdmissiblePrescribable.PLTop.PLVocab
public import AdmissiblePrescribable.PLTop.Surgery.Par.Clause6

@[expose] public section

/-!
# Near `X`, the affine `G`-sheet lies in `G(b_G)` (C1♭, the field `S8Data.hGX`)

`G` agrees with an affine map `A` (injective linear part) near the interior point `v_X`, with
`G v_X = X`, and `h < 0` at `X` with `h` continuous. Then a small ball around `X` in the affine
sheet `X + range A.linear` lies in `G(b_G)`, `b_G = {v ∈ I^q | h (G v) ≤ 0}` (`exists_sheet_sub`).

`exists_thin₂` is `exists_thin` with separate radii at `X` and `Y`, in the form of the field
`S8Data.hthin`. The box map must stay within `δ` of `K`.
-/

noncomputable section

open Set Filter Topology Metric

namespace AdmissiblePrescribable

namespace C6

/-- **The affine sheet near `X` lies in `G(b_G)`.** -/
theorem exists_sheet_sub {q d : ℕ} {G : (Fin q → ℝ) → Fin d → ℝ} {h : (Fin d → ℝ) → ℝ}
    {A : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ} (hA : Function.Injective A.linear) {vX : Fin q → ℝ}
    {X : Fin d → ℝ} (hvX : vX ∈ interior (unitCube q)) (hGX : G vX = X)
    (hGA : ∀ᶠ v in 𝓝 vX, G v = A v) (hh : ContinuousAt h X) (hX : h X < 0) {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    ∃ rX > 0, rX ≤ r₀ ∧ ∀ z, dist z X < rX → z - X ∈ LinearMap.range A.linear →
      z ∈ G '' {v | v ∈ unitCube q ∧ h (G v) ≤ 0} := by
  -- `A v_X = X`
  have hAX : A vX = X := hGA.self_of_nhds ▸ hGX
  -- the inverse bound of the injective linear part
  obtain ⟨K, -, hK⟩ := (LinearMap.injective_iff_antilipschitz A.linear).1 hA
  -- the neighbourhood of `v_X` where everything holds
  have hnear : ∀ᶠ v in 𝓝 vX, G v = A v ∧ v ∈ unitCube q :=
    hGA.and (mem_interior_iff_mem_nhds.1 hvX)
  obtain ⟨ε, hε, hεv⟩ := Metric.eventually_nhds_iff.1 hnear
  have hhX : ∀ᶠ z in 𝓝 X, h z < 0 := hh.eventually_lt continuousAt_const hX
  obtain ⟨δ, hδ, hδz⟩ := Metric.eventually_nhds_iff.1 hhX
  set rX := min r₀ (min δ (ε / (K + 1)))
  have hK1 : (0 : ℝ) < K + 1 := by positivity
  refine ⟨rX, lt_min hr₀ (lt_min hδ (div_pos hε hK1)), min_le_left _ _, fun z hz hzr => ?_⟩
  obtain ⟨w, hw⟩ := hzr
  have hwle : ‖w‖ ≤ K * ‖z - X‖ := by
    have := hK.le_mul_dist w 0
    simpa [dist_eq_norm, hw] using this
  have hzX : ‖z - X‖ < ε / (K + 1) := by
    rw [← dist_eq_norm]; exact hz.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hwε : dist (w + vX) vX < ε := by
    rw [dist_eq_norm, add_sub_cancel_right]
    calc ‖w‖ ≤ K * ‖z - X‖ := hwle
      _ ≤ (K + 1) * ‖z - X‖ := by gcongr; linarith
      _ < (K + 1) * (ε / (K + 1)) := by gcongr
      _ = ε := by field_simp
  obtain ⟨hGv, hcube⟩ := hεv hwε
  have hGz : G (w + vX) = z := by
    rw [hGv, ← vadd_eq_add, A.map_vadd, hAX, hw, vadd_eq_add, sub_add_cancel]
  refine ⟨w + vX, ⟨hcube, ?_⟩, hGz⟩
  rw [hGz]
  exact (hδz (hz.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le

/-- **Thinness with two radii** (the field `S8Data.hthin`). For compact `K` and closed `Q` with
`K ∩ Q ⊆ {X, Y}`: a point within `δ` of `K`, at distance `≥ rX` from `X` and `≥ rY` from `Y`, is
not in `Q`. -/
theorem exists_thin₂ {E : Type*} [NormedAddCommGroup E] {K Q : Set E} (hK : IsCompact K)
    (hQ : IsClosed Q) {X Y : E} (hKQ : K ∩ Q ⊆ {X, Y}) {rX rY : ℝ} (hrX : 0 < rX)
    (hrY : 0 < rY) :
    ∃ δ > 0, ∀ w, (∃ y ∈ K, dist w y < δ) → rX ≤ dist w X → rY ≤ dist w Y → w ∉ Q := by
  obtain ⟨δ, hδ, h⟩ := exists_thin hK hQ hKQ (lt_min hrX hrY)
  exact ⟨δ, hδ, fun w ⟨y, hy, hwy⟩ hX hY =>
    h w y hy hwy ((min_le_left _ _).trans hX) ((min_le_right _ _).trans hY)⟩

end C6

end AdmissiblePrescribable
