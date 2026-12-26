module

public import TopComb.PeriodicMetrics.AsymptoticVolume

/-!
# The lattice `ℤⁿ` in `ℝⁿ`

The lattice `integerLattice n` consists of the points with integral coordinates in `Fin n → ℝ`. The
cube `[0, 1)ⁿ` is a fundamental domain for every measure, and the covolume for the Lebesgue measure
is `1`. The asymptotic volume of a `ℤⁿ`-periodic length metric for a measure `ν` is therefore
`ν [0, 1)ⁿ * vol D`, where `D` is the unit ball of the stable norm
(`tendsto_measureReal_ball_div_pow_integerLattice`). If `ν` is absolutely continuous, the cube can
be replaced by `[0, 1]ⁿ` (`measureReal_cube_eq`).
-/

@[expose] public section

open Filter Module Set Topology Bornology MeasureTheory TauCeti

namespace TopComb.PeriodicMetrics

/-- The lattice `ℤⁿ` in `ℝⁿ`. -/
noncomputable abbrev integerLattice (n : ℕ) : Submodule ℤ (Fin n → ℝ) :=
  Submodule.span ℤ (range (Pi.basisFun ℝ (Fin n)))

variable {n : ℕ}

theorem mem_integerLattice_iff {v : Fin n → ℝ} :
    v ∈ integerLattice n ↔ ∀ i, ∃ m : ℤ, (m : ℝ) = v i := by
  rw [Basis.mem_span_iff_repr_mem]
  exact forall_congr' fun i ↦ by simp

theorem isAddFundamentalDomain_cube (ν : Measure (Fin n → ℝ)) :
    IsAddFundamentalDomain (integerLattice n) (univ.pi fun _ ↦ Ico (0 : ℝ) 1) ν := by
  rw [← ZSpan.fundamentalDomain_pi_basisFun]
  exact ZSpan.isAddFundamentalDomain _ ν

theorem covolume_integerLattice : ZLattice.covolume (integerLattice n) = 1 := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (isAddFundamentalDomain_cube volume),
    measureReal_def, volume_pi_pi]
  simp

theorem isBounded_cube : IsBounded (univ.pi fun _ : Fin n ↦ Ico (0 : ℝ) 1) :=
  IsBounded.pi fun _ ↦ Metric.isBounded_Ico 0 1

/-- The cubes `[0, 1]ⁿ` and `[0, 1)ⁿ` have the same volume for absolutely continuous measures. -/
theorem measureReal_cube_eq {ν : Measure (Fin n → ℝ)} (hν : ν ≪ volume) :
    ν.real (univ.pi fun _ ↦ Ico (0 : ℝ) 1) = ν.real (Icc 0 1) := by
  have h : (univ.pi fun _ : Fin n ↦ Ico (0 : ℝ) 1) =ᵐ[volume] Icc 0 1 := by
    rw [volume_pi]
    exact Measure.univ_pi_Ico_ae_eq_Icc (f := 0) (g := 1)
  exact measureReal_congr (hν.ae_le h)

/-- **The asymptotic volume of a `ℤⁿ`-periodic length metric**: for a `ℤⁿ`-invariant measure `ν`
that is finite on compact sets, the volumes of the balls of radius `r` about any point, divided by
`r ^ n`, tend to `ν [0, 1)ⁿ * vol D`, where `D` is the unit ball of the stable norm. -/
theorem tendsto_measureReal_ball_div_pow_integerLattice (d : PeriodicMetric (integerLattice n))
    [IsLengthSpace d.Space] (ν : Measure (Fin n → ℝ)) [VAddInvariantMeasure (integerLattice n) _ ν]
    [IsFiniteMeasureOnCompacts ν] (x : Fin n → ℝ) :
    Tendsto (fun r : ℝ ↦ ν.real {y | d.dist x y < r} / r ^ n) atTop
      (𝓝 (ν.real (univ.pi fun _ ↦ Ico (0 : ℝ) 1) * volume.real {v | d.stableNorm v ≤ 1})) := by
  have h := d.tendsto_measureReal_ball_div_pow (isAddFundamentalDomain_cube ν) isBounded_cube
    volume x
  rwa [covolume_integerLattice, div_one, finrank_fin_fun] at h

end TopComb.PeriodicMetrics
