module

public import TopComb.GeometryOfNumbers.LatticeConstant
public import Mathlib.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.Topology

@[expose] public section

/-!
# Densities of lattice packings

The density of a set `S` in a finite-dimensional normed space is the limit for `r → ∞` of the part
of the ball of radius `r` about the origin that `S` covers. For the maximum norm on `ℝ ^ n` the
balls are cubes.

## Main results

* `GeometryOfNumbers.HasDensity`: density as a limit over large balls.
* `GeometryOfNumbers.IsLatticePacking`: the translates of `C` by the points of a lattice have
  disjoint interiors.
* `GeometryOfNumbers.IsLatticePacking.hasDensity`: the translates in a packing of a bounded set `C`
  whose boundary has measure zero cover a set of density `vol(C) / det(Λ)`.
* `GeometryOfNumbers.isLatticePacking_iff`: for a convex set `C = -C` the lattice `Λ` gives a
  packing if and only if it is admissible for `2 C`.
* `GeometryOfNumbers.isGreatest_density`: for a bounded convex set `C = -C` with interior points the
  largest density of a lattice packing is `2 ^ (-n) vol(C) / Δ(C)`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 2.2.
-/

noncomputable section

open Filter Metric Module MeasureTheory Set Submodule Bornology
open scoped Topology Pointwise

namespace TopComb.GeometryOfNumbers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set `S` has density `δ`: this is the limit, for `r → ∞`, of the part of the ball of radius
`r` about the origin that is covered by `S`. -/
def HasDensity [MeasurableSpace E] (μ : Measure E) (S : Set E) (δ : ℝ) : Prop :=
  Tendsto (fun r : ℝ => μ.real (ball 0 r ∩ S) / μ.real (ball 0 r)) atTop (𝓝 δ)

/-- The subgroup `Λ` is a lattice, and the translates `v + C`, `v ∈ Λ`, have pairwise disjoint
interiors. -/
def IsLatticePacking (Λ : Submodule ℤ E) (C : Set E) : Prop :=
  (∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ) ∧
    (Λ : Set E).PairwiseDisjoint fun v => interior (v +ᵥ C)

variable {Λ : Submodule ℤ E} {C : Set E}

/-- For a convex set `C` that is symmetric about the origin the translates `v + C`, `v ∈ Λ`, form a
packing if and only if `Λ` is admissible for `2 C`. -/
theorem isLatticePacking_iff (hC : Convex ℝ C) (hs : ∀ x ∈ C, -x ∈ C) :
    IsLatticePacking Λ C ↔ IsAdmissibleLattice Λ ((2 : ℝ) • C) := by
  have hneg : (Homeomorph.neg E) ⁻¹' C = C := by
    ext x
    exact ⟨fun h => by simpa using hs _ h, fun h => hs x h⟩
  have hsi : ∀ x ∈ interior C, -x ∈ interior C := fun x hx => by
    rw [← hneg, ← (Homeomorph.neg E).preimage_interior] at hx
    exact hx
  refine and_congr_right fun _ => ⟨fun h x hx hxC => ?_, fun h v hv w hw hvw => ?_⟩
  · by_contra hx0
    rw [interior_smul₀ two_ne_zero] at hxC
    obtain ⟨c, hc, hcx⟩ := hxC
    have hcx' : (2 : ℝ) • c = x := hcx
    have hdis : Disjoint (interior (x +ᵥ C)) (interior ((0 : E) +ᵥ C)) := h hx Λ.zero_mem hx0
    have h1 : c ∈ interior (x +ᵥ C) := by
      rw [interior_vadd]
      refine ⟨-c, hsi c hc, ?_⟩
      change x + -c = c
      rw [← hcx', two_smul]
      abel
    have h2 : c ∈ interior ((0 : E) +ᵥ C) := by
      rw [interior_vadd]
      exact ⟨c, hc, zero_add c⟩
    exact Set.disjoint_left.1 hdis h1 h2
  · refine Set.disjoint_left.2 ?_
    intro p hp hq
    change p ∈ interior (v +ᵥ C) at hp
    change p ∈ interior (w +ᵥ C) at hq
    rw [interior_vadd] at hp hq
    obtain ⟨a, ha, hap⟩ := hp
    obtain ⟨b, hb, hbp⟩ := hq
    have hap' : v + a = p := hap
    have hbp' : w + b = p := hbp
    refine hvw (sub_eq_zero.1 (h _ (Λ.sub_mem hv hw) ?_))
    rw [interior_smul₀ two_ne_zero]
    refine ⟨(1 / 2 : ℝ) • b + (1 / 2 : ℝ) • (-a), hC.interior hb (hsi a ha) (by norm_num)
      (by norm_num) (by norm_num), ?_⟩
    change (2 : ℝ) • ((1 / 2 : ℝ) • b + (1 / 2 : ℝ) • (-a)) = v - w
    rw [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, one_smul,
      ← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add, add_comm b w, hbp', ← hap']

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

section Counting

variable [DiscreteTopology Λ] {ρ : ℝ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem finite_inter_ball [ProperSpace E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] (r : ℝ) :
    ((Λ : Set E) ∩ ball 0 r).Finite := by
  have h := Metric.finite_isBounded_inter_isClosed (s := (Λ : Set E)) (K := ball (0 : E) r)
    DiscreteTopology.isDiscrete isBounded_ball Λ.toAddSubgroup.isClosed_of_discreteTopology
  rwa [inter_comm] at h

/-- The translates of `C` cover at most the volume of those that meet the ball. -/
private theorem measureReal_inter_le (hC : C ⊆ ball 0 ρ) (r : ℝ) :
    μ.real (ball 0 r ∩ ((Λ : Set E) + C)) ≤ ((Λ : Set E) ∩ ball 0 (r + ρ)).ncard * μ.real C := by
  have hfin := finite_inter_ball Λ (r + ρ)
  have hsub : ball 0 r ∩ ((Λ : Set E) + C) ⊆ ⋃ v ∈ hfin.toFinset, v +ᵥ C := by
    rintro x ⟨hx, v, hv, c, hc, rfl⟩
    refine mem_iUnion₂.2 ⟨v, hfin.mem_toFinset.2 ⟨hv, ?_⟩, c, hc, rfl⟩
    have h1 := mem_ball_zero_iff.1 hx
    have h2 := mem_ball_zero_iff.1 (hC hc)
    refine mem_ball_zero_iff.2 ?_
    calc ‖v‖ = ‖(v + c) - c‖ := by simp
      _ ≤ ‖v + c‖ + ‖c‖ := norm_sub_le _ _
      _ < r + ρ := add_lt_add h1 h2
  have hb : ∀ v : E, μ (v +ᵥ C) ≠ ⊤ := fun v => by
    rw [measure_vadd]
    exact ((isBounded_ball.subset hC).measure_lt_top).ne
  calc _ ≤ μ.real (⋃ v ∈ hfin.toFinset, v +ᵥ C) := measureReal_mono hsub
        ((measure_biUnion_lt_top hfin.toFinset.finite_toSet fun v _ => (hb v).lt_top).ne)
    _ ≤ ∑ v ∈ hfin.toFinset, μ.real (v +ᵥ C) := measureReal_biUnion_finset_le _ _
    _ = _ := by
      simp only [measureReal_def, measure_vadd, Finset.sum_const, nsmul_eq_mul]
      rw [← ncard_eq_toFinset_card _ hfin]

/-- The translates of `C` in a packing cover at least the volume of those that lie in the ball. -/
private theorem le_measureReal_inter (hC : C ⊆ ball 0 ρ) (hm : NullMeasurableSet C μ)
    (hd : (Λ : Set E).Pairwise fun v w => AEDisjoint μ (v +ᵥ C) (w +ᵥ C)) (r : ℝ) :
    ((Λ : Set E) ∩ ball 0 r).ncard * μ.real C ≤ μ.real (ball 0 (r + ρ) ∩ ((Λ : Set E) + C)) := by
  have hfin := finite_inter_ball Λ r
  have hsub : ⋃ v ∈ hfin.toFinset, v +ᵥ C ⊆ ball 0 (r + ρ) ∩ ((Λ : Set E) + C) := by
    intro x hx
    obtain ⟨v, hv, c, hc, rfl⟩ := mem_iUnion₂.1 hx
    obtain ⟨hv1, hv2⟩ := hfin.mem_toFinset.1 hv
    refine ⟨mem_ball_zero_iff.2 ?_, v, hv1, c, hc, rfl⟩
    exact (norm_add_le v c).trans_lt
      (add_lt_add (mem_ball_zero_iff.1 hv2) (mem_ball_zero_iff.1 (hC hc)))
  calc _ = ∑ v ∈ hfin.toFinset, μ.real (v +ᵥ C) := by
        simp only [measureReal_def, measure_vadd, Finset.sum_const, nsmul_eq_mul]
        rw [← ncard_eq_toFinset_card _ hfin]
    _ = μ.real (⋃ v ∈ hfin.toFinset, v +ᵥ C) := by
        rw [measureReal_def, measure_biUnion_finset₀, ENNReal.toReal_sum]
        · rfl
        · intro v _
          rw [measure_vadd]
          exact ((isBounded_ball.subset hC).measure_lt_top).ne
        · exact fun v hv w hw h => hd (hfin.mem_toFinset.1 hv).1 (hfin.mem_toFinset.1 hw).1 h
        · exact fun v _ => hm.vadd v
    _ ≤ _ := measureReal_mono hsub ((measure_mono inter_subset_left).trans_lt
        isBounded_ball.measure_lt_top).ne

end Counting

private theorem measureReal_ball {r : ℝ} (hr : 0 < r) :
    μ.real (ball (0 : E) r) = r ^ finrank ℝ E * μ.real (ball (0 : E) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos μ _ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), measureReal_def]

private theorem tendsto_ball_ratio (c : ℝ) :
    Tendsto (fun r : ℝ => μ.real (ball (0 : E) (r + c)) / μ.real (ball (0 : E) r)) atTop
      (𝓝 1) := by
  have hB : μ.real (ball (0 : E) 1) ≠ 0 :=
    (ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' isBounded_ball.measure_lt_top.ne).ne'
  have h1 : Tendsto (fun r : ℝ => (1 + c / r) ^ finrank ℝ E) atTop (𝓝 1) := by
    have h : Tendsto (fun r : ℝ => c / r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using (h.const_add 1).pow (finrank ℝ E)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-c)] with r hr hrc
  rw [measureReal_ball μ hr, measureReal_ball μ (show 0 < r + c by linarith),
    mul_div_mul_right _ _ hB, ← div_pow, add_div, div_self hr.ne']

/-- **Density of a lattice arrangement.** Let `C` be a bounded measurable set whose translates by
the points of the lattice `Λ` overlap only in sets of measure zero. Then their union has density
`vol(C) / det(Λ)`. -/
theorem hasDensity_add [DiscreteTopology Λ] [IsZLattice ℝ Λ] (hC : IsBounded C)
    (hm : NullMeasurableSet C μ)
    (hd : (Λ : Set E).Pairwise fun v w => AEDisjoint μ (v +ᵥ C) (w +ᵥ C)) :
    HasDensity μ ((Λ : Set E) + C) (μ.real C / ZLattice.covolume Λ μ) := by
  let b := (Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ Λ
  have hF := ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ Λ) μ
  set F := ZSpan.fundamentalDomain b with hFdef
  obtain ⟨ρ, hρ⟩ := ((hC.union (ZSpan.fundamentalDomain_isBounded b))).subset_ball 0
  have hCρ : C ⊆ ball 0 ρ := subset_union_left.trans hρ
  have hFρ : F ⊆ ball 0 ρ := subset_union_right.trans hρ
  have hFd : (Λ : Set E).Pairwise fun v w => AEDisjoint μ (v +ᵥ F) (w +ᵥ F) := by
    intro v hv w hw h
    exact hF.aedisjoint (i := ⟨v, hv⟩) (j := ⟨w, hw⟩) fun h' => h (congrArg Subtype.val h')
  have hFu : (Λ : Set E) + F = univ := by
    refine eq_univ_of_forall fun x => ?_
    refine ⟨(ZSpan.floor b x : E), ?_, ZSpan.fract b x, ZSpan.fract_mem_fundamentalDomain b x, ?_⟩
    · exact (Basis.ofZLatticeBasis_span ℝ Λ (Free.chooseBasis ℤ Λ)).le (ZSpan.floor b x).2
    · simp [ZSpan.fract_apply]
  have hcov : ZLattice.covolume Λ μ = μ.real F :=
    ZLattice.covolume_eq_measure_fundamentalDomain Λ μ hF
  have hpos : 0 < ZLattice.covolume Λ μ := ZLattice.covolume_pos Λ μ
  have hvol : 0 ≤ μ.real C := measureReal_nonneg
  have hB : ∀ r : ℝ, 0 < r → 0 < μ.real (ball (0 : E) r) := fun r hr =>
    ENNReal.toReal_pos (measure_ball_pos μ _ hr).ne' isBounded_ball.measure_lt_top.ne
  -- numbers of lattice points in balls
  have hN1 : ∀ r : ℝ, ((Λ : Set E) ∩ ball 0 r).ncard * ZLattice.covolume Λ μ ≤
      μ.real (ball (0 : E) (r + ρ)) := fun r => by
    have h := le_measureReal_inter μ hFρ hF.nullMeasurableSet hFd r
    rwa [hFu, inter_univ, ← hcov] at h
  have hN2 : ∀ r : ℝ, μ.real (ball (0 : E) r) ≤
      ((Λ : Set E) ∩ ball 0 (r + ρ)).ncard * ZLattice.covolume Λ μ := fun r => by
    have h := measureReal_inter_le (Λ := Λ) μ hFρ r
    rwa [hFu, inter_univ, ← hcov] at h
  have hlow : Tendsto (fun r : ℝ => μ.real C / ZLattice.covolume Λ μ *
      (μ.real (ball (0 : E) (r + -(2 * ρ))) / μ.real (ball (0 : E) r))) atTop
      (𝓝 (μ.real C / ZLattice.covolume Λ μ)) := by
    simpa using (tendsto_ball_ratio (E := E) μ (-(2 * ρ))).const_mul
      (μ.real C / ZLattice.covolume Λ μ)
  have hup : Tendsto (fun r : ℝ => μ.real C / ZLattice.covolume Λ μ *
      (μ.real (ball (0 : E) (r + 2 * ρ)) / μ.real (ball (0 : E) r))) atTop
      (𝓝 (μ.real C / ZLattice.covolume Λ μ)) := by
    simpa using (tendsto_ball_ratio (E := E) μ (2 * ρ)).const_mul
      (μ.real C / ZLattice.covolume Λ μ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (hB r hr).le
    have h1 := le_measureReal_inter μ hCρ hm hd (r + -ρ)
    have h2 := hN2 (r + -(2 * ρ))
    rw [show r + -(2 * ρ) + ρ = r + -ρ by ring] at h2
    rw [neg_add_cancel_right] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    calc _ ≤ μ.real C * (((Λ : Set E) ∩ ball 0 (r + -ρ)).ncard * ZLattice.covolume Λ μ) := by
          gcongr
      _ = ((Λ : Set E) ∩ ball 0 (r + -ρ)).ncard * μ.real C * ZLattice.covolume Λ μ := by ring
      _ ≤ _ := by gcongr
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (hB r hr).le
    have h1 := measureReal_inter_le (Λ := Λ) μ hCρ r
    have h2 := hN1 (r + ρ)
    rw [show r + ρ + ρ = r + 2 * ρ by ring] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    calc _ ≤ ((Λ : Set E) ∩ ball 0 (r + ρ)).ncard * μ.real C * ZLattice.covolume Λ μ := by gcongr
      _ = μ.real C * (((Λ : Set E) ∩ ball 0 (r + ρ)).ncard * ZLattice.covolume Λ μ) := by ring
      _ ≤ _ := by gcongr

/-- The translates of a bounded set `C` in a lattice packing cover a set of density
`vol(C) / det(Λ)`, if the boundary of `C` has measure zero. -/
theorem IsLatticePacking.hasDensity (h : IsLatticePacking Λ C) (hC : IsBounded C)
    (hf : μ (frontier C) = 0) :
    HasDensity μ ((Λ : Set E) + C) (μ.real C / ZLattice.covolume Λ μ) := by
  obtain ⟨⟨_, _⟩, hd⟩ := h
  refine hasDensity_add μ hC (nullMeasurableSet_of_null_frontier hf) fun v hv w hw hvw => ?_
  have hi : ∀ v : E, (interior (v +ᵥ C) : Set E) =ᵐ[μ] (v +ᵥ C : Set E) := fun v => by
    refine interior_ae_eq_of_null_frontier ?_
    have : frontier (v +ᵥ C) = v +ᵥ frontier C :=
      ((Homeomorph.addLeft v).image_frontier C).symm
    rw [this, measure_vadd, hf]
  exact (hd hv hw hvw).aedisjoint.congr (hi v).symm (hi w).symm

/-- **The largest density of a lattice packing.** Let `C` be a bounded convex set with interior
points that is symmetric about the origin. The largest density of a packing by translates `v + C`,
where `v` runs through a lattice, is `vol(C) / (2 ^ n Δ(C))`. -/
theorem isGreatest_density (hC : Convex ℝ C) (hb : IsBounded C) (hs : ∀ x ∈ C, -x ∈ C)
    (hi : (interior C).Nonempty) :
    IsGreatest {δ : ℝ | ∃ Λ : Submodule ℤ E,
        IsLatticePacking Λ C ∧ HasDensity μ ((Λ : Set E) + C) δ}
      (μ.real C / (2 ^ finrank ℝ E * latticeConstant C μ)) := by
  have h0 : (0 : E) ∈ interior C := hC.zero_mem_interior_of_symmetric hs hi
  have h2 : (0 : E) ∈ interior ((2 : ℝ) • C) := by
    rw [interior_smul₀ two_ne_zero]
    exact ⟨0, h0, smul_zero _⟩
  rw [← latticeConstant_smul μ two_pos]
  have hf := hC.addHaar_frontier μ
  constructor
  · obtain ⟨Λ, hΛ, hc⟩ := (isLeast_latticeConstant μ (hb.smul₀ 2) h2).1
    have hp := (isLatticePacking_iff hC hs).2 hΛ
    exact ⟨Λ, hp, hc ▸ hp.hasDensity μ hb hf⟩
  · rintro δ ⟨Λ, hp, hδ⟩
    rw [tendsto_nhds_unique hδ (hp.hasDensity μ hb hf)]
    exact div_le_div_of_nonneg_left measureReal_nonneg (latticeConstant_pos μ (hb.smul₀ 2) h2)
      (((isLatticePacking_iff hC hs).1 hp).latticeConstant_le μ)

end TopComb.GeometryOfNumbers
