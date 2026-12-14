module

public import TopComb.Index.Products.RamosDegree.Basic
public import TopComb.Index.Products.RamosDegree.Avoid
public import TopComb.Index.Products.RamosInvariance

@[expose] public section

/-!
# Independence of the hemisphere degree parity

An equivariant homotopy is perturbed away from the codimension-two coordinate strata.
Rouché comparison preserves the endpoint degrees, and paired pieces of the radial collar
make their difference even. This proves Lemma 2.3 of arXiv:1902.00935 without any hypothesis
on the interior zero sets.
-/

noncomputable section

open Set Metric Topology TauCeti

namespace TopComb.Products

variable {k N : ℕ}

private theorem exists_positive_margin {X Y : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] {K : Set X} (hK : IsCompact K) {f : X → Y}
    (hf : ContinuousOn f K) (hne : ∀ x ∈ K, f x ≠ 0) :
    ∃ δ > 0, ∀ x ∈ K, δ ≤ ‖f x‖ := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn h (continuous_norm.comp_continuousOn hf)
    exact ⟨‖f x‖, norm_pos_iff.2 (hne x hx), fun y hy => hmin hy⟩

/-- Lemma 2.3 of arXiv:1902.00935: admissible equivariant maps have the same degree parity.
No finiteness, isolation, or regularity of their interior zeros is required. -/
theorem degParity_eq_of_admissible (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k))
    (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n)
    (F G : SphereProduct n → EuclideanSpace ℝ (Fin N)) (hN : N = ∑ i, n i)
    (hF : IsAdmissible n χ F) (hG : IsAdmissible n χ G) :
    degParity n L F = degParity n L G := by
  obtain ⟨δF, hδF, hFmargin⟩ := exists_positive_margin (isCompact_sphere (0 : DegreeSpace n) 1)
    (continuous_degreeMap n L hF.continuous).continuousOn
    (degreeMap_ne_zero_on_sphere n L hF.boundary_ne)
  obtain ⟨δG, hδG, hGmargin⟩ := exists_positive_margin (isCompact_sphere (0 : DegreeSpace n) 1)
    (continuous_degreeMap n L hG.continuous).continuousOn
    (degreeMap_ne_zero_on_sphere n L hG.boundary_ne)
  let δ := min δF δG
  have hδ : 0 < δ := lt_min hδF hδG
  let c := ‖L.toContinuousLinearMap‖ + 1
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨H, hH, heH, hnear, havoid⟩ := RamosAvoid.exists_avoiding_homotopy n χ
    (by omega) F G hF.continuous hG.continuous hF.equivariant hG.equivariant (div_pos hδ hc)
  let A : ℝ → DegreeSpace n → DegreeSpace n := fun t w => L (H (t, chartB n w))
  have hA : Continuous fun p : ℝ × DegreeSpace n => A p.1 p.2 :=
    L.continuous.comp (hH.comp
      (continuous_fst.prodMk ((continuous_chartB n).comp continuous_snd)))
  have hAnear (t : ℝ) (w : DegreeSpace n) :
      ‖A t w - L ((1 - t) • F (chartB n w) + t • G (chartB n w))‖ < δ := by
    change ‖L (H (t, chartB n w)) - L _‖ < δ
    rw [← map_sub]
    calc
      ‖L (H (t, chartB n w) - ((1 - t) • F (chartB n w) + t • G (chartB n w)))‖
          ≤ ‖L.toContinuousLinearMap‖ *
            ‖H (t, chartB n w) - ((1 - t) • F (chartB n w) + t • G (chartB n w))‖ :=
        L.toContinuousLinearMap.le_opNorm _
      _ ≤ c * ‖H (t, chartB n w) -
          ((1 - t) • F (chartB n w) + t • G (chartB n w))‖ := by
        apply mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) (norm_nonneg _)
      _ < c * (δ / c) := mul_lt_mul_of_pos_left (hnear t (chartB n w)) hc
      _ = δ := mul_div_cancel₀ δ hc.ne'
  have hA0 (w : DegreeSpace n) : ‖A 0 w - degreeMap n L F w‖ < δ := by
    simpa [degreeMap] using hAnear 0 w
  have hA1 (w : DegreeSpace n) : ‖A 1 w - degreeMap n L G w‖ < δ := by
    simpa [degreeMap] using hAnear 1 w
  have hδFm (w : DegreeSpace n) (hw : ‖w‖ = 1) : δ ≤ ‖degreeMap n L F w‖ :=
    (min_le_left δF δG).trans (hFmargin w (mem_sphere_zero_iff_norm.2 hw))
  have hδGm (w : DegreeSpace n) (hw : ‖w‖ = 1) : δ ≤ ‖degreeMap n L G w‖ :=
    (min_le_right δF δG).trans (hGmargin w (mem_sphere_zero_iff_norm.2 hw))
  have hzero : ∀ w : DegreeSpace n, ‖w‖ = 1 → A 0 w ≠ 0 := by
    intro w hw he
    have hh := hA0 w
    rw [he, zero_sub, norm_neg] at hh
    exact hh.not_ge (hδFm w hw)
  have hone : ∀ w : DegreeSpace n, ‖w‖ = 1 → A 1 w ≠ 0 := by
    intro w hw he
    have hh := hA1 w
    rw [he, zero_sub, norm_neg] at hh
    exact hh.not_ge (hδGm w hw)
  have hav : RamosCollar.AvoidsSeparators A := by
    constructor
    · intro t ht w _ i j hij hi hj hzero'
      apply havoid t ht (chartB n w) _ (L.map_eq_zero_iff.1 hzero')
      exact mem_badSphereSet_of_two_blocks n (RamosAvoid.norm_ambient n (chartB n w)) hij
        (Fin.last (n i)) (Fin.last (n j)) (chartB_last_eq_zero n i hi)
        (chartB_last_eq_zero n j hj)
    · intro t ht w _ i hi hs hzero'
      by_cases hp : 0 < n i
      · apply havoid t ht (chartB n w) _ (L.map_eq_zero_iff.1 hzero')
        refine mem_badSphereSet_of_two_in_block n
          (RamosAvoid.norm_ambient n (chartB n w)) i
          (a := (⟨0, hp⟩ : Fin (n i)).castSucc) (b := Fin.last (n i))
          (Fin.castSucc_ne_last _) ?_ (chartB_last_eq_zero n i hi)
        change (hemisphereChart (n i) (w i)).val (⟨0, hp⟩ : Fin (n i)).castSucc = 0
        rw [hemisphereChart_castSucc, RadialCollar.retract_eq_self hi.le]
        simpa only [RamosCollar.separator_apply, dite_eq_left hp] using hs
      · have hw0 : w i = 0 := by
          ext j
          have := j.isLt
          omega
        simp [hw0] at hi
  let T : Fin k → DegreeSpace n ≃L[ℝ] DegreeSpace n := fun i =>
    (L.symm.trans (RamosAvoid.targetEquiv χ (Pi.mulSingle i (-1)))).trans L
  have heq : ∀ i t, t ∈ Icc (0 : ℝ) 1 → ∀ w : DegreeSpace n,
      ‖w‖ = 1 → ‖w i‖ = 1 → A t (RamosCollar.blockFlip n i w) = T i (A t w) := by
    intro i t _ w _ hi
    change L (H (t, chartB n (RamosCollar.blockFlip n i w))) =
      L (RamosAvoid.targetEquiv χ (Pi.mulSingle i (-1)) (L.symm (L (H (t, chartB n w)))))
    rw [L.symm_apply_apply, RamosCollar.blockFlip_eq_update,
      chartB_update_neg_of_norm_eq_one n i hi]
    apply congrArg L
    ext j
    rw [RamosAvoid.targetEquiv_single]
    exact heH t (chartB n w) i j
  have hev := RamosCollar.even_degree_difference hA hzero hone hav T heq
  have hFdegree : brouwerDegree (degreeMap n L F) (ball 0 1) 0 =
      brouwerDegree (A 0) (ball 0 1) 0 := by
    refine brouwerDegree_eq_of_norm_sub_lt isOpen_ball (isBounded_ball (x := 0) (r := 1))
      (continuous_degreeMap n L hF.continuous).continuousOn
      (hA.comp (continuous_const.prodMk continuous_id)).continuousOn ?_
    intro w hw
    simpa only [sub_zero] using (hA0 w).trans_le (hδFm w (RadialCollar.frontier_ball_norm hw))
  have hGdegree : brouwerDegree (degreeMap n L G) (ball 0 1) 0 =
      brouwerDegree (A 1) (ball 0 1) 0 := by
    refine brouwerDegree_eq_of_norm_sub_lt isOpen_ball (isBounded_ball (x := 0) (r := 1))
      (continuous_degreeMap n L hG.continuous).continuousOn
      (hA.comp (continuous_const.prodMk continuous_id)).continuousOn ?_
    intro w hw
    simpa only [sub_zero] using (hA1 w).trans_le (hδGm w (RadialCollar.frontier_ball_norm hw))
  have hcast : (brouwerDegree (A 1) (ball 0 1) 0 : ZMod 2) -
      (brouwerDegree (A 0) (ball 0 1) 0 : ZMod 2) = 0 := by
    simpa only [Int.cast_sub] using hev.intCast_zmod_two
  unfold degParity
  rw [hFdegree, hGdegree]
  exact (sub_eq_zero.mp hcast).symm

end TopComb.Products
