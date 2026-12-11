module

public import TopComb.PLMfd.LinkInvariance

@[expose] public section

/-!
# Shrinking cone neighbourhoods

`TopComb.IsConeNbhd.exists_shrink`: a cone neighbourhood `p * L` of `p` in `X` can be shrunk, by the
homothety `y ↦ λ y + (1 − λ) p` of the base, into any ball around `p`; the new base is PL
homeomorphic to `L`, and the trace on a set `Y` that is a cone near `p` is transported.
-/

noncomputable section

open Set Metric Topology Filter TauCeti

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Shrinking a cone neighbourhood** into the ball `ball p ε`. -/
theorem IsConeNbhd.exists_shrink {X : Set E} {p : E} {L : Set E} (h : IsConeNbhd X p L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L' : Set E, IsConeNbhd X p L' ∧ Nonempty (PLEquiv L L') ∧ coneSet p L' ⊆ ball p ε := by
  obtain ⟨hP, hp, hi, hX, hN⟩ := h
  rcases L.eq_empty_or_nonempty with rfl | hLne
  · refine ⟨∅, ⟨hP, hp, hi, hX, hN⟩, ⟨PLEquiv.refl _⟩, ?_⟩
    intro z hz
    obtain ⟨y, hy, -⟩ := hz
    exact hy.elim
  -- bounds
  obtain ⟨R, hR⟩ := hP.isCompact.isBounded.subset_closedBall p
  have hd : 0 < infDist p L := (hP.isClosed.notMem_iff_infDist_pos hLne).1 hp
  set d := infDist p L
  set lam : ℝ := min 1 (ε / (2 * (|R| + 1))) with hlam
  have hlam0 : 0 < lam := lt_min one_pos (div_pos hε (by positivity))
  have hlam1 : lam ≤ 1 := min_le_left _ _
  let H : E →ᴬ[ℝ] E := lam • (ContinuousLinearMap.id ℝ E).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ E ((1 - lam) • p)
  have hH : ∀ y, H y = lam • y + (1 - lam) • p := fun y => by simp [H]
  have hHinj : Function.Injective H := fun y y' h => by
    rw [hH, hH] at h
    exact smul_right_injective E hlam0.ne' (add_right_cancel h)
  set L' := H '' L
  let e₁ : PLEquiv L L' := PLEquiv.ofInjOn' hP (isPLOn_continuousAffineMap H _) hHinj.injOn rfl
  have hcone : ∀ y : E, ∀ t : ℝ, t • H y + (1 - t) • p = (t * lam) • y + (1 - t * lam) • p :=
    fun y t => by rw [hH]; module
  have hnorm : ∀ y ∈ L, ‖y - p‖ ≤ |R| := fun y hy =>
    (mem_closedBall_iff_norm.1 (hR hy)).trans (le_abs_self R)
  have hsub : coneSet p L' ⊆ coneSet p L := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, t, ht, rfl⟩
    exact ⟨y, hy, t * lam, ⟨mul_nonneg ht.1 hlam0.le, by nlinarith [ht.2, ht.1]⟩, hcone y t⟩
  refine ⟨L', ⟨e₁.isCompactPolyhedron hP, ?_, ?_, hsub.trans hX, ?_⟩, ⟨e₁⟩, ?_⟩
  · rintro ⟨y, hy, hyp⟩
    rw [hH] at hyp
    have h0 : lam • (y - p) = 0 := by
      rw [← sub_eq_zero] at hyp
      rw [← hyp]
      module
    have : y = p := sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left hlam0.ne')
    exact hp (this ▸ hy)
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ t ⟨ht0, ht1⟩ t' ⟨ht0', ht1'⟩ hEq
    rw [hcone, hcone] at hEq
    have hl : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → u * lam ∈ Icc (0 : ℝ) 1 := fun hu0 hu1 =>
      ⟨mul_nonneg hu0 hlam0.le, by nlinarith⟩
    rcases hi y hy y' hy' _ (hl ht0 ht1) _ (hl ht0' ht1') hEq with ⟨h0, h0'⟩ | ⟨htt, rfl⟩
    · exact .inl ⟨(mul_eq_zero.1 h0).resolve_right hlam0.ne',
        (mul_eq_zero.1 h0').resolve_right hlam0.ne'⟩
    · exact .inr ⟨mul_right_cancel₀ hlam0.ne' htt, rfl⟩
  · -- `p * L'` contains the part of `p * L` in a small ball
    refine Filter.mem_of_superset (inter_mem hN (inter_mem_nhdsWithin X
      (ball_mem_nhds p (mul_pos hlam0 hd)))) ?_
    rintro z ⟨⟨y, hy, t, ht, rfl⟩, -, hzb⟩
    have hdy : d ≤ ‖y - p‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact infDist_le_dist_of_mem hy
    have hyp : 0 < ‖y - p‖ := hd.trans_le hdy
    rw [mem_ball, dist_eq_norm, show t • y + (1 - t) • p - p = t • (y - p) by module, norm_smul,
      Real.norm_of_nonneg ht.1] at hzb
    have htl : t < lam := by
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul hc hdy hd.le ht.1]
    refine ⟨H y, ⟨y, hy, rfl⟩, t / lam, ⟨div_nonneg ht.1 hlam0.le, (div_le_one hlam0).2 htl.le⟩,
      ?_⟩
    rw [hcone, div_mul_cancel₀ t hlam0.ne']
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, t, ht, rfl⟩
    rw [hcone, mem_ball, dist_eq_norm,
      show (t * lam) • y + (1 - t * lam) • p - p = (t * lam) • (y - p) by module, norm_smul,
      Real.norm_of_nonneg (mul_nonneg ht.1 hlam0.le)]
    have h1 : lam * |R| < ε := by
      have : lam ≤ ε / (2 * (|R| + 1)) := min_le_right _ _
      calc lam * |R| ≤ ε / (2 * (|R| + 1)) * |R| := by gcongr
        _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg R]
    calc t * lam * ‖y - p‖ ≤ 1 * lam * |R| := by
          have h2 := hnorm y hy
          have h3 : t * lam ≤ 1 * lam := by nlinarith [ht.2]
          nlinarith [norm_nonneg (y - p), mul_nonneg ht.1 hlam0.le]
      _ < ε := by rw [one_mul]; exact h1

end TopComb
