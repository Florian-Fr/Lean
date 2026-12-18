module

public import TopComb.PLTop.Whitney.MoveCont
public import TopComb.PLTop.Whitney.TubeAvoid

@[expose] public section

/-!
# The sweep of the injective Whitney move

The moved sheet of the injective Whitney move (`PLTop/Whitney/InjStatement.lean`) is
`F' = moved χ K Φ F` (`PLTop/Whitney/MoveCont.lean`): on the box `K = [a, b] × B(0, ε)` of the
chart `χ` of `F` it is the sweep `Φ = sweepPt W Fr m ν ε`, which sends `(t, w)` to the point
`W(c) + Fr(c) w` of the thin tube over the core point `c = (t, ν(‖w‖/ε) m(t))`, and off the box it
is `F`. Near `σ = 0` the sheet `F` itself is the tube over the edge of the core:
`F(χ(t, w)) = W(t, 0) + Fr(t, 0) w`.

`exists_sweep`: if the thin tubes over the core are injective, the core over `[a, b]` meets
`F(A)` only on its edge `σ = 0` (at `F(χ(t, 0))`), `m` vanishes near the ends of `[a, b]` and `ν`
vanishes on `[3/4, ∞)`, then for every small `ε > 0` the moved sheet is continuous and injective
on `A`, equal to `F` off the box, and on the box a point of the thin tube of radius `ε` over the
core.

Proof. Injectivity of the sweep on the box: the thin tube is injective. The sweep misses the rest
of `F`: a point of `F(χ(t', w'))` with `‖w'‖ ≤ ρ` is on the tube of radius `ρ` over the edge, so
by the injectivity of that tube (`tube_eq_of_injOn`) it lies on the box; the other points of `F`
form a compact set that the core misses (the image of the open chart is open by invariance of
domain), so the thin tube misses it (`exists_tube_avoid`). Continuity: `continuousOn_moved`.
-/

noncomputable section

open Set Metric Filter Topology

namespace TopComb

namespace InjMove

variable {p' : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The sweep: the box point `(t, w)` goes to the point `W c + Fr c w` of the tube over the core
point `c = (t, ν(‖w‖/ε) m(t))`. -/
def sweepPt (W : ℝ × ℝ → V) (Fr : ℝ × ℝ → (Fin p' → ℝ) →L[ℝ] V) (m ν : ℝ → ℝ) (ε : ℝ)
    (x : ℝ × (Fin p' → ℝ)) : V :=
  W (x.1, ν (‖x.2‖ / ε) * m x.1) + Fr (x.1, ν (‖x.2‖ / ε) * m x.1) x.2

theorem sweepPt_eq_tube (W : ℝ × ℝ → V) (Fr : ℝ × ℝ → (Fin p' → ℝ) →L[ℝ] V) (m ν : ℝ → ℝ)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ × (Fin p' → ℝ)) :
    sweepPt W Fr m ν ε x = W (x.1, ν (‖x.2‖ / ε) * m x.1) +
      ε • Fr (x.1, ν (‖x.2‖ / ε) * m x.1) (ε⁻¹ • x.2) := by
  rw [sweepPt, map_smul, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- **Injectivity of a moved sheet.** -/
theorem injOn_moved {χ : ℝ × (Fin p' → ℝ) → Fin (p' + 1) → ℝ} {K : Set (ℝ × (Fin p' → ℝ))}
    {Φ : ℝ × (Fin p' → ℝ) → V} {F : (Fin (p' + 1) → ℝ) → V} {A : Set (Fin (p' + 1) → ℝ)}
    (hχ : InjOn χ K) (hΦ : InjOn Φ K) (hF : InjOn F A)
    (hav : ∀ x ∈ K, ∀ u ∈ A, u ∉ χ '' K → Φ x ≠ F u) : InjOn (moved χ K Φ F) A := by
  classical
  intro u hu v hv he
  by_cases huK : u ∈ χ '' K <;> by_cases hvK : v ∈ χ '' K
  · obtain ⟨x, hx, rfl⟩ := huK
    obtain ⟨y, hy, rfl⟩ := hvK
    rw [moved_chart hχ Φ F hx, moved_chart hχ Φ F hy] at he
    rw [hΦ hx hy he]
  · obtain ⟨x, hx, rfl⟩ := huK
    rw [moved_chart hχ Φ F hx, moved, piecewise_eq_of_notMem _ _ _ hvK] at he
    exact absurd he (hav x hx v hv hvK)
  · obtain ⟨y, hy, rfl⟩ := hvK
    rw [moved_chart hχ Φ F hy, moved, piecewise_eq_of_notMem _ _ _ huK] at he
    exact absurd he.symm (hav y hy u hu huK)
  · rw [moved, piecewise_eq_of_notMem _ _ _ huK, piecewise_eq_of_notMem _ _ _ hvK] at he
    exact hF hu hv he

/-- **The sweep.** See the module docstring. -/
theorem exists_sweep {χ : ℝ × (Fin p' → ℝ) → Fin (p' + 1) → ℝ} {a₀ a a' b' b b₀ ρ CF : ℝ}
    (ha : a₀ < a) (ha' : a < a') (hb' : b' < b) (hb : b < b₀) (hρ : 0 < ρ)
    {W : ℝ × ℝ → V} {Fr : ℝ × ℝ → (Fin p' → ℝ) →L[ℝ] V} {m ν : ℝ → ℝ} {B : Set (ℝ × ℝ)}
    (hB : IsCompact B) (hWc : ContinuousOn W B) (hFrc : ContinuousOn Fr B)
    (hFrb : ∀ c ∈ B, ‖Fr c‖ ≤ CF) (hmc : Continuous m) (hm0 : ∀ t, t ≤ a' ∨ b' ≤ t → m t = 0)
    (hνc : Continuous ν) (hν0 : ∀ r, 3 / 4 ≤ r → ν r = 0)
    (hB0 : ∀ t ∈ Icc a₀ b₀, (t, (0 : ℝ)) ∈ B) (hBm : ∀ t ∈ Icc a b, ∀ r, (t, ν r * m t) ∈ B)
    (htube : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀,
      InjOn (fun x : (ℝ × ℝ) × (Fin p' → ℝ) => W x.1 + ε • Fr x.1 x.2) (B ×ˢ closedBall 0 1))
    {F : (Fin (p' + 1) → ℝ) → V} {A : Set (Fin (p' + 1) → ℝ)} (hA : IsCompact A)
    (hFc : ContinuousOn F A) (hFi : InjOn F A)
    (hχc : ContinuousOn χ (Icc a₀ b₀ ×ˢ closedBall 0 ρ))
    (hχi : InjOn χ (Icc a₀ b₀ ×ˢ closedBall 0 ρ))
    (hFχ : ∀ t ∈ Icc a₀ b₀, ∀ w ∈ closedBall (0 : Fin p' → ℝ) ρ,
      F (χ (t, w)) = W (t, 0) + Fr (t, 0) w)
    (hcore : ∀ c ∈ B, c.1 ∈ Icc a b → ∀ u ∈ A, W c = F u → c.2 = 0 ∧ u = χ (c.1, 0)) :
    ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ ε ∈ Ioc 0 ε₂,
      ContinuousOn (moved χ (Icc a b ×ˢ closedBall 0 ε) (sweepPt W Fr m ν ε) F) A ∧
      InjOn (moved χ (Icc a b ×ˢ closedBall 0 ε) (sweepPt W Fr m ν ε) F) A ∧
      (∀ u, u ∉ χ '' (Icc a b ×ˢ closedBall 0 ε) →
        moved χ (Icc a b ×ˢ closedBall 0 ε) (sweepPt W Fr m ν ε) F u = F u) ∧
      (∀ x ∈ Icc a b ×ˢ closedBall (0 : Fin p' → ℝ) ε, ∃ c ∈ B,
        ∃ z ∈ closedBall (0 : Fin p' → ℝ) 1,
        moved χ (Icc a b ×ˢ closedBall 0 ε) (sweepPt W Fr m ν ε) F (χ x) = W c + ε • Fr c z) := by
  classical
  obtain ⟨ε₀, hε₀, htube⟩ := htube
  set ρ' := min ρ ε₀ with hρ'
  have hρ'0 : 0 < ρ' := lt_min hρ hε₀
  have hρ'ρ : ρ' ≤ ρ := min_le_left _ _
  -- the rest of `F`: off the open chart of radius `ρ'`
  set Ob := Ioo a₀ b₀ ×ˢ ball (0 : Fin p' → ℝ) ρ' with hOb
  have hObsub : Ob ⊆ Icc a₀ b₀ ×ˢ closedBall 0 ρ :=
    prod_mono Ioo_subset_Icc_self (ball_subset_closedBall.trans (closedBall_subset_closedBall hρ'ρ))
  have hObo : IsOpen (χ '' Ob) :=
    IsOpen.image_of_continuousOn_of_injOn (E := ℝ × (Fin p' → ℝ)) (F := Fin (p' + 1) → ℝ)
      (isOpen_Ioo.prod isOpen_ball) (hχc.mono hObsub) (hχi.mono hObsub)
      (by simp [Module.finrank_prod, add_comm])
  set S := F '' (A \ χ '' Ob) with hS
  have hSc : IsClosed S := ((hA.diff hObo).image_of_continuousOn (hFc.mono sdiff_subset)).isClosed
  -- the core points over the moved box
  set B' := B ∩ (Icc a b ×ˢ univ) with hB'
  have hB'c : IsCompact B' := hB.inter_right (isClosed_Icc.prod isClosed_univ)
  have hWS : ∀ c ∈ B', W c ∉ S := by
    rintro c ⟨hc, hcab, -⟩ ⟨u, ⟨hu, hnot⟩, he⟩
    obtain ⟨h1, h3⟩ := hcore c hc hcab u hu he.symm
    exact hnot ⟨(c.1, 0), ⟨⟨ha.trans_le hcab.1, hcab.2.trans_lt hb⟩, mem_ball_self hρ'0⟩, h3.symm⟩
  obtain ⟨ε₃, hε₃, hav⟩ := exists_tube_avoid hB'c (hWc.mono inter_subset_left) hSc hWS
    (Fr := fun c z => Fr c z) (CF := CF)
    (fun c hc z hz => ((Fr c).le_opNorm z).trans (by
      have := mem_closedBall_zero_iff.1 hz
      nlinarith [hFrb c hc.1, norm_nonneg (Fr c)]))
  refine ⟨min ρ' ε₃, lt_min hρ'0 hε₃, fun ε hε => ?_⟩
  have hε0 : 0 < ε := hε.1
  have hερ' : ε ≤ ρ' := hε.2.trans (min_le_left _ _)
  have hεε₀ : ε ≤ ε₀ := hερ'.trans (min_le_right _ _)
  have hεε₃ : ε ≤ ε₃ := hε.2.trans (min_le_right _ _)
  set K := Icc a b ×ˢ closedBall (0 : Fin p' → ℝ) ε with hK
  have hKsub : K ⊆ Icc a₀ b₀ ×ˢ closedBall 0 ρ :=
    prod_mono (Icc_subset_Icc ha.le hb.le)
      (closedBall_subset_closedBall (hερ'.trans hρ'ρ))
  have hχK : InjOn χ K := hχi.mono hKsub
  set Φ := sweepPt W Fr m ν ε with hΦ
  have hσB : ∀ x ∈ K, (x.1, ν (‖x.2‖ / ε) * m x.1) ∈ B := fun x hx => hBm x.1 hx.1 _
  have hzB : ∀ x ∈ K, ε⁻¹ • x.2 ∈ closedBall (0 : Fin p' → ℝ) 1 := fun x hx => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε0]
    rw [inv_mul_le_iff₀ hε0, mul_one]
    exact mem_closedBall_zero_iff.1 hx.2
  -- the sweep is injective on the box
  have hΦi : InjOn Φ K := by
    intro x hx y hy he
    rw [hΦ, sweepPt_eq_tube W Fr m ν hε0, sweepPt_eq_tube W Fr m ν hε0] at he
    have := @htube ε ⟨hε0, hεε₀⟩ ((x.1, ν (‖x.2‖ / ε) * m x.1), ε⁻¹ • x.2) ⟨hσB x hx, hzB x hx⟩
      ((y.1, ν (‖y.2‖ / ε) * m y.1), ε⁻¹ • y.2) ⟨hσB y hy, hzB y hy⟩ he
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.1.1 (smul_right_injective _ (inv_ne_zero hε0.ne') this.2)
  -- the sweep is `F ∘ χ` where the core parameter vanishes
  have hΦF0 : ∀ x ∈ K, ν (‖x.2‖ / ε) * m x.1 = 0 → Φ x = F (χ x) := by
    rintro ⟨t, w⟩ hx h0
    have hx' := hKsub hx
    simp only at h0
    rw [hΦ, sweepPt, h0, hFχ t hx'.1 w hx'.2]
  -- the sweep misses the rest of `F`
  have hav' : ∀ x ∈ K, ∀ u ∈ A, u ∉ χ '' K → Φ x ≠ F u := by
    rintro ⟨t, w⟩ hx u hu hnot he
    rw [hΦ, sweepPt_eq_tube W Fr m ν hε0] at he
    simp only at he
    by_cases huO : u ∈ χ '' Ob
    · obtain ⟨⟨t', w'⟩, hx', rfl⟩ := huO
      have hw' : ‖w'‖ ≤ ρ' := (mem_ball_zero_iff.1 hx'.2).le
      rw [hFχ t' (Ioo_subset_Icc_self hx'.1) w'
        (closedBall_subset_closedBall hρ'ρ (mem_closedBall_zero_iff.2 hw'))] at he
      obtain ⟨hc, hw⟩ := tube_eq_of_injOn hρ'0 (htube ρ' ⟨hρ'0, min_le_right _ _⟩) hε0.le hερ'
        (hσB _ hx) (hB0 t' (Ioo_subset_Icc_self hx'.1)) (mem_closedBall_zero_iff.1 (hzB _ hx))
        hw' he
      simp only [Prod.mk.injEq] at hc
      rw [smul_smul, mul_inv_cancel₀ hε0.ne', one_smul] at hw
      exact hnot ⟨(t, w), hx, by rw [← hc.1, hw]⟩
    · exact hav ε ⟨hε0, hεε₃⟩ _ ⟨hσB _ hx, hx.1, mem_univ _⟩ _ (hzB _ hx)
        ⟨u, ⟨hu, huO⟩, he.symm⟩
  refine ⟨?_, injOn_moved hχK hΦi hFi hav', fun u hu => ?_, fun x hx => ?_⟩
  · -- continuity
    refine continuousOn_moved (O := Ioo a b ×ˢ ball 0 ε)
      (K' := Icc a' b' ×ˢ closedBall 0 (3 / 4 * ε)) (isCompact_Icc.prod (isCompact_closedBall _ _))
      (hχc.mono hKsub) hχK (isOpen_Ioo.prod isOpen_ball)
      (prod_mono Ioo_subset_Icc_self ball_subset_closedBall)
      (isCompact_Icc.prod (isCompact_closedBall _ _))
      (prod_mono (Icc_subset_Ioo ha' hb') (closedBall_subset_ball (by linarith))) ?_ ?_ hFc
    · have hg : ContinuousOn (fun x : ℝ × (Fin p' → ℝ) => (x.1, ν (‖x.2‖ / ε) * m x.1)) K :=
        (continuous_fst.prodMk ((hνc.comp ((continuous_norm.comp continuous_snd).div_const ε)).mul
          (hmc.comp continuous_fst))).continuousOn
      exact (hWc.comp hg hσB).add ((hFrc.comp hg hσB).clm_apply continuousOn_snd)
    · rintro ⟨t, w⟩ hx hx'
      refine hΦF0 _ hx ?_
      simp only
      rcases not_and_or.1 hx' with h | h
      · rw [hm0 t (by
          rcases not_and_or.1 h with h | h
          · exact .inl (not_le.1 h).le
          · exact .inr (not_le.1 h).le), mul_zero]
      · rw [hν0 _ ?_, zero_mul]
        rw [mem_closedBall_zero_iff, not_le] at h
        rw [le_div_iff₀ hε0]; exact h.le
  · rw [moved, piecewise_eq_of_notMem _ _ _ hu]
  · refine ⟨_, hσB x hx, _, hzB x hx, ?_⟩
    rw [moved_chart hχK Φ F hx, hΦ, sweepPt_eq_tube W Fr m ν hε0]

end InjMove

end TopComb
