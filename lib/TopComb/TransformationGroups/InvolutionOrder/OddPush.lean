module

public import TopComb.TransformationGroups.InvolutionOrder.FillingTheorem

/-!
# Pushes along a real function

A real function `f` on a compact space, considered as a complex function, gives a phased space with
the phases `1` and `-1`. If `f` is regular at its zeros, there are homotopies that move the points
in the direction in which `f` decreases (`TopComb.exists_isPush_real`); they come from pushes along
the complex function `f(x) + i s` on `X × ℝ`, which is a coordinate of a chart near its zeros
(`TopComb.hasFlatChart_real`). They give the pushes of the sets `{f ≤ 0}` and `{f ≥ 0}` of a ball
with a collar (`TopComb.coneCollar_nonempty_push`).
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric Module unitInterval

open scoped Manifold ContDiff

namespace TopComb

section Real

variable {X : Type} [TopologicalSpace X] {f : X → ℝ}

/-- **Regular points of a real function**: if `f` has a nonzero derivative at `x` in a chart, then
the function `f(x) + i s` on `X × ℝ` is a coordinate of a chart near `(x, 0)`. -/
theorem hasFlatChart_real {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : X} (e : OpenPartialHomeomorph X E) (hx : x ∈ e.source)
    {f' : E →L[ℝ] ℝ} (hf : HasStrictFDerivAt (f ∘ e.symm) f' (e x)) (h0 : f' ≠ 0) :
    HasFlatChart (fun p : X × ℝ => (f p.1 : ℂ) + p.2 * Complex.I) (x, 0) := by
  refine HasFlatChart.of_comp (e.prod (OpenPartialHomeomorph.refl ℝ))
    ⟨hx, mem_univ (0 : ℝ)⟩ ?_
  let G' : E × ℝ →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (f'.comp (ContinuousLinearMap.fst ℝ E ℝ)) +
      ((ContinuousLinearMap.toSpanSingleton ℝ Complex.I).comp (ContinuousLinearMap.snd ℝ E ℝ))
  have h1 : HasStrictFDerivAt (fun q : E × ℝ => ((f (e.symm q.1) : ℝ) : ℂ) + q.2 • Complex.I) G'
      (e x, 0) := by
    refine HasStrictFDerivAt.add ?_ ?_
    · exact Complex.ofRealCLM.hasStrictFDerivAt.comp (e x, (0 : ℝ))
        (HasStrictFDerivAt.comp (e x, (0 : ℝ)) (g := f ∘ e.symm) hf hasStrictFDerivAt_fst)
    · exact ((ContinuousLinearMap.toSpanSingleton ℝ Complex.I).comp
        (ContinuousLinearMap.snd ℝ E ℝ)).hasStrictFDerivAt
  refine hasFlatChart_of_hasStrictFDerivAt (G' := G') ?_ fun w => ?_
  · refine h1.congr_of_eventuallyEq (.of_forall fun q => ?_)
    exact congrArg (((f (e.symm q.1) : ℝ) : ℂ) + ·) Complex.real_smul
  · obtain ⟨v, hv⟩ : ∃ v, f' v ≠ 0 := by
      by_contra! h
      exact h0 (ContinuousLinearMap.ext h)
    refine ⟨((w.re / f' v) • v, w.im), ?_⟩
    change ((f' ((w.re / f' v) • v) : ℝ) : ℂ) + w.im • Complex.I = w
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, Complex.real_smul]
    exact Complex.re_add_im w

/-- **Pushing the zeros of a real function off a compact set**, in the direction `t = ±1`. -/
theorem exists_isPush_real [T2Space X] (hf : Continuous f) {t : Circle} (ht : (t : ℂ).im = 0)
    {O C : Set X} (hO : IsOpen O) (hC : IsCompact C) (hCO : C ⊆ O)
    (h : ∀ x ∈ C, f x = 0 → HasFlatChart (fun p : X × ℝ => (f p.1 : ℂ) + p.2 * Complex.I) (x, 0)) :
    ∃ P, IsPush (fun x => (f x : ℂ)) t O P ∧
      ∀ z ∈ C, (f z : ℂ) = 0 → ∃ r : ℝ, 0 < r ∧ (f (P (z, 1)) : ℂ) = r * t := by
  let G : X × ℝ → ℂ := fun p => (f p.1 : ℂ) + p.2 * Complex.I
  have hG : ∀ p, (G p).re = f p.1 ∧ (G p).im = p.2 := fun p => by simp [G]
  have hGc : Continuous G := by fun_prop
  have h0 : ∀ x, G (x, 0) = f x := fun x => by simp [G]
  obtain ⟨P, hP, hP'⟩ := exists_isPush (G := G) hGc t (O := O ×ˢ univ) (hO.prod isOpen_univ)
    (C := C ×ˢ {0}) (hC.prod isCompact_singleton) (prod_mono hCO (subset_univ _)) (by
      rintro ⟨x, s⟩ ⟨hx, hs⟩ h1
      obtain rfl : s = 0 := hs
      refine h x hx ?_
      have := (hG (x, 0)).1
      rw [h1] at this
      exact this.symm)
  have hsnd : ∀ x u, (P ((x, 0), u)).2 = 0 := fun x u => by
    obtain ⟨r, -, h1, -⟩ := hP.exists_eq (x, 0) u
    rw [← (hG _).2, h1, h0]
    simp [ht]
  have hpair : ∀ x u, P ((x, 0), u) = ((P ((x, 0), u)).1, 0) := fun x u =>
    Prod.ext rfl (hsnd x u)
  refine ⟨⟨fun q => (P ((q.1, 0), q.2)).1, by fun_prop⟩, ⟨fun z => ?_, fun z u => ?_,
    fun z u hz => ?_, fun z u hz => (hP.mem (z, 0) u ⟨hz, mem_univ _⟩).1⟩, fun z hz h1 => ?_⟩
  · exact congrArg Prod.fst (hP.zero (z, 0))
  · obtain ⟨r, hr, h1, h2⟩ := hP.exists_eq (z, 0) u
    refine ⟨r, hr, ?_, fun h => congrArg Prod.fst (h2 h)⟩
    rw [h0, hpair, h0] at h1
    exact h1
  · exact congrArg Prod.fst (hP.eq_self (z, 0) u fun h => hz h.1)
  · obtain ⟨r, hr, h2⟩ := hP' (z, 0) ⟨hz, rfl⟩ ((h0 z).trans h1)
    refine ⟨r, hr, ?_⟩
    rw [hpair, h0] at h2
    exact h2

end Real

section Ball

variable {n : ℕ} {S : Type} [TopologicalSpace S] (h : S ≃ₜ USph n) {ρ : ℝ} (hρ : 0 < ρ)
  [CompactSpace S] {P : PhasedSpace S} {γ : S → ℂ} (hP : P.IsGivenBy γ)
  {Q : PhasedSpace (CollarBall n ρ)} {G : Euc (n + 1) → ℂ}
  (hQ : Q.IsGivenBy fun y => G y)
  (hG : ∀ s, ∀ r ≥ ρ, G (r • (h s : Euc (n + 1))) = γ s)

/-- **Pushes of a page of a ball** from pushes on the boundary `S` and on the interior of the ball
that move the zeros of the functions. -/
theorem coneCollar_nonempty_push {t : Circle} {O : Set Circle} (htO : {t} ⊆ O)
    {Ps : C(S × I, S)} (hPs : IsPush γ t univ Ps)
    (hPs' : ∀ z ∈ (univ : Set S), γ z = 0 → ∃ r : ℝ, 0 < r ∧ γ (Ps (z, 1)) = r * t)
    {Pe : C(Euc (n + 1) × I, Euc (n + 1))}
    (hPe : IsPush G t (ball (0 : Euc (n + 1)) (ρ + 1)) Pe)
    (hPe' : ∀ z ∈ closedBall (0 : Euc (n + 1)) (ρ + 1 / 2), G z = 0 →
      ∃ r : ℝ, 0 < r ∧ G (Pe (z, 1)) = r * t) :
    Nonempty ((coneCollar h hρ hP hQ hG).Push t O htO) := by
  let c := coneCollar h hρ hP hQ hG
  -- the values on the page of `S`
  have hS : ∀ s q, 0 ≤ q → γ s = (q : ℝ) * t → ∀ u, ∃ q' : ℝ, 0 ≤ q' ∧ γ (Ps (s, u)) = q' * t := by
    intro s q hq hs u
    obtain ⟨r, hr, h1, -⟩ := hPs.exists_eq s u
    exact ⟨q + r, by positivity, by rw [h1, hs]; push_cast; ring⟩
  have hS1 : ∀ s q, 0 ≤ q → γ s = (q : ℝ) * t → γ (Ps (s, 1)) ≠ 0 := by
    intro s q hq hs h0
    have ht := Circle.coe_ne_zero t
    rcases hq.eq_or_lt with rfl | hq
    · obtain ⟨r, hr, h1⟩ := hPs' s (mem_univ s) (by simp [hs])
      rw [h1] at h0
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') ht h0
    · obtain ⟨r, hr, h1, -⟩ := hPs.exists_eq s 1
      rw [h1, hs, ← add_mul, ← Complex.ofReal_add] at h0
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) ht h0
  -- the push on the levels of the collar
  let η : C(I, I) := ⟨fun r => projIcc 0 1 zero_le_one (2 - 2 * (r : ℝ)), by fun_prop⟩
  have hη0 : ∀ r : I, (r : ℝ) ≤ 1 / 2 → η r = 1 := fun r hr =>
    projIcc_of_right_le zero_le_one (by linarith)
  have hη1 : η 1 = 0 := projIcc_of_le_left zero_le_one (by simp)
  obtain ⟨g, hg, hgc⟩ := c.exists_glue ⟨fun p => (Ps (p.1, η p.2), p.2), by fun_prop⟩ fun s => by
    change (Ps (s, η 1), (1 : I)) = _
    rw [hη1, hPs.zero]
  have hGc' : ∀ p : S × I, G (c.toMap p : Euc (n + 1)) = γ p.1 := fun p =>
    hG p.1 _ (by linarith [p.2.2.2])
  have hg' : ∀ (y : CollarBall n ρ) (q : ℝ), 0 ≤ q → G (y : Euc (n + 1)) = (q : ℝ) * t →
      ∃ q' : ℝ, 0 ≤ q' ∧ G (g y : Euc (n + 1)) = q' * t ∧
        (q' = 0 → (g y : Euc (n + 1)) ∈ closedBall 0 (ρ + 1 / 2)) := by
    intro y q hq hy
    rcases c.range_union_core.ge (mem_univ y) with ⟨p, rfl⟩ | hyc
    · rw [hGc'] at hy
      obtain ⟨q', hq', h1⟩ := hS p.1 q hq hy (η p.2)
      have h2 : G (g (c.toMap p) : Euc (n + 1)) = q' * t := by
        rw [hg, hGc']
        exact h1
      refine ⟨q', hq', h2, fun h0 => ?_⟩
      have h3 : 1 / 2 < (p.2 : ℝ) := by
        by_contra h4
        rw [hη0 p.2 (not_lt.1 h4), h0] at h1
        exact hS1 p.1 q hq hy (by simp [h1])
      rw [mem_closedBall_zero_iff, hg]
      refine (norm_coneCollarMap h hρ _).le.trans ?_
      change ρ + 1 - (p.2 : ℝ) ≤ _
      linarith
    · rw [hgc y hyc]
      refine ⟨q, hq, hy, fun _ => ?_⟩
      rw [mem_closedBall_zero_iff]
      linarith [norm_le_of_mem_coneCollar_core h hρ hP hQ hG hyc]
  -- the push of the page
  have hmem : ∀ y : CollarBall n ρ, Pe (y, 1) ∈ closedBall (0 : Euc (n + 1)) (ρ + 1) := fun y => by
    by_cases hy : (y : Euc (n + 1)) ∈ ball (0 : Euc (n + 1)) (ρ + 1)
    · exact ball_subset_closedBall (hPe.mem _ 1 hy)
    · rw [hPe.eq_self _ 1 hy]
      exact y.2
  let p : C(Q.sector {t}, CollarBall n ρ) := ⟨fun y => ⟨Pe (g y, 1), hmem (g y)⟩, by fun_prop⟩
  have hp : ∀ y, ∃ q : ℝ, 0 < q ∧ G (p y : Euc (n + 1)) = q * t := fun y => by
    obtain ⟨q, hq, hy⟩ := hQ.mem_page_iff.1 y.2
    obtain ⟨q', hq', h1, h2⟩ := hg' y.1 q hq hy
    rcases hq'.eq_or_lt with rfl | hq''
    · obtain ⟨r, hr, h3⟩ := hPe' _ (h2 rfl) (by simp [h1])
      exact ⟨r, hr, h3⟩
    · obtain ⟨r, hr, h3, -⟩ := hPe.exists_eq (g y) 1
      refine ⟨q' + r, by positivity, ?_⟩
      change G (Pe (g y, 1)) = _
      rw [h3, h1]
      push_cast
      ring
  have hpage : ∀ (x : P.sector {t}) (u : I), Ps (x.1, u) ∈ P.sector {t} := fun x u => by
    obtain ⟨q, hq, hx⟩ := hP.mem_page_iff.1 x.2
    exact hP.mem_page_iff.2 (hS x.1 q hq hx u)
  refine ⟨⟨p, ⟨fun x => ⟨Ps (x.1, 1), hpage x 1⟩, by fun_prop⟩, fun y hy => ?_, fun y => ?_,
    fun x => ?_, ?_⟩⟩
  · obtain ⟨q, hq, h1⟩ := hp y
    have h2 : G (p y : Euc (n + 1)) = 0 := (hQ.mem_binding_iff _).1 hy
    rw [h1] at h2
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hq.ne') (Circle.coe_ne_zero t) h2
  · obtain ⟨q, hq, h1⟩ := hp y
    exact hQ.phase_eq hq h1
  · have h1 : g (c.toMap (x.1, 0)) = c.toMap (Ps (x.1, 1), 0) := by
      rw [hg]
      change c.toMap (Ps (x.1, η 0), 0) = _
      rw [hη0 0 (by norm_num)]
    refine Subtype.ext ?_
    change Pe (g (c.toMap (x.1, 0)), 1) = (c.toMap (Ps (x.1, 1), 0) : Euc (n + 1))
    rw [h1]
    refine hPe.eq_self _ 1 fun h2 => ?_
    rw [mem_ball_zero_iff] at h2
    have h3 := norm_coneCollarMap h hρ (Ps (x.1, 1), 0)
    have h4 : ((0 : I) : ℝ) = 0 := rfl
    rw [h4, sub_zero] at h3
    exact h2.ne h3
  · refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun q => ⟨Ps (q.2.1, q.1),
      PhasedSpace.sector_mono htO (hpage q.2 q.1)⟩, by fun_prop⟩, fun x => ?_, fun x => rfl⟩⟩
    exact Subtype.ext (hPs.zero _)

end Ball

end TopComb
