module

public import TopComb.MW.LML.TubeEndpoint
public import TopComb.Unknot.SublevelChart

@[expose] public section

/-!
# A full-dimensional marked chart at the end of a PL arc

At an interior point of an arbitrary PL manifold the charted arc is linear on
a terminal subinterval. Choose the derivative of the new chart on the marked
diagonal and restrict the chart to a small cube. This supplies a genuine,
unstabilized tube germ in any intrinsic dimension.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti TopComb

/-- A PL embedded arc arriving at an interior point has an unstabilized marked
chart on a closed cube of positive radius. -/
theorem exists_endpointChart {s m : ℕ} {M : Set (Fin s → ℝ)} {f : ℝ → Fin s → ℝ}
    (hf : IsPiecewiseAffineOn f (Icc 0 1)) (hi : InjOn f (Icc 0 1))
    (hm : MapsTo f (Icc 0 1) M) (hint : IsPLInteriorPoint m M (f 1)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ G : (Fin m → ℝ) → Fin s → ℝ,
      IsPiecewiseAffineOn G (closedBall 0 δ) ∧ InjOn G (closedBall 0 δ) ∧
      MapsTo G (closedBall 0 δ) M ∧ ∀ t ∈ Icc 0 δ,
      G (t • (fun _ => (1:ℝ))) = f (1-t) := by
  classical
  have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have h1M := hm h1
  obtain ⟨I,_,charts,hcover⟩ := exists_chartPieces (X:={f 1}) isCompact_singleton
    (singleton_subset_iff.mpr h1M) (by simpa using hint)
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover (mem_singleton (f 1)))
  let P := charts j
  have h1ball : f 1 ∈ ball P.x P.r := by
    exact closedBall_subset_ball (by linarith [P.r_pos] : P.r / 2 < P.r) (P.Δ_sub hj)
  have h1int := P.h_int ⟨ball_subset_closedBall h1ball,h1M⟩
  have hnear : f ⁻¹' ball P.x P.r ∈ 𝓝[Icc 0 1] 1 :=
    hf.continuousOn 1 h1 (isOpen_ball.mem_nhds h1ball)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  let a := 1 - min (r/2) (1/2)
  have ha : 0 ≤ a := by have := min_le_right (r/2) (1/2:ℝ); dsimp [a]; linarith
  have ha' : a < 1 := by
    have h : 0 < min (r/2) (1/2:ℝ) := lt_min (by linarith) (by norm_num)
    dsimp [a]; linarith
  have hsub : Icc a 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_left ha
  have hB : MapsTo f (Icc a 1) P.B := by
    intro t ht
    apply P.ball_sub
    refine ⟨ball_subset_closedBall (hb ⟨?_,hsub ht⟩),hm (hsub ht)⟩
    rw [mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
    have := min_le_left (r/2) (1/2:ℝ)
    have := ht.1
    dsimp [a] at *
    linarith
  have hpf := (P.h_pl.comp (hf.mono hsub).isPLOn hB).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional isCompact_Icc
  have hpi : InjOn (P.h ∘ f) (Icc a 1) := P.gh.injOn.comp (hi.mono hsub) hB
  obtain ⟨β,hβ,hβa,v,hv,hvel⟩ := exists_endpointVelocity ha' hpf hpi
  obtain ⟨L,hLi,hLv⟩ := exists_linear_markedRay hv
  let g : (Fin m → ℝ) → Fin m → ℝ := fun y => P.h (f 1) + L y
  have hg0 : g 0 = P.h (f 1) := by simp [g]
  have hgc : Continuous g := continuous_const.add L.continuous
  have hn : g ⁻¹' interior (unitCube m) ∈ 𝓝 0 := hgc.continuousAt (isOpen_interior.mem_nhds (hg0 ▸ h1int))
  obtain ⟨r',hr',hrg⟩ := Metric.mem_nhds_iff.mp hn
  let δ := min β (r'/2)
  have hδ : 0 < δ := lt_min hβ (by linarith)
  have hδβ : δ ≤ β := min_le_left _ _
  have hδr : δ < r' := (min_le_right _ _).trans_lt (by linarith)
  have hgm : MapsTo g (closedBall 0 δ) (unitCube m) := fun _ h =>
    interior_subset (hrg (closedBall_subset_ball hδr h))
  have hg : IsPiecewiseAffineOn g (closedBall 0 δ) :=
    (isPiecewiseAffineOn_vconst (P.h (f 1)) _).vadd
      (isPiecewiseAffineOn_continuousAffineMap L.toContinuousAffineMap _)
  have hgi : Function.Injective g := fun _ _ h => hLi (add_left_cancel h)
  refine ⟨δ,hδ,(hδβ.trans hβa).trans (by linarith),P.g ∘ g,
    (P.g_pl.comp hg.isPLOn hgm).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      (isCompact_closedBall 0 δ), P.hg.injOn.comp hgi.injOn hgm, (P.g_maps.comp hgm).mono_right P.B_sub,?_⟩
  intro t ht
  have htv := hvel t ⟨ht.1,ht.2.trans hδβ⟩
  change P.h (f (1-t)) = P.h (f 1) + t • v at htv
  change P.g (P.h (f 1) + L (t • (fun _ => (1:ℝ)))) = f (1-t)
  rw [map_smul,hLv,← htv, P.gh (hB ⟨by linarith [ht.2.trans hδβ],by linarith [ht.1]⟩)]

end TopComb.MW.LinearFrame.LML
