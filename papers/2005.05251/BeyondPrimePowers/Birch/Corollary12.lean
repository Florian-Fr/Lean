module

public import BeyondPrimePowers.Birch.Exterior

@[expose] public section

/-!
# Corollary 1.2 by winding parity

The local majority identity forces zero boundary parity on a disk mesh. The exterior angle
increments at any one index add to one, giving the required packing.
-/

namespace BeyondPrimePowers.Birch

open Finset Set TopComb.Planar
open scoped unitInterval

noncomputable section

variable {N : ℕ} (D : Drawing N)

/-- The arc transports add to the transport around the full exterior loop. The computation uses
one real lift of the entire moving direction and telescopes the chosen endpoint lifts. -/
theorem Drawing.polar_boundary_transport_sum {q : ℕ} (R : ℝ)
    (hboundary : ∀ t : I, polarFill R (1,t) ∉ D.trace)
    (V : (u : ↥(D.traceᶜ)) → D.Viewpoint q u.val)
    (n : ℕ) (hn : 0 < n) (i : Fin (N + 1)) (hi : ‖D.vertex i‖ < R) :
    ∑ j ∈ range n, (V ⟨polarFill R (1,meshPoint n j),hboundary _⟩).pathBit
        (V ⟨polarFill R (1,meshPoint n (j + 1)),hboundary _⟩)
        (meshBoundaryArc (polarFill R) n j) i = 1 := by
  let F := polarFill R
  let P := polarBoundary R
  let X (t : I) := V ⟨F (1,t),hboundary t⟩
  have hAvoid (t : I) : D.vertex i ≠ P t :=
    fun he => hboundary t (he ▸ D.vertex_mem_trace i)
  let γ := movingDirectionPath P (D.vertex i) hAvoid
  have h₀ : γ 0 = Circle.exp ((X 0).lifts i).val := ((X 0).lifts i).prop.symm
  let θ := Circle.isCoveringMap_exp.liftPath γ.toContinuousMap ((X 0).lifts i).val h₀
  have hθ (t : I) : Circle.exp (θ t) = γ t :=
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts γ.toContinuousMap _ h₀) t
  let α (t : I) := ((X t).lifts i).val
  have hα : α 1 = α 0 :=
    congrArg (fun u : ↥(D.traceᶜ) => ((V u).lifts i).val) (Subtype.ext (polarFill_seam R 1))
  have hθdiff : θ 1 - θ 0 = 2 * Real.pi :=
    (Circle.angleChange_eq_sub γ θ.continuous hθ).symm.trans
      (angleChange_movingDirection_polarBoundary R (D.vertex i) hi)
  let η (j : ℕ) := meshBoundaryArc F n j
  have hav (j : ℕ) (t : I) : D.vertex i ≠ η j t :=
    hAvoid (meshArc n j t)
  let m (j : ℕ) := D.vertexTransport (X (meshPoint n j)).offTrace
    (X (meshPoint n (j + 1))).offTrace (η j)
    (X (meshPoint n j)).lifts (X (meshPoint n (j + 1))).lifts i (hav j)
  have hbit (j : ℕ) : (X (meshPoint n j)).pathBit (X (meshPoint n (j + 1))) (η j) i =
      (m j : ZMod 2) := (X (meshPoint n j)).pathBit_of_avoids _ _ _ (hav j)
  let B (j : ℕ) := θ (meshPoint n j) - α (meshPoint n j)
  have he (j : ℕ) : (m j : ℝ) * (2 * Real.pi) = B (j + 1) - B j := by
    let γj := movingDirectionPath (η j) (D.vertex i) (hav j)
    have hang : Circle.angleChange γj = θ (meshPoint n (j + 1)) - θ (meshPoint n j) := by
      have hh := Circle.angleChange_eq_sub γj (θ := fun t => θ (meshArc n j t))
        (θ.continuous.comp (continuous_meshArc n j)) (fun t => hθ (meshArc n j t))
      simpa only [meshArc_zero, meshArc_one] using hh
    change (angleIncrement γj _ _ : ℝ) * (2 * Real.pi) = _
    rw [← angleIncrement_spec, hang]
    change α (meshPoint n j) + (θ (meshPoint n (j + 1)) - θ (meshPoint n j)) -
      α (meshPoint n (j + 1)) = B (j + 1) - B j
    simp only [B]
    ring
  have ht (k : ℕ) : ∑ j ∈ range k, (B (j + 1) - B j) = B k - B 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      ring
  have hsum : ∑ j ∈ range n, m j = 1 := by
    apply Int.cast_injective (α := ℝ)
    apply mul_right_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
    rw [Int.cast_sum, sum_mul, sum_congr rfl (fun j _ => he j), ht]
    simp only [Int.cast_one, one_mul, B, meshPoint_last n hn, meshPoint_zero, hα]
    linarith
  change ∑ j ∈ range n, (X (meshPoint n j)).pathBit (X (meshPoint n (j + 1))) (η j) i = 1
  simp only [hbit, ← Int.cast_sum, hsum, Int.cast_one]

/-- The planar Birch theorem in complex coordinates, with the point in the bounded component
of each triangle and outside the whole drawing. -/
theorem Drawing.exists_inside_packing {q : ℕ} (hN : N + 1 = 3 * q) (hq : 2 ≤ q) :
    ∃ p ∉ D.trace, ∃ P,
      IsPacking 3 (fun T => Bornology.IsBounded (connectedComponentIn (D.toFun '' threeCycle T)ᶜ p)) P ∧
      P.card = q := by
  classical
  by_contra! hNo
  obtain ⟨R,hBall⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).mp
    (D.isCompact_trace (by omega)).isBounded
  have hInside (i : Fin (N + 1)) : ‖D.vertex i‖ < R := by
    simpa only [Metric.mem_ball, dist_zero_right] using hBall (D.vertex_mem_trace i)
  have hR : 0 < R := (norm_nonneg _).trans_lt (hInside 0)
  have hExterior (u : ℂ) (hu : u ∉ Metric.ball (0 : ℂ) R) :=
    D.exists_exterior_viewpoint q (convex_ball 0 R) hBall hu
  have hlabels (u : ↥(D.traceᶜ)) : Nonempty (D.Viewpoint q u.val) := by
    have hoff : u.val ∉ D.trace := u.prop
    obtain ⟨l,⟨C⟩⟩ := D.exists_viewpoint_labels hoff hN
      (fun ⟨P,hP,hc⟩ => hNo u.val hoff P hP hc)
    exact ⟨⟨hoff,l,C⟩⟩
  let V (u : ↥(D.traceᶜ)) : D.Viewpoint q u.val :=
    if h : u.val ∉ Metric.ball (0 : ℂ) R then (hExterior u.val h).choose
    else (hlabels u).some
  have hOutside (t : I) : polarFill R (1,t) ∉ Metric.ball (0 : ℂ) R := by
    simp only [Metric.mem_ball, dist_zero_right, norm_polarFill_boundary R hR.le, lt_irrefl, not_false_eq_true]
  have hboundary (t : I) : polarFill R (1,t) ∉ D.trace :=
    fun h => hOutside t (hBall h)
  have hEmpty (t : I) (i j : Fin (N + 1)) :
      (D.edgeLabel (V ⟨polarFill R (1,t), hboundary t⟩).offTrace
        (V ⟨polarFill R (1,t), hboundary t⟩).lifts).label i j = 0 := by
    have he : V ⟨polarFill R (1,t), hboundary t⟩ =
        (hExterior (polarFill R (1,t)) (hOutside t)).choose :=
      dite_eq_left (hOutside t)
    rw [he]
    exact (hExterior _ (hOutside t)).choose_spec i j
  obtain ⟨n,hn,hzero⟩ := D.exists_mesh_boundary_sum_eq_zero hN hq (polarFill R)
    (polarFill_seam R) (polarFill_center R) hboundary V hEmpty
  have hone := D.polar_boundary_transport_sum R hboundary V n hn 0 (hInside 0)
  exact one_ne_zero (hone.symm.trans (hzero 0))

end

end BeyondPrimePowers.Birch

namespace BeyondPrimePowers

open Finset Set
open Birch

/-- Corollary 1.2 with a common point off the drawing and in the bounded complementary
component of every triangle. -/
theorem corollary_1_2_strict {q : ℕ} (hq : 2 ≤ q)
    (f : (Fin (3 * q - 1 + 1) → ℝ) → Fin 2 → ℝ)
    (hf : ContinuousOn f (graphSkeleton (3 * q - 1)))
    (hinj : ∀ T : Finset (Fin (3 * q - 1 + 1)), T.card = 3 → InjOn f (threeCycle T)) :
    ∃ σ : Fin q → Finset (Fin (3 * q - 1 + 1)), (∀ i, (σ i).card = 3) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ∃ y ∉ f '' graphSkeleton (3 * q - 1),
        ∀ i, Bornology.IsBounded (connectedComponentIn (f '' threeCycle (σ i))ᶜ y) := by
  classical
  let D := Drawing.ofReal f hf hinj
  obtain ⟨p,hp,P,hP,hCard⟩ := D.exists_inside_packing (by omega) hq
  let e : Fin q ≃ ↥P := Fintype.equivOfCardEq (by simp [hCard])
  let σ (i : Fin q) := (e i).val
  refine ⟨σ,fun i => (hP.1 _ (e i).prop).1,fun i j h => hP.disjoint (e i).prop (e j).prop ?_,
    planeEquiv.symm p, ?_, ?_⟩
  · exact fun he => h (e.injective (Subtype.ext he))
  · rintro ⟨x,hx,he⟩
    apply hp
    refine ⟨x,hx,?_⟩
    change planeEquiv (f x) = p
    rw [he, planeEquiv.apply_symm_apply]
  · intro i
    have hSub : threeCycle (σ i) ⊆ graphSkeleton (3 * q - 1) :=
      fun _ h => ⟨h.1.1,h.2⟩
    have hp' : p ∈ (D.toFun '' threeCycle (σ i))ᶜ :=
      fun h => hp (image_mono hSub h)
    have he : planeEquiv.symm '' (D.toFun '' threeCycle (σ i)) = f '' threeCycle (σ i) := by
      rw [Set.image_image]
      congr 1
      funext x
      exact planeEquiv.symm_apply_apply (f x)
    have hImage := planeEquiv.symm.toHomeomorph.image_connectedComponentIn hp'
    change planeEquiv.symm '' _ = connectedComponentIn (planeEquiv.symm '' _) (planeEquiv.symm p)
      at hImage
    rw [Set.image_compl_eq planeEquiv.symm.bijective, he] at hImage
    rw [← hImage]
    exact planeEquiv.symm.toContinuousLinearMap.lipschitzWith.isBounded_image (hP.1 _ (e i).prop).2

/-- Corollary 1.2 of arXiv:2005.05251, proved for all `q ≥ 2` by winding parity. -/
theorem corollary_1_2 {q : ℕ} (hq : 2 ≤ q) : Corollary12 q := by
  intro f hf hinj
  obtain ⟨σ,hσ,hdisj,y,_,hy⟩ := corollary_1_2_strict hq f hf hinj
  exact ⟨σ,hσ,hdisj,y,fun i => Or.inr (hy i)⟩

end BeyondPrimePowers
