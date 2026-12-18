module

public import BeyondPrimePowers.Birch.DiskMesh

@[expose] public section

/-!
# The exterior winding of the disk boundary
-/

namespace BeyondPrimePowers.Birch

open Set Finset TopComb.Planar
open scoped unitInterval

noncomputable section

variable {N : ℕ} (D : Drawing N)

/-- Loops in a convex set have zero winding about points outside the set. -/
private theorem winding_eq_zero_of_convex {U : Set ℂ} (hU : Convex ℝ U) {x p : ℂ}
    (γ : Path x x) (hγ : ∀ t, γ t ∈ U) (hp : p ∉ U) :
    winding γ p (fun t h => hp (h ▸ hγ t)) = 0 := by
  have hx : x ∈ U := γ.source ▸ hγ 0
  let F : C(I × I, ℂ) :=
    ⟨fun st => AffineMap.lineMap (γ st.2) x (st.1 : ℝ),
      by simp only [AffineMap.lineMap_apply_module']; fun_prop⟩
  have hF (st : I × I) : F st ≠ p := fun he =>
    hp (he ▸ hU.segment_subset (hγ st.2) hx (lineMap_mem_segment ℝ _ _ st.1.prop))
  have h := winding_eq_of_homotopy (p := p) γ (Path.refl x)
    (fun t h => hp (h ▸ hγ t)) (fun _ h => hp ((show x = p from h) ▸ hx)) F hF
    (fun t => by change AffineMap.lineMap (γ t) x 0 = γ t; simp)
    (fun t => by change AffineMap.lineMap (γ t) x 1 = x; simp)
    (fun s => by change AffineMap.lineMap (γ 0) x _ = AffineMap.lineMap (γ 1) x _; rw [γ.source, γ.target])
  rw [h]
  unfold winding
  rw [show directionPath (Path.refl x) p _ = Path.refl _ from Path.ext rfl, Circle.degree_refl]

/-- Outside a convex set containing the drawing one can take the parity graph to be empty. -/
theorem Drawing.exists_exterior_viewpoint (q : ℕ) {p : ℂ} {U : Set ℂ} (hU : Convex ℝ U)
    (hTrace : D.trace ⊆ U) (hp : p ∉ U) :
    ∃ X : D.Viewpoint q p, ∀ i j, (D.edgeLabel X.offTrace X.lifts).label i j = 0 := by
  have hoff : p ∉ D.trace := fun h => hp (hTrace h)
  let l : D.VertexLifts hoff := fun i => principalLift _
  have htri (i j k) : (D.edgeLabel hoff l).triple i j k = 0 := by
    have hIn (t : I) : D.triangle i j k t ∈ U := by
      unfold Drawing.triangle
      rw [Path.trans_apply]
      split_ifs
      · exact hTrace (D.edge_mem_trace _ _ _)
      · rw [Path.trans_apply]
        split_ifs <;> exact hTrace (D.edge_mem_trace _ _ _)
    rw [D.edgeLabel_triple, D.triangleIndex_eq_winding, winding_eq_zero_of_convex hU _ hIn hp, Int.cast_zero]
  let a : Fin (N + 1) := 0
  let g := D.edgeLabel hoff l
  obtain ⟨l',hs⟩ := D.edgeLabel_switch hoff l (fun i => g.label a i)
  have hz (i j) : (D.edgeLabel hoff l').label i j = 0 := by
    rw [hs]
    change g.label i j + g.label a i + g.label a j = 0
    have ht := htri a i j
    unfold EdgeLabel.triple at ht
    rw [g.symm j a] at ht
    simpa only [add_comm, add_left_comm, add_assoc] using ht
  let labels : ComponentLabels (D.edgeLabel hoff l') q :=
    ⟨∅, id, by simp, fun i j _ _ h => by
      change (D.edgeLabel hoff l').label i j = 1 at h
      rw [hz] at h
      exact (zero_ne_one h).elim,
      by simp⟩
  exact ⟨⟨hoff,l',labels⟩,hz⟩

/-- The disk parametrized by radial distance and one full turn. -/
def polarFill (R : ℝ) : C(I × I, ℂ) :=
  ⟨fun st => ((st.1 : ℝ) * R) • ((Circle.exp (2 * Real.pi * (st.2 : ℝ))) : ℂ), by fun_prop⟩

theorem polarFill_seam (R : ℝ) (s : I) : polarFill R (s,1) = polarFill R (s,0) := by
  simp [polarFill]

theorem polarFill_center (R : ℝ) (t : I) : polarFill R (0,t) = polarFill R (0,0) := by
  simp [polarFill]

@[simp] theorem norm_polarFill_boundary (R : ℝ) (hR : 0 ≤ R) (t : I) :
    ‖polarFill R (1,t)‖ = R := by
  change ‖((1 : ℝ) * R) • ((Circle.exp (2 * Real.pi * (t : ℝ))) : ℂ)‖ = R
  rw [one_mul, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hR]

/-- The outside boundary loop of the polar disk. -/
def polarBoundary (R : ℝ) : Path (polarFill R (1,0)) (polarFill R (1,0)) where
  toFun t := polarFill R (1,t)
  continuous_toFun := (polarFill R).continuous.comp (continuous_const.prodMk continuous_id)
  source' := rfl
  target' := polarFill_seam R 1

/-- From every point strictly inside the disk, the moving direction along the boundary takes
one positive turn. -/
theorem angleChange_movingDirection_polarBoundary (R : ℝ) (p : ℂ) (hp : ‖p‖ < R) :
    Circle.angleChange (movingDirectionPath (polarBoundary R) p (fun t h => by
      have hr := norm_polarFill_boundary R ((norm_nonneg p).trans hp.le) t
      change p = polarFill R (1,t) at h
      rw [h, hr] at hp
      exact (lt_irrefl _ hp))) = 2 * Real.pi := by
  have hR : 0 < R := (norm_nonneg p).trans_lt hp
  let P := polarBoundary R
  let diff : C(I × I, ℂ) :=
    ⟨fun st => (1 - (st.1 : ℝ)) • p - P st.2, by fun_prop⟩
  have hd (st : I × I) : diff st ≠ 0 := by
    intro hh
    have he := congrArg norm (sub_eq_zero.mp hh)
    change ‖(1 - (st.1 : ℝ)) • p‖ = ‖polarFill R (1,st.2)‖ at he
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr st.1.prop.2),
      norm_polarFill_boundary R hR.le] at he
    nlinarith [st.1.prop.1, norm_nonneg p]
  let F := diff.normalizeToCircle hd
  let η := intervalPath (⟨fun t => F (1,t),by fun_prop⟩ : C(I,Circle))
  have hP (t : I) : p ≠ P t := by
    intro h
    have hr := norm_polarFill_boundary R hR.le t
    change p = polarFill R (1,t) at h
    rw [h, hr] at hp
    exact lt_irrefl _ hp
  have hF (s : I) : F (s,1) = F (s,0) := by
    have he : diff (s,1) = diff (s,0) := by
      change (1 - (s : ℝ)) • p - P 1 = (1 - (s : ℝ)) • p - P 0
      rw [P.target, P.source]
    apply Circle.ext
    simp only [F, ContinuousMap.coe_normalizeToCircle_apply, he]
  change Circle.angleChange (movingDirectionPath P p hP) = _
  rw [Circle.angleChange_eq_of_homotopy _ η F (fun t => ?_) (fun _ => rfl) (fun s => ?_)]
  · rw [Circle.angleChange_eq_sub η (θ := fun t => Real.pi + 2 * Real.pi * (t : ℝ)) (by fun_prop)]
    · change Real.pi + 2 * Real.pi * 1 - (Real.pi + 2 * Real.pi * 0) = _
      ring
    · intro t
      apply Circle.ext
      change (Circle.exp (Real.pi + 2 * Real.pi * (t : ℝ)) : ℂ) = (F (1,t) : ℂ)
      rw [Circle.exp_add, Circle.coe_mul, ContinuousMap.coe_normalizeToCircle_apply]
      rw [show diff (1,t) = -polarFill R (1,t) by simp [diff, P, polarBoundary],
        norm_neg, norm_polarFill_boundary R hR.le]
      simp [polarFill, Complex.real_smul, Circle.coe_exp, Complex.exp_pi_mul_I]
      have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
      field_simp [hR']
  · apply Circle.ext
    simp only [F, ContinuousMap.coe_normalizeToCircle_apply, coe_movingDirectionPath_apply]
    rw [show diff (0,t) = p - P t by simp [diff]]
  · simp [hF s]

end

end BeyondPrimePowers.Birch
