module

public import TopComb.GraphDiagrams.Realization

/-!
# Finite level sets on a metric graph

For any basepoint, including a point in an open edge, the distance along
each edge is the minimum of the two distances through its ends and, on
the basepoint edge, the direct distance. At a fixed level this gives at
most four candidate parameters on each edge.
-/

@[expose] public section

noncomputable section

open Set TopComb.MetricGraphs TopComb.MetricGraphs.MetricGraph TauCeti
open scoped NNReal ENNReal

universe u

namespace TopComb.GraphDiagrams

variable {V E : Type u} {Γ : Multigraph V E} {ℓ : E → ℝ≥0}
    (h : MetricGraphs.IsConnected Γ)

/-- Intrinsic distance from a point of the realization. -/
def radius (u x : MetricGraph Γ ℓ) := (edist x u).toReal

include h in
theorem continuous_radius (u : MetricGraph Γ ℓ) : Continuous (radius u) := by
  let := metricSpace Γ ℓ h
  exact (continuous_id.dist (continuous_const (y := u)) : Continuous fun x => dist x u)

private def fromEnds (e : E) (u : MetricGraph Γ ℓ) (r : ℝ) : Set ℝ :=
  {r - radius u (vertex Γ ℓ (Γ.ends e false)),
    ℓ e + radius u (vertex Γ ℓ (Γ.ends e true)) - r}

include h in
private theorem through_end {t r : ℝ} {e : E} {u : MetricGraph Γ ℓ}
    (ht : t ∈ Icc 0 (ℓ e : ℝ))
    (hr : (min (ENNReal.ofReal t + edist (vertex Γ ℓ (Γ.ends e false)) u)
      (ENNReal.ofReal (ℓ e - t) + edist (vertex Γ ℓ (Γ.ends e true)) u)).toReal = r) :
    t ∈ fromEnds e u r := by
  rcases min_choice (ENNReal.ofReal t + edist (vertex Γ ℓ (Γ.ends e false)) u)
      (ENNReal.ofReal (ℓ e - t) + edist (vertex Γ ℓ (Γ.ends e true)) u) with he | he
  · rw [he, ENNReal.toReal_add ENNReal.ofReal_ne_top (edist_ne_top h.exists_isWalk _ _),
      ENNReal.toReal_ofReal ht.1] at hr
    exact .inl (eq_sub_of_add_eq hr)
  · rw [he, ENNReal.toReal_add ENNReal.ofReal_ne_top (edist_ne_top h.exists_isWalk _ _),
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)] at hr
    right
    rw [mem_singleton_iff]
    unfold radius
    linarith

include h in
/-- Every fiber of the distance function is finite on each edge separately. -/
theorem finite_parameters (u : MetricGraph Γ ℓ) (r : ℝ) (e : E) :
    {t ∈ Icc (0 : ℝ) (ℓ e) | radius u (point Γ ℓ e t) = r}.Finite := by
  have hf (x : MetricGraph Γ ℓ) : (fromEnds e x r).Finite :=
    (finite_singleton _).insert _
  induction u using MetricGraph.ind with
  | hV v =>
    refine (hf (vertex Γ ℓ v)).subset ?_
    rintro t ⟨ht,hr⟩
    rw [radius,edist_point_vertex e ht,← edist_vertex_vertex,← edist_vertex_vertex] at hr
    exact through_end h ht hr
  | hE f s hs =>
    by_cases he : e = f
    · subst f
      refine (((hf (point Γ ℓ e s)).insert (s-r)).insert (r+s)).subset ?_
      rintro t ⟨ht,hr⟩
      rw [radius, edist_point_point e ht hs] at hr
      rcases min_choice (ENNReal.ofReal |t-s|)
          (min (ENNReal.ofReal t + edist (vertex Γ ℓ (Γ.ends e false)) (point Γ ℓ e s))
            (ENNReal.ofReal (ℓ e - t) +
              edist (vertex Γ ℓ (Γ.ends e true)) (point Γ ℓ e s))) with he | he
      · rw [he, ENNReal.toReal_ofReal (abs_nonneg _)] at hr
        rcases le_total s t with hl | hl
        · rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hr
          exact .inl (by linarith)
        · rw [abs_of_nonpos (sub_nonpos.mpr hl)] at hr
          exact .inr (.inl (by linarith))
      · rw [he] at hr
        exact .inr (.inr (through_end h ht hr))
    refine (hf (point Γ ℓ f s)).subset ?_
    rintro t ⟨ht,hr⟩
    rw [radius,edist_point_point_of_ne he ht] at hr
    exact through_end h ht hr

variable [Finite V] [Finite E]

include h in
theorem lower_cw (u : MetricGraph Γ ℓ) (r : ℝ) :
    FiniteCWType {x | radius u x ≤ r} := by
  have he : {x | radius u x ≤ r} = {x | radius u x - r ≤ 0} := by ext; simp
  rw [he]
  obtain ⟨D⟩ := sublevel_subdivision ((continuous_radius h u).sub continuous_const)
    (f := fun x => radius u x - r)
    (fun e => by simpa only [sub_eq_zero] using finite_parameters h u r e)
  exact D.finiteCW

include h in
theorem upper_cw (u : MetricGraph Γ ℓ) (a r : ℝ) :
    FiniteCWType {x | a - radius u x ≤ r} := by
  have he : {x | a - radius u x ≤ r} = {x | (a - r) - radius u x ≤ 0} := by
    ext x
    simp only [mem_ofPred_eq]
    constructor <;> intro <;> linarith
  rw [he]
  obtain ⟨D⟩ := sublevel_subdivision (continuous_const.sub (continuous_radius h u))
    (f := fun x => (a - r) - radius u x)
    (fun e => (finite_parameters h u (a-r) e).subset
      (fun _ ht => ⟨ht.1,(sub_eq_zero.mp ht.2).symm⟩))
  exact D.finiteCW

include h in
/-- This applies to levels as well as closed interlevel sets. -/
theorem band_cw (u : MetricGraph Γ ℓ) (a b : ℝ) :
    FiniteCWType {x | radius u x ∈ Icc a b} := by
  let f := fun x => max (a - radius u x) (radius u x - b)
  have he : {x | radius u x ∈ Icc a b} = {x | f x ≤ 0} := by
    ext x
    simp [f]
  rw [he]
  have hc := continuous_radius h u
  have hf : Continuous f := (continuous_const.sub hc).max (hc.sub continuous_const)
  suffices hn : ∀ e, {t ∈ Icc (0 : ℝ) (ℓ e) | f (point Γ ℓ e t) = 0}.Finite by
    exact (sublevel_subdivision hf hn).some.finiteCW
  intro e
  refine ((finite_parameters h u a e).union (finite_parameters h u b e)).subset ?_
  rintro t ⟨ht,h₀⟩
  unfold f at h₀
  rcases max_choice (a - radius u (point Γ ℓ e t)) (radius u (point Γ ℓ e t) - b)
      with hem | hem
  · exact .inl ⟨ht,(sub_eq_zero.mp (hem.symm.trans h₀)).symm⟩
  exact .inr ⟨ht,sub_eq_zero.mp (hem.symm.trans h₀)⟩

end TopComb.GraphDiagrams
