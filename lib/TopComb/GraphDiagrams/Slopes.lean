module

public import TopComb.GraphDiagrams.Network

/-!
# Affine branches of the radial function

Each edge function takes values among finitely many affine functions
of slopes plus and minus one. These include the distances via the ends
and both signs of direct displacement from an interior basepoint.
-/

@[expose] public section

noncomputable section

open Set TopComb.MetricGraphs TopComb.MetricGraphs.MetricGraph
open scoped NNReal ENNReal Classical

universe u

namespace TopComb.GraphDiagrams

/-- An affine real function with slope `+1` or `-1`. -/
structure Line where
  /-- The slope is positive precisely when this flag is true. -/
  up : Bool
  /-- Value at zero. -/
  offset : ℝ

namespace Line

/-- Value of the affine function. -/
def eval (m : Line) (t : ℝ) := if m.up then m.offset + t else m.offset - t

/-- Parameter associated to a given height. -/
def atHeight (m : Line) (r : ℝ) := if m.up then r - m.offset else m.offset - r

variable (m : Line)

@[simp] theorem eval_atHeight (r : ℝ) : m.eval (m.atHeight r) = r := by
  simp only [eval, atHeight]
  split <;> ring

@[simp] theorem atHeight_eval (t : ℝ) : m.atHeight (m.eval t) = t := by
  simp only [eval, atHeight]
  split <;> ring

theorem cont : Continuous m.eval := by
  unfold eval
  by_cases h : m.up = true <;> simp [h] <;> fun_prop

theorem continuous_atHeight : Continuous m.atHeight := by
  unfold atHeight
  by_cases h : m.up = true <;> simp [h] <;> fun_prop

theorem crossing {m' : Line} {r : ℝ} (h : m.atHeight r = m'.atHeight r)
    (hne : r ≠ (m.offset + m'.offset) / 2) : m = m' := by
  rcases m with ⟨_ | _,b⟩ <;> rcases m' with ⟨_ | _,c⟩ <;>
    simp [atHeight] at h hne ⊢ <;> first | exact h | exact (hne (by linarith)).elim

end Line

variable {V E : Type u} {Γ : Multigraph V E} {ℓ : E → ℝ≥0} (h : MetricGraphs.IsConnected Γ)

private def endLines (e : E) (u : MetricGraph Γ ℓ) : Finset Line :=
  {⟨true,radius u (vertex Γ ℓ (Γ.ends e false))⟩,
    ⟨false,ℓ e + radius u (vertex Γ ℓ (Γ.ends e true))⟩}

include h in
private theorem end_value (e : E) (u : MetricGraph Γ ℓ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (ℓ e)) :
    ∃ m ∈ endLines e u, m.eval t =
      (min (ENNReal.ofReal t + edist (vertex Γ ℓ (Γ.ends e false)) u)
        (ENNReal.ofReal (ℓ e - t) + edist (vertex Γ ℓ (Γ.ends e true)) u)).toReal := by
  rcases min_choice (ENNReal.ofReal t + edist (vertex Γ ℓ (Γ.ends e false)) u)
      (ENNReal.ofReal (ℓ e - t) + edist (vertex Γ ℓ (Γ.ends e true)) u) with he | he
  · rw [he,ENNReal.toReal_add ENNReal.ofReal_ne_top (edist_ne_top h.exists_isWalk _ _),
      ENNReal.toReal_ofReal ht.1]
    exact ⟨_,Finset.mem_insert_self _ _,add_comm _ _⟩
  · rw [he,ENNReal.toReal_add ENNReal.ofReal_ne_top (edist_ne_top h.exists_isWalk _ _),
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]
    refine ⟨_,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),?_⟩
    simp only [Line.eval, radius, Bool.false_eq_true, ite_false]
    ring

include h in
theorem edge_lines (u : MetricGraph Γ ℓ) (e : E) :
    ∃ F : Finset Line, ∀ t ∈ Icc (0 : ℝ) (ℓ e),
      ∃ m ∈ F, m.eval t = radius u (point Γ ℓ e t) := by
  induction u using MetricGraph.ind with
  | hV v =>
    refine ⟨endLines e (vertex Γ ℓ v),fun t ht => ?_⟩
    rw [radius,edist_point_vertex e ht,← edist_vertex_vertex,← edist_vertex_vertex]
    exact end_value h e _ ht
  | hE e' s hs =>
    let u := point Γ ℓ e' s
    by_cases he : e = e'
    · subst e'
      refine ⟨insert ⟨true,-s⟩ (insert ⟨false,s⟩ (endLines e u)),fun t ht => ?_⟩
      rw [radius,edist_point_point e ht hs]
      rcases min_choice (ENNReal.ofReal |t-s|)
          (min (ENNReal.ofReal t + edist (vertex Γ ℓ (Γ.ends e false)) u)
            (ENNReal.ofReal (ℓ e - t) + edist (vertex Γ ℓ (Γ.ends e true)) u)) with ha | ha
      · rw [ha,ENNReal.toReal_ofReal (abs_nonneg _)]
        rcases le_total s t with hp | hp
        · refine ⟨_,Finset.mem_insert_self _ _,?_⟩
          rw [abs_of_nonneg (sub_nonneg.mpr hp)]
          simp [Line.eval]; ring
        · refine ⟨_,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),?_⟩
          rw [abs_of_nonpos (sub_nonpos.mpr hp)]
          simp [Line.eval]
      · rw [ha]
        obtain ⟨m,hm,hv⟩ := end_value h e u ht
        exact ⟨m,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),hv⟩
    refine ⟨endLines e u,fun t ht => ?_⟩
    rw [radius,edist_point_point_of_ne he ht]
    exact end_value h e u ht

end TopComb.GraphDiagrams
