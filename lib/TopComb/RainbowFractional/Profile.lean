module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Rainbow profiles and a separating threshold

Aharoni, Holzman and Jiang, arXiv:1805.09732.
-/

@[expose] public section
noncomputable section
namespace TopComb.RainbowFractional

open Finset

variable {C E V : Type*} [Fintype C] [Fintype V] {n t : ℝ}
  {a : E → V → ℝ} {σ : C → E} {w : C → ℝ} {U : C → Finset E}

/-- Nonnegative weights on colors, of prescribed mass. -/
def weights (C : Type*) [Fintype C] (n : ℝ) : Set (C → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = n}

/-- One representative per color, with repetitions allowed. -/
def choices (U : C → Finset E) : Finset (C → E) := by
  classical
  exact Fintype.piFinset U

theorem mem_choices : σ ∈ choices U ↔ ∀ i, σ i ∈ U i := by
  classical
  exact Fintype.mem_piFinset

/-- Total vertex load for one such choice of edges. -/
def load (a : E → V → ℝ) (σ : C → E) (w : C → ℝ) (v : V) :=
  ∑ i, w i * a (σ i) v

theorem compact_weights (C : Type*) [Fintype C] (n : ℝ) : IsCompact (weights C n) := by
  apply (isCompact_univ_pi (fun _ : C => isCompact_Icc (a := (0 : ℝ)) (b := n))).of_isClosed_subset
  · have h : weights C n =
        (⋂ i, {w : C → ℝ | 0 ≤ w i}) ∩ {w : C → ℝ | ∑ i, w i = n} := by
      ext
      simp [weights]
    rw [h]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  exact fun w hw i _ => ⟨hw.1 i,(single_le_sum (f := w)
    (fun i _ => hw.1 i) (mem_univ i)).trans hw.2.le⟩

theorem weights_ne [Nonempty C] (hn : 0 ≤ n) : (weights C n).Nonempty := by
  classical
  let i : C := Classical.arbitrary C
  exact ⟨Pi.single i n, by simp [Pi.single_apply]; intro j; split <;> simp [hn],
    by simp [Pi.single_apply]⟩

theorem choices_ne (hu : ∀ i, (U i).Nonempty) : (choices U).Nonempty := by
  choose σ hσ using hu
  exact ⟨σ,mem_choices.mpr hσ⟩

omit [Fintype V] in
theorem cont_load (a : E → V → ℝ) (σ : C → E) (v : V) :
    Continuous fun w => load a σ w v := by
  unfold load
  fun_prop

/-- First minimize over a compact set for each profile, then over profiles. -/
theorem minimize [Nonempty C] (hu : ∀ i, (U i).Nonempty) (hn : 0 ≤ n)
    (F : (C → E) → (C → ℝ) → ℝ) (hc : ∀ σ, Continuous (F σ)) :
    ∃ σ ∈ choices U, ∃ w ∈ weights C n,
      ∀ σ' ∈ choices U, ∀ y ∈ weights C n, F σ w ≤ F σ' y := by
  choose y hy hy' using fun σ => (compact_weights C n).exists_isMinOn
    (weights_ne hn) (hc σ).continuousOn
  obtain ⟨σ,hσ,hmin⟩ := (choices U).exists_min_image (fun σ => F σ (y σ)) (choices_ne hu)
  exact ⟨σ,hσ,y σ,hy σ,fun σ' hs z hz => (hmin σ' hs).trans (hy' σ' hz)⟩

theorem threshold [Nonempty C] (hu : ∀ i, (U i).Nonempty) (hn : 0 ≤ n)
    (h : ∀ σ ∈ choices U, ∀ w ∈ weights C n, ∃ v, 1 < load a σ w v) :
    ∃ t : ℝ, 1 < t ∧ ∀ σ ∈ choices U, ∀ w ∈ weights C n, ∃ v, t < load a σ w v := by
  obtain ⟨σ,hσ⟩ := choices_ne hu
  obtain ⟨w,hw⟩ := weights_ne (C := C) hn
  obtain ⟨v,_⟩ := h σ hσ w hw
  have hV : (univ : Finset V).Nonempty := ⟨v,mem_univ _⟩
  let F (σ : C → E) (w : C → ℝ) := univ.sup' hV (load a σ w)
  have hc (σ) : Continuous (F σ) :=
    Continuous.finset_sup'_apply hV (f := fun v w => load a σ w v) fun v _ => cont_load _ _ _
  obtain ⟨σ,hσ,w,hw,hmin⟩ := minimize hu hn F hc
  obtain ⟨v,hv⟩ := h σ hσ w hw
  obtain ⟨t,ht,h'⟩ := exists_between hv
  refine ⟨t,ht,fun σ' hs y hy => ?_⟩
  have hs' : t < F σ' y := h'.trans_le
    ((le_sup' (load a σ w) (mem_univ v)).trans (hmin _ hs _ hy))
  obtain ⟨u,_,hu'⟩ := exists_mem_eq_sup' hV (load a σ' y)
  exact ⟨u,hs'.trans_eq hu'⟩

end TopComb.RainbowFractional
