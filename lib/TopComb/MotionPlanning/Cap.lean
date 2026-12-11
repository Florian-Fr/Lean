module

public import TopComb.MotionPlanning.Theorem

@[expose] public section

/-!
# Capping the planner width

A fixed positive upper bound on the planner width preserves every hypothesis
of the lifted motion planning theorem. This is the quantitative modification
used in Section 5 of arXiv:1906.04417.
-/

noncomputable section

open Set Filter Topology
open TopComb.Examples (Sphere)

namespace TopComb.MotionPlanning

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
variable {φ : Y → Z} {ρ : Y → Y} {σ : Z → Z} {r : Y → Y → Prop}

/-- A width in `(0, 1]` stays in `(0, 1]` after capping by a positive `c`. -/
theorem min_cap_mem_Ioc_zero_one {w c : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) (hc : 0 < c) :
    min w c ∈ Ioc (0 : ℝ) 1 :=
  ⟨lt_min hw.1 hc, (min_le_left _ _).trans hw.2⟩

/-- Restrict the smoothing width by a fixed positive cap. -/
def LiftedMPA.cap (S : LiftedMPA φ r) (c : ℝ) (hc : 0 < c) : LiftedMPA φ r where
  s w a b t := S.s (min w c) a b t
  cont := by
    apply S.cont.comp (f := fun p : ℝ × Y × Y × ℝ => (min p.1 c, p.2))
    · exact (continuous_fst.min continuous_const).continuousOn.prodMk
        continuous_snd.continuousOn
    · intro p hp
      exact ⟨min_cap_mem_Ioc_zero_one hp.1 hc, hp.2⟩
  start := fun w a b hw hab => S.start _ _ _ (min_cap_mem_Ioc_zero_one hw hc) hab
  finish := fun w a b hw hab => S.finish _ _ _ (min_cap_mem_Ioc_zero_one hw hc) hab
  lifted := by
    intro y V hV
    obtain ⟨U, hU, δ, hδ, hS⟩ := S.lifted y V hV
    refine ⟨U, hU, δ, hδ, ?_⟩
    intro w a b t hw hwδ hab ht ha hb
    exact hS _ _ _ _ (min_cap_mem_Ioc_zero_one hw hc) ((min_le_left _ _).trans_lt hwδ) hab ht ha hb

@[simp] theorem LiftedMPA.cap_s (S : LiftedMPA φ r) (c : ℝ) (hc : 0 < c)
    (w : ℝ) (a b : Y) (t : ℝ) :
    (S.cap c hc).s w a b t = S.s (min w c) a b t := rfl

/-- Capping the width preserves the order and equivariance data. -/
def LiftedSystem.cap (D : LiftedSystem φ ρ σ r) (c : ℝ) (hc : 0 < c) :
    LiftedSystem φ ρ σ r :=
  { D with
    planner := D.planner.cap c hc
    bounds := fun _ _ _ _ hw hab ht => D.bounds _ _ _ _ (min_cap_mem_Ioc_zero_one hw hc) hab ht }

/-- The good-lift invariant only refers to the order, actions and projection.
It is therefore unchanged if the planner is replaced by a capped one. -/
theorem GoodLift.changeSystem {D D' : LiftedSystem φ ρ σ r} {n : ℕ} {y₀ : Y}
    {α : Sphere n → Y} (h : GoodLift D n y₀ α) : GoodLift D' n y₀ α :=
  ⟨h.positive_bounds, h.antipodal_positive, h.vertical_order,
    h.continuous_upper, h.continuous_projected⟩

end TopComb.MotionPlanning
