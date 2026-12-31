module

public import TopComb.RealPyramid.Identification
public import TopComb.GraphConstancy.Main

/-!
# From the graph sweep to the canonical real diagrams

For every graph point the regular cuts can be chosen independently of
the coefficient field. Each degree-zero level-set label corresponds
to exactly one real extended bar, with the prescribed decoration.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TopComb.PersistenceModules TopComb.ZigzagDistance
open TopComb.Pyramid TopComb.ThinBands
open scoped Classical

universe u

namespace TopComb.RealPyramid

variable {C : Set ℝ} {n i j : ℕ} (S : Sampling C n)

open TopComb.BandDiamonds TopComb.GraphDiagrams TopComb.GraphConstancy

namespace Graph

variable (G : Network.{u}) (v : G.Space)
local notation "diam" => Metric.diam (univ : Set G.Space)

theorem strict (x : G.Space) : dist x v < G.height :=
  (radial_range G v x).2.trans_lt (lt_add_one _)

theorem constancy (hC : Levels G v C) (ht : S.s n = G.height)
    (k : Type u) [Field k] (p : ℕ) :
    Constructible S ((radial G.bound v).extended k p) := by
  intro a b hab hd
  apply extended_iso_clipped G v k p G.bound hab
  apply hd.mono_right
  rw [events,changes,ht]
  exact union_subset_union hC.includes (image_mono hC.includes)

/-- An elementary level-set sweep on the common real time axis. -/
structure RegularSweep where
  /-- Heights separating the elementary bands. -/
  heights : Set ℝ
  /-- Number of elementary slabs. -/
  count : ℕ
  /-- The interleaved critical and regular heights. -/
  sampling : Sampling heights count
  covers : Levels G v heights
  top : sampling.s count = G.height

theorem exists_sweep : Nonempty (RegularSweep G v) := by
  obtain ⟨C,n,T,hC,ht⟩ := choose_levels G v
  exact ⟨⟨C,n,T,hC,ht⟩⟩

variable {G v} (T : RegularSweep G v) (k : Type u) [Field k]

/-- The diagrams extracted from the actual level-set zigzag. -/
abbrev sweepBars : Diagrams k (fun x => dist x v) T.sampling.mono.monotone T.count :=
  Pyramid.diagrams (fun p => G.sweep_finite k v p T.count T.sampling.mono.monotone)

theorem canonical (p : ℕ) :
    let _ := G.radial_finite k v p
    Matched T.sampling G v k G.bound (sweepBars T k) p := by
  intro
  exact match_all T.sampling G v k G.bound (sweepBars T k) T.covers T.top (strict G v) p
    (constancy _ G v T.covers T.top k p)

/-- The identification in §4 of arXiv:1903.08298 on the full real parameter
line, using the graph's fixed transition time. -/
theorem real_union :
    let _ := G.radial_finite k v 0
    let _ := G.radial_finite k v 1
    ∃ e : (sweepBars T k 0).Label ≃ BarIndex ((radial G.bound v).extended k 0) ⊕
        BarIndex ((radial G.bound v).extended k 1),
      ∀ a, let x := parse (sweepBars T k) ⟨0,a⟩
        let q := Sum.elim (G.diagram k v 0) (G.diagram k v 1) (e a)
        q.birth = level T.sampling x.low ∧ q.death = level T.sampling x.high := by
  intro _ _
  exact union_real T.sampling G v k G.bound _ T.covers T.top
    (canonical T k 0) (canonical T k 1)

end Graph

end TopComb.RealPyramid
