module

public import TopComb.RealPyramid.Inequalities

/-!
# Independence of regular cuts

The full real interval and the folded point are preserved by the same
bijection of occurrences. Higher extended degrees are empty.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TopComb.PersistenceModules TopComb.ZigzagDistance
open TopComb.Pyramid TopComb.ThinBands
open scoped Classical

universe u

namespace TopComb.RealPyramid

variable {C : Set ℝ} {n i j : ℕ} (S : Sampling C n)

open TopComb.GraphDiagrams
namespace Graph

variable {G : Network.{u}} {v : G.Space} (T U : RegularSweep G v) (k : Type u) [Field k]

theorem degree {p : ℕ} (a : Label T k p) : p ≤ 1 := by
  rw [a.property,Bar.shifted]
  split <;> simp [parse]

theorem higher (p : ℕ) (hp : 1 < p) :
    let _ := G.radial_finite k v p
    IsEmpty (BarIndex ((radial G.bound v).extended k p)) := by
  intro
  obtain ⟨T⟩ := exists_sweep G v
  obtain ⟨e,_⟩ := identifies T k p
  exact ⟨fun i => hp.not_ge (degree T k (e.symm i))⟩

/-- The entire interval is independent of the choice of separating cuts.
The set of distinguished heights may itself differ between sweeps. -/
theorem independent (p : ℕ) :
    ∃ e : Label T k p ≃ Label U k p, ∀ a,
      lifetime T.sampling (parse (sweepBars T k) ⟨0,a.val⟩) =
        lifetime U.sampling (parse (sweepBars U k) ⟨0,(e a).val⟩) ∧
      diagram T k p a = diagram U k p (e a) := by
  obtain ⟨e,he⟩ := identifies T k p
  obtain ⟨d,hd⟩ := identifies U k p
  refine ⟨e.trans d.symm,fun a => ?_⟩
  have h := hd (d.symm (e a))
  rw [d.apply_symm_apply] at h
  exact ⟨(he a).1.symm.trans h.1,(he a).2.trans h.2.symm⟩

theorem same_distance (p : ℕ) (W : Point) :
    distance (fun a => (diagram T k p a).project W)
      (fun a => (diagram U k p a).project W) = 0 := by
  obtain ⟨e,he⟩ := independent T U k p
  apply zero e
  intro a
  dsimp only
  rw [(he a).2]

end Graph

end TopComb.RealPyramid
