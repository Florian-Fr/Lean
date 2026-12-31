module

public import TopComb.RealPyramid.Diagram

/-!
# Local distances for the level-set labels of metric graphs

Corollaries 5 and 6 of Gasparovic et al., arXiv:1903.08298.
Each point and each graph may use its own regular sweep. The
bottleneck matchings respect the two colors.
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
open scoped ENNReal
namespace Graph

variable {G H : Network.{u}} {v w : G.Space} {y : H.Space}
    (T : RegularSweep G v) (U : RegularSweep G w) (V : RegularSweep H y)
    (k : Type u) [Field k]

/-- The local bottleneck distances computed from the two kinds of diagram agree. -/
theorem local_eq (p : ℕ) (W : Point) :
    distance (fun a => (diagram T k p a).project W)
      (fun a => (diagram V k p a).project W) =
    distance (fun a => (G.diagram k v p a).project W)
      (fun a => (H.diagram k y p a).project W) := by
  obtain ⟨e,he⟩ := identifies T k p
  obtain ⟨d,hd⟩ := identifies V k p
  exact relabel e d (fun i => by dsimp only; rw [(he i).2]) (fun j => by dsimp only; rw [(hd j).2])
    (fun _ => Point.bar_connected _) (fun _ => Point.bar_connected _)

/-- Corollary 5 for level sets at arbitrary basepoints, including points on edges. -/
theorem basepoints (W : Point) :
    (⨆ i : Fin 2, distance (fun a => (diagram T k i.val a).project W)
      (fun a => (diagram U k i.val a).project W)) ≤ ENNReal.ofReal (dist v w) := by
  simp only [local_eq]
  exact G.basepoints k v w W

variable (A : ∀ v, RegularSweep G v) (B : ∀ w, RegularSweep H w)

/-- The two colors of the level-set labels over the graph. -/
def family (A : ∀ v, RegularSweep G v) (k : Type u) [Field k] : Family G.Space (Fin 2) where
  Label v p := Label (A v) k p.val
  bars v p i := (diagram (A v) k p.val i).bar
  connected _ _ _ := Point.bar_connected _

theorem distortion_eq {W : Set ℝ} (hw : W.OrdConnected) :
    distortion (family A k) (family B k) W = distortion (G.diagrams k) (H.diagrams k) W := by
  unfold distortion
  congr 1
  funext a b
  apply iSup_congr
  intro p
  obtain ⟨e,he⟩ := identifies (A a) k p.val
  obtain ⟨d,hd⟩ := identifies (B b) k p.val
  change bottleneckDist (fun i => (diagram (A a) k p.val i).bar ∩ W)
    (fun i => (diagram (B b) k p.val i).bar ∩ W) =
    bottleneckDist (fun i => (G.diagram k a p.val i).bar ∩ W)
      (fun i => (H.diagram k b p.val i).bar ∩ W)
  refine relabel e d (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · rw [(he i).2]
  · rw [(hd i).2]
  · exact (Point.bar_connected _).inter hw
  exact (Point.bar_connected _).inter hw

/-- Corollary 6 for the actual level-set families. -/
theorem local_mono {r r' : ℝ} (hr : r ≤ r') :
    distortion (family A k) (family B k) (Ico 0 r) ≤
      distortion (family A k) (family B k) (Ico 0 r') := by
  rw [distortion_eq k A B ordConnected_Ico,distortion_eq k A B ordConnected_Ico]
  exact G.local_mono H k hr

end Graph

end TopComb.RealPyramid
