module

public import TopComb.GraphDiagrams.Network
public import TopComb.GraphDiagrams.Pairs
public import TopComb.ZigzagDistance.Canonical
public import TopComb.ZigzagDistance.LevelSets

/-!
# Local diagrams of finite metric graphs

Corollaries 5 and 6 of Gasparovic et al., arXiv:1903.08298. The diagram
uses the two extended homological degrees of §4. The spaces are connected
finite metric multigraphs, including the interiors of their edges.
-/

@[expose] public section

noncomputable section

open Set TauCeti TopComb.ZigzagDistance TopComb.PersistenceModules
open scoped ENNReal

universe u

namespace TopComb.GraphDiagrams.Network

variable (G H : Network.{u}) (k : Type u) [Field k]

/-- Every finite sweep of closed interlevel sets has pointwise finite homology. -/
theorem sweep_finite (u : G.Space) (i n : ℕ) {s : ℕ → ℝ} (hs : Monotone s) :
    IsPointwiseFinite (homology k i (sweep (fun x => dist x u) n hs)) := by
  intro p
  have := G.band u (s p.left) (s p.right)
  exact finite_singularHomology_of_finiteCWType
    {x : G.Space | dist x u ∈ Icc (s p.left) (s p.right)} (ModuleCat.of k k) i

/-- Corollary 4 for any two sweeps of metric graphs. -/
theorem sweep_distance (u : G.Space) (v : H.Space) (i n m : ℕ)
    {s t s' t' : ℕ → ℝ} (hs : Monotone s) (ht : StrictMono t)
    (hs' : Monotone s') (ht' : StrictMono t') (w : Point) :
    let _ := G.sweep_finite k u i n hs
    let _ := H.sweep_finite k v i m hs'
    let D := levelBarcode k i (fun x => dist x u) n hs ht
    let E := levelBarcode k i (fun x => dist x v) m hs' ht'
    distance (D.localPoints w) (E.localPoints w) ≤ distance D.point E.point := by
  have := G.sweep_finite k u i n hs
  have := H.sweep_finite k v i m hs'
  exact level_distance k i (fun x => dist x u) (fun x => dist x v) n m hs ht hs' ht' w

/-- Pointwise finite-dimensional extended homology of every distance function. -/
theorem radial_finite (u : G.Space) (i : ℕ) :
    IsPointwiseFinite ((radial G.bound u).extended k i) :=
  extended_finite k _ _ (G.lower u) (G.upper u)

/-- The canonical extended diagram of a basepoint in degree `i`. -/
def diagram (u : G.Space) (i : ℕ) :=
  letI := G.radial_finite k u i
  radialPoint k G.bound u i

/-- **Corollary 5.** For any two basepoints, the local diagrams are at
bottleneck distance at most the intrinsic distance between the points. -/
theorem basepoints (u v : G.Space) (w : Point) :
    (⨆ i : Fin 2, distance (fun a => (G.diagram k u i.val a).project w)
      (fun b => (G.diagram k v i.val b).project w)) ≤ ENNReal.ofReal (dist u v) := by
  refine iSup_le fun i => ?_
  have := G.radial_finite k u i.val
  have := G.radial_finite k v i.val
  exact canonical_basepoint_distance k G.bound u v i.val w

/-- Canonical barcodes indexed by all points, with separate degrees zero and one. -/
def diagrams : Family G.Space (Fin 2) :=
  letI : ∀ (u : G.Space) (i : Fin 2), IsPointwiseFinite ((radial G.bound u).extended k i.val) :=
    fun u i => G.radial_finite k u i.val
  canonicalFamily k G.bound

/-- **Corollary 6.** Persistence distortion is monotone in the local radius. -/
theorem local_mono {r r' : ℝ} (hr : r ≤ r') :
    distortion (G.diagrams k) (H.diagrams k) (Ico 0 r) ≤
      distortion (G.diagrams k) (H.diagrams k) (Ico 0 r') := by
  have : ∀ (u : G.Space) (i : Fin 2), IsPointwiseFinite ((radial G.bound u).extended k i.val) :=
    fun u i => G.radial_finite k u i.val
  have : ∀ (v : H.Space) (i : Fin 2), IsPointwiseFinite ((radial H.bound v).extended k i.val) :=
    fun v i => H.radial_finite k v i.val
  exact canonical_distortion k G.bound H.bound hr

end TopComb.GraphDiagrams.Network
