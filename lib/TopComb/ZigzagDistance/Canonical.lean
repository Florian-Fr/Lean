module

public import TopComb.ZigzagDistance.Metric

/-!
# Canonical diagrams of bounded distance functions

A bounded metric space gives extended persistence modules supported in a
bounded interval. For pointwise finite-dimensional homology, the canonical
barcodes give diagrams directly, including bars with any endpoint decorations.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory PaperLib.CategoryTheory TopComb.PersistenceModules
open scoped Classical NNReal ENNReal

universe u

namespace TopComb.ZigzagDistance

namespace Point

variable {S T : Set ℝ} {δ : ℝ}

/-- Coordinates of a bounded interval, with endpoint decorations forgotten. -/
def ends (h : S.Nonempty) (l : BddBelow S) (r : BddAbove S) : Point :=
  ⟨sInf S, sSup S, csInf_le_csSup h l r⟩

theorem starts_le (h : S.Nonempty) (l : BddBelow T) (hc : IsClose δ S T) :
    sInf T - δ ≤ sInf S := by
  refine le_csInf h fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := hc.1 x hx
  linarith [csInf_le l hy, (abs_le.mp hxy).1]

theorem stops_le (h : S.Nonempty) (r : BddAbove T) (hc : IsClose δ S T) :
    sSup S ≤ sSup T + δ := by
  refine csSup_le h fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := hc.1 x hx
  linarith [le_csSup r hy, (abs_le.mp hxy).2]

theorem ends_cost (h : S.Nonempty) (l : BddBelow S) (r : BddAbove S)
    (h' : T.Nonempty) (l' : BddBelow T) (r' : BddAbove T) (hc : IsClose δ S T) :
    (ends h l r).cost (ends h' l' r') ≤ δ := by
  refine max_le (abs_le.mpr ?_) (abs_le.mpr ?_)
  · dsimp only [ends]
    constructor <;> linarith [starts_le h l' hc, starts_le h' l hc.symm]
  · dsimp only [ends]
    constructor <;> linarith [stops_le h r' hc, stops_le h' r hc.symm]

theorem ends_diagonal (h : S.Nonempty) (l : BddBelow S) (r : BddAbove S)
    (ho : S.OrdConnected) (hδ : 0 ≤ δ) (hs : IsShort δ S) :
    (ends h l r).diagonal ≤ δ := by
  have ht : sSup S ≤ sInf S + δ + δ := by
    refine csSup_le h fun y hy => ?_
    rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
    refine le_csInf h fun x hx => ?_
    by_contra! hn
    exact hs x hx (ho.out hx hy ⟨by linarith, by linarith⟩)
  dsimp only [diagonal, ends]
  linarith

end Point

namespace Height

variable {X : Type u} [TopologicalSpace X] {R : ℝ} (f : Height X R)
  (k : Type u) [Field k] (i : ℕ)

/-- Empty ambient spaces and full relative subspaces give zero homology. -/
theorem outside (hf : ∀ x, 0 ≤ f.val x) {t : ℝ} (h : t < 0 ∨ 2 * R ≤ t) :
    Limits.IsZero ((f.extended k i).obj t) := by
  rw [extended, Functor.comp_obj, TopPair.singularHomologyFunctor_obj]
  apply TopPair.isZero_singularHomology_of_surjective_map
  intro x
  change {y | f.val y ≤ t} at x
  have hx : f.val x.val ≤ t := x.property
  refine ⟨⟨x.val, ?_⟩, rfl⟩
  change 2 * R - f.val x.val ≤ t
  rcases h with h | h <;> linarith [hf x.val]

variable [IsPointwiseFinite (f.extended k i)]

theorem support (hf : ∀ x, 0 ≤ f.val x) (a : BarIndex (f.extended k i)) :
    barcode (f.extended k i) a ⊆ Ico 0 (2 * R) := by
  intro t ht
  by_contra hn
  have e : t < 0 ∨ 2 * R ≤ t := by
    simp only [mem_Ico, not_and_or, not_le, not_lt] at hn
    exact hn
  have := ModuleCat.isZero_iff_subsingleton.mp (f.outside k i hf e)
  exact (intervalDecomposition _).gen_ne_zero ht (Subsingleton.elim _ _)

/-- Canonical time coordinates of a bar of extended persistent homology. -/
def coords (hf : ∀ x, 0 ≤ f.val x) (a : BarIndex (f.extended k i)) : Point :=
  Point.ends (barcode_nonempty _ a) (bddBelow_Ico.mono (f.support k i hf a))
    (bddAbove_Ico.mono (f.support k i hf a))

/-- Stability of the canonical extended diagrams after folding. -/
theorem stable (g : Height X R) [IsPointwiseFinite (g.extended k i)]
    (hf : ∀ x, 0 ≤ f.val x) (hg : ∀ x, 0 ≤ g.val x)
    {δ : ℝ≥0} (h : ∀ x, |f.val x - g.val x| ≤ δ) :
    distance (fun a => (f.coords k i hf a).fold R)
      (fun b => (g.coords k i hg b).fold R) ≤ δ := by
  obtain ⟨m, hm⟩ := exists_isBarMatching_of_interleaving
    ((f.interleaving g δ.2 h).whiskerRight (TopPair.singularHomologyFunctor (ModuleCat.of k k) i))
    (intervalDecomposition _) (intervalDecomposition _)
  refine bottleneckDist_le (matching_of_cost (m := m) δ.2 ?_ ?_ ?_)
  · intro a b hab
    exact (Point.fold_cost _ _ R).trans (Point.ends_cost _ _ _ _ _ _ (hm.isClose hab))
  · intro a ha
    exact (Point.fold_diagonal _ R).trans
      (Point.ends_diagonal _ _ _ inferInstance δ.2 (hm.isShort_left a ha))
  · intro b hb
    exact (Point.fold_diagonal _ R).trans
      (Point.ends_diagonal _ _ _ inferInstance δ.2 (hm.isShort_right b hb))

end Height

variable {G H : Type u} [MetricSpace G] [MetricSpace H] {R S : ℝ}
  (k : Type u) [Field k] (h : ∀ x y : G, dist x y ≤ R)

/-- A point in the extended persistence diagram of a distance function,
with endpoints in the original function values. -/
def radialPoint (u : G) (i : ℕ) [IsPointwiseFinite ((radial h u).extended k i)]
    (a : BarIndex ((radial h u).extended k i)) : Point :=
  ((radial h u).coords k i (fun _ => dist_nonneg) a).fold R

/-- Corollary 5 for canonical diagrams, in each degree of pointwise
finite-dimensional extended homology, in particular zero and one. -/
theorem canonical_basepoint_distance (u v : G) (i : ℕ)
    [IsPointwiseFinite ((radial h u).extended k i)]
    [IsPointwiseFinite ((radial h v).extended k i)] (w : Point) :
    distance (fun a => (radialPoint k h u i a).project w)
      (fun b => (radialPoint k h v i b).project w) ≤ ENNReal.ofReal (dist u v) := by
  rw [ENNReal.ofReal_eq_coe_nnreal (show 0 ≤ dist u v from dist_nonneg)]
  exact (distance_project _ _ w).trans ((radial h u).stable k i (radial h v)
    (fun _ => dist_nonneg) (fun _ => dist_nonneg) (δ := nndist u v)
    (fun x => by
      change |dist x u - dist x v| ≤ dist u v
      rw [dist_comm x u, dist_comm x v]
      exact abs_dist_sub_le u v x))

/-- Corollary 5 with the two degrees of the metric graph diagram. -/
theorem canonical_distance (u v : G)
    [∀ i : Fin 2, IsPointwiseFinite ((radial h u).extended k i.val)]
    [∀ i : Fin 2, IsPointwiseFinite ((radial h v).extended k i.val)] (w : Point) :
    (⨆ i : Fin 2, distance (fun a => (radialPoint k h u i.val a).project w)
      (fun b => (radialPoint k h v i.val b).project w)) ≤ ENNReal.ofReal (dist u v) :=
  iSup_le fun i => canonical_basepoint_distance k h u v i.val w

/-- The canonical diagrams of distance functions in degrees zero and one. -/
def canonicalFamily
    [∀ (u : G) (i : Fin 2), IsPointwiseFinite ((radial h u).extended k i.val)] :
    Family G (Fin 2) where
  Label u i := BarIndex ((radial h u).extended k i.val)
  bars u i a := (radialPoint k h u i.val a).bar
  connected _ _ _ := Point.bar_connected _

/-- Corollary 6 for the canonical diagrams of distance functions. -/
theorem canonical_distortion (h' : ∀ x y : H, dist x y ≤ S)
    [∀ (u : G) (i : Fin 2), IsPointwiseFinite ((radial h u).extended k i.val)]
    [∀ (v : H) (i : Fin 2), IsPointwiseFinite ((radial h' v).extended k i.val)]
    {r r' : ℝ} (hr : r ≤ r') :
    distortion (canonicalFamily k h) (canonicalFamily k h') (Ico 0 r) ≤
      distortion (canonicalFamily k h) (canonicalFamily k h') (Ico 0 r') :=
  hausdorff_mono fun u v => iSup_mono fun i =>
    nested (Ico_subset_Ico le_rfl hr) ordConnected_Ico ordConnected_Ico
      ((canonicalFamily k h).connected u i) ((canonicalFamily k h').connected v i)

end TopComb.ZigzagDistance
