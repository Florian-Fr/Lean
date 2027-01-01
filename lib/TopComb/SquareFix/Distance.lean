module

public import TopComb.SquareSnap.Equivalence
public import TopComb.Vacancy.Compact
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Distance to cubical square configurations

The product metric measures the largest displacement among all
coordinates of all centers. Truncating the distance to the cubical
locus at a quarter of a unit gives a continuous relabeling invariant.
-/

@[expose] public section

noncomputable section

open TopComb.SquareSnap Metric

namespace TopComb.SquareFix

variable {n w h : ℕ}

/-- Center lists in the cubical locus of the rectangle. -/
def cubical (n w h : ℕ) : Set (Fin n → Pt) :=
  Set.range (fun y : Discrete n w h => y.val)

/-- Truncated distance from the cubical locus. -/
def radius (x : Board n w h) : ℝ :=
  min (1/4) (infDist x.val (cubical n w h))

theorem radius_bounds (x : Board n w h) : 0 ≤ radius x ∧ radius x ≤ 1/4 :=
  ⟨le_min (by norm_num) infDist_nonneg,min_le_left _ _⟩

theorem radius_zero (x : Discrete n w h) : radius (inclusion n w h x) = 0 := by
  have hx : (inclusion n w h x).val ∈ cubical n w h := ⟨x,rfl⟩
  rw [radius,infDist_zero_of_mem hx,min_eq_right (by norm_num)]

theorem radius_continuous : Continuous (radius (n := n) (w := w) (h := h)) :=
  continuous_const.min ((continuous_infDist_pt _).comp continuous_subtype_val)

theorem closest (x : Board n w h) :
    ∃ y : Discrete n w h, infDist x.val (cubical n w h) = dist x.val y.val := by
  have := TopComb.Vacancy.compact n w h
  have hc : IsCompact (cubical n w h) := isCompact_range continuous_subtype_val
  have hn : (cubical n w h).Nonempty := ⟨_,compress n w h x,rfl⟩
  obtain ⟨_,⟨y,rfl⟩,he⟩ := hc.exists_infDist_eq_dist hn x.val
  exact ⟨y,he⟩

theorem near (x : Board n w h) (hx : radius x < 1/4) :
    ∃ y : Discrete n w h, ∀ i, dist (x.val i) (y.val i) ≤ radius x := by
  obtain ⟨y,hy⟩ := closest x
  have hlt : infDist x.val (cubical n w h) < 1/4 := by
    exact (min_lt_iff.mp hx).resolve_left (lt_irrefl _)
  rw [radius,min_eq_right hlt.le,hy]
  exact ⟨y,dist_le_pi_dist x.val y.val⟩

private theorem perm_le (x y : Board n w h) (σ : Equiv.Perm (Fin n))
    (he : ∀ i, y.val i = x.val (σ i)) : radius y ≤ radius x := by
  obtain ⟨z,hz⟩ := closest x
  let z' : Discrete n w h := ⟨fun i => z.val (σ i),fun i => z.property.1 (σ i),
    fun i j hij => z.property.2 (σ i) (σ j) (σ.injective.ne hij)⟩
  have hm : z'.val ∈ cubical n w h := ⟨z',rfl⟩
  rw [radius,radius,hz]
  refine min_le_min le_rfl ((infDist_le_dist_of_mem hm).trans ?_)
  refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
  rw [he]
  exact dist_le_pi_dist x.val z.val (σ i)

theorem radius_perm (x y : Board n w h) (σ : Equiv.Perm (Fin n))
    (he : ∀ i, y.val i = x.val (σ i)) : radius y = radius x :=
  le_antisymm (perm_le x y σ he) (perm_le y x σ.symm fun i => by rw [he,σ.apply_symm_apply])

end TopComb.SquareFix
