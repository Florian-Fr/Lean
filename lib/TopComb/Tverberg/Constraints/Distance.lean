module

public import TopComb.Tverberg.Constraints.Unavoidable
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-! # Equal-distance constraints force membership in unavoidable subcomplexes -/

noncomputable section

open Finset

namespace TopComb

variable {r N d c : ℕ}

/-- The geometric part of the constraint method. It preserves any additional
properties inherited by subfaces of the original coincidence faces. -/
theorem supports_mem_unavoidable_of_equal_infDist (hr : 0 < r)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {σ : Fin r → Finset (Fin (N + 1))}
    (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j))
    {x : Fin r → Fin (N + 1) → ℝ}
    (hx : ∀ i, x i ∈ face (σ i)) (heq : ∀ i j, f (x i) = f (x j))
    (K : Fin c → Cx N) (hK : ∀ t, TvUnavoidable r f (K t))
    (hdist : ∀ i j t,
      Metric.infDist (x i) (K t).space = Metric.infDist (x j) (K t).space) :
    ∀ i t, supp (x i) ∈ (K t).faces := by
  have hpart := IsTvPartition.supports hr hdisj hx heq
  intro i t
  obtain ⟨j, hj⟩ := hK t (fun i => supp (x i)) hpart
  have hxj : x j ∈ (K t).space :=
    (K t).face_subset_space hj (mem_face_supp (hx j).1)
  have hzero : Metric.infDist (x i) (K t).space = 0 :=
    (hdist i j t).trans (Metric.infDist_zero_of_mem hxj)
  have hxi : x i ∈ (K t).space :=
    ((K t).isClosed_space.mem_iff_infDist_zero ⟨x j, hxj⟩).mpr hzero
  exact hxi.2.2

end TopComb
