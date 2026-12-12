module

public import Youden.CoverDefs
public import Youden.Radon
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

/-! # Strict affine separation and Radon partitions -/

noncomputable section

namespace Youden.Cover

/-- The hulls of the two sides are disjoint precisely when a strict affine
separator exists. This includes empty sides and requires no general position. -/
theorem not_radon_iff_affineSeparation {n d : ℕ} (x : Fin n → Pt d) (A : Finset (Fin n)) :
    ¬ IsRadonPartition x A ↔ StrictAffineSeparation x A := by
  classical
  let s := x '' (Aᶜ : Finset (Fin n))
  let t := x '' (A : Set (Fin n))
  constructor
  · intro h
    have hdis : Disjoint (convexHull ℝ s) (convexHull ℝ t) :=
      Set.disjoint_left.mpr fun _ hs ht => h ⟨_, ht, hs⟩
    obtain ⟨f, u, v, hlo, huv, hhi⟩ := geometric_hahn_banach_compact_closed
      (convex_convexHull ℝ s) ((Aᶜ.finite_toSet.image x).isCompact_convexHull ℝ)
      (convex_convexHull ℝ t) ((A.finite_toSet.image x).isCompact_convexHull ℝ).isClosed hdis
    refine ⟨f.toLinearMap, -u, ?_, ?_⟩
    · intro i hi
      have hgt := huv.trans (hhi _ (subset_convexHull ℝ t ⟨i, hi, rfl⟩))
      change 0 < f (x i) + -u
      linarith
    · intro i hi
      have hlt := hlo _ (subset_convexHull ℝ s ⟨i, Finset.mem_compl.mpr hi, rfl⟩)
      change f (x i) + -u < 0
      linarith
  · rintro ⟨f, b, hpos, hneg⟩ ⟨z, hz, hz'⟩
    have ht : t ⊆ {y | -b < f y} := by
      rintro _ ⟨i, hi, rfl⟩
      have := hpos i hi
      change -b < f (x i)
      linarith
    have hs : s ⊆ {y | f y < -b} := by
      rintro _ ⟨i, hi, rfl⟩
      have := hneg i (Finset.mem_compl.mp hi)
      change f (x i) < -b
      linarith
    have hp : -b < f z := convexHull_min ht (convex_halfSpace_gt f.isLinear _) hz
    have hn : f z < -b := convexHull_min hs (convex_halfSpace_lt f.isLinear _) hz'
    exact hp.asymm hn

end Youden.Cover
