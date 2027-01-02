import SphericalRips.RipsAttHomFibre
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.Bounded

/-!
# The Minkowski functional of a convex body is a disk gauge

For a bounded convex set `P` in a real normed space with the origin in its interior, the Minkowski
functional `gauge P` is a disk gauge (`SphericalRips.AttHom.isDiskGauge_gauge`); if `P` is closed
its disk is `P` (`SphericalRips.AttHom.diskSet_gauge`) and its boundary sphere is the frontier of
`P` (`SphericalRips.AttHom.gauge_eq_one_iff`). A linear automorphism preserving `P` preserves
`gauge P` (`SphericalRips.AttHom.gauge_apply_eq`).

This is how a balancing polytope `P(X)` of the manuscript (Lemma `lem:attach`), translated so that
its barycentre is the origin of its affine direction space, with `G⁺_X` acting by the permutations
of coordinates, enters the disk bundles of `SphericalRips.AttHom.AttDisk`.
-/

noncomputable section

open Topology Set

namespace SphericalRips.AttHom

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Set F}

/-- **The Minkowski functional of a bounded convex neighbourhood of `0` is a disk gauge.** -/
theorem isDiskGauge_gauge (hc : Convex ℝ P) (h0 : P ∈ 𝓝 (0 : F)) (hb : Bornology.IsBounded P) :
    IsDiskGauge (gauge P) where
  continuous := continuous_gauge hc h0
  smul ht v := by rw [gauge_smul_of_nonneg ht, smul_eq_mul]
  pos hv := (gauge_pos (absorbent_nhds_zero h0)
    ((NormedSpace.isVonNBounded_iff ℝ).2 hb)).2 hv

/-- For a closed convex neighbourhood of `0`, the disk of its gauge is the set itself. -/
theorem diskSet_gauge (hc : Convex ℝ P) (h0 : P ∈ 𝓝 (0 : F)) (hcl : IsClosed P) :
    diskSet (gauge P) = P := by
  ext v
  change gauge P v ≤ 1 ↔ v ∈ P
  rw [gauge_le_one_iff_mem_closure hc h0, hcl.closure_eq]

/-- The boundary sphere of the gauge is the frontier. -/
theorem gauge_eq_one_iff (hc : Convex ℝ P) (h0 : P ∈ 𝓝 (0 : F)) (v : F) :
    gauge P v = 1 ↔ v ∈ frontier P :=
  gauge_eq_one_iff_mem_frontier hc h0

/-- **A linear automorphism preserving `P` preserves its gauge.** -/
theorem gauge_apply_eq (A : F ≃L[ℝ] F) (hA : ∀ v, A v ∈ P ↔ v ∈ P) (v : F) :
    gauge P (A v) = gauge P v := by
  unfold gauge
  congr 1
  ext r
  simp only [mem_ofPred_eq, mem_smul_set]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨p, hp, hpv⟩
    refine ⟨A.symm p, (hA _).1 (by simpa using hp), ?_⟩
    rw [← map_smul, hpv, A.symm_apply_apply]
  · rintro ⟨p, hp, rfl⟩
    exact ⟨A p, (hA p).2 hp, (map_smul A r p).symm⟩

end SphericalRips.AttHom
