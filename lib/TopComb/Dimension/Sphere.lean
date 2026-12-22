module

public import TopComb.Homotopy.EuclideanRetractExtension
public import PaperLib.AlgebraicTopology.SimplicialComplex.GroupComplexity
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Unit spheres as extension targets

A unit sphere in a real vector space of dimension greater than `n` is an
`(n - 1)`-connected Euclidean neighborhood retract. These are the target hypotheses
for the extension in Corollary 1.4 of Kushkuley and Balanov.
-/

@[expose] public section

open Set Module Metric NormedSpace Topology TopologicalSpace

namespace TopComb

/-- Connectivity of the unit sphere from the rank of its ambient space. -/
theorem isConnBelow_sphere_of_finrank {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (h : n < finrank ℝ V) :
    IsConnBelow n (sphere (0 : V) 1) := by
  have : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank ℝ V)
  refine ⟨(NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort, fun x k hk => ?_⟩
  exact TauCeti.subsingleton_homotopyGroup_sphere_of_lt
    (show finrank ℝ V = finrank ℝ V - 1 + 1 by omega) (by simpa using
      (show k < finrank ℝ V - 1 by omega)) x

/-- Radial projection realizes the unit sphere as a retract of the punctured space. -/
theorem isEuclideanNeighborhoodRetract_sphere (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (hp : 0 < finrank ℝ V) :
    IsEuclideanNeighborhoodRetract (sphere (0 : V) 1) := by
  obtain ⟨p⟩ := (isConnBelow_sphere_of_finrank hp).1
  let U := ({0}ᶜ : Set V)
  let r : U → sphere (0 : V) 1 := fun z => ⟨NormedSpace.normalize (z : V),
    mem_sphere_zero_iff_norm.mpr (norm_normalize (show (z : V) ≠ 0 from z.2))⟩
  have hr : Continuous r := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.norm.inv₀ fun z : U =>
      norm_ne_zero_iff.mpr z.2).smul continuous_subtype_val
  let R := Function.extend (Subtype.val : U → V) r (fun _ => p)
  have hR (z : U) : R z = r z := Subtype.val_injective.extend_apply r _ z
  have hi (x : sphere (0 : V) 1) : (x : V) ∈ U := ne_zero_of_mem_sphere one_ne_zero x
  refine IsEuclideanNeighborhoodRetract.of_isEmbedding (r := R) IsEmbedding.subtypeVal
    isClosed_singleton.isOpen_compl (range_subset_iff.mpr hi)
    (continuousOn_iff_continuous_domRestrict.mpr (hr.congr fun z => (hR z).symm)) fun x => ?_
  rw [show R x = r ⟨x, hi x⟩ from hR ⟨x, hi x⟩]
  exact Subtype.ext (normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.2))

end TopComb
