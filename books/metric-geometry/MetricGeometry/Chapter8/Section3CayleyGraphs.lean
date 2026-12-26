module

public import TopComb.GromovHausdorff.Hausdorff
public import TopComb.GromovHyperbolic.HyperbolicGroups
public import TopComb.MetricGraphs.Overview

/-!
# Chapter 8, Sections 3 and 4: Cayley graphs as length spaces

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Example 8.3.11, p. 281, and
Definition 8.4.25, pp. 293–294.

`TopComb.MetricGraphs.CayleySpace S` is the metric graph with the vertices `G` and with an edge of
length `1` from `g` to `g s` for each pair of `g ∈ G` and `s ∈ S`. If `S` generates `G`, which is
given by an instance of `Fact (Subgroup.closure S = ⊤)`, then it is a geodesic space with finite
distances. `Group.WithWordDist S` is the group with the word metric.
-/

@[expose] public section

open Group Metric Set TauCeti TopComb TopComb.GromovHyperbolic TopComb.MetricGraphs
open scoped ENNReal

namespace MetricGeometry

variable {G : Type*} [Group G] {S : Set G} [Fact (Subgroup.closure S = ⊤)]

/-- **Example 8.3.11** (p. 281): the Cayley graph is a geodesic space on which `G` acts by
isometries, and the word metric is the orbit metric of the vertex `1`. -/
theorem example_8_3_11_cayleyGraph :
    IsGeodesicSpace (CayleySpace S) ∧ (∀ a : G, Isometry fun x : CayleySpace S => a • x) ∧
      ∀ g h : G, wordDist S g h =
        dist (g • CayleySpace.vertex S 1) (h • CayleySpace.vertex S 1) :=
  ⟨inferInstance, isometry_smul _, fun g h => by
    rw [CayleySpace.smul_vertex, CayleySpace.smul_vertex, mul_one, mul_one,
      CayleySpace.dist_vertex_vertex]⟩

/-- **Before Definition 8.4.25** (pp. 293–294): the group with the word metric is embedded
isometrically into the Cayley graph, every point of the graph has distance at most `1 / 2` from the
group, and the Gromov–Hausdorff distance of the group and the graph is at most `1 / 2`. -/
theorem definition_8_4_25_distance :
    Isometry (fun g : WithWordDist S => CayleySpace.vertex S g.toGroup) ∧
      (∀ x : CayleySpace S, ∃ g : G, dist (CayleySpace.vertex S g) x ≤ 1 / 2) ∧
      correspondenceEGHDist (WithWordDist S) (CayleySpace S) ≤ ENNReal.ofReal (1 / 2) := by
  refine ⟨CayleySpace.isometry_vertex, CayleySpace.exists_dist_vertex_le, ?_⟩
  refine (correspondenceEGHDist_le_hausdorffEDist_range CayleySpace.isometry_vertex
    isometry_id).trans (hausdorffEDist_le_of_mem_edist ?_ ?_)
  · exact fun x _ => ⟨x, mem_range_self x, by simp⟩
  · intro x _
    obtain ⟨g, hg⟩ := CayleySpace.exists_dist_vertex_le (S := S) x
    refine ⟨_, ⟨.ofGroup g, rfl⟩, ?_⟩
    rw [edist_comm, edist_dist]
    exact ENNReal.ofReal_le_ofReal hg

/-- **Definition 8.4.25** (p. 294): a group with a finite set `S` of generators is hyperbolic if and
only if its Cayley graph is a Gromov hyperbolic metric space. -/
theorem definition_8_4_25_cayleyGraph (hS : S.Finite) :
    IsHyperbolicGroup G ↔ IsGromovHyperbolic (CayleySpace S) :=
  isHyperbolicGroup_iff_of_isQuasiIsometric_space hS ⟨_, _, _, CayleySpace.isQuasiIsometry_vertex⟩

end MetricGeometry
