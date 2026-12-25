module

public import TopComb.TransformationGroups.ComparisonLocallyConnected.Degree
public import TopComb.TransformationGroups.ExercisesIDegreeZeroSymmetric
public import TopComb.Index.SphereDegree

/-!
# The degree of the negative of a map to a sphere

For a map `f` from a closed connected oriented manifold to the sphere of the same dimension `m + 1`
the degree of `-f` is `(-1) ^ (m + 2)` times the degree of `f`. In particular the antipodal map of a
sphere of even dimension has degree `-1`.

The proof compares the zeros of the cylinder `(1 - t) c + t f(x)`, for a constant map `c`, with the
zeros of its negative.
-/

@[expose] public section

noncomputable section

open Set Topology Module Metric TauCeti unitInterval
open TauCeti.HomologicalOrientation TopComb.EquivHopf

namespace TopComb.LocallyConnectedComparison

variable {M E V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
  (o : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))

/-- **The degree of `-f`** for a map `f` to a sphere of dimension `m + 1` is
`(-1) ^ (m + 2) deg f`. -/
theorem degree_neg_comp (f : C(M, sphere (0 : V) 1)) :
    o.degree oS hE ((⟨fun x => -x, continuous_neg⟩ : C(sphere (0 : V) 1, sphere (0 : V) 1)).comp f)
      = (-1) ^ (m + 1 + 1) * o.degree oS hE f := by
  have hV : finrank ℝ V = m + 1 + 1 := Fact.out
  have : ConnectedSpace (sphere (0 : V) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  have : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nontrivial (sphere (0 : V) 1) := SphereDegree.nontrivial_sphere
  have hP : finrank ℝ (E × ℝ) = m + 1 + 1 := by rw [finrank_prod, hE, finrank_self]
  obtain ⟨oP⟩ := nonempty_cylinder_orientation o hE
  obtain ⟨oV⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := V) hV
  obtain ⟨s, hs, h⟩ := localDegree_cylMap_eq o hE oP hP oV oS
  let y : sphere (0 : V) 1 := Classical.arbitrary _
  have hc (z : sphere (0 : V) 1) : o.degree oS hE (ContinuousMap.const M z) = 0 :=
    SphereDegree.degree_eq_zero_of_homotopic_const o oS hE finrank_euclideanSpace_fin
      (y := z) (.refl _)
  let a : C(sphere (0 : V) 1, sphere (0 : V) 1) := ⟨fun x => -x, continuous_neg⟩
  have h1 := h (ContinuousMap.const M y) f
  have h2 := h (ContinuousMap.const M (-y)) (a.comp f)
  have he : cylMap (ContinuousMap.const M (-y)) (a.comp f) =
      ((Homeomorph.neg V : V ≃ₜ V) : C(V, V)).comp (cylMap (ContinuousMap.const M y) f) := by
    ext p
    change cylMap _ _ p = -cylMap _ _ p
    rw [cylMap_apply, cylMap_apply]
    change (1 - (p.2 : ℝ)) • (-(y : V)) + (p.2 : ℝ) • (-(f p.1 : V)) =
      -((1 - (p.2 : ℝ)) • (y : V) + (p.2 : ℝ) • (f p.1 : V))
    rw [smul_neg, smul_neg, neg_add]
  have h3 := TopComb.OrientationCalculus.localDegree_comp_homeomorph oP oV oV hP hV hV
    (cylMap (ContinuousMap.const M y) f) (Homeomorph.neg V) 0
  rw [show Homeomorph.neg V 0 = 0 from neg_zero,
    oV.localDegree_eq_degree oV hV hV (Homeomorph.neg V).isProperMap 0,
    show ((Homeomorph.neg V : V ≃ₜ V) : C(V, V)) = ⟨Neg.neg, continuous_neg⟩ from rfl,
    degree_neg_map oV hV] at h3
  rw [he, show ((Homeomorph.neg V : V ≃ₜ V) : C(V, V)) = ⟨Neg.neg, continuous_neg⟩ from rfl, h3,
    h1, hc, hc, sub_zero, sub_zero] at h2
  rcases hs with rfl | rfl <;> linarith

/-- **The degree of the antipodal map** of a sphere of dimension `m + 1` is `(-1) ^ (m + 2)`. -/
theorem degree_antipode :
    oS.degree oS finrank_euclideanSpace_fin
      (⟨fun x => -x, continuous_neg⟩ : C(sphere (0 : V) 1, sphere (0 : V) 1)) =
        (-1) ^ (m + 1 + 1) := by
  have : ConnectedSpace (sphere (0 : V) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  have h := degree_neg_comp oS finrank_euclideanSpace_fin oS (.id _)
  rwa [HomologicalOrientation.degree_id, mul_one, ContinuousMap.comp_id] at h

end TopComb.LocallyConnectedComparison
