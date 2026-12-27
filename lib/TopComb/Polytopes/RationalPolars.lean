module

public import TopComb.Polytopes.RationalRealizations
public import TopComb.Polytopes.FacetGraphs
public import TopComb.Polytopes.VertexCuts
public import TopComb.Polytopes.InteriorPoints

/-!
# Polar polytopes and cuts with rational vertices

* `TopComb.Polytopes.HasRationalVertices P`: all vertices of the set `P` in `ℝ^d` have rational
  coordinates.
* `TopComb.Polytopes.exists_polar_realization`: every polytope of dimension `d` in `ℝ^d` has a
  combinatorially polar polytope in `ℝ^d` that has rational vertices if the given polytope has.
* `TopComb.Polytopes.IsVertexCut.hasRationalVertices`: a polytope with rational vertices keeps this
  property if a simple vertex is cut off through points that divide the edges in rational ratios.
-/

@[expose] public section

open Set Convex OrderDual

namespace TopComb.Polytopes

variable {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}

/-- All vertices of `P` have rational coordinates. -/
def HasRationalVertices (P : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ v ∈ P.extremePoints ℝ, ∀ i, ∃ q : ℚ, v i = q

/-- **Polars with rational vertices.** Every polytope `P` of dimension `d` in `ℝ^d` has a
combinatorially polar polytope of dimension `d` in `ℝ^d`, whose vertices are rational if those of
`P` are rational. It is the polar with respect to the barycenter of the vertices. -/
theorem exists_polar_realization (hP : IsPolytope P) (hne : P.Nonempty) (hd : affineDim P = d) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin d)), IsPolytope Q ∧ affineDim Q = d ∧
      (HasRationalVertices P → HasRationalVertices Q) ∧
      Nonempty (FaceLattice P ≃o (FaceLattice Q)ᵒᵈ) := by
  have := hP.extremePoints_finite.fintype
  let q : EuclideanSpace ℝ (Fin d) :=
    (1 / Fintype.card (P.extremePoints ℝ) : ℝ) • ∑ v : P.extremePoints ℝ, (v : EuclideanSpace ℝ _)
  have hq : q ∈ interior P := by
    rw [← intrinsicInterior_eq_interior ((affineSpan_eq_top_iff hne).2 (by simpa using hd))]
    exact barycenter_vertices_mem_intrinsicInterior hP hne
  let t : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    AffineEquiv.constVAdd ℝ _ (-q)
  have ht (x) : t x = -q + x := rfl
  have hP' : IsPolytope (t '' P) := hP.image_affineEquiv t
  have h0 : 0 ∈ interior (t '' P) := by
    have h1 := t.toContinuousAffineEquiv.toHomeomorph.image_interior P
    change t '' interior P = interior (t '' P) at h1
    rw [← h1]
    exact ⟨q, hq, by rw [ht, neg_add_cancel]⟩
  let e₁ : FaceLattice P ≃o FaceLattice (t '' P) :=
    imageFaceOrderIso (f := t.toAffineMap) t.injective.injOn
  let e₂ := InnerProductSpace.dualFaceOrderIso hP' h0
  refine ⟨_, InnerProductSpace.isPolytope_oneSidedPolar hP' h0, ?_, fun hr => ?_,
    ⟨e₁.trans e₂⟩⟩
  · exact (IsCombinatoriallyPolar.affineDim_eq hP
      (InnerProductSpace.isPolytope_oneSidedPolar hP' h0) ⟨e₁.trans e₂⟩).symm.trans hd
  · refine exists_rat_extremePoints_oneSidedPolar hP' ?_
    have h1 := extremePoints_image_of_injective (f := t.toAffineMap) hP t.injective
    rw [AffineEquiv.coe_toAffineMap] at h1
    rw [h1]
    rintro _ ⟨v, hv, rfl⟩ i
    choose r hr' using fun u : P.extremePoints ℝ => hr u u.2 i
    obtain ⟨a, ha⟩ := hr v hv i
    refine ⟨-(1 / Fintype.card (P.extremePoints ℝ) * ∑ u, r u) + a, ?_⟩
    rw [ht]
    simp [q, ha, hr', WithLp.ofLp_sum]

/-- **Cuts with rational points**: if the vertices of `P` are rational, and the cutting points
divide the edges at the simple vertex `v` in rational ratios, then the vertices of the remaining
part are rational. -/
theorem IsVertexCut.hasRationalVertices {ι : Type*} [Fintype ι] {v : EuclideanSpace ℝ (Fin d)}
    {n : ι → EuclideanSpace ℝ (Fin d)} {s : ι → ℝ} {f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ}
    (h : IsVertexCut P v n s f) (hs : ∀ i, ∃ q : ℚ, s i = q) (hr : HasRationalVertices P) :
    HasRationalVertices (upperPart P f (f v + 1)) := by
  intro x hx i
  rw [h.extremePoints_upperPart] at hx
  rcases hx with hx | ⟨j, rfl⟩
  · exact hr x hx.1 i
  · obtain ⟨a, ha⟩ := hr v h.mem_extremePoints i
    obtain ⟨b, hb⟩ := hr (n j) (h.neighbor_mem j).1 i
    obtain ⟨c, hc⟩ := hs j
    refine ⟨a + c * (b - a), ?_⟩
    simp [cutPoint, ha, hb, hc]

end TopComb.Polytopes
