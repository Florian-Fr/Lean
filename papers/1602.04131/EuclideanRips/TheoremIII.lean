module

public import EuclideanRips.Main
public import EuclideanRips.OpenStars
public import TopComb.Simplicial.PresentationR4

/-!
# Theorem III: finitely presented groups as fundamental groups of Rips complexes in `ℝ⁴`

Theorem III of arXiv:1602.04131: for every finitely presented group `G` there is a finite set
`X ⊆ ℝ⁴` with `π₁(R(X)) = G` (`theorem_III`). The printed proof combines Theorem II with the
cited theorem of Dranishnikov and Repovš: every finitely presented group is the fundamental group
of a `2`-dimensional polyhedron `M ⊆ ℝ⁴` (`dranishnikov_repovs`), which is the space of a finite
geometric simplicial complex `L` in `ℝ⁴`.

The library proves the cited theorem by an explicit construction
(`TopComb.PresentationComplex.exists_geomComplex_of_isFinitelyPresented`, for the polyhedron
`|vertexComplex L|`); `dranishnikov_repovs` transfers it to the subspace `L.space` of `ℝ⁴` through
the barycentric homeomorphism. Theorem 5.4 then gives a finite `X ⊆ |L|` and a scale `ε` with
`R(X; ε) ≃ |L|`, and rescaling gives scale `1`, as in `theorem_II`. Homotopy equivalences
preserve path-connectedness and fundamental groups.
-/

@[expose] public section

noncomputable section

open Set Geometry TopComb PreAbstractSimplicialComplex AbstractSimplicialComplex Topology

namespace EuclideanRips

/-- A space homotopy equivalent to a path-connected space is path-connected. -/
theorem pathConnectedSpace_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : ContinuousMap.HomotopyEquiv X Y) [PathConnectedSpace Y] : PathConnectedSpace X := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  have hx : ∀ x : X, Joined (h.invFun (h.toFun x)) x := fun x =>
    ⟨(Classical.choice h.left_inv).evalAt x⟩
  refine ⟨⟨h.invFun y⟩, fun x₁ x₂ => ?_⟩
  have h12 : Joined (h.invFun (h.toFun x₁)) (h.invFun (h.toFun x₂)) :=
    (PathConnectedSpace.joined (h.toFun x₁) (h.toFun x₂)).map h.invFun.continuous
  exact (hx x₁).symm.trans (h12.trans (hx x₂))

section Polyhedra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The polyhedron of `vertexComplex L` is homeomorphic to its image in coordinate space. -/
def polyCoordsHomeomorph (L : SimplicialComplex ℝ E) [Fintype L.vertices] :
    Nerve.Poly (vertexComplex L) ≃ₜ realizedCoords (vertexComplex L) := by
  classical
  let f : Nerve.Poly (vertexComplex L) → (L.vertices → ℝ) := fun x => x.1.1
  have hf : IsEmbedding f :=
    ((⊤ : AbstractSimplicialComplex L.vertices).isClosedEmbedding_realization_coe
      (Set.toFinite _)).isEmbedding.comp IsEmbedding.subtypeVal
  exact hf.toHomeomorph.trans (Homeomorph.setCongr rfl)

/-- The polyhedron of `vertexComplex L` is homeomorphic to the space of `L`. -/
def polySpaceHomeomorph (L : SimplicialComplex ℝ E) [Fintype L.vertices] :
    Nerve.Poly (vertexComplex L) ≃ₜ L.space := by
  classical
  exact (polyCoordsHomeomorph L).trans (baryHomeomorph L)

end Polyhedra

/-- The theorem of Dranishnikov and Repovš, cited in the proof of Theorem III of
arXiv:1602.04131: every finitely presented group is the fundamental group of a `2`-dimensional
polyhedron in `ℝ⁴`, the space of a finite geometric simplicial complex whose faces have at most
three vertices. -/
theorem dranishnikov_repovs (G : Type*) [Group G] [Group.IsFinitelyPresented G] :
    ∃ L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)), L.faces.Finite ∧
      (∀ σ ∈ L.faces, σ.card ≤ 3) ∧ PathConnectedSpace L.space ∧
      ∀ x : L.space, Nonempty (FundamentalGroup L.space x ≃* G) := by
  obtain ⟨L, hL, hcard, hconn, hπ⟩ :=
    PresentationComplex.exists_geomComplex_of_isFinitelyPresented G
  let : Fintype L.vertices := (finite_vertices hL).fintype
  let e := polySpaceHomeomorph L
  refine ⟨L, hL, hcard, e.pathConnectedSpace, fun x => ?_⟩
  obtain ⟨g⟩ := hπ (e.symm x)
  exact ⟨(e.symm.toHomotopyEquiv.fundamentalGroupMulEquiv x).trans g⟩

/-- Theorem III of arXiv:1602.04131. For every finitely presented group `G` there is a finite
set `X ⊆ ℝ⁴` such that `π₁(R(X)) = G`: the Rips complex `R(X)` is path-connected and its
fundamental group at every point is isomorphic to `G`. -/
theorem theorem_III (G : Type*) [Group G] [Group.IsFinitelyPresented G] :
    ∃ X : Finset (EuclideanSpace ℝ (Fin 4)),
      PathConnectedSpace (Nerve.Poly (Rips X 1)) ∧
      ∀ x : Nerve.Poly (Rips X 1), Nonempty (FundamentalGroup (Nerve.Poly (Rips X 1)) x ≃* G) := by
  classical
  obtain ⟨L, hL, -, hconn, hπ⟩ := PresentationComplex.exists_geomComplex_of_isFinitelyPresented G
  obtain ⟨ε, hε, X, -, ⟨e⟩⟩ := theorem_5_4 L hL
  let h := (scaleHomeomorph X ε hε).symm.toHomotopyEquiv.trans e
  refine ⟨X.image (fun x => ε⁻¹ • x), pathConnectedSpace_of_homotopyEquiv h, fun x => ?_⟩
  obtain ⟨g⟩ := hπ (h.toFun x)
  exact ⟨(h.fundamentalGroupMulEquiv x).trans g⟩

end EuclideanRips
