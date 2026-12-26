module

public import TopComb.BorsukUlamForms.LovaszFunctor
public import TopComb.BorsukUlamForms.LovaszSphere
public import TopologicalMethods.Section4.NeighborhoodComplexes

/-!
# Section 4: the functor of Walker

A. Björner, *Topological methods*, pp. 1826–1827; J. W. Walker (1983).

For a finite graph `G` the complex `lovaszComplex G` of the chains of fixed points of `ν²` is the
complex that the text obtains from the neighborhood complex `𝒩(G)`; the element `-1` of the group
`ℤˣ` acts on its realization by `ν`. This file adds that the construction is a functor, and that the
complete graph on `k + 1` vertices gives the sphere `(Sᵏ⁻¹, α)`.

The category `AntipodalityCat` has as objects the spaces with an involution without fixed points,
written as an action of `ℤˣ`. Its morphisms are the homotopy classes of equivariant maps; the
homotopies are through equivariant maps.
-/

public section

open CategoryTheory TopComb TopComb.Lovasz TopComb.BorsukUlamForms

namespace TopologicalMethods

section Maps

variable {V W U : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype U]
  [DecidableEq U] {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
  {K : SimpleGraph U} [DecidableRel K.Adj]

/-- **Section 4, the induced maps** (p. 1826): the equivariant map `inducedMap g` of a graph map `g`
between the complexes of the chains of fixed points of `ν²`. The identity induces the identity, and
the map of a composition `h ∘ g` is homotopic to the composition of the maps of `g` and of `h`,
through equivariant maps. -/
theorem section_4_induced_maps (g : G →g H) (h : H →g K) :
    inducedMap (SimpleGraph.Hom.id : G →g G) = .id ℤˣ (lovaszComplex G).Realization ∧
      EquivariantHomotopic (inducedMap (h.comp g)) ((inducedMap h).comp (inducedMap g)) :=
  ⟨inducedMap_id G, equivariantHomotopic_inducedMap_comp h g⟩

end Maps

/-- **Section 4, the functor of Walker** (pp. 1826–1827): `lovaszFunctor` is a functor from the
category of finite graphs and graph maps to the category of antipodality spaces and homotopy classes
of equivariant maps. It sends `G` to the realization of the complex of the chains of fixed points of
`ν²` with the involution `ν`, and `g` to the class of the equivariant map `inducedMap g`. -/
theorem section_4_walker_functor :
    (∀ G, lovaszFunctor.obj G = { carrier := (lovaszComplex G.graph).Realization
                                  free := isFreeAction_lovaszComplex G.graph }) ∧
      ∀ {G H : FiniteGraphCat} (g : G.graph →g H.graph),
        lovaszFunctor.map (X := G) (Y := H) g = EquivariantHomotopyClasses.mk (inducedMap g) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- **Section 4, the closed sets of a complete graph** (p. 1827): for the complete graph on `k + 1`
vertices the fixed points of `ν²` are all simplices of the neighborhood complex, that is, all
nonempty proper subsets of the set of the vertices, and `ν` is the complement. So the complex of the
chains is the barycentric subdivision of the boundary of a simplex of dimension `k`. -/
theorem section_4_complete_graph (k : ℕ) :
    ∃ e : Closed (completeG k) ≃o {S : Finset (Fin (k + 1)) // S.Nonempty ∧ S ≠ Finset.univ},
      (∀ A, (e A : Finset (Fin (k + 1))) = A.1.map (Function.Embedding.subtype _)) ∧
        (∀ A, (e (cnClosed A) : Finset (Fin (k + 1))) = (e A : Finset (Fin (k + 1)))ᶜ) ∧
        ∀ S : Finset (Fin (k + 1)), S ∈ neighborhoodPre (completeG k) ↔
          S.Nonempty ∧ S ≠ Finset.univ := by
  refine ⟨closedOrderIso k, fun _ => rfl, closedSet_cnClosed, fun S => ?_⟩
  rw [mem_neighborhoodPre]
  refine and_congr_right fun _ => ⟨fun ⟨v, hv⟩ h => ?_, fun h => ?_⟩
  · exact (hv v (h ▸ Finset.mem_univ v)).ne rfl
  · by_contra! h1
    refine h (Finset.eq_univ_iff_forall.2 fun v => ?_)
    obtain ⟨a, ha, hav⟩ := h1 v
    rwa [← show a = v by simpa using hav]

/-- **Section 4, the sphere of a complete graph** (p. 1827): for `k ≥ 0` the antipodality space of
the complete graph on `k + 1` vertices is isomorphic to `(Sᵏ⁻¹, α)`: there is a homeomorphism to the
sphere that carries `ν` to the antipodal map `x ↦ -x`. For `k = 0` both spaces are empty. -/
theorem section_4_complete_graph_sphere (k : ℕ) :
    ∃ e : (lovaszComplex (completeG k)).Realization ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      ∀ x, e ((-1 : ℤˣ) • x) = -e x :=
  ⟨sphereHomeomorph k, fun _ => sphereHomeomorph_neg_one_smul⟩

/-- **Section 4, colorings and equivariant maps to spheres** (p. 1827): a coloring of a finite graph
`G` with `k + 1` colors gives an equivariant map from the antipodality space of `G` to the sphere
`Sᵏ⁻¹`. -/
theorem section_4_coloring_map {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (h : G.Colorable (k + 1)) :
    ∃ φ : C((lovaszComplex G).Realization, Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1),
      ∀ x, φ ((-1 : ℤˣ) • x) = -φ x :=
  exists_equivariantMap_sphere_of_colorable h

end TopologicalMethods
