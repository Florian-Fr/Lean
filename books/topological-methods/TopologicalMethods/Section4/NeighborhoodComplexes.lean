module

public import TopComb.Index.BoxComplexRetraction
public import TopComb.Kneser.Box
public import TopComb.Nerve.NeighborhoodComplex

/-!
# Section 4: neighborhood complexes

A. Björner, *Topological methods*, Section 4, pp. 1825–1827.

The neighborhood complex `𝒩(G)` of a graph `G` is `neighborhoodPre G`: its simplices are the
nonempty finite sets of vertices with a common neighbor. Isolated vertices are not in this complex.
`Nerve.Poly K` is the realization of a complex `K`, and a space `T` is `k`-connected if `ConnGE T k`
holds, for an integer `k`; every nonempty space is `(-1)`-connected.

The map `ν` sends a simplex `A` to the set of the common neighbors of the vertices of `A`. The
complex of the chapter that consists of the chains of fixed points of `ν²` is `lovaszComplex G`; the
nontrivial element `-1` of the group `ℤˣ` acts on its realization by `ν`. The vertex type `Vert G`
of the sets in these chains is the type of the vertices of `G` that are not isolated.
-/

public section

open TopComb TopComb.Lovasz AbstractSimplicialComplex

namespace TopologicalMethods

/-- **Theorem 4.2** (p. 1825; L. Lovász): let `G` be a finite graph. If the neighborhood complex
`𝒩(G)` is `(k - 1)`-connected, then `G` is not `(k + 1)`-colorable. -/
theorem theorem_4_2 {V : Type} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (h : ConnGE (Nerve.Poly (neighborhoodPre G)) ((k : ℤ) - 1)) : ¬G.Colorable (k + 1) := by
  classical
  have := Fintype.ofFinite V
  intro hc
  have h1 := (NeighborhoodComplex.natCast_le_chromaticNumber G h).trans hc.chromaticNumber_le
  have h2 : k + 2 ≤ k + 1 := by exact_mod_cast h1
  omega

/-- **Section 4, the neighborhood complex of the Kneser graph** (p. 1825): for `n ≥ 1` the complex
`𝒩(KG_{n,k})` is `(k - 1)`-connected. -/
theorem section_4_neighborhood_kneser {n k : ℕ} (hn : 1 ≤ n) :
    ConnGE (Nerve.Poly (neighborhoodPre (SimpleGraph.kneserGraph (Fin (2 * n + k)) n)))
      ((k : ℤ) - 1) := by
  have h := NeighborhoodComplex.connGE_kneser (n := 2 * n + k) (k := n) hn
  convert h using 1
  push_cast
  ring

section Retract

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Section 4, the map `ν`** (p. 1826): for a set `A` of vertices let `ν(A)` be the set of the
common neighbors. Then `ν` maps `𝒩(G)` into `𝒩(G)`, and (i) `A ⊆ B` implies `ν(A) ⊇ ν(B)`,
(ii) `ν²(A) ⊇ A`. -/
theorem section_4_nu (ν : Finset V → Finset V)
    (hν : ∀ A, ν A = Finset.univ.filter fun v => ∀ a ∈ A, G.Adj v a) :
    (∀ A ∈ neighborhoodPre G, ν A ∈ neighborhoodPre G) ∧ (∀ A B, A ⊆ B → ν B ⊆ ν A) ∧
      ∀ A, A ⊆ ν (ν A) := by
  have hmem : ∀ A v, v ∈ ν A ↔ ∀ a ∈ A, G.Adj v a := fun A v => by simp [hν]
  refine ⟨fun A hA => ?_, fun A B h v hv => (hmem A v).2 fun a ha => (hmem B v).1 hv a (h ha),
    fun A a ha => (hmem _ a).2 fun v hv => ((hmem A v).1 hv a ha).symm⟩
  obtain ⟨⟨a, ha⟩, v, hv⟩ := mem_neighborhoodPre.1 hA
  exact mem_neighborhoodPre.2 ⟨⟨v, (hmem A v).2 fun a ha => (hv a ha).symm⟩, a,
    fun w hw => (hmem A w).1 hw a ha⟩

/-- **Section 4, the retract of the neighborhood complex** (p. 1826): the realization of the complex
of the chains of fixed points of `ν²` is a strong deformation retract of the realization of
`𝒩(G)`. -/
theorem section_4_retract :
    ∃ (i : C((lovaszComplex G).Realization, Nerve.Poly (neighborhoodPre G)))
      (r : C(Nerve.Poly (neighborhoodPre G), (lovaszComplex G).Realization)),
      Topology.IsEmbedding i ∧ Function.LeftInverse r i ∧
        (ContinuousMap.id _).HomotopicRel (i.comp r) (Set.range i) :=
  exists_deformationRetraction_neighborhoodPre G

/-- **Section 4, the antipodality** (p. 1826): `ν` restricts to an involution of the fixed points of
`ν²` that reverses the inclusions. On the realization of the complex of the chains it induces an
involution without fixed points, the action of `-1`: it moves the barycentric coordinate at `A` to
`ν(A)`. -/
theorem section_4_antipodality :
    (∀ A : Closed G, cnClosed (cnClosed A) = A) ∧
      (∀ A B : Closed G, A ≤ B → cnClosed B ≤ cnClosed A) ∧
      (∀ (x : (lovaszComplex G).Realization) (A : Closed G),
        ((-1 : ℤˣ) • x).1 (cnClosed A) = x.1 A) ∧
      (Continuous fun x : (lovaszComplex G).Realization => (-1 : ℤˣ) • x) ∧
      (∀ x : (lovaszComplex G).Realization, (-1 : ℤˣ) • (-1 : ℤˣ) • x = x) ∧
      ∀ x : (lovaszComplex G).Realization, (-1 : ℤˣ) • x ≠ x := by
  refine ⟨cnClosed_involutive, fun A B h => cnClosed_antitone h, fun x A => ?_,
    continuous_const_smul _, fun x => by rw [smul_smul]; simp, fun x h => ?_⟩
  · rw [realizationMulAction_smul_val]
    have h1 : cnClosed A = (-1 : ℤˣ) • A := (closed_neg_one_smul A).symm
    rw [h1]
    exact Finsupp.mapDomain_apply_of_injective (MulAction.injective (-1 : ℤˣ)) _ _
  · exact absurd (isFreeAction_lovaszComplex G h) (by decide)

variable {W : Type*} [Fintype W] [DecidableEq W] (G' : SimpleGraph W) [DecidableRel G'.Adj]

/-- **Section 4, graph maps induce equivariant maps** (p. 1826): if there is a graph map `G → G'`,
then there is a continuous map between the realizations of the complexes of the chains of fixed
points of `ν²` that commutes with the involutions. The functor to the homotopy
classes of equivariant maps is `section_4_walker_functor`. -/
theorem section_4_graph_maps (g : G →g G') :
    ∃ φ : C((lovaszComplex G).Realization, (lovaszComplex G').Realization),
      ∀ x, φ ((-1 : ℤˣ) • x) = (-1 : ℤˣ) • φ x := by
  let ψ := (lovaszRetraction G').comp ((boxEquivariantMap g).comp (lovaszEmbedding G))
  exact ⟨ψ.toContinuousMap, ψ.map_smul' (-1)⟩

end Retract

/-- **Section 4, uniform hypergraphs** (p. 1827; N. Alon, P. Frankl, L. Lovász): let `t` be a power
of a prime and `H` a `t`-uniform hypergraph on a finite set. If the box complex `boxSpace t H` is
`((k + 1)(t - 1) - 1)`-connected, then `H` is not `(k + 1)`-colorable. The box complex takes the
part of the complex `𝒞(H)` of the chapter, which is not defined there. Its simplices are the
families of `t` pairwise disjoint sets of vertices, not all empty, such that every subset of their
union with at most one vertex in each of them is contained in an edge. The number `(k + 1)(t - 1)`
belongs to this complex; the chapter has the number `k(t - 1)` for its complex. -/
theorem section_4_hypergraphs {V : Type} [Fintype V] [DecidableEq V] {t k : ℕ} (ht : IsPrimePow t)
    (H : Set (Finset V)) (hH : ∀ e ∈ H, e.card = t)
    (h : ConnGE (boxSpace t H) (((k + 1 : ℕ) * (t - 1 : ℕ) : ℤ) - 1)) :
    ¬∃ c : V → Fin (k + 1), ∀ e ∈ H, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v := by
  refine not_hypergraphColorable_of_box_connBelow H ht hH (h _ ?_)
  push_cast
  linarith

end TopologicalMethods
