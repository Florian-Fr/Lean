module

public import TopComb.Evasive.EdgeAction
public import TopComb.EvasiveProperties.OrbitSums

/-!
# Orbits on the pairs of vertices and monotone graph properties

J. Kahn, M. Saks, D. Sturtevant, *A topological approach to evasiveness*, Combinatorica 4 (1984).

Let a finite group `G` act on the finite set `V` of vertices, and assume that `G` has a normal
`p`-subgroup with cyclic quotient. The orbits of `G` on the pairs of vertices are given by a
coloring of the pairs. A graph that is invariant under `G` is given by the set `T` of the colors of
its edges (`colorGraph c T`). If a monotone graph property is not evasive, then the sum of
`(-1) ^ |T|` over all `T` such that `colorGraph c T` has the property is `0`
(`sum_colorGraph_eq_zero`). If one orbit consists of one pair, then the same holds for the sum over
all `T` that contain the color of this pair (`sum_colorGraph_link_eq_zero`).

* `colorGraph c T`: the graph whose edges are the pairs with color in `T`;
* `IsOrbitColoring G c r`: the color classes of `c` are the orbits of `G` on the pairs, and `r`
  chooses a pair of each color;
* `mem_of_injective`: a monotone graph property contains with a graph all graphs that have an
  injective homomorphism to it.
-/

@[expose] public section

open Finset TopComb.Smith

namespace TopComb.EvasiveProperties

/-! ### Subgraphs up to isomorphism -/

section Subgraph

variable {V : Type*} [Finite V] {𝒢 : Set (SimpleGraph V)}

/-- A graph property that is closed under the removal of edges contains with a graph `H` every graph
on the same finite set of vertices that has an injective homomorphism to `H`. -/
theorem mem_of_injective (h𝒢 : IsGraphProperty 𝒢) (h : IsLowerSet 𝒢) {G H : SimpleGraph V}
    (f : V → V) (hf : Function.Injective f) (hle : ∀ x y, G.Adj x y → H.Adj (f x) (f y))
    (hH : H ∈ 𝒢) : G ∈ 𝒢 := by
  let σ : Equiv.Perm V := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
  have h1 : H.comap σ ∈ 𝒢 := h𝒢 ⟨(SimpleGraph.Iso.comap σ H).symm⟩ hH
  exact h (fun x y hxy => hle x y hxy) h1

end Subgraph

/-! ### Colorings of the pairs of vertices -/

section Coloring

variable {V κ : Type*}

/-- The graph whose edges are the pairs with color in `T`. -/
def colorGraph (c : V → V → κ) (T : Finset κ) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => c x y ∈ T

instance [DecidableEq V] [DecidableEq κ] (c : V → V → κ) (T : Finset κ) :
    DecidableRel (colorGraph c T).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun x y => c x y ∈ T).Adj)

variable {c : V → V → κ} {S T : Finset κ}

theorem colorGraph_adj {x y : V} :
    (colorGraph c T).Adj x y ↔ x ≠ y ∧ (c x y ∈ T ∨ c y x ∈ T) := Iff.rfl

theorem colorGraph_mono (h : S ⊆ T) : colorGraph c S ≤ colorGraph c T :=
  fun _ _ hxy => ⟨hxy.1, hxy.2.imp (fun h1 => h h1) fun h1 => h h1⟩

@[simp]
theorem colorGraph_empty : colorGraph c ∅ = ⊥ := by
  ext x y
  simp [colorGraph_adj]

@[simp]
theorem colorGraph_univ [Fintype κ] : colorGraph c univ = ⊤ := by
  ext x y
  simp [colorGraph_adj]

/-- Renaming the vertices of the graph of a set of colors. -/
theorem colorGraph_comap {W : Type*} (e : W ≃ V) :
    (colorGraph c T).comap e = colorGraph (fun x y => c (e x) (e y)) T := by
  ext x y
  simp [colorGraph_adj]

/-- The color of a potential edge. -/
def edgeColor (c : V → V → κ) (hc : ∀ x y, c x y = c y x) (e : PotentialEdge V) : κ :=
  Sym2.lift ⟨c, hc⟩ e.1

theorem edgeColor_potentialEdge (hc : ∀ x y, c x y = c y x) {x y : V} (h : x ≠ y) :
    edgeColor c hc (potentialEdge h) = c x y := rfl

theorem graphOfEdges_orbitUnion [DecidableEq κ] [Fintype (PotentialEdge V)]
    (hc : ∀ x y, c x y = c y x) :
    graphOfEdges (orbitUnion (edgeColor c hc) T : Set (PotentialEdge V)) = colorGraph c T := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [← potentialEdge_mem_edgeOracle hxy, edgeOracle_graphOfEdges, mem_coe, mem_orbitUnion,
      edgeColor_potentialEdge, colorGraph_adj, hc y x, or_self]
    exact (and_iff_right hxy).symm

/-- **The coloring of the pairs of vertices by orbits.** The function `c` is symmetric and invariant
under the action of `G`; `r k` is a pair of different vertices with the color `k`, and each pair
`{x, y}` of different vertices is the image of the pair `r (c x y)` under an element of `G`. -/
structure IsOrbitColoring (G : Type*) [Group G] [MulAction G V] (c : V → V → κ) (r : κ → V × V) :
    Prop where
  /-- The coloring is symmetric. -/
  symm : ∀ x y, c x y = c y x
  /-- The coloring is invariant. -/
  smul : ∀ (g : G) (x y : V), c (g • x) (g • y) = c x y
  /-- The chosen vertices are different. -/
  ne : ∀ k, (r k).1 ≠ (r k).2
  /-- The chosen pair for a color has this color. -/
  color : ∀ k, c (r k).1 (r k).2 = k
  /-- Pairs of the same color are in the same orbit. -/
  exists_smul : ∀ x y, x ≠ y → ∃ g : G,
    (g • (r (c x y)).1 = x ∧ g • (r (c x y)).2 = y) ∨
      (g • (r (c x y)).1 = y ∧ g • (r (c x y)).2 = x)

namespace IsOrbitColoring

variable {G : Type*} [Group G] [MulAction G V] {r : κ → V × V}

theorem edgeColor_surjective (h : IsOrbitColoring G c r) :
    Function.Surjective (edgeColor c h.symm) :=
  fun k => ⟨potentialEdge (h.ne k), h.color k⟩

/-- The color classes are the orbits of the potential edges. -/
theorem edgeColor_eq_iff (h : IsOrbitColoring G c r) (x y : PotentialEdge V) :
    edgeColor c h.symm x = edgeColor c h.symm y ↔ ∃ g : G, g • x = y := by
  have key : ∀ x : PotentialEdge V, ∃ g : G,
      g • potentialEdge (h.ne (edgeColor c h.symm x)) = x := by
    rintro ⟨x, hx⟩
    induction x using Sym2.ind with | _ a b => ?_
    obtain ⟨g, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h.exists_smul a b (by simpa using hx)
    · exact ⟨g, Subtype.ext (congrArg₂ (fun u v => s(u, v)) h1 h2)⟩
    · exact ⟨g, Subtype.ext ((congrArg₂ (fun u v => s(u, v)) h1 h2).trans Sym2.eq_swap)⟩
  constructor
  · intro hxy
    obtain ⟨g₁, h₁⟩ := key x
    obtain ⟨g₂, h₂⟩ := key y
    refine ⟨g₂ * g₁⁻¹, ?_⟩
    rw [← h₂, mul_smul, smul_left_cancel_iff, inv_smul_eq_iff, ← h₁]
    simp only [hxy]
  · rintro ⟨g, rfl⟩
    obtain ⟨x, hx⟩ := x
    induction x using Sym2.ind with | _ a b => ?_
    exact (h.smul g a b).symm

end IsOrbitColoring

end Coloring

/-! ### Graph properties that are not evasive -/

section Sums

variable {V κ : Type} [Finite V] [Fintype κ] [DecidableEq κ] {𝒢 : Set (SimpleGraph V)} {G : Type}
  [Group G] [Finite G] [MulAction G V] {p : ℕ} [Fact p.Prime] {c : V → V → κ} {r : κ → V × V}

omit [Finite V] in
private theorem map_mem {G : Type*} [Group G] [MulAction G V] (h𝒢 : IsGraphProperty 𝒢) (g : G)
    (S : Finset (PotentialEdge V))
    (hS : S ∈ {S : Finset (PotentialEdge V) | graphOfEdges (S : Set (PotentialEdge V)) ∈ 𝒢}) :
    S.map ⟨(g • ·), MulAction.injective g⟩ ∈
      {S : Finset (PotentialEdge V) | graphOfEdges (S : Set (PotentialEdge V)) ∈ 𝒢} := by
  have := isGraphProperty_iff_perm.1 h𝒢 (MulAction.toPerm g) _ hS
  rw [Set.mem_ofPred_eq, coe_map]
  rwa [← graphOfEdges_image] at this

open Classical in
/-- **Graphs with many symmetries in properties that are not evasive.** Let `G` be a finite group
with a normal `p`-subgroup `H` such that `G/H` is cyclic, let `G` act on the finite set `V`, and let
the orbits on the pairs of vertices be the color classes of `c`. If a nonempty graph property that
is closed under the removal of edges is not evasive, then the sum of `(-1) ^ |T|` over all sets `T`
of colors such that the graph with the colors in `T` has the property is `0`. -/
theorem sum_colorGraph_eq_zero [Nontrivial V] (h𝒢 : IsGraphProperty 𝒢) (h : IsLowerSet 𝒢)
    (hne : 𝒢.Nonempty) (hev : ¬IsEvasiveGraphProperty 𝒢) (H : Subgroup G) [H.Normal]
    (hH : IsPGroup p H) [IsCyclic (G ⧸ H)] (hc : IsOrbitColoring G c r) :
    ∑ T : Finset κ with colorGraph c T ∈ 𝒢, (-1 : ℤ) ^ T.card = 0 := by
  have := Fintype.ofFinite (PotentialEdge V)
  have := nonempty_potentialEdge (V := V)
  rw [isEvasiveGraphProperty_iff_family] at hev
  have key := sum_orbitUnion_eq_zero (G := G)
    (fun S T hTS hS => h (graphOfEdges_mono (coe_subset.2 hTS)) hS)
    (hne.preimage graphOfEdges_coe_surjective) hev (map_mem h𝒢) H hH hc.edgeColor_surjective
    hc.edgeColor_eq_iff
  simpa only [Set.mem_preimage, graphOfEdges_orbitUnion] using key

open Classical in
/-- **Graphs with many symmetries that contain a fixed edge.** In the situation of
`sum_colorGraph_eq_zero`, let `V` have at least three elements, and let the pair with the color `k`
be fixed by `G`. Then also the sum of `(-1) ^ |T|` over all sets `T` of colors that contain `k` and
such that the graph with the colors in `T` has the property is `0`. -/
theorem sum_colorGraph_link_eq_zero (hV : 2 < Nat.card V) (h𝒢 : IsGraphProperty 𝒢)
    (h : IsLowerSet 𝒢) (hne : 𝒢.Nonempty) (hev : ¬IsEvasiveGraphProperty 𝒢) (H : Subgroup G)
    [H.Normal] (hH : IsPGroup p H) [IsCyclic (G ⧸ H)] (hc : IsOrbitColoring G c r) {k : κ}
    (hk : ∀ x y, x ≠ y → c x y = k → s(x, y) = s((r k).1, (r k).2)) :
    ∑ T : Finset κ with k ∈ T ∧ colorGraph c T ∈ 𝒢, (-1 : ℤ) ^ T.card = 0 := by
  have := Fintype.ofFinite (PotentialEdge V)
  have hcard : 1 < Fintype.card (PotentialEdge V) := by
    rw [← Nat.card_eq_fintype_card, natCard_potentialEdge]
    calc 1 < Nat.choose 3 2 := by decide
      _ ≤ _ := Nat.choose_le_choose 2 hV
  rw [isEvasiveGraphProperty_iff_family] at hev
  have hv : ∀ g : G, g • potentialEdge (hc.ne k) = potentialEdge (hc.ne k) := fun g => by
    refine Subtype.ext (hk _ _ ((MulAction.injective g).ne (hc.ne k)) ?_)
    exact (hc.smul g _ _).trans (hc.color k)
  have : MulAction.IsMultiplyPretransitive (Equiv.Perm V) V 2 :=
    Equiv.Perm.isMultiplyPretransitive V 2
  have key := sum_orbitUnion_link_eq_zero (G := G) (Λ := Equiv.Perm V) hcard
    (fun S T hTS hS => h (graphOfEdges_mono (coe_subset.2 hTS)) hS)
    (hne.preimage graphOfEdges_coe_surjective) hev (map_mem h𝒢) (map_mem h𝒢) H hH
    hc.edgeColor_surjective hc.edgeColor_eq_iff hv
  simpa only [Set.mem_preimage, graphOfEdges_orbitUnion, edgeColor_potentialEdge, hc.color]
    using key

end Sums

end TopComb.EvasiveProperties
