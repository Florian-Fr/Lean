module

public import TopComb.Planar.DrawingExamples

/-!
# Chapter 17, Section 1: Planar graphs

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 17.1.3, pp. 295–297: Euler's formula
(Theorem 17.3), vertices of small valency (Lemma 17.4), the five-colour theorem (Theorem 17.5), and
the statement of the Hadwiger conjecture (Conjecture 17.7).

A graph with loops and multiple edges is given by a map `ends : E → Sym2 V` from the edges to the
unordered pairs of vertices. "Drawn in a plane without self-intersections" is the structure
`TopComb.GraphDrawing`, described in `definition_17_3_drawing`: the edges are arbitrary continuous
arcs, and `V` and `E` may be infinite unless stated otherwise. The set `R(G)` of regions is
`D.regions univ`, described in `definition_17_3_regions`.
-/

@[expose] public section

open Set TopComb unitInterval

namespace CombinatorialAlgebraicTopology

universe u v

variable {V : Type u} {E : Type v} {ends : E → Sym2 V}

/-- **A graph drawn in a plane without self-intersections**, Theorem 17.3 (p. 295): the vertices are
different points `p x` of the plane, and an edge `e` with the ends `x` and `y` is a continuous path
`γ e : [0,1] → ℝ²` from one of the points `p x`, `p y` to the other, injective on the open interval
`(0,1)`, whose values on `(0,1)` are not points of vertices and not interior points of other edges.
A graph with such a drawing is called planar. -/
theorem definition_17_3_drawing : IsPlanar ends ↔
    ∃ (p : V → EuclideanSpace ℝ (Fin 2)) (γ : E → C(I, EuclideanSpace ℝ (Fin 2))),
      Function.Injective p ∧ (∀ e, s(γ e 0, γ e 1) = (ends e).map p) ∧
      (∀ e, InjOn (γ e) (Ioo 0 1)) ∧ (∀ e, ∀ t ∈ Ioo (0 : I) 1, ∀ x, γ e t ≠ p x) ∧
      ∀ e e', e ≠ e' → ∀ t ∈ Ioo (0 : I) 1, ∀ t' ∈ Ioo (0 : I) 1, γ e t ≠ γ e' t' :=
  ⟨fun ⟨D⟩ => ⟨D.point, D.arc, D.point_injective, D.arc_ends, D.arc_injOn, D.arc_ne_point,
    D.arc_ne_arc⟩, fun ⟨p, γ, h₁, h₂, h₃, h₄, h₅⟩ => ⟨⟨p, γ, h₁, h₂, h₃, h₄, h₅⟩⟩⟩

/-- **The regions into which the plane is divided**, Theorem 17.3 (p. 295): the connected components
of the complement of the points of all vertices and edges, the unbounded component included. -/
theorem definition_17_3_regions (D : GraphDrawing ends (EuclideanSpace ℝ (Fin 2)))
    (R : Set (EuclideanSpace ℝ (Fin 2))) :
    R ∈ D.regions univ ↔ ∃ z ∈ (range D.point ∪ ⋃ e, range (D.arc e))ᶜ,
      R = connectedComponentIn (range D.point ∪ ⋃ e, range (D.arc e))ᶜ z := by
  have h : D.support univ = range D.point ∪ ⋃ e, range (D.arc e) := by
    simp [GraphDrawing.support]
  rw [← h]
  exact ⟨fun ⟨z, hz, hR⟩ => ⟨z, hz, hR.symm⟩, fun ⟨z, hz, hR⟩ => ⟨z, hz, hR.symm⟩⟩

/-- **Theorem 17.3** (Euler's formula, p. 295). Let `G` be a nonempty finite connected graph, loops
and multiple edges allowed, drawn in a plane without self-intersections. Then the set `R(G)` of
regions is finite, and `|V(G)| + |R(G)| - |E(G)| = 2`, the formula (17.1). -/
theorem theorem_17_3 [Finite V] [Finite E] (D : GraphDrawing ends (EuclideanSpace ℝ (Fin 2)))
    (hG : (edgeGraph ends univ).Connected) :
    (D.regions univ).Finite ∧
      (Nat.card V : ℤ) + (D.regions univ).ncard - Nat.card E = 2 := by
  obtain ⟨h₁, h₂⟩ := D.ncard_regions_of_connected euclideanPlaneHomeomorph hG
  exact ⟨h₁, by lia⟩

/-- **The formula (17.1) without the assumption of connectedness**: for a finite graph `G` with `c`
connected components, drawn in a plane without self-intersections,
`|V(G)| + |R(G)| - |E(G)| = c + 1`. -/
theorem theorem_17_3_components [Finite V] [Finite E]
    (D : GraphDrawing ends (EuclideanSpace ℝ (Fin 2))) :
    (D.regions univ).Finite ∧ (Nat.card V : ℤ) + (D.regions univ).ncard - Nat.card E =
      Nat.card (edgeGraph ends univ).ConnectedComponent + 1 := by
  obtain ⟨h₁, h₂⟩ := D.ncard_regions euclideanPlaneHomeomorph (S := univ) (toFinite _)
  rw [ncard_univ] at h₂
  exact ⟨h₁, by lia⟩

/-- **The trees in the proof of Theorem 17.3** (p. 295): `|R(G)| = 1` for a finite tree `G`. -/
theorem theorem_17_3_tree [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    (D : GraphDrawing (Subtype.val : G.edgeSet → Sym2 V) (EuclideanSpace ℝ (Fin 2))) :
    (D.regions univ).ncard = 1 :=
  D.ncard_regions_isTree euclideanPlaneHomeomorph hG

/-- **The double counting in the proof of Lemma 17.4** (p. 296). Let a finite simple graph be drawn
in a plane without self-intersections. An edge borders a region if the region has an interior point
of the edge in its closure. Every edge borders at most two regions. If there are two regions or
more, every region is bordered by at least three edges. If there are two edges or more, then
`2 |E(G)| ≥ 3 |R(G)|`. -/
theorem lemma_17_4_double_counting [Finite V] {G : SimpleGraph V}
    (D : GraphDrawing (Subtype.val : G.edgeSet → Sym2 V) (EuclideanSpace ℝ (Fin 2))) :
    (∀ e, {R ∈ D.regions univ | D.Borders e R}.ncard ≤ 2) ∧
    (2 ≤ (D.regions univ).ncard → ∀ R ∈ D.regions univ, 3 ≤ {e | D.Borders e R}.ncard) ∧
    (2 ≤ G.edgeSet.ncard → 3 * (D.regions univ).ncard ≤ 2 * G.edgeSet.ncard) :=
  ⟨fun e => D.ncard_borders_le_two euclideanPlaneHomeomorph (toFinite _) (mem_univ e),
    fun h => (D.three_le_ncard_borders euclideanPlaneHomeomorph h).1,
    D.three_mul_ncard_regions_le euclideanPlaneHomeomorph⟩

/-- **The inequality in the proof of Lemma 17.4** (p. 296): a finite planar simple graph with at
least three vertices satisfies `|E(G)| ≤ 3 |V(G)| - 6`. -/
theorem lemma_17_4_edges [Finite V] {G : SimpleGraph V} (hG : IsPlanarGraph G)
    (hV : 3 ≤ Nat.card V) : G.edgeSet.ncard + 6 ≤ 3 * Nat.card V :=
  hG.ncard_edgeSet_add_six_le hV

/-- **Lemma 17.4** (p. 295). A nonempty finite planar simple graph has a vertex with valency at
most 5. -/
theorem lemma_17_4 [Finite V] [Nonempty V] {G : SimpleGraph V} (hG : IsPlanarGraph G) :
    ∃ x, (G.neighborSet x).ncard ≤ 5 :=
  hG.exists_neighborSet_le_five

/-- **Theorem 17.5** (the five-colour theorem, p. 296). Every loopless planar graph is
five-colourable: there is a map `c` from the vertices to a set of five colours with `c x ≠ c y` for
every edge with the ends `x` and `y`. Multiple edges are allowed, and the graph may be infinite. -/
theorem theorem_17_5 (hG : IsPlanar ends) (hl : ∀ e, ¬ (ends e).IsDiag) :
    ∃ c : V → Fin 5, ∀ e x y, ends e = s(x, y) → c x ≠ c y :=
  hG.exists_coloring_five hl

/-- **Theorem 17.5** (p. 296) for a planar simple graph, finite or infinite: `χ(G) ≤ 5`. -/
theorem theorem_17_5_simple {G : SimpleGraph V} (hG : IsPlanarGraph G) : G.chromaticNumber ≤ 5 :=
  hG.colorable_five.chromaticNumber_le

/-- **Examples** for the notion of a planar graph: the graph with one vertex and one loop has a
drawing, simple graphs with at most four vertices are planar, among them a single vertex, the
triangle and `K₄`; the graphs `K₅` and `K_{3,3}` are not planar. -/
theorem definition_17_3_examples :
    IsPlanar (fun _ : Unit => s((), ())) ∧
    (∀ (W : Type u) [Finite W] (G : SimpleGraph W), Nat.card W ≤ 4 → IsPlanarGraph G) ∧
    ¬ IsPlanarGraph (⊤ : SimpleGraph (Fin 5)) ∧
    ¬ IsPlanarGraph (completeBipartiteGraph (Fin 3) (Fin 3)) :=
  ⟨loopDrawing.isPlanar, fun _ _ G h => .of_card_le_four h G, not_isPlanarGraph_completeGraph_five,
    not_isPlanarGraph_completeBipartite⟩

/-! ### The Hadwiger conjecture -/

/-- **Conjecture 17.7** (the Hadwiger conjecture, p. 297), as a statement; it is not proved here.
For every positive integer `t`, a finite simple graph without the minor `K_{t+1}` has a
vertex-colouring with `t` colours. Minors are described by branch sets, see `TopComb.IsMinorOf`. -/
def conjecture_17_7 : Prop :=
  ∀ (V : Type u) [Finite V] (G : SimpleGraph V) (t : ℕ), 0 < t →
    ¬ IsMinorOf (⊤ : SimpleGraph (Fin (t + 1))) G → G.Colorable t

/-- **The second form of Conjecture 17.7** (p. 297): it is equivalent to the statement that every
finite graph `G` has the complete graph with `χ(G)` vertices as a minor. -/
theorem conjecture_17_7_iff : conjecture_17_7.{u} ↔
    ∀ (V : Type u) [Finite V] (G : SimpleGraph V) (n : ℕ), G.chromaticNumber = n →
      IsMinorOf (⊤ : SimpleGraph (Fin n)) G := by
  constructor
  · intro h V _ G n hn
    by_contra hm
    have hcol (k : ℕ) (hk : G.Colorable k) : n ≤ k := by
      exact_mod_cast hn ▸ hk.chromaticNumber_le
    rcases n with _ | _ | t
    · exact hm ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    · have : Nonempty V := by
        by_contra hV
        rw [not_nonempty_iff] at hV
        have := hcol 0 ⟨SimpleGraph.Coloring.mk (fun v => hV.elim v) fun {v} => hV.elim v⟩
        lia
      obtain ⟨v⟩ := this
      have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      exact hm ((isMinorOf_refl G).of_injective (fun _ => v)
        (Function.injective_of_subsingleton _) fun i j hij => (hij (Subsingleton.elim i j)).elim)
    · have := hcol _ (h V G (t + 1) (Nat.succ_pos t) hm)
      lia
  · intro h V _ G t ht hm
    have := Fintype.ofFinite V
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1
      (SimpleGraph.chromaticNumber_ne_top_iff_exists.2 ⟨_, G.colorable_of_fintype⟩)
    refine (SimpleGraph.chromaticNumber_le_iff_colorable.1 hn.symm.le).mono ?_
    by_contra! hlt
    exact hm ((h V G n hn.symm).of_injective (Fin.castLE hlt) (Fin.castLE_injective hlt)
      fun i j hij => (Fin.castLE_injective hlt).ne hij)

/-- **The cases `χ(G) ≤ 2` of Conjecture 17.7** (p. 297): `K₁` is a minor of every nonempty graph,
and `K₂` is a minor of every graph that contains an edge. -/
theorem conjecture_17_7_one_two (G : SimpleGraph V) :
    (Nonempty V → IsMinorOf (⊤ : SimpleGraph (Fin 1)) G) ∧
      ∀ x y, G.Adj x y → IsMinorOf (⊤ : SimpleGraph (Fin 2)) G := by
  refine ⟨fun ⟨v⟩ => (isMinorOf_refl G).of_injective (fun _ => v)
    (Function.injective_of_subsingleton _) fun i j hij => (hij (Subsingleton.elim i j)).elim,
    fun x y h => (isMinorOf_refl G).of_injective ![x, y] ?_ ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    exacts [rfl, (h.ne hij).elim, (h.ne hij.symm).elim, rfl]
  · intro i j hij
    fin_cases i <;> fin_cases j
    exacts [(hij rfl).elim, h, h.symm, (hij rfl).elim]

end CombinatorialAlgebraicTopology
