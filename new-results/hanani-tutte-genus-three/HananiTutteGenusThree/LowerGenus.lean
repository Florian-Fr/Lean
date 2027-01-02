import HananiTutteGenusThree.LowerBound

/-!
# Orientable genus of K: combinatorial statement and the cited topological bridge

A finite loopless multigraph is described by its darts `D`, a fixed-point-free reversal, the
vertex at which each dart starts and the edge containing it. A *rotation system* of such a graph
is a `RibbonData` structure with these incidences; its capped ribbon surface is a closed
orientable triangulated surface. The *combinatorial orientable genus* of the graph is the least
`g` for which some rotation system has capped Euler characteristic at least `2 - 2g`
(it is `⊤` if the graph has no rotation system in this sense).

We prove that the combinatorial orientable genus of K is at least four, unconditionally.

For the topological genus we do not formalize the passage from an arbitrary embedding to a
rotation system. We state it as a single cited proposition, `HeffterEdmondsYoungs`, and derive
from it that K does not embed in the closed orientable surface of genus three.
-/

namespace HananiTutteGenusThree.Grid

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open HananiTutteGenusThree.Ribbon
open TopComb.TriangulatedSurfaces

set_option linter.unusedSectionVars false

/-! ### Rotation systems and the combinatorial genus -/

/-- The graph with darts `D`, reversal `rev`, initial vertices `vertex` and edges `edge` has a
rotation system whose capped ribbon surface has Euler characteristic at least `2 - 2g`, that is,
genus at most `g`. -/
def HasRotationOfGenusLE (D V E : Type) [DecidableEq D] [DecidableEq V] [DecidableEq E]
    (rev : D → D) (vertex : D → V) (edge : D → E) (g : ℕ) : Prop :=
  ∃ (F : Type) (_ : DecidableEq F) (_ : Fintype F) (R : RibbonData D V E F),
    (∀ d, R.rev d = rev d) ∧ (∀ d, R.vertex d = vertex d) ∧ (∀ d, R.edge d = edge d) ∧
      2 - 2 * (g : ℤ) ≤ R.surface.eulerChar

/-- The combinatorial orientable genus: the least genus of the capped ribbon surface of a
rotation system. -/
noncomputable def rotationGenus (D V E : Type) [DecidableEq D] [DecidableEq V] [DecidableEq E]
    (rev : D → D) (vertex : D → V) (edge : D → E) : ℕ∞ :=
  ⨅ (g : ℕ) (_ : HasRotationOfGenusLE D V E rev vertex edge g), (g : ℕ∞)

/-- The combinatorial orientable genus of the explicit graph K. -/
noncomputable def KRotationGenus : ℕ∞ := rotationGenus Dart KVertex KEdge rev tail Prod.fst

/-- A rotation system of K in the sense of `HasRotationOfGenusLE` is a `GridRotation`. -/
theorem K_rotation_genus_le_imp (g : ℕ) (h : HasRotationOfGenusLE Dart KVertex KEdge rev tail
    Prod.fst g) : 4 ≤ g := by
  obtain ⟨F, hF1, hF2, R, hrev, hvert, hedge, hχ⟩ := h
  let G : GridRotation F := ⟨R, hvert, hrev, hedge⟩
  have hle := gridRotation_eulerChar_le G
  change 2 - 2 * (g : ℤ) ≤ G.ribbon.surface.eulerChar at hχ
  omega

/-- **The combinatorial orientable genus of K is at least four.** -/
theorem four_le_KRotationGenus : 4 ≤ KRotationGenus := by
  unfold KRotationGenus rotationGenus
  refine le_iInf₂ fun g hg => ?_
  exact_mod_cast K_rotation_genus_le_imp g hg

/-! ### Topological embeddings -/

/-- The topological realization of a graph: its barycentric subdivision, the simplicial complex
on vertices and edges with a segment from each edge to each of its end vertices. -/
def graphComplex {D V E : Type} [DecidableEq V] [DecidableEq E] (vertex : D → V)
    (edge : D → E) : PreAbstractSimplicialComplex (V ⊕ E) :=
  TopComb.Nerve.generated
    {s | ∃ d, s = ({Sum.inl (vertex d), Sum.inr (edge d)} : Finset (V ⊕ E))}

/-- The closed orientable surface of genus `g`, as the polygon with the normal-form word. -/
abbrev OrientableSurface (g : ℕ) : Type := WordSpace (SurfaceType.orientable g).word

/-- The graph embeds topologically in the closed orientable surface of genus `g`. -/
def EmbedsInOrientable {D V E : Type} [DecidableEq V] [DecidableEq E] (vertex : D → V)
    (edge : D → E) (g : ℕ) : Prop :=
  ∃ f : TopComb.Nerve.Poly (graphComplex vertex edge) → OrientableSurface g,
    Continuous f ∧ Function.Injective f

/-- The topological orientable genus of a graph. -/
noncomputable def topologicalGenus {D V E : Type} [DecidableEq V] [DecidableEq E]
    (vertex : D → V) (edge : D → E) : ℕ∞ :=
  ⨅ (g : ℕ) (_ : EmbedsInOrientable vertex edge g), (g : ℕ∞)

/-- **The Heffter–Edmonds–Ringel rotation principle together with Youngs' theorem.**

Let `G` be a finite nonempty connected loopless multigraph, given by darts, a fixed-point-free
reversal, initial vertices and edges, in which every vertex has degree at least two. If `G`
embeds in the closed orientable surface of genus `g`, then `G` has a rotation system whose
capped ribbon surface has genus at most `g`.

Proof sketch from the literature. A topological embedding of a finite graph in a surface is
tame, so it may be taken piecewise linear (Epstein, *Curves on 2-manifolds and isotopies*, Acta
Math. 115 (1966)). Youngs (*Minimal imbeddings and the genus of a graph*, J. Math. Mech. 12
(1963) 303–315) shows that a connected graph embedded in a surface of genus `g` has a cellular
embedding in an orientable surface of genus at most `g`: cut the surface along non-contractible
curves in faces that are not disks and cap the resulting boundary circles. By the rotation
principle of Heffter (1891) and Edmonds (*A combinatorial representation for polyhedral
surfaces*, Notices Amer. Math. Soc. 7 (1960) 646), a cellular embedding in an orientable surface
is determined by the cyclic orders of the darts at the vertices, and its faces are the orbits of
the face permutation, so the surface is the capped ribbon surface of that rotation system. See
Mohar–Thomassen, *Graphs on Surfaces* (2001), Chapter 3, and Gross–Tucker, *Topological Graph
Theory* (1987), Chapter 3.

This proposition is stated here and used as an explicit hypothesis in this module and its
conditional consequences. It is proved in Lean in the modules `Embedding*`
(`Embedding.heffterEdmondsYoungs`). -/
def HeffterEdmondsYoungs : Prop :=
  ∀ (D V E : Type) [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [Nonempty V] (rev : D → D) (vertex : D → V) (edge : D → E),
    (∀ d, rev (rev d) = d) → (∀ d, vertex (rev d) ≠ vertex d) →
    (∀ d a, edge a = edge d ↔ a = d ∨ a = rev d) → Function.Surjective edge →
    (∀ v, 2 ≤ Fintype.card {d // vertex d = v}) →
    (∀ x y, Relation.ReflTransGen (fun a c => ∃ d, vertex d = a ∧ vertex (rev d) = c) x y) →
    ∀ g : ℕ, EmbedsInOrientable vertex edge g → HasRotationOfGenusLE D V E rev vertex edge g

/-! ### The graph K satisfies the hypotheses -/

theorem K_rev_rev (d : Dart) : rev (rev d) = d := rev_rev d

theorem K_tail_rev_ne (d : Dart) : tail (rev d) ≠ tail d := by
  intro h
  exact tail_ne_head d (by rw [head, h])

theorem K_edge_fibre (d a : Dart) : a.1 = d.1 ↔ a = d ∨ a = rev d := by
  constructor
  · intro h
    exact dart_eq_or_rev h.symm
  · rintro (rfl | rfl) <;> rfl

theorem K_edge_surj : Function.Surjective (Prod.fst : Dart → KEdge) :=
  fun e => ⟨(e, false), rfl⟩

/-- Every vertex of K has two distinct darts. -/
theorem K_two_darts (v : KVertex) : ∃ d d' : Dart, d ≠ d' ∧ tail d = v ∧ tail d' = v := by
  rcases v with ⟨x, y⟩ | i
  · by_cases hy0 : y.val = 0
    · refine ⟨upDart (x, y) (by show y.val < 1000; omega), ?_⟩
      by_cases hx : x.val < 1000
      · refine ⟨((.inl ⟨(⟨x.val, hx⟩, y), by simp only [Removed]; omega⟩), false), ?_,
          up_tail _ _, ?_⟩
        · intro h
          have := congrArg (fun d : Dart => d.1) h
          simp [upDart] at this
        · simp [tail, ends, low]
      · refine ⟨((.inl ⟨(⟨999, by omega⟩, y), by simp only [Removed]; omega⟩), true), ?_,
          up_tail _ _,
          ?_⟩
        · intro h
          have := congrArg (fun d : Dart => d.1) h
          simp [upDart] at this
        · simp only [tail, ends, high, ite_true]
          congr 1
          exact Prod.ext (Fin.ext (by
            first | (show 999 + 1 = x.val; omega) | (show x.val = 999 + 1; omega))) rfl
    · by_cases hy1 : y.val = 1000
      · refine ⟨downDart (x, y) (by show 0 < y.val; omega), ?_⟩
        by_cases hx : x.val < 1000
        · refine ⟨((.inl ⟨(⟨x.val, hx⟩, y), by simp only [Removed]; omega⟩), false), ?_,
            down_tail _ _, ?_⟩
          · intro h
            have := congrArg (fun d : Dart => d.1) h
            simp [downDart] at this
          · simp [tail, ends, low]
        · refine ⟨((.inl ⟨(⟨999, by omega⟩, y), by simp only [Removed]; omega⟩), true),
            ?_,
            down_tail _ _, ?_⟩
          · intro h
            have := congrArg (fun d : Dart => d.1) h
            simp [downDart] at this
          · simp only [tail, ends, high, ite_true]
            congr 1
            exact Prod.ext (Fin.ext (by
            first | (show 999 + 1 = x.val; omega) | (show x.val = 999 + 1; omega))) rfl
      · refine ⟨upDart (x, y) (by show y.val < 1000; omega),
          downDart (x, y) (by show 0 < y.val; omega), ?_, up_tail _ _,
          down_tail _ _⟩
        intro h
        have := congrArg (fun d : Dart => d.2) h
        simp [upDart, downDart] at this
  · refine ⟨starDart ⟨4 * i.val, by omega⟩, starDart ⟨4 * i.val + 1, by omega⟩, ?_, ?_,
      ?_⟩
    · intro h
      have := congrArg Fin.val (starDart_injective h)
      simp at this
    · change Sum.inr (centerOf _) = _
      congr 1
      apply Fin.ext
      simp [centerOf]
    · change Sum.inr (centerOf _) = _
      congr 1
      apply Fin.ext
      simp [centerOf]
      omega

theorem K_min_degree (v : KVertex) : 2 ≤ Fintype.card {d : Dart // tail d = v} := by
  obtain ⟨d, d', hne, h1, h2⟩ := K_two_darts v
  have := (Fintype.one_lt_card_iff (α := {d : Dart // tail d = v})).2
    ⟨⟨d, h1⟩, ⟨d', h2⟩, fun h => hne (congrArg Subtype.val h)⟩
  omega

theorem K_connected (x y : KVertex) :
    Relation.ReflTransGen (fun a c => ∃ d, tail d = a ∧ tail (rev d) = c) x y := by
  have h := KGraph_connected.preconnected x y
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  refine Relation.ReflTransGen.mono ?_ x y h
  intro a c hac
  obtain ⟨d, hd1, hd2⟩ := hac
  exact ⟨d, hd1, hd2⟩

/-- **Topological lower bound, from the cited rotation principle.** If the explicit graph K
embeds in the closed orientable surface of genus `g`, then `g ≥ 4`. -/
theorem K_embeds_genus_ge_four (hHEY : HeffterEdmondsYoungs) (g : ℕ)
    (h : EmbedsInOrientable (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) g) : 4 ≤ g :=
  K_rotation_genus_le_imp g (hHEY Dart KVertex KEdge rev tail Prod.fst K_rev_rev
    K_tail_rev_ne K_edge_fibre K_edge_surj K_min_degree K_connected g h)

/-- **The topological orientable genus of K is at least four**, assuming the cited rotation
principle. -/
theorem four_le_K_topologicalGenus (hHEY : HeffterEdmondsYoungs) :
    4 ≤ topologicalGenus (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) := by
  unfold topologicalGenus
  refine le_iInf₂ fun g hg => ?_
  exact_mod_cast K_embeds_genus_ge_four hHEY g hg

end HananiTutteGenusThree.Grid
