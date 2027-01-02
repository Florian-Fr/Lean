import HananiTutteGenusThree

/-! # Audit: the strong Hanani–Tutte theorem fails in orientable genus three

For each result listed in `README.md`: the statement, restated below and checked against the
declaration by `example`, the output of `#check`, and a guard on the axioms. The definitions that
enter the statements are pinned by `rfl` and `Iff.rfl`. -/

-- Definitions in the statements
#check @HananiTutteGenusThree.Grid.KVertex
#check @HananiTutteGenusThree.Grid.KEdge
#check @HananiTutteGenusThree.Grid.HEdge
#check @HananiTutteGenusThree.Grid.VEdge
#check @HananiTutteGenusThree.Grid.Removed
#check @HananiTutteGenusThree.Grid.Dart
#check @HananiTutteGenusThree.Grid.ends
#check @HananiTutteGenusThree.Grid.port
#check @HananiTutteGenusThree.Grid.centerOf
#check @HananiTutteGenusThree.Grid.tail
#check @HananiTutteGenusThree.Grid.rev
#check @HananiTutteGenusThree.Ribbon.RibbonData
#check @HananiTutteGenusThree.Grid.HasRotationOfGenusLE
#check @HananiTutteGenusThree.Grid.rotationGenus
#check @HananiTutteGenusThree.Grid.KRotationGenus
#check @HananiTutteGenusThree.Grid.graphComplex
#check @HananiTutteGenusThree.Grid.OrientableSurface
#check @HananiTutteGenusThree.Grid.EmbedsInOrientable
#check @HananiTutteGenusThree.Grid.topologicalGenus
#check @HananiTutteGenusThree.Grid.HeffterEdmondsYoungs
#check @HananiTutteGenusThree.Upper.KDrawing
#check @HananiTutteGenusThree.Upper.KIndependent
#check @HananiTutteGenusThree.Upper.KDrawing.IsEmbedding
#check @HananiTutteGenusThree.Upper.KDrawing.IndependentlyEven
#check @HananiTutteGenusThree.Upper.KDrawing.IsProper
#check @HananiTutteGenusThree.Upper.TransversalAt
#check @HananiTutteGenusThree.Upper.kRotation
#check @TopComb.TriangulatedSurfaces.WordSpace
#check @TopComb.TriangulatedSurfaces.SurfaceType.word
#check @TopComb.Nerve.Poly
#check @TopComb.Nerve.generated
#check @HananiTutteGenusThree.Corollary.KkVertex
#check @HananiTutteGenusThree.Corollary.KkEdge
#check @HananiTutteGenusThree.Corollary.KkDart
#check @HananiTutteGenusThree.Corollary.kkEnds
#check @HananiTutteGenusThree.Corollary.kkTail
#check @HananiTutteGenusThree.Corollary.kkRev
#check @HananiTutteGenusThree.Corollary.kkEdge
#check @HananiTutteGenusThree.Corollary.KkIndependent
#check @HananiTutteGenusThree.Corollary.KkDrawing
#check @HananiTutteGenusThree.Corollary.KkDrawing.IsEmbedding
#check @HananiTutteGenusThree.Corollary.KkDrawing.IndependentlyEven
#check @HananiTutteGenusThree.Corollary.KkDrawing.IsProper
#check @HananiTutteGenusThree.Corollary.HasRotationOfGenusLEWith
#check @HananiTutteGenusThree.Corollary.KkRotationGenus
#check @HananiTutteGenusThree.Corollary.KkTopologicalGenus
#check @HananiTutteGenusThree.Corollary.KkZ2Genus
#check @HananiTutteGenusThree.Corollary.BattleHararyKodamaYoungs
#check @HananiTutteGenusThree.Embedding.EmbeddingRotationPrinciple

namespace HananiTutteGenusThree

open Grid Upper Set
open TopComb.Nerve TopComb.TriangulatedSurfaces

/-! ## The graph `K` -/

-- The vertices: the grid points `{0, …, 1000}²` and the three centers `U₀, U₁, U₂`.
example : KVertex = ((Fin 1001 × Fin 1001) ⊕ Fin 3) := rfl

-- The sixteen deleted horizontal edges `{(100, j), (101, j)}` and `{(899, j), (900, j)}`,
-- `480 ≤ j ≤ 487`; a horizontal edge `(x, y)` joins `(x, y)` and `(x + 1, y)`.
example (p : Fin 1000 × Fin 1001) :
    Removed p ↔ ((p.1.val = 100 ∨ p.1.val = 899) ∧ 480 ≤ p.2.val ∧ p.2.val ≤ 487) := Iff.rfl

-- The edges: horizontal grid edges that are not deleted, vertical grid edges, twelve star edges.
example : KEdge =
    ({p : Fin 1000 × Fin 1001 // ¬ Removed p} ⊕ (Fin 1001 × Fin 1000) ⊕ Fin 12) := rfl

-- The ends of the edges.
example (p : {p : Fin 1000 × Fin 1001 // ¬ Removed p}) :
    ends (.inl p) = (.inl (low p.val.1, p.val.2), .inl (high p.val.1, p.val.2)) := rfl
example (p : Fin 1001 × Fin 1000) :
    ends (.inr (.inl p)) = (.inl (p.1, low p.2), .inl (p.1, high p.2)) := rfl
example (s : Fin 12) : ends (.inr (.inr s)) = (.inr (centerOf s), .inl (port s)) := rfl
example (x : Fin 1000) : (low x).val = x.val ∧ (high x).val = x.val + 1 := ⟨rfl, rfl⟩
example (s : Fin 12) : (centerOf s).val = s.val / 4 := rfl

-- The ports: the star edge `4 i + k` joins `U_i` to the port labelled `a_i, b_i, c_i, d_i` for
-- `k = 0, 1, 2, 3`; these are `(101, 486 - i)`, `(101, 483 - i)`, `(899, 481 + i)` and
-- `(899, 484 + i)`.
example : (List.finRange 12).map (fun s => ((port s).1.val, (port s).2.val)) =
    [(101, 486), (101, 483), (899, 481), (899, 484),
     (101, 485), (101, 482), (899, 482), (899, 485),
     (101, 484), (101, 481), (899, 483), (899, 486)] := by decide

-- Darts, their initial vertices and their reversal.
example : Dart = (KEdge × Bool) := rfl
example (d : Dart) : tail d = if d.2 then (ends d.1).2 else (ends d.1).1 := rfl
example (d : Dart) : rev d = (d.1, !d.2) := rfl

/-! ## Rotation systems and the genus -/

example (g : ℕ) : HasRotationOfGenusLE Dart KVertex KEdge rev tail Prod.fst g ↔
    ∃ (F : Type) (_ : DecidableEq F) (_ : Fintype F)
      (R : HananiTutteGenusThree.Ribbon.RibbonData Dart KVertex KEdge F),
      (∀ d, R.rev d = rev d) ∧ (∀ d, R.vertex d = tail d) ∧ (∀ d, R.edge d = d.1) ∧
        2 - 2 * (g : ℤ) ≤ R.surface.eulerChar := Iff.rfl

example : KRotationGenus = ⨅ (g : ℕ) (_ : HasRotationOfGenusLE Dart KVertex KEdge rev tail
    Prod.fst g), (g : ℕ∞) := rfl

example (g : ℕ) : OrientableSurface g = WordSpace (SurfaceType.orientable g).word := rfl

example : graphComplex (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) =
    TopComb.Nerve.generated {s | ∃ d : Dart,
      s = ({Sum.inl (tail d), Sum.inr d.1} : Finset (KVertex ⊕ KEdge))} := rfl

example (g : ℕ) : EmbedsInOrientable (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) g ↔
    ∃ f : Poly (graphComplex (tail : Dart → KVertex) (Prod.fst : Dart → KEdge)) →
      WordSpace (SurfaceType.orientable g).word, Continuous f ∧ Function.Injective f := Iff.rfl

example : topologicalGenus (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) =
    ⨅ (g : ℕ) (_ : EmbedsInOrientable (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) g),
      (g : ℕ∞) := rfl

-- The cited proposition, exactly.
example : HeffterEdmondsYoungs ↔
    ∀ (D V E : Type) [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] [Nonempty V] (rev : D → D) (vertex : D → V) (edge : D → E),
      (∀ d, rev (rev d) = d) → (∀ d, vertex (rev d) ≠ vertex d) →
      (∀ d a, edge a = edge d ↔ a = d ∨ a = rev d) → Function.Surjective edge →
      (∀ v, 2 ≤ Fintype.card {d // vertex d = v}) →
      (∀ x y, Relation.ReflTransGen
        (fun a c => ∃ d, vertex d = a ∧ vertex (rev d) = c) x y) →
      ∀ g : ℕ, EmbedsInOrientable vertex edge g →
        HasRotationOfGenusLE D V E rev vertex edge g :=
  Iff.rfl

/-! ## Drawings -/

-- The fields of a drawing: injective vertex points, closed embedded unit-interval arcs from the
-- first to the second end of each edge, meeting no other vertex point.
example (X : Type) [TopologicalSpace X] (Dr : KDrawing X) :
    Function.Injective Dr.site ∧ (∀ e, Topology.IsClosedEmbedding (Dr.arc e)) ∧
    (∀ e, Dr.arc e 0 = Dr.site (ends e).1) ∧ (∀ e, Dr.arc e 1 = Dr.site (ends e).2) ∧
    (∀ e v t, Dr.arc e t = Dr.site v → v = (ends e).1 ∨ v = (ends e).2) :=
  ⟨Dr.site_injective, Dr.arc_embedding, Dr.arc_zero, Dr.arc_one, Dr.arc_vertex⟩

example (e f : KEdge) : KIndependent e f ↔
    ((ends e).1 ≠ (ends f).1 ∧ (ends e).1 ≠ (ends f).2 ∧ (ends e).2 ≠ (ends f).1 ∧
      (ends e).2 ≠ (ends f).2) := Iff.rfl

example (X : Type) [TopologicalSpace X] (Dr : KDrawing X) : Dr.IsEmbedding ↔
    ∀ e f, e ≠ f → range (Dr.arc e) ∩ range (Dr.arc f) =
      Dr.site '' {v | (v = (ends e).1 ∨ v = (ends e).2) ∧ (v = (ends f).1 ∨ v = (ends f).2)} :=
  Iff.rfl

example (X : Type) [TopologicalSpace X] (Dr : KDrawing X) : Dr.IndependentlyEven ↔
    ∀ e f, KIndependent e f →
      (range (Dr.arc e) ∩ range (Dr.arc f)).Finite ∧
        (range (Dr.arc e) ∩ range (Dr.arc f)).ncard % 2 = 0 := Iff.rfl

example (X : Type) [TopologicalSpace X] (Dr : KDrawing X) : Dr.IsProper ↔
    ∀ e f, e ≠ f → (range (Dr.arc e) ∩ range (Dr.arc f)).Finite ∧
      ∀ x ∈ range (Dr.arc e) ∩ range (Dr.arc f),
        (∃ v, (v = (ends e).1 ∨ v = (ends e).2) ∧ (v = (ends f).1 ∨ v = (ends f).2) ∧
          x = Dr.site v) ∨
        (TransversalAt (range (Dr.arc e)) (range (Dr.arc f)) x ∧
          ∀ g, x ∈ range (Dr.arc g) → g = e ∨ g = f) := Iff.rfl

example {X : Type} [TopologicalSpace X] (A B : Set X) (x : X) : TransversalAt A B x ↔
    ∃ (U : Set X) (_ : IsOpen U) (hx : x ∈ U) (φ : U ≃ₜ Metric.ball (0 : ℝ × ℝ) 1),
      ((φ ⟨x, hx⟩ : ℝ × ℝ) = 0) ∧ (∀ u : U, (u : X) ∈ A ↔ (φ u : ℝ × ℝ).2 = 0) ∧
        (∀ u : U, (u : X) ∈ B ↔ (φ u : ℝ × ℝ).1 = 0) := Iff.rfl

-- The unit ball of `ℝ × ℝ` (max metric) is the open square.
example (p : ℝ × ℝ) : p ∈ Metric.ball (0 : ℝ × ℝ) 1 ↔ |p.1| < 1 ∧ |p.2| < 1 :=
  Upper.Deg4.ball_iff p

-- `kRotation` is a rotation system of `K` itself.
example : (∀ d, kRotation.ribbon.vertex d = tail d) ∧ (∀ d, kRotation.ribbon.rev d = rev d) ∧
    (∀ d, kRotation.ribbon.edge d = d.1) :=
  ⟨kRotation.vertex_eq, kRotation.rev_eq, kRotation.edge_eq⟩

/-! ## The statements, restated -/

-- Theorem 1, assembled: the five parts.
example :
    KRotationGenus = 4 ∧
    (∃ Dr : KDrawing (WordSpace (SurfaceType.orientable 4).word), Dr.IsEmbedding) ∧
    EmbedsInOrientable (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) 4 ∧
    (∃ Dr : KDrawing (WordSpace (SurfaceType.orientable 3).word),
      Dr.IsProper ∧ Dr.IndependentlyEven) ∧
    (HeffterEdmondsYoungs →
      topologicalGenus (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) = 4) :=
  HananiTutteMain

-- Part (1): the rotation-system genus of `K` is four.
example : KRotationGenus = 4 := KRotationGenus_eq_four

-- Part (1), lower bound: every rotation system of `K` has Euler characteristic at most `-6`.
example : ∀ {F : Type} [DecidableEq F] [Fintype F] (R : GridRotation F),
    R.ribbon.surface.eulerChar ≤ -6 :=
  @gridRotation_eulerChar_le

example : 4 ≤ KRotationGenus := four_le_KRotationGenus

-- Part (1), upper bound: the explicit rotation system `kRotation` has genus four.
example :
    kRotation.ribbon.surface.eulerChar = -6 ∧
    Nonempty (Poly kRotation.ribbon.surface ≃ₜ WordSpace (SurfaceType.orientable 4).word) ∧
    Topology.IsClosedEmbedding kRotation.ribbon.graphInclusion :=
  kRotation_genus_four

-- Part (2): an embedding of `K` in the closed orientable surface of genus four.
example : ∃ Dr : KDrawing (WordSpace (SurfaceType.orientable 4).word), Dr.IsEmbedding :=
  K_embedding_genus_four

-- Part (3): the realization of `K` embeds in the closed orientable surface of genus four.
example : EmbedsInOrientable (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) 4 :=
  K_embedsInOrientable_four

-- Part (4): a proper independently even drawing on the closed orientable surface of genus three.
example : ∃ Dr : KDrawing (WordSpace (SurfaceType.orientable 3).word),
    Dr.IsProper ∧ Dr.IndependentlyEven :=
  K_proper_independentlyEven_genus_three

-- Part (5): with the cited proposition, the topological genus of `K` is four.
example (hHEY : HeffterEdmondsYoungs) :
    topologicalGenus (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) = 4 :=
  K_topologicalGenus_eq_four hHEY

example : HeffterEdmondsYoungs → ∀ g : ℕ,
    EmbedsInOrientable (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) g → 4 ≤ g :=
  K_embeds_genus_ge_four

-- Lemma 8, the gluing: the capped surface of the glued rotation system has the exact genus.
example {m k nf : ℕ} (I : InnerData m k nf) :
    ∃ g : ℕ, 2 - 2 * (g : ℤ) = (k : ℤ) + nf - m ∧
      Nonempty (Poly (gluedRibbon I).surface ≃ₜ WordSpace (SurfaceType.orientable g).word) :=
  glued_surface_exact I

example : Nonempty (Poly (gluedRibbon gadgetData).surface ≃ₜ
    WordSpace (SurfaceType.orientable 3).word) :=
  gadgetSurface_genus_three

/-! ## Corollary 2: the disjoint union `K_k` of `k` copies of `K` -/

section Corollary2

open Corollary CorollaryDrawing

-- Vertices, edges and darts of `K_k`, and its maps, copy by copy.
example (k : ℕ) : KkVertex k = (Fin k × KVertex) := rfl
example (k : ℕ) : KkEdge k = (Fin k × KEdge) := rfl
example (k : ℕ) : KkDart k = (Fin k × Dart) := rfl
example (k : ℕ) (e : KkEdge k) : kkEnds e = ((e.1, (ends e.2).1), (e.1, (ends e.2).2)) := rfl
example (k : ℕ) (d : KkDart k) : kkTail d = (d.1, tail d.2) := rfl
example (k : ℕ) (d : KkDart k) : kkRev d = (d.1, rev d.2) := rfl
example (k : ℕ) (d : KkDart k) : kkEdge d = (d.1, d.2.1) := rfl

-- Drawings of `K_k`: the definitions for `K`, with `ends` replaced by `kkEnds`.
example (k : ℕ) (X : Type) [TopologicalSpace X] (Dr : KkDrawing k X) :
    Function.Injective Dr.site ∧ (∀ e, Topology.IsClosedEmbedding (Dr.arc e)) ∧
    (∀ e, Dr.arc e 0 = Dr.site (kkEnds e).1) ∧ (∀ e, Dr.arc e 1 = Dr.site (kkEnds e).2) ∧
    (∀ e v t, Dr.arc e t = Dr.site v → v = (kkEnds e).1 ∨ v = (kkEnds e).2) :=
  ⟨Dr.site_injective, Dr.arc_embedding, Dr.arc_zero, Dr.arc_one, Dr.arc_vertex⟩

example (k : ℕ) (e f : KkEdge k) : KkIndependent e f ↔
    ((kkEnds e).1 ≠ (kkEnds f).1 ∧ (kkEnds e).1 ≠ (kkEnds f).2 ∧
      (kkEnds e).2 ≠ (kkEnds f).1 ∧ (kkEnds e).2 ≠ (kkEnds f).2) := Iff.rfl

example (k : ℕ) (X : Type) [TopologicalSpace X] (Dr : KkDrawing k X) : Dr.IsEmbedding ↔
    ∀ e f, e ≠ f → range (Dr.arc e) ∩ range (Dr.arc f) =
      Dr.site '' {v | (v = (kkEnds e).1 ∨ v = (kkEnds e).2) ∧
        (v = (kkEnds f).1 ∨ v = (kkEnds f).2)} := Iff.rfl

example (k : ℕ) (X : Type) [TopologicalSpace X] (Dr : KkDrawing k X) : Dr.IndependentlyEven ↔
    ∀ e f, KkIndependent e f →
      (range (Dr.arc e) ∩ range (Dr.arc f)).Finite ∧
        (range (Dr.arc e) ∩ range (Dr.arc f)).ncard % 2 = 0 := Iff.rfl

example (k : ℕ) (X : Type) [TopologicalSpace X] (Dr : KkDrawing k X) : Dr.IsProper ↔
    ∀ e f, e ≠ f → (range (Dr.arc e) ∩ range (Dr.arc f)).Finite ∧
      ∀ x ∈ range (Dr.arc e) ∩ range (Dr.arc f),
        (∃ v, (v = (kkEnds e).1 ∨ v = (kkEnds e).2) ∧ (v = (kkEnds f).1 ∨ v = (kkEnds f).2) ∧
          x = Dr.site v) ∨
        (TransversalAt (range (Dr.arc e)) (range (Dr.arc f)) x ∧
          ∀ g, x ∈ range (Dr.arc g) → g = e ∨ g = f) := Iff.rfl

-- The genera of `K_k`. The rotation-system genus counts the `k` components: Euler
-- characteristic at least `2k - 2g`.
example (c : ℕ) (D V E : Type) [DecidableEq D] [DecidableEq V] [DecidableEq E]
    (rev : D → D) (vertex : D → V) (edge : D → E) (g : ℕ) :
    HasRotationOfGenusLEWith c D V E rev vertex edge g ↔
      ∃ (F : Type) (_ : DecidableEq F) (_ : Fintype F)
        (R : HananiTutteGenusThree.Ribbon.RibbonData D V E F),
        (∀ d, R.rev d = rev d) ∧ (∀ d, R.vertex d = vertex d) ∧ (∀ d, R.edge d = edge d) ∧
          2 * (c : ℤ) - 2 * (g : ℤ) ≤ R.surface.eulerChar := Iff.rfl

example (k : ℕ) : KkRotationGenus k = ⨅ (g : ℕ) (_ : HasRotationOfGenusLEWith k (KkDart k)
    (KkVertex k) (KkEdge k) kkRev kkTail kkEdge g), (g : ℕ∞) := rfl

example (k : ℕ) : KkTopologicalGenus k = ⨅ (g : ℕ) (_ : EmbedsInOrientable
    (kkTail : KkDart k → KkVertex k) (kkEdge : KkDart k → KkEdge k) g), (g : ℕ∞) := rfl

example (k : ℕ) : KkZ2Genus k = ⨅ (g : ℕ) (_ : ∃ Dr : KkDrawing k (OrientableSurface g),
    Dr.IsProper ∧ Dr.IndependentlyEven), (g : ℕ∞) := rfl

-- The second cited proposition, exactly: additivity of the genus (Battle, Harary, Kodama,
-- Youngs 1962) in the form used.
example : BattleHararyKodamaYoungs ↔
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D V E : ι → Type) [∀ i, Fintype (D i)]
      [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)] (vertex : ∀ i, D i → V i)
      (edge : ∀ i, D i → E i) (g : ℕ),
      EmbedsInOrientable (fun x : (Σ i, D i) => (⟨x.1, vertex x.1 x.2⟩ : Σ i, V i))
        (fun x : (Σ i, D i) => (⟨x.1, edge x.1 x.2⟩ : Σ i, E i)) g →
      ∑ i, topologicalGenus (vertex i) (edge i) ≤ (g : ℕ∞) := Iff.rfl

-- Corollary 2, assembled.
example (k : ℕ) (hk : 1 ≤ k) :
    KkRotationGenus k = ((4 * k : ℕ) : ℕ∞) ∧
    (∃ Dr : KkDrawing k (WordSpace (SurfaceType.orientable (4 * k)).word), Dr.IsEmbedding) ∧
    EmbedsInOrientable (kkTail : KkDart k → KkVertex k) (kkEdge : KkDart k → KkEdge k)
      (4 * k) ∧
    (∃ Dr : KkDrawing k (WordSpace (SurfaceType.orientable (3 * k)).word),
      Dr.IsProper ∧ Dr.IndependentlyEven) ∧
    KkZ2Genus k ≤ ((3 * k : ℕ) : ℕ∞) ∧
    (HeffterEdmondsYoungs → BattleHararyKodamaYoungs →
      KkTopologicalGenus k = ((4 * k : ℕ) : ℕ∞)) :=
  Corollary.Corollary2 k hk

-- The rotation-system genus of `K_k` is `4k`.
example (k : ℕ) : KkRotationGenus k = ((4 * k : ℕ) : ℕ∞) := KkRotationGenus_eq k

-- An embedding of `K_k` in the closed orientable surface of genus `4k`.
example (k : ℕ) (hk : 1 ≤ k) :
    ∃ Dr : KkDrawing k (WordSpace (SurfaceType.orientable (4 * k)).word), Dr.IsEmbedding :=
  KUnion_embedding k hk

-- A proper independently even drawing of `K_k` on the closed orientable surface of genus `3k`.
example (k : ℕ) (hk : 1 ≤ k) :
    ∃ Dr : KkDrawing k (WordSpace (SurfaceType.orientable (3 * k)).word),
      Dr.IsProper ∧ Dr.IndependentlyEven :=
  KUnion_proper_independentlyEven k hk

-- With the two cited propositions, the topological genus of `K_k` is `4k`.
example (hHEY : HeffterEdmondsYoungs) (hBHKY : BattleHararyKodamaYoungs) (k : ℕ) (hk : 1 ≤ k) :
    KkTopologicalGenus k = ((4 * k : ℕ) : ℕ∞) :=
  KkTopologicalGenus_eq hHEY hBHKY k hk

end Corollary2

/-! ## Without cited input: the embedding–rotation principle -/

section Unconditional

open Corollary CorollaryDrawing _root_.HananiTutteGenusThree.Embedding

-- The embedding–rotation principle: a finite loopless multigraph of minimum degree at least two
-- that embeds in `M_g`, with a surjective vertex colouring by `Fin c` constant along edges, has a
-- rotation system with Euler characteristic at least `2c - 2g`.
example : EmbeddingRotationPrinciple ↔
    ∀ (D V E : Type) [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] (rev : D → D) (vertex : D → V) (edge : D → E),
      (∀ d, rev (rev d) = d) → (∀ d, vertex (rev d) ≠ vertex d) →
      (∀ d a, edge a = edge d ↔ a = d ∨ a = rev d) → Function.Surjective edge →
      (∀ v, 2 ≤ Fintype.card {d // vertex d = v}) →
      ∀ (c : ℕ) (κ : V → Fin c), Function.Surjective κ →
        (∀ d, κ (vertex (rev d)) = κ (vertex d)) →
      ∀ g : ℕ, EmbedsInOrientable vertex edge g →
        HasRotationOfGenusLEWith c D V E rev vertex edge g := Iff.rfl

-- The principle is proved.
example : EmbeddingRotationPrinciple := embeddingRotationPrinciple

-- The formerly cited proposition `HeffterEdmondsYoungs`, pinned above, is proved.
example : HeffterEdmondsYoungs := Embedding.heffterEdmondsYoungs

-- The topological genus of `K` is four, without cited input.
example : topologicalGenus (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) = 4 :=
  Embedding.K_topologicalGenus_eq_four

-- The topological genus of `K_k` is `4k`, without cited input.
example (k : ℕ) (hk : 1 ≤ k) : KkTopologicalGenus k = ((4 * k : ℕ) : ℕ∞) :=
  Embedding.KkTopologicalGenus_eq k hk

-- Theorem 1, all five parts unconditional.
example :
    KRotationGenus = 4 ∧
    (∃ Dr : KDrawing (WordSpace (SurfaceType.orientable 4).word), Dr.IsEmbedding) ∧
    EmbedsInOrientable (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) 4 ∧
    (∃ Dr : KDrawing (WordSpace (SurfaceType.orientable 3).word),
      Dr.IsProper ∧ Dr.IndependentlyEven) ∧
    topologicalGenus (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) = 4 :=
  HananiTutteMain_unconditional

-- Corollary 2, all parts unconditional.
example (k : ℕ) (hk : 1 ≤ k) :
    KkRotationGenus k = ((4 * k : ℕ) : ℕ∞) ∧
    (∃ Dr : KkDrawing k (WordSpace (SurfaceType.orientable (4 * k)).word), Dr.IsEmbedding) ∧
    EmbedsInOrientable (kkTail : KkDart k → KkVertex k) (kkEdge : KkDart k → KkEdge k)
      (4 * k) ∧
    (∃ Dr : KkDrawing k (WordSpace (SurfaceType.orientable (3 * k)).word),
      Dr.IsProper ∧ Dr.IndependentlyEven) ∧
    KkZ2Genus k ≤ ((3 * k : ℕ) : ℕ∞) ∧
    KkTopologicalGenus k = ((4 * k : ℕ) : ℕ∞) :=
  Corollary2_unconditional k hk

end Unconditional

end HananiTutteGenusThree

-- Declarations and transitive axioms

#check @HananiTutteGenusThree.HananiTutteMain
/-- info: 'HananiTutteGenusThree.HananiTutteMain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.HananiTutteMain

#check @HananiTutteGenusThree.KRotationGenus_eq_four
/-- info: 'HananiTutteGenusThree.KRotationGenus_eq_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.KRotationGenus_eq_four

#check @HananiTutteGenusThree.Grid.gridRotation_eulerChar_le
/-- info: 'HananiTutteGenusThree.Grid.gridRotation_eulerChar_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.Grid.gridRotation_eulerChar_le

#check @HananiTutteGenusThree.Grid.four_le_KRotationGenus
/-- info: 'HananiTutteGenusThree.Grid.four_le_KRotationGenus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.Grid.four_le_KRotationGenus

#check @HananiTutteGenusThree.Upper.kRotation_genus_four
/-- info: 'HananiTutteGenusThree.Upper.kRotation_genus_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.Upper.kRotation_genus_four

#check @HananiTutteGenusThree.Upper.K_embedding_genus_four
/-- info: 'HananiTutteGenusThree.Upper.K_embedding_genus_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.Upper.K_embedding_genus_four

#check @HananiTutteGenusThree.Upper.K_embedsInOrientable_four
/-- info: 'HananiTutteGenusThree.Upper.K_embedsInOrientable_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.Upper.K_embedsInOrientable_four

#check @HananiTutteGenusThree.Upper.K_proper_independentlyEven_genus_three
/-- info: 'HananiTutteGenusThree.Upper.K_proper_independentlyEven_genus_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.Upper.K_proper_independentlyEven_genus_three

#check @HananiTutteGenusThree.K_topologicalGenus_eq_four
/-- info: 'HananiTutteGenusThree.K_topologicalGenus_eq_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.K_topologicalGenus_eq_four

#check @HananiTutteGenusThree.Grid.K_embeds_genus_ge_four
/-- info: 'HananiTutteGenusThree.Grid.K_embeds_genus_ge_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.Grid.K_embeds_genus_ge_four

#check @HananiTutteGenusThree.Upper.glued_surface_exact
/-- info: 'HananiTutteGenusThree.Upper.glued_surface_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.Upper.glued_surface_exact

#check @HananiTutteGenusThree.Upper.gadgetSurface_genus_three
/-- info: 'HananiTutteGenusThree.Upper.gadgetSurface_genus_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.Upper.gadgetSurface_genus_three

#check @HananiTutteGenusThree.Grid.combExtraction_nonempty
/-- info: 'HananiTutteGenusThree.Grid.combExtraction_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.Grid.combExtraction_nonempty

#check @HananiTutteGenusThree.Planarization.genusTwoIndependentlyEvenGadget_finite
/-- info: 'HananiTutteGenusThree.Planarization.genusTwoIndependentlyEvenGadget_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.Planarization.genusTwoIndependentlyEvenGadget_finite

#check @HananiTutteGenusThree.Planarization.genusTwoGadgetEvenAwayFromTerminals_finite
/-- info: 'HananiTutteGenusThree.Planarization.genusTwoGadgetEvenAwayFromTerminals_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.Planarization.genusTwoGadgetEvenAwayFromTerminals_finite

#check @HananiTutteGenusThree.Corollary.Corollary2
/-- info: 'HananiTutteGenusThree.Corollary.Corollary2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.Corollary.Corollary2

#check @HananiTutteGenusThree.Corollary.KkRotationGenus_eq
/-- info: 'HananiTutteGenusThree.Corollary.KkRotationGenus_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.Corollary.KkRotationGenus_eq

#check @HananiTutteGenusThree.CorollaryDrawing.KUnion_embedding
/-- info: 'HananiTutteGenusThree.CorollaryDrawing.KUnion_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.CorollaryDrawing.KUnion_embedding

#check @HananiTutteGenusThree.CorollaryDrawing.KUnion_proper_independentlyEven
/-- info: 'HananiTutteGenusThree.CorollaryDrawing.KUnion_proper_independentlyEven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.CorollaryDrawing.KUnion_proper_independentlyEven

#check @HananiTutteGenusThree.Corollary.KkTopologicalGenus_eq
/-- info: 'HananiTutteGenusThree.Corollary.KkTopologicalGenus_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.Corollary.KkTopologicalGenus_eq

#check @HananiTutteGenusThree.Embedding.embeddingRotationPrinciple
/-- info: 'HananiTutteGenusThree.Embedding.embeddingRotationPrinciple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.Embedding.embeddingRotationPrinciple

#check @HananiTutteGenusThree.Embedding.heffterEdmondsYoungs
/-- info: 'HananiTutteGenusThree.Embedding.heffterEdmondsYoungs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.Embedding.heffterEdmondsYoungs

#check @HananiTutteGenusThree.Embedding.K_topologicalGenus_eq_four
/-- info: 'HananiTutteGenusThree.Embedding.K_topologicalGenus_eq_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.Embedding.K_topologicalGenus_eq_four

#check @HananiTutteGenusThree.Embedding.KkTopologicalGenus_eq
/-- info: 'HananiTutteGenusThree.Embedding.KkTopologicalGenus_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.Embedding.KkTopologicalGenus_eq

#check @HananiTutteGenusThree.Embedding.HananiTutteMain_unconditional
/-- info: 'HananiTutteGenusThree.Embedding.HananiTutteMain_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.Embedding.HananiTutteMain_unconditional

#check @HananiTutteGenusThree.Embedding.Corollary2_unconditional
/-- info: 'HananiTutteGenusThree.Embedding.Corollary2_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HananiTutteGenusThree.Embedding.Corollary2_unconditional
