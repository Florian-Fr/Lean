import HananiTutteGenusThree.CorollaryDrawingMain

/-!
# Audit of the drawings of `K_k` (upper half of Corollary 2)

Statement pins (each main theorem restated verbatim and proved by the original name), pins of
the definitions entering the statements, and `#print axioms` guards.
-/

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Ribbon HananiTutteGenusThree.Upper
open HananiTutteGenusThree.Corollary HananiTutteGenusThree.CorollaryDrawing
open TopComb.Nerve TopComb.TriangulatedSurfaces Set

/-! ## Definitions entering the statements -/

example (k : Nat) (e : KkEdge k) :
    kkEnds e = ((e.1,(ends e.2).1),(e.1,(ends e.2).2)) := rfl

example (k : Nat) (e f : KkEdge k) : KkIndependent e f ↔
    ((kkEnds e).1≠(kkEnds f).1 ∧ (kkEnds e).1≠(kkEnds f).2 ∧ (kkEnds e).2≠(kkEnds f).1 ∧
      (kkEnds e).2≠(kkEnds f).2) := Iff.rfl

example (k : Nat) (X : Type) [TopologicalSpace X] (Dr : KkDrawing k X) :
    Dr.IndependentlyEven ↔ ∀ e f, KkIndependent e f →
      (range (Dr.arc e) ∩ range (Dr.arc f)).Finite ∧
        (range (Dr.arc e) ∩ range (Dr.arc f)).ncard % 2 = 0 := Iff.rfl

example (k : Nat) (X : Type) [TopologicalSpace X] (Dr : KkDrawing k X) :
    Dr.IsProper ↔ ∀ e f, e ≠ f → (range (Dr.arc e) ∩ range (Dr.arc f)).Finite ∧
      ∀ x ∈ range (Dr.arc e) ∩ range (Dr.arc f),
        (∃ v, (v = (kkEnds e).1 ∨ v = (kkEnds e).2) ∧ (v = (kkEnds f).1 ∨ v = (kkEnds f).2) ∧
          x = Dr.site v) ∨
        (TransversalAt (range (Dr.arc e)) (range (Dr.arc f)) x ∧
          ∀ g, x ∈ range (Dr.arc g) → g = e ∨ g = f) := Iff.rfl

example (k : Nat) (X : Type) [TopologicalSpace X] (Dr : KkDrawing k X) :
    Dr.IsEmbedding ↔ ∀ e f, e ≠ f → range (Dr.arc e) ∩ range (Dr.arc f) =
      Dr.site '' {v | (v = (kkEnds e).1 ∨ v = (kkEnds e).2) ∧
        (v = (kkEnds f).1 ∨ v = (kkEnds f).2)} := Iff.rfl

/-- The fields of a drawing of `K_k`: injective vertex points, closed embedded unit-interval
arcs from the first to the second end of each edge, meeting no other vertex point. -/
example (k : Nat) (X : Type) [TopologicalSpace X] (Dr : KkDrawing k X) :
    Function.Injective Dr.site ∧ (∀ e, Topology.IsClosedEmbedding (Dr.arc e)) ∧
    (∀ e, Dr.arc e 0 = Dr.site (kkEnds e).1) ∧ (∀ e, Dr.arc e 1 = Dr.site (kkEnds e).2) ∧
    (∀ e v t, Dr.arc e t = Dr.site v → v = (kkEnds e).1 ∨ v = (kkEnds e).2) :=
  ⟨Dr.site_injective,Dr.arc_embedding,Dr.arc_zero,Dr.arc_one,Dr.arc_vertex⟩

/-- `TransversalAt`: an open neighbourhood homeomorphic to the open square, sending the point to
the origin and the two sets to the two axes. -/
example (X : Type) [TopologicalSpace X] (A B : Set X) (x : X) : TransversalAt A B x ↔
    ∃ (U : Set X) (_ : IsOpen U) (hx : x ∈ U) (φ : U ≃ₜ Metric.ball (0 : ℝ × ℝ) 1),
      ((φ ⟨x,hx⟩ : ℝ × ℝ) = 0) ∧ (∀ u : U, (u : X) ∈ A ↔ (φ u : ℝ × ℝ).2 = 0) ∧
        (∀ u : U, (u : X) ∈ B ↔ (φ u : ℝ × ℝ).1 = 0) := Iff.rfl

/-- The bridged rotation system consists of `n+1` copies of the darts, vertices and edges of
`R`, plus `n+1` bridges; copy darts keep their vertex, edge and reversal. -/
example {D V E F : Type} [DecidableEq D] [DecidableEq V] [DecidableEq E] [DecidableEq F]
    [Fintype D] [Fintype V] [Fintype E] [Fintype F] (R : RibbonData D V E F) (n : Nat) (a : D)
    (j : Fin (n+1)) (d : D) :
    (bridged R n a).vertex (.inl (j,d)) = (j,R.vertex d) ∧
    (bridged R n a).rev (.inl (j,d)) = .inl (j,R.rev d) ∧
    (bridged R n a).edge (.inl (j,d)) = .inl (j,R.edge d) ∧
    (bridged R n a).vertex (.inr (j,false)) = (j,R.vertex a) ∧
    (bridged R n a).vertex (.inr (j,true)) = (j+1,R.vertex (R.rev (R.next a))) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-! ## Statement pins -/

theorem pinKUnionProper : ∀ k : Nat, 1 ≤ k →
    ∃ Dr : KkDrawing k (WordSpace (SurfaceType.orientable (3*k)).word),
      Dr.IsProper ∧ Dr.IndependentlyEven :=
  KUnion_proper_independentlyEven

theorem pinKUnionEmbedding : ∀ k : Nat, 1 ≤ k →
    ∃ Dr : KkDrawing k (WordSpace (SurfaceType.orientable (4*k)).word), Dr.IsEmbedding :=
  KUnion_embedding

theorem pinBridgedHomeomorph {D V E F : Type} [DecidableEq D] [DecidableEq V] [DecidableEq E]
    [DecidableEq F] [Fintype D] [Fintype V] [Fintype E] [Fintype F]
    (R : RibbonData D V E F) (n : Nat) (a : D)
    (hc : ∀ x y : V, Relation.ReflTransGen
      (fun u w => ∃ d, R.vertex d = u ∧ R.vertex (R.rev d) = w) x y)
    (g : Nat) (he : R.surface.eulerChar = 2 - 2*(g:Int)) :
    Nonempty (Poly (bridged R n a).surface ≃ₜ
      WordSpace (SurfaceType.orientable ((n+1)*g)).word) :=
  bridged_homeomorph R n a hc g he

theorem pinBridgedEuler {D V E F : Type} [DecidableEq D] [DecidableEq V] [DecidableEq E]
    [DecidableEq F] [Fintype D] [Fintype V] [Fintype E] [Fintype F]
    (R : RibbonData D V E F) (n : Nat) (a : D) :
    (bridged R n a).surface.eulerChar = (n+1) * R.surface.eulerChar - 2*n :=
  bridged_euler R n a

/-! ## Axioms -/

/-- info: 'pinKUnionProper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pinKUnionProper

/-- info: 'pinKUnionEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pinKUnionEmbedding

/-- info: 'pinBridgedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pinBridgedHomeomorph

/-- info: 'pinBridgedEuler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pinBridgedEuler
