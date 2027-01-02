import HananiTutteGenusThree.HananiTutteMain

/-!
# Audit of the assembled main theorem

Pins of the definitions entering the statement, the statement itself, and axiom guards.
-/

open HananiTutteGenusThree HananiTutteGenusThree.Grid HananiTutteGenusThree.Upper
open HananiTutteGenusThree.Planarization
open TopComb.Nerve TopComb.TriangulatedSurfaces Set

/-! ## Definitions -/

example {X : Type} [TopologicalSpace X] (A B : Set X) (x : X) : TransversalAt A B x ↔
    ∃ (U : Set X) (_ : IsOpen U) (hx : x ∈ U) (φ : U ≃ₜ Metric.ball (0 : ℝ × ℝ) 1),
      ((φ ⟨x,hx⟩ : ℝ × ℝ) = 0) ∧ (∀ u : U, (u : X) ∈ A ↔ (φ u : ℝ × ℝ).2 = 0) ∧
        (∀ u : U, (u : X) ∈ B ↔ (φ u : ℝ × ℝ).1 = 0) := Iff.rfl

/-- The unit ball of `ℝ × ℝ` is the open square (max metric). -/
example (p : ℝ × ℝ) : p ∈ Metric.ball (0 : ℝ × ℝ) 1 ↔ |p.1| < 1 ∧ |p.2| < 1 :=
  Deg4.ball_iff p

example (X : Type) [TopologicalSpace X] (Dr : KDrawing X) : Dr.IsProper ↔
    ∀ e f, e≠f → (range (Dr.arc e) ∩ range (Dr.arc f)).Finite ∧
      ∀ x ∈ range (Dr.arc e) ∩ range (Dr.arc f),
        (∃ v, (v=(ends e).1 ∨ v=(ends e).2) ∧ (v=(ends f).1 ∨ v=(ends f).2) ∧ x = Dr.site v) ∨
        (TransversalAt (range (Dr.arc e)) (range (Dr.arc f)) x ∧
          ∀ g, x ∈ range (Dr.arc g) → g = e ∨ g = f) := Iff.rfl

example (X : Type) [TopologicalSpace X] (Dr : KDrawing X) : Dr.IndependentlyEven ↔
    ∀ e f, KIndependent e f →
      (range (Dr.arc e) ∩ range (Dr.arc f)).Finite ∧
        (range (Dr.arc e) ∩ range (Dr.arc f)).ncard % 2 = 0 := Iff.rfl

example (X : Type) [TopologicalSpace X] (Dr : KDrawing X) : Dr.IsEmbedding ↔
    ∀ e f, e≠f → range (Dr.arc e) ∩ range (Dr.arc f) =
      Dr.site '' {v | (v=(ends e).1 ∨ v=(ends e).2) ∧ (v=(ends f).1 ∨ v=(ends f).2)} := Iff.rfl

example (e f : KEdge) : KIndependent e f ↔
    ((ends e).1≠(ends f).1 ∧ (ends e).1≠(ends f).2 ∧ (ends e).2≠(ends f).1 ∧
      (ends e).2≠(ends f).2) := Iff.rfl

example : topologicalGenus (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) =
    ⨅ (g : ℕ) (_ : EmbedsInOrientable (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) g),
      (g : ℕ∞) := rfl

example (g : ℕ) : EmbedsInOrientable (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) g ↔
    ∃ f : Poly (graphComplex (tail : Dart → KVertex) (Prod.fst : Dart → KEdge)) →
      OrientableSurface g, Continuous f ∧ Function.Injective f := Iff.rfl

example : graphComplex (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) =
    TopComb.Nerve.generated {s | ∃ d : Dart,
      s = ({Sum.inl (tail d),Sum.inr d.1} : Finset (KVertex ⊕ KEdge))} := rfl

example (g : ℕ) : OrientableSurface g = WordSpace (SurfaceType.orientable g).word := rfl

/-! ## The main theorem -/

theorem pinMain :
    KRotationGenus = 4 ∧
    (∃ Dr : KDrawing (WordSpace (SurfaceType.orientable 4).word), Dr.IsEmbedding) ∧
    EmbedsInOrientable (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) 4 ∧
    (∃ Dr : KDrawing (WordSpace (SurfaceType.orientable 3).word),
      Dr.IsProper ∧ Dr.IndependentlyEven) ∧
    (HeffterEdmondsYoungs →
      topologicalGenus (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) = 4) :=
  HananiTutteMain

theorem pinGadgetFinite :
    (∀ c c' : Fin 12, c≠c' → (range (colorArc c) ∩ range (colorArc c')).Finite) ∧
    (∀ c c' : Fin 12, (ag originalEdges c.val).1≠(ag originalEdges c'.val).1 →
      ((range (colorArc c) ∩ range (colorArc c')) \ terminalSites).Finite ∧
      ((range (colorArc c) ∩ range (colorArc c')) \ terminalSites).ncard % 2 = 0) :=
  ⟨genusTwoGadgetEvenAwayFromTerminals_finite.2.2.2.1,
    genusTwoGadgetEvenAwayFromTerminals_finite.2.2.2.2.1⟩

/-! ## Axioms -/

/-- info: 'pinMain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pinMain

/-- info: 'pinGadgetFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pinGadgetFinite
