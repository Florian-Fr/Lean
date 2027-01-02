import HananiTutteGenusThree.Corollary2

/-!
# Audit of Corollary 2

Pins of the definitions entering the statements (`rfl`, `Iff.rfl`), the statements restated and
proved by the original names, and axiom guards.
-/

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Ribbon HananiTutteGenusThree.Upper
open HananiTutteGenusThree.Corollary HananiTutteGenusThree.CorollaryDrawing
open TopComb.Nerve TopComb.TriangulatedSurfaces Set

/-! ## Definitions -/

example (k : ℕ) (d : KkDart k) : kkTail d = (d.1, tail d.2) := rfl
example (k : ℕ) (d : KkDart k) : kkRev d = (d.1, rev d.2) := rfl
example (k : ℕ) (d : KkDart k) : kkEdge d = (d.1, d.2.1) := rfl

example (c : ℕ) (D V E : Type) [DecidableEq D] [DecidableEq V] [DecidableEq E]
    (rev : D → D) (vertex : D → V) (edge : D → E) (g : ℕ) :
    HasRotationOfGenusLEWith c D V E rev vertex edge g ↔
      ∃ (F : Type) (_ : DecidableEq F) (_ : Fintype F) (R : RibbonData D V E F),
        (∀ d, R.rev d = rev d) ∧ (∀ d, R.vertex d = vertex d) ∧ (∀ d, R.edge d = edge d) ∧
          2 * (c : ℤ) - 2 * (g : ℤ) ≤ R.surface.eulerChar := Iff.rfl

example (k : ℕ) : KkRotationGenus k = ⨅ (g : ℕ) (_ : HasRotationOfGenusLEWith k (KkDart k)
    (KkVertex k) (KkEdge k) kkRev kkTail kkEdge g), (g : ℕ∞) := rfl

example (k : ℕ) : KkTopologicalGenus k = ⨅ (g : ℕ) (_ : EmbedsInOrientable
    (kkTail : KkDart k → KkVertex k) (kkEdge : KkDart k → KkEdge k) g), (g : ℕ∞) := rfl

example (k : ℕ) : KkZ2Genus k = ⨅ (g : ℕ) (_ : ∃ Dr : KkDrawing k (OrientableSurface g),
    Dr.IsProper ∧ Dr.IndependentlyEven), (g : ℕ∞) := rfl

example : BattleHararyKodamaYoungs ↔
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D V E : ι → Type) [∀ i, Fintype (D i)]
      [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)] (vertex : ∀ i, D i → V i)
      (edge : ∀ i, D i → E i) (g : ℕ),
      EmbedsInOrientable (fun x : (Σ i, D i) => (⟨x.1, vertex x.1 x.2⟩ : Σ i, V i))
        (fun x : (Σ i, D i) => (⟨x.1, edge x.1 x.2⟩ : Σ i, E i)) g →
      ∑ i, topologicalGenus (vertex i) (edge i) ≤ (g : ℕ∞) := Iff.rfl

/-! ## Statements -/

theorem pinCorollary2 : ∀ k : ℕ, 1 ≤ k →
    KkRotationGenus k = ((4 * k : ℕ) : ℕ∞) ∧
    (∃ Dr : KkDrawing k (WordSpace (SurfaceType.orientable (4 * k)).word), Dr.IsEmbedding) ∧
    EmbedsInOrientable (kkTail : KkDart k → KkVertex k) (kkEdge : KkDart k → KkEdge k)
      (4 * k) ∧
    (∃ Dr : KkDrawing k (WordSpace (SurfaceType.orientable (3 * k)).word),
      Dr.IsProper ∧ Dr.IndependentlyEven) ∧
    KkZ2Genus k ≤ ((3 * k : ℕ) : ℕ∞) ∧
    (HeffterEdmondsYoungs → BattleHararyKodamaYoungs →
      KkTopologicalGenus k = ((4 * k : ℕ) : ℕ∞)) :=
  Corollary2

theorem pinKkRotationGenus : ∀ k : ℕ, KkRotationGenus k = ((4 * k : ℕ) : ℕ∞) :=
  KkRotationGenus_eq

theorem pinSplit {k : ℕ} {F : Type} [DecidableEq F] [Fintype F]
    (R : RibbonData (KkDart k) (KkVertex k) (KkEdge k) F) (hrev : ∀ d, R.rev d = kkRev d)
    (hvertex : ∀ d, R.vertex d = kkTail d) (hedge : ∀ d, R.edge d = kkEdge d) :
    ∃ (Fi : Fin k → Type) (_ : ∀ i, DecidableEq (Fi i)) (_ : ∀ i, Fintype (Fi i))
      (Ri : ∀ i, GridRotation (Fi i)),
      R.surface.eulerChar = ∑ i, (Ri i).ribbon.surface.eulerChar ∧
      2 * (k : ℤ) - R.surface.eulerChar = ∑ i, (2 - (Ri i).ribbon.surface.eulerChar) :=
  kkRotation_split R hrev hvertex hedge

theorem pinLowerTopological (hHEY : HeffterEdmondsYoungs) (hBHKY : BattleHararyKodamaYoungs)
    (k g : ℕ)
    (h : EmbedsInOrientable (kkTail : KkDart k → KkVertex k) (kkEdge : KkDart k → KkEdge k) g) :
    4 * k ≤ g :=
  kk_embeds_genus_ge hHEY hBHKY k g h

theorem pinEmbedsOfDrawing {k g : ℕ} (Dr : KkDrawing k (OrientableSurface g))
    (hemb : Dr.IsEmbedding) :
    EmbedsInOrientable (kkTail : KkDart k → KkVertex k) (kkEdge : KkDart k → KkEdge k) g :=
  kk_embedsInOrientable_of_drawing Dr hemb

/-! ## Axioms -/

/-- info: 'pinCorollary2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pinCorollary2

/-- info: 'pinKkRotationGenus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pinKkRotationGenus

/-- info: 'pinSplit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pinSplit

/-- info: 'pinLowerTopological' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pinLowerTopological

/-- info: 'pinEmbedsOfDrawing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pinEmbedsOfDrawing
