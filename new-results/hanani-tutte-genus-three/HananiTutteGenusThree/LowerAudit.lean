import HananiTutteGenusThree.LowerGenus

/-!
# Audit of the lower bound

Axiom guards for the main theorems of the lower bound, and statement pins.
-/

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Ribbon HananiTutteGenusThree.RotationMinor
open TopComb.TriangulatedSurfaces

/-! ### Statement pins -/

/-- Every rotation system of K has capped Euler characteristic at most `-6`. -/
example : ∀ {F : Type} [DecidableEq F] [Fintype F] (R : GridRotation F),
    R.ribbon.surface.eulerChar ≤ -6 :=
  @gridRotation_eulerChar_le

/-- Every rotation system of K has capped genus at least four. -/
example : ∀ {F : Type} [DecidableEq F] [Fintype F] (R : GridRotation F) (g : ℕ),
    R.ribbon.surface.eulerChar = 2 - 2 * (g : ℤ) → 4 ≤ g :=
  @gridRotation_genus_ge_four

/-- The combinatorial orientable genus of K is at least four. -/
example : 4 ≤ KRotationGenus := four_le_KRotationGenus

example : KRotationGenus = ⨅ (g : ℕ) (_ : HasRotationOfGenusLE Dart KVertex KEdge rev tail
    Prod.fst g), (g : ℕ∞) := rfl

example (g : ℕ) : HasRotationOfGenusLE Dart KVertex KEdge rev tail Prod.fst g ↔
    ∃ (F : Type) (_ : DecidableEq F) (_ : Fintype F) (R : RibbonData Dart KVertex KEdge F),
      (∀ d, R.rev d = rev d) ∧ (∀ d, R.vertex d = tail d) ∧ (∀ d, R.edge d = d.1) ∧
        2 - 2 * (g : ℤ) ≤ R.surface.eulerChar := Iff.rfl

/-- The comb extraction witness exists for every rotation system of K with a block of faces. -/
example : ∀ {F : Type} [DecidableEq F] [Fintype F] (R : GridRotation F)
    (b : HananiTutteGenusThree.Grid.Block),
    (∀ u, blockCell b u ∈ R.goodCells) → Nonempty (CombExtraction R) :=
  @combExtraction_nonempty

/-- The topological lower bound, from the single cited proposition. -/
example : HeffterEdmondsYoungs →
    4 ≤ topologicalGenus (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) :=
  four_le_K_topologicalGenus

example : HeffterEdmondsYoungs → ∀ g : ℕ,
    EmbedsInOrientable (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) g → 4 ≤ g :=
  K_embeds_genus_ge_four

/-- The exact content of the cited proposition. -/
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

example (g : ℕ) : EmbedsInOrientable (tail : Dart → KVertex) (Prod.fst : Dart → KEdge) g ↔
    ∃ f : TopComb.Nerve.Poly
        (graphComplex (tail : Dart → KVertex) (Prod.fst : Dart → KEdge)) →
      WordSpace (SurfaceType.orientable g).word, Continuous f ∧ Function.Injective f := Iff.rfl

/-! ### Axiom guards -/

/--
info: 'HananiTutteGenusThree.Grid.gridRotation_eulerChar_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gridRotation_eulerChar_le

/--
info: 'HananiTutteGenusThree.Grid.four_le_KRotationGenus'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms four_le_KRotationGenus

/--
info: 'HananiTutteGenusThree.Grid.combExtraction_nonempty'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms combExtraction_nonempty

/--
info: 'HananiTutteGenusThree.Grid.four_le_K_topologicalGenus'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms four_le_K_topologicalGenus

/--
info: 'HananiTutteGenusThree.RotationMinor.Chains.suppress'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Chains.suppress

/--
info: 'HananiTutteGenusThree.Grid.cnext_faceNext'
  depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cnext_faceNext
