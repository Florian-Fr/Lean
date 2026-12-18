module

public import MetricReconstruction.PersistenceDecoratedBarcodeIso
public import MetricReconstruction.PersistenceTameDiagramStability

import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Bottleneck stability for decorated q-tame diagrams

The four finite endpoint decorations partition the labels at each pair of
numerical endpoints. The essential labels already carry their birth decorations.
The bottleneck distance uses numerical endpoints, so reindexing preserves it.
-/

noncomputable section

open CategoryTheory PaperLib.CategoryTheory
open scoped NNReal ENNReal

namespace MetricReconstruction

universe u

variable {k : Type*} [Field k]

/-- The finite and essential labels of a decorated persistence diagram. -/
abbrev PersistenceDecoratedDiagramLabel (V : ℝ≥0 ⥤ ModuleCat k) :=
  PersistenceFiniteDecoratedLabel V ⊕ PersistenceEssentialLabel V

/-- The full diagram with the endpoint decorations of the original module. -/
def persistenceDecoratedDiagramBar (V : ℝ≥0 ⥤ ModuleCat k) :
    PersistenceDecoratedDiagramLabel V → DecoratedPersistenceBar :=
  Sum.elim (persistenceFiniteDecoratedBar V) (persistenceDecoratedEssentialBar V)

private def endpointSideSumEquiv (A : PersistenceEndpointSide → Type) :
    (Σ s, A s) ≃ A .before ⊕ A .after where
  toFun
    | ⟨.before, a⟩ => .inl a
    | ⟨.after, a⟩ => .inr a
  invFun
    | .inl a => ⟨.before, a⟩
    | .inr a => ⟨.after, a⟩
  left_inv := by rintro ⟨(_ | _), _⟩ <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

private abbrev FiniteEndpoints := {p : ℝ≥0 × ℝ≥0 // p.1 < p.2}

private def indexedDecoratedEquiv (V : ℝ≥0 ⥤ ModuleCat k) :
    PersistenceFiniteDecoratedLabel V ≃
      Σ p : FiniteEndpoints, Σ b : PersistenceEndpointSide, Σ d : PersistenceEndpointSide,
        Fin (persistenceFiniteDecoratedPointMultiplicity V p.val b d) where
  toFun a := ⟨⟨a.1.point, a.1.birth_lt_death⟩, a.1.birthSide, a.1.deathSide, a.2⟩
  invFun a := ⟨⟨a.1.val, a.1.property, a.2.1, a.2.2.1⟩, a.2.2.2⟩
  left_inv := by rintro ⟨⟨_, _, _, _⟩, _⟩; rfl
  right_inv := by rintro ⟨⟨_, _⟩, _, _, _⟩; rfl

private def decorationFiberEquiv (V : ℝ≥0 ⥤ ModuleCat k) (hV : IsQTamePersistenceModule V)
    (p : FiniteEndpoints) :
    (Σ b : PersistenceEndpointSide, Σ d : PersistenceEndpointSide,
      Fin (persistenceFiniteDecoratedPointMultiplicity V p.val b d)) ≃
      Fin (persistenceFinitePointMultiplicity V p.val) :=
  let m := persistenceFiniteDecoratedPointMultiplicity V p.val
  (Equiv.sigmaCongrRight fun b => (endpointSideSumEquiv fun d => Fin (m b d)).trans
    finSumFinEquiv).trans
      ((endpointSideSumEquiv fun b => Fin (m b .before + m b .after)).trans
        (finSumFinEquiv.trans (finCongr (persistenceFinitePointMultiplicity_eq_add_decorations V hV p.val).symm)))

private def finiteDiagramEndpoints (V : ℝ≥0 ⥤ ModuleCat k)
    (a : PersistenceFiniteDiagramLabel V) : FiniteEndpoints :=
  ⟨persistenceFiniteDiagramPoint V a, ENNReal.coe_lt_coe.mp (by
    simpa only [persistenceFiniteDiagramBar_birth, persistenceFiniteDiagramBar_death] using
      (persistenceFiniteDiagramBar V a).birth_lt_death)⟩

private def finiteDiagramFiberEquiv (V : ℝ≥0 ⥤ ModuleCat k) (p : FiniteEndpoints) :
    {a : PersistenceFiniteDiagramLabel V // finiteDiagramEndpoints V a = p} ≃
      Fin (persistenceFinitePointMultiplicity V p.val) :=
  (Equiv.subtypeEquivRight fun _ => ⟨fun h => congrArg Subtype.val h, Subtype.ext⟩).trans
    (persistenceFiniteDiagramPointFiberEquiv V p.val)

private theorem persistenceBar_eq_of_endpoints {b c : PersistenceBar}
    (hb : b.birth = c.birth) (hd : b.death = c.death) : b = c := by
  cases b
  cases c
  simp_all

/-- Forgetting the decorations reindexes the finite labels without moving any endpoint. -/
theorem exists_persistenceFiniteDecoratedLabel_equiv_finiteDiagram
    (V : ℝ≥0 ⥤ ModuleCat k) (hV : IsQTamePersistenceModule V) :
    ∃ e : PersistenceFiniteDecoratedLabel V ≃ PersistenceFiniteDiagramLabel V,
      ∀ a, (persistenceFiniteDecoratedBar V a).toPersistenceBar = persistenceFiniteDiagramBar V (e a) := by
  let fiber (p : FiniteEndpoints) :=
    (decorationFiberEquiv V hV p).trans (finiteDiagramFiberEquiv V p).symm
  let e := ((indexedDecoratedEquiv V).trans (Equiv.sigmaCongrRight fiber)).trans
    (Equiv.sigmaFiberEquiv (finiteDiagramEndpoints V))
  refine ⟨e, fun a => ?_⟩
  let a' := indexedDecoratedEquiv V a
  have ep : persistenceFiniteDiagramPoint V (e a) = a.1.point :=
    congrArg Subtype.val (fiber a'.1 a'.2).property
  apply persistenceBar_eq_of_endpoints
  · change a.1.point.1 = (persistenceFiniteDiagramBar V (e a)).birth
    rw [persistenceFiniteDiagramBar_birth, ep]
  · change (a.1.point.2 : ℝ≥0∞) = (persistenceFiniteDiagramBar V (e a)).death
    rw [persistenceFiniteDiagramBar_death, ep]

/-- Forgetting the decorations reindexes the full diagram without moving any endpoint. -/
theorem exists_persistenceDecoratedDiagramLabel_equiv_diagram
    (V : ℝ≥0 ⥤ ModuleCat k) (hV : IsQTamePersistenceModule V) :
    ∃ e : PersistenceDecoratedDiagramLabel V ≃ PersistenceDiagramLabel V,
      ∀ a, (persistenceDecoratedDiagramBar V a).toPersistenceBar = persistenceDiagramBar V (e a) := by
  obtain ⟨e, he⟩ := exists_persistenceFiniteDecoratedLabel_equiv_finiteDiagram V hV
  refine ⟨Equiv.sumCongr e (Equiv.refl _), ?_⟩
  rintro (a | a)
  · exact he a
  · rfl

/-- The ordinary bottleneck cost between two diagrams carrying endpoint decorations. -/
def persistenceDecoratedDiagramBottleneckDistance (V W : ℝ≥0 ⥤ ModuleCat k) : ℝ≥0∞ :=
  persistenceBottleneckDistance
    (fun a => (persistenceDecoratedDiagramBar V a).toPersistenceBar)
    (fun b => (persistenceDecoratedDiagramBar W b).toPersistenceBar)

/-- The endpoint bottleneck distance is unchanged when the decorations are forgotten. -/
theorem persistenceDecoratedDiagramBottleneckDistance_eq {V W : ℝ≥0 ⥤ ModuleCat k}
    (hV : IsQTamePersistenceModule V) (hW : IsQTamePersistenceModule W) :
    persistenceDecoratedDiagramBottleneckDistance V W =
      persistenceBottleneckDistance (persistenceDiagramBar V) (persistenceDiagramBar W) := by
  obtain ⟨e, he⟩ := exists_persistenceDecoratedDiagramLabel_equiv_diagram V hV
  obtain ⟨f, hf⟩ := exists_persistenceDecoratedDiagramLabel_equiv_diagram W hW
  unfold persistenceDecoratedDiagramBottleneckDistance
  rw [funext he, funext hf]
  exact persistenceBottleneckDistance_reindex _ _ e f

/-- The bottleneck distance of decorated q-tame diagrams is bounded by the interleaving distance. -/
theorem persistenceDecoratedDiagramBottleneckDistance_le_interleavingDist
    {k : Type u} [Field k] {V W : ℝ≥0 ⥤ ModuleCat.{u} k}
    (hV : IsQTamePersistenceModule V) (hW : IsQTamePersistenceModule W) :
    persistenceDecoratedDiagramBottleneckDistance V W ≤
      interleavingDist (AddMonoidHom.id NNReal) monotone_id V W := by
  calc
    _ = persistenceBottleneckDistance (persistenceDiagramBar V) (persistenceDiagramBar W) :=
      persistenceDecoratedDiagramBottleneckDistance_eq hV hW
    _ ≤ _ := persistenceDiagramBottleneckDistance_le_interleavingDist (V := V) (W := W) hV hW

end MetricReconstruction
