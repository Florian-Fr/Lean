module

public import MetricReconstruction.PersistenceDecoratedBarcodeRecovery
public import MetricReconstruction.PersistenceTameEssentialBarcode
public import MetricReconstruction.PersistenceTameFullDiagram

import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

/-!
# Matching canonical diagrams of decorated interval sums

The labels of a q-tame interval sum can be reindexed by its canonical diagram
while preserving the two numerical endpoints, and hence all bottleneck costs.
-/

noncomputable section

open CategoryTheory
open scoped NNReal ENNReal Classical

namespace MetricReconstruction

variable {k : Type*} [Field k]

private theorem shifted_point_eq {V : ℝ≥0 ⥤ ModuleCat k} {p : ℝ≥0 × ℝ≥0}
    (a : {a : PersistenceFiniteDiagramLabel V // persistenceFiniteDiagramPoint V a = p}) :
    a.val.1.val = (p.1 + 1, p.2 + 1) := by
  obtain ⟨h₁, h₂⟩ := persistenceFiniteDiagramPoint_add_one V a.val
  rw [a.property] at h₁ h₂
  exact Prod.ext h₁.symm h₂.symm

/-- The canonical finite labels at an endpoint pair enumerate its multiplicity. -/
@[no_expose] def persistenceFiniteDiagramPointFiberEquiv (V : ℝ≥0 ⥤ ModuleCat k)
    (p : ℝ≥0 × ℝ≥0) :
    {a : PersistenceFiniteDiagramLabel V // persistenceFiniteDiagramPoint V a = p} ≃
      Fin (persistenceFinitePointMultiplicity V p) where
  toFun a := ⟨a.val.2.val, by
    unfold persistenceFinitePointMultiplicity
    rw [← shifted_point_eq a]
    exact a.val.2.isLt⟩
  invFun i := by
    let a : PersistenceFiniteDiagramLabel V := ⟨⟨(p.1 + 1, p.2 + 1),
      Nat.zero_lt_of_lt i.isLt⟩, i⟩
    exact ⟨a, Prod.ext (add_tsub_cancel_right p.1 1) (add_tsub_cancel_right p.2 1)⟩
  left_inv a := by
    have hp := shifted_point_eq a
    rcases a with ⟨⟨⟨q, _⟩, _⟩, _⟩
    change q = (p.1 + 1, p.2 + 1) at hp
    subst q
    rfl
  right_inv _ := rfl

variable (k) {ι : Type*} (bars : ι → DecoratedPersistenceBar)

private theorem finite_intervalEndpointFiber (hV : IsQTamePersistenceModule (decoratedBarModule k bars))
    {p : ℝ≥0 × ℝ≥0} (hp : p.1 < p.2) :
    {i | (bars i).birth = p.1 ∧ (bars i).death = (p.2 : ℝ≥0∞)}.Finite := by
  obtain ⟨s, hs, hs'⟩ := exists_between hp
  obtain ⟨t, ht, ht'⟩ := exists_between hs'
  let _ := (isQTame_decoratedBarModule_iff k bars).mp hV s t ht
  refine (Set.toFinite {i | (bars i).BornBy s ∧ (bars i).DiesAfter t}).subset ?_
  rintro i ⟨hb, hd⟩
  exact ⟨Or.inl (hb ▸ hs), Or.inl (hd ▸ ENNReal.coe_lt_coe.mpr ht')⟩

private abbrev FiniteEndpoints := {p : ℝ≥0 × ℝ≥0 // p.1 < p.2}

private def canonicalFiniteEndpoints {V : ℝ≥0 ⥤ ModuleCat k} (a : PersistenceFiniteDiagramLabel V) :
    FiniteEndpoints :=
  ⟨persistenceFiniteDiagramPoint V a, ENNReal.coe_lt_coe.mp (by
    simpa only [persistenceFiniteDiagramBar_birth, persistenceFiniteDiagramBar_death] using
      (persistenceFiniteDiagramBar V a).birth_lt_death)⟩

private def intervalFiniteEndpoints (a : {i : ι // (bars i).death ≠ ⊤}) : FiniteEndpoints :=
  ⟨((bars a.val).birth, (bars a.val).death.toNNReal), ENNReal.coe_lt_coe.mp (by
    simpa only [ENNReal.coe_toNNReal a.property] using (bars a.val).birth_lt_death)⟩

private def intervalFiniteEndpointFiberEquiv (p : FiniteEndpoints) :
    {a : {i : ι // (bars i).death ≠ ⊤} // intervalFiniteEndpoints bars a = p} ≃
      {i : ι // (bars i).birth = p.val.1 ∧ (bars i).death = (p.val.2 : ℝ≥0∞)} where
  toFun a := by
    have hp : ((bars a.val.val).birth, (bars a.val.val).death.toNNReal) = p.val :=
      congrArg Subtype.val a.property
    exact ⟨a.val.val, congrArg Prod.fst hp, (ENNReal.coe_toNNReal a.val.property).symm.trans
      (congrArg (fun q : ℝ≥0 × ℝ≥0 => (q.2 : ℝ≥0∞)) hp)⟩
  invFun a := by
    refine ⟨⟨a.val, a.property.2.trans_ne ENNReal.coe_ne_top⟩, Subtype.ext (Prod.ext a.property.1 ?_)⟩
    change (bars a.val).death.toNNReal = p.val.2
    rw [a.property.2, ENNReal.toNNReal_coe]
  left_inv _ := rfl
  right_inv _ := rfl

private theorem persistenceBar_eq_of_endpoints {b c : PersistenceBar}
    (hb : b.birth = c.birth) (hd : b.death = c.death) : b = c := by
  cases b
  cases c
  simp_all

/-- The finite-death canonical labels of a q-tame decorated interval sum can be
identified with its finite-death interval labels while preserving both endpoints. -/
theorem exists_persistenceFiniteDiagramLabel_equiv_of_decoratedBarModule
    (hV : IsQTamePersistenceModule (decoratedBarModule k bars)) :
    ∃ e : PersistenceFiniteDiagramLabel (decoratedBarModule k bars) ≃ {i : ι // (bars i).death ≠ ⊤},
      ∀ a, (bars (e a).val).toPersistenceBar = persistenceFiniteDiagramBar (decoratedBarModule k bars) a := by
  let V := decoratedBarModule k bars
  let fiber (p : FiniteEndpoints) :
      {a : PersistenceFiniteDiagramLabel V // canonicalFiniteEndpoints k a = p} ≃
        {a : {i : ι // (bars i).death ≠ ⊤} // intervalFiniteEndpoints bars a = p} := by
    let e₁ : {a : PersistenceFiniteDiagramLabel V // canonicalFiniteEndpoints k a = p} ≃
        Fin (persistenceFinitePointMultiplicity V p.val) :=
      (Equiv.subtypeEquivRight fun _ => ⟨fun h => congrArg Subtype.val h, Subtype.ext⟩).trans
        (persistenceFiniteDiagramPointFiberEquiv V p.val)
    let e₂ := intervalFiniteEndpointFiberEquiv bars p
    let _ := (finite_intervalEndpointFiber k bars hV p.property).to_subtype
    let e₃ := Finite.equivFinOfCardEq (persistenceFinitePointMultiplicity_decoratedBarModule k bars hV p.property).symm
    exact e₁.trans (e₃.symm.trans e₂.symm)
  refine ⟨Equiv.ofFiberEquiv fiber, fun a => ?_⟩
  let i := Equiv.ofFiberEquiv fiber a
  have h : ((bars i.val).birth, (bars i.val).death.toNNReal) = persistenceFiniteDiagramPoint V a :=
    congrArg Subtype.val (Equiv.ofFiberEquiv_map fiber a)
  apply persistenceBar_eq_of_endpoints
  · exact (congrArg Prod.fst h).trans (persistenceFiniteDiagramBar_birth V a).symm
  · exact (ENNReal.coe_toNNReal i.property).symm.trans
      ((congrArg (fun q : ℝ≥0 × ℝ≥0 => (q.2 : ℝ≥0∞)) h).trans (persistenceFiniteDiagramBar_death V a).symm)

/-- The full canonical label family of a q-tame decorated interval sum is
equivalent to its interval labels, preserving both numerical endpoints. -/
theorem exists_persistenceDiagramLabel_equiv_of_decoratedBarModule
    (hV : IsQTamePersistenceModule (decoratedBarModule k bars)) :
    ∃ e : PersistenceDiagramLabel (decoratedBarModule k bars) ≃ ι,
      ∀ a, (bars (e a)).toPersistenceBar = persistenceDiagramBar (decoratedBarModule k bars) a := by
  obtain ⟨ef, hf⟩ := exists_persistenceFiniteDiagramLabel_equiv_of_decoratedBarModule k bars hV
  obtain ⟨ee, he⟩ := exists_persistenceEssentialLabel_equiv_of_decoratedBarModule k bars hV
  let en := Equiv.subtypeEquivRight (fun i => (not_not : (¬¬ (bars i).death = ⊤) ↔ _).symm)
  refine ⟨(Equiv.sumCongr ef (ee.trans en)).trans (Equiv.sumCompl (fun i => (bars i).death ≠ ⊤)), ?_⟩
  intro a
  cases a with
  | inl a => exact hf a
  | inr a =>
    apply persistenceBar_eq_of_endpoints
    · exact (he a).1
    · exact (ee a).property

/-- A separated pair of finite endpoints with its two cut-side decorations. -/
structure PersistenceFiniteDecoratedPoint where
  point : ℝ≥0 × ℝ≥0
  birth_lt_death : point.1 < point.2
  birthSide : PersistenceEndpointSide
  deathSide : PersistenceEndpointSide

/-- The canonical finite-death labels indexed by decorated endpoint pairs. -/
abbrev PersistenceFiniteDecoratedLabel {k : Type*} [Field k] (V : ℝ≥0 ⥤ ModuleCat k) :=
  Σ p : PersistenceFiniteDecoratedPoint,
    Fin (persistenceFiniteDecoratedPointMultiplicity V p.point p.birthSide p.deathSide)

private def intervalFiniteDecoratedPoint (a : {i : ι // (bars i).death ≠ ⊤}) :
    PersistenceFiniteDecoratedPoint :=
  ⟨(intervalFiniteEndpoints bars a).val, (intervalFiniteEndpoints bars a).property,
    (bars a.val).birthSide, (bars a.val).deathSide⟩

private def intervalFiniteDecoratedPointFiberEquiv (p : PersistenceFiniteDecoratedPoint) :
    {a : {i : ι // (bars i).death ≠ ⊤} // intervalFiniteDecoratedPoint bars a = p} ≃
      {i : ι // ((bars i).birth = p.point.1 ∧ (bars i).death = (p.point.2 : ℝ≥0∞)) ∧
        (bars i).birthSide = p.birthSide ∧ (bars i).deathSide = p.deathSide} where
  toFun a := by
    have hp : ((bars a.val.val).birth, (bars a.val.val).death.toNNReal) = p.point :=
      congrArg PersistenceFiniteDecoratedPoint.point a.property
    exact ⟨a.val.val, ⟨congrArg Prod.fst hp, (ENNReal.coe_toNNReal a.val.property).symm.trans
      (congrArg (fun q : ℝ≥0 × ℝ≥0 => (q.2 : ℝ≥0∞)) hp)⟩,
      congrArg PersistenceFiniteDecoratedPoint.birthSide a.property,
      congrArg PersistenceFiniteDecoratedPoint.deathSide a.property⟩
  invFun a := by
    refine ⟨⟨a.val, a.property.1.2.trans_ne ENNReal.coe_ne_top⟩, ?_⟩
    have hpoint : ((bars a.val).birth, (bars a.val).death.toNNReal) = p.point :=
      Prod.ext a.property.1.1 ((congrArg ENNReal.toNNReal a.property.1.2).trans (ENNReal.toNNReal_coe _))
    cases p
    simp only [intervalFiniteDecoratedPoint, PersistenceFiniteDecoratedPoint.mk.injEq]
    exact ⟨hpoint, a.property.2.1, a.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The decorated finite-death labels of a q-tame interval sum identify with its
finite-death interval labels, preserving both endpoints and both cut sides. -/
theorem exists_persistenceFiniteDecoratedLabel_equiv_of_decoratedBarModule
    (hV : IsQTamePersistenceModule (decoratedBarModule k bars)) :
    ∃ e : PersistenceFiniteDecoratedLabel (decoratedBarModule k bars) ≃ {i : ι // (bars i).death ≠ ⊤},
      ∀ a, ((bars (e a).val).birth = a.1.point.1 ∧ (bars (e a).val).death = (a.1.point.2 : ℝ≥0∞)) ∧
        (bars (e a).val).birthSide = a.1.birthSide ∧ (bars (e a).val).deathSide = a.1.deathSide := by
  let V := decoratedBarModule k bars
  let fiber (p : PersistenceFiniteDecoratedPoint) :
      Fin (persistenceFiniteDecoratedPointMultiplicity V p.point p.birthSide p.deathSide) ≃
        {a : {i : ι // (bars i).death ≠ ⊤} // intervalFiniteDecoratedPoint bars a = p} := by
    let e := intervalFiniteDecoratedPointFiberEquiv bars p
    have hfin := (finite_intervalEndpointFiber k bars hV p.birth_lt_death).subset
      (t := {i : ι | ((bars i).birth = p.point.1 ∧ (bars i).death = (p.point.2 : ℝ≥0∞)) ∧
        (bars i).birthSide = p.birthSide ∧ (bars i).deathSide = p.deathSide}) (fun _ hi => hi.1)
    let _ := hfin.to_subtype
    let e' := Finite.equivFinOfCardEq
      (persistenceFiniteDecoratedPointMultiplicity_decoratedBarModule k bars hV p.birth_lt_death
        p.birthSide p.deathSide).symm
    exact e'.symm.trans e.symm
  refine ⟨(Equiv.sigmaCongrRight fiber).trans (Equiv.sigmaFiberEquiv (intervalFiniteDecoratedPoint bars)), ?_⟩
  intro a
  exact ((intervalFiniteDecoratedPointFiberEquiv bars a.1) (fiber a.1 a.2)).property

/-- Reindexing the two sides of a matching preserves its cost. -/
def PersistencePartialMatching.reindex {A B C D : Type*} {left : A → PersistenceBar}
    {right : B → PersistenceBar} {δ : ℝ≥0} (m : PersistencePartialMatching left right δ)
    (e : C ≃ A) (f : D ≃ B) : PersistencePartialMatching (left ∘ e) (right ∘ f) δ where
  pairs c d := m.pairs (e c) (f d)
  leftUnique h h' := e.injective (m.leftUnique h h')
  rightUnique h h' := f.injective (m.rightUnique h h')
  birthBounds := m.birthBounds
  deathBounds := m.deathBounds
  leftDiagonal c h := m.leftDiagonal (e c) fun ⟨b, hb⟩ =>
    h ⟨f.symm b, (f.apply_symm_apply b).symm ▸ hb⟩
  rightDiagonal d h := m.rightDiagonal (f d) fun ⟨a, ha⟩ =>
    h ⟨e.symm a, (e.apply_symm_apply a).symm ▸ ha⟩

/-- Reindexing both bar families leaves their bottleneck distance unchanged. -/
theorem persistenceBottleneckDistance_reindex {A B C D : Type*} (left : A → PersistenceBar)
    (right : B → PersistenceBar) (e : C ≃ A) (f : D ≃ B) :
    persistenceBottleneckDistance (left ∘ e) (right ∘ f) = persistenceBottleneckDistance left right := by
  apply le_antisymm
  · refine le_iInf₂ fun δ ⟨m⟩ => ?_
    exact persistenceBottleneckDistance_le_of_matching (m.reindex e f)
  · refine le_iInf₂ fun δ ⟨m⟩ => ?_
    have h := persistenceBottleneckDistance_le_of_matching (m.reindex e.symm f.symm)
    simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using h

/-- The bottleneck distance between canonical diagrams of q-tame decorated sums
is the endpoint bottleneck distance of the supplied interval families. -/
theorem persistenceDiagramBottleneckDistance_decoratedBarModule_eq {κ : Type*}
    (other : κ → DecoratedPersistenceBar) (hV : IsQTamePersistenceModule (decoratedBarModule k bars))
    (hW : IsQTamePersistenceModule (decoratedBarModule k other)) :
    persistenceBottleneckDistance (persistenceDiagramBar (decoratedBarModule k bars))
        (persistenceDiagramBar (decoratedBarModule k other)) =
      persistenceBottleneckDistance (fun i => (bars i).toPersistenceBar) (fun j => (other j).toPersistenceBar) := by
  obtain ⟨e, he⟩ := exists_persistenceDiagramLabel_equiv_of_decoratedBarModule k bars hV
  obtain ⟨f, hf⟩ := exists_persistenceDiagramLabel_equiv_of_decoratedBarModule k other hW
  rw [← funext he, ← funext hf]
  exact persistenceBottleneckDistance_reindex (fun i => (bars i).toPersistenceBar)
    (fun j => (other j).toPersistenceBar) e f

end MetricReconstruction
