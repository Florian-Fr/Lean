module

import RipsApproximation
import RipsApproximation.Basic
import RipsApproximation.Factorization
import RipsApproximation.Filtrations
import RipsApproximation.GraphSpaces
import RipsApproximation.Exponential
import RipsApproximation.HomotopyApproximations
import RipsApproximation.Slices
import RipsApproximation.LargeGirth
import RipsApproximation.Superlinear
import RipsApproximation.Exponent
import TopComb.PersistenceModules.FreePresentations

/-! The statements of the results of arXiv:2607.06524, the definitions in them, and the axioms. -/

open RipsApproximation TopComb TopComb.PersistenceModules CategoryTheory

set_option pp.funBinderTypes true in
/--
info: constructor TopComb.SimplicialComplexCat.of.{u} : (carrier : Type u) →
  AbstractSimplicialComplex carrier → SimplicialComplexCat
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SimplicialComplexCat.of

/--
info: 'TopComb.SimplicialComplexCat.of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.of

set_option pp.funBinderTypes true in
/--
info: structure TopComb.SimplicialComplexCat.{u} : Type (u + 1)
number of parameters: 0
fields:
  TopComb.SimplicialComplexCat.carrier : Type u
  TopComb.SimplicialComplexCat.complex : AbstractSimplicialComplex self.carrier
constructor:
  TopComb.SimplicialComplexCat.of.{u} (carrier : Type u) (complex : AbstractSimplicialComplex
    carrier) :
    SimplicialComplexCat
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SimplicialComplexCat

/--
info: 'TopComb.SimplicialComplexCat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat

set_option pp.funBinderTypes true in
/--
info: @[reducible] def RipsApproximation.SCpx : Type 1 :=
SimplicialComplexCat
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.SCpx

/--
info: 'RipsApproximation.SCpx' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.SCpx

set_option pp.funBinderTypes true in
/--
info: @[reducible] def TopComb.SimplicialComplexCat.carrier.{u} : SimplicialComplexCat → Type u :=
fun (self : SimplicialComplexCat) => self.1
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SimplicialComplexCat.carrier

/--
info: 'TopComb.SimplicialComplexCat.carrier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.carrier

set_option pp.funBinderTypes true in
/--
info: @[reducible] def TopComb.SimplicialComplexCat.complex.{u} : (self : SimplicialComplexCat) →
  AbstractSimplicialComplex self.carrier :=
fun (self : SimplicialComplexCat) => self.2
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SimplicialComplexCat.complex

/--
info: 'TopComb.SimplicialComplexCat.complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.complex

set_option pp.funBinderTypes true in
/--
info: @[reducible] def TopComb.SimplicialComplexCat.Map.{u} : SimplicialComplexCat →
    SimplicialComplexCat → Type u :=
fun (X Y : SimplicialComplexCat) => X.complex.SimplicialMap
    Y.complex.toPreAbstractSimplicialComplex
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SimplicialComplexCat.Map

/--
info: 'TopComb.SimplicialComplexCat.Map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.Map

set_option pp.funBinderTypes true in
/--
info: def TopComb.SimplicialComplexCat.Map.mk.{u} : {X Y : SimplicialComplexCat} →
  [inst : DecidableEq Y.carrier] →
    (f : X.carrier → Y.carrier) → (∀ σ ∈ X.complex, Finset.image f σ ∈ Y.complex) → X.Map Y :=
fun {X Y : SimplicialComplexCat} [DecidableEq Y.carrier] (f : X.carrier → Y.carrier)
    (hf : ∀ σ ∈ X.complex, Finset.image f σ ∈ Y.complex) =>
  { toFun := f, map_face' := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SimplicialComplexCat.Map.mk

/--
info: 'TopComb.SimplicialComplexCat.Map.mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.Map.mk

set_option pp.funBinderTypes true in
/--
info: def TopComb.SimplicialComplexCat.Map.toFun.{u} : {X Y : SimplicialComplexCat} → X.Map Y →
    X.carrier → Y.carrier :=
fun {X Y : SimplicialComplexCat} (f : X.Map Y) => f.toFun
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SimplicialComplexCat.Map.toFun

/--
info: 'TopComb.SimplicialComplexCat.Map.toFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.Map.toFun

set_option pp.funBinderTypes true in
/--
info: @[instance_reducible] def TopComb.SimplicialComplexCat.instCategory.{u} : Category.{u, u +
    1} SimplicialComplexCat :=
{ Hom := SimplicialComplexCat.Map, id := fun (X : SimplicialComplexCat) =>
    SimplicialComplexCat.Map.mk id ⋯,
  comp := fun {X Y Z : SimplicialComplexCat} (f : X.Map Y) (g : Y.Map Z) =>
    SimplicialComplexCat.Map.mk (g.toFun ∘ f.toFun) ⋯,
  id_comp := @SimplicialComplexCat.instCategory._proof_3, comp_id :=
    @SimplicialComplexCat.instCategory._proof_4,
  assoc := @SimplicialComplexCat.instCategory._proof_5 }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SimplicialComplexCat.instCategory

/--
info: 'TopComb.SimplicialComplexCat.instCategory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.instCategory

set_option pp.funBinderTypes true in
/--
info: def TopComb.PersistenceModules.birthInclusion.{u_1} : {P : Type u_1} →
  [inst : Preorder P] → {ι : Type} → (b : ι → P) → {v w : P} → v ≤ w → { i : ι // b i ≤ v } → { i
    : ι // b i ≤ w } :=
fun {P : Type u_1} [Preorder P] {ι : Type} (b : ι → P) {v w : P} (h : v ≤ w) (i : { i : ι // b i
    ≤ v }) => ⟨↑i, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.birthInclusion

/--
info: 'TopComb.PersistenceModules.birthInclusion' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.birthInclusion

set_option pp.funBinderTypes true in
/--
info: def TopComb.PersistenceModules.freeModule.{u, u_1} : {P : Type u_1} →
  [inst : Preorder P] → (k : Type u) → [inst_1 : Field k] → {ι : Type} → (ι → P) → P ⥤ ModuleCat
    k :=
fun {P : Type u_1} [Preorder P] (k : Type u) [Field k] {ι : Type} (b : ι → P) =>
  { obj := fun (v : P) => ↧({ i : ι // b i ≤ v } →₀ k),
    map := fun {X Y : P} (h : X ⟶ Y) => ModuleCat.ofHom (Finsupp.lmapDomain k k (birthInclusion b
    ⋯)), map_id := ⋯,
    map_comp := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.freeModule

/--
info: 'TopComb.PersistenceModules.freeModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.freeModule

set_option pp.funBinderTypes true in
/--
info: structure TopComb.PersistenceModules.FreePresentation.{u, u_1} {P : Type u_1} [Preorder P]
    {k : Type u} [Field k]
  (M : P ⥤ ModuleCat k) (ι₁ ι₀ : Type) : Type (max u u_1)
number of parameters: 7
fields:
  TopComb.PersistenceModules.FreePresentation.births₁ : ι₁ → P
  TopComb.PersistenceModules.FreePresentation.births₀ : ι₀ → P
  TopComb.PersistenceModules.FreePresentation.d : freeModule k self.births₁ ⟶ freeModule k
    self.births₀
  TopComb.PersistenceModules.FreePresentation.π : freeModule k self.births₀ ⟶ M
  TopComb.PersistenceModules.FreePresentation.surjective : ∀ (v : P),
      Function.Surjective ⇑(ModuleCat.Hom.hom (self.π.app v))
  TopComb.PersistenceModules.FreePresentation.exact : ∀ (v : P),
      Function.Exact ⇑(ModuleCat.Hom.hom (self.d.app v)) ⇑(ModuleCat.Hom.hom (self.π.app v))
constructor:
  TopComb.PersistenceModules.FreePresentation.mk.{u, u_1} {P : Type u_1} [Preorder P] {k : Type
    u} [Field k]
    {M : P ⥤ ModuleCat k} {ι₁ ι₀ : Type} (births₁ : ι₁ → P) (births₀ : ι₀ → P)
    (d : freeModule k births₁ ⟶ freeModule k births₀) (π : freeModule k births₀ ⟶ M)
    (surjective : ∀ (v : P), Function.Surjective ⇑(ModuleCat.Hom.hom (π.app v)))
    (exact : ∀ (v : P), Function.Exact ⇑(ModuleCat.Hom.hom (d.app v)) ⇑(ModuleCat.Hom.hom (π.app
    v))) :
    FreePresentation M ι₁ ι₀
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.FreePresentation

/--
info: 'TopComb.PersistenceModules.FreePresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.FreePresentation

set_option pp.funBinderTypes true in
/--
info: def TopComb.PersistenceModules.IsFinitelyPresented.{u, u_1} : {P : Type u_1} →
  [inst : Preorder P] → {k : Type u} → [inst_1 : Field k] → P ⥤ ModuleCat k → Prop :=
fun {P : Type u_1} [Preorder P] {k : Type u} [Field k] (M : P ⥤ ModuleCat k) =>
  ∃ (m : ℕ) (n : ℕ), Nonempty (FreePresentation M (Fin m) (Fin n))
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.IsFinitelyPresented

/--
info: 'TopComb.PersistenceModules.IsFinitelyPresented' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.IsFinitelyPresented

set_option pp.funBinderTypes true in
/--
info: @[reducible] def TopComb.SimplicialComplexCat.vertexOrder.{u} : (X : SimplicialComplexCat)
    → LinearOrder X.carrier :=
fun (X : SimplicialComplexCat) =>
  { toPartialOrder := (linearOrderOfSTO WellOrderingRel).toPartialOrder,
    toMin := (linearOrderOfSTO WellOrderingRel).toMin, toMax := (linearOrderOfSTO
    WellOrderingRel).toMax,
    toOrd := (linearOrderOfSTO WellOrderingRel).toOrd, le_total := ⋯, toDecidableLE :=
    LinearOrder.toDecidableLE,
    toDecidableEq := Classical.decEq X.carrier, toDecidableLT := LinearOrder.toDecidableLT,
    min_def := ⋯, max_def := ⋯,
    compare_eq_compareOfLessAndEq := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SimplicialComplexCat.vertexOrder

/--
info: 'TopComb.SimplicialComplexCat.vertexOrder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.vertexOrder

set_option pp.funBinderTypes true in
/--
info: def TopComb.SimplicialComplexCat.chainComplex.{u, v} : (R : Type v) →
  [inst : Ring R] → SimplicialComplexCat ⥤ ChainComplex (ModuleCat R) ℕ :=
fun (R : Type v) [Ring R] =>
  { obj := fun (X : SimplicialComplexCat) => TauCeti.orderedSimplicialChainComplex X.complex R,
    map := fun {X Y : SimplicialComplexCat} (f : X ⟶ Y) =>
    TauCeti.orderedSimplicialChainComplexMap R f, map_id := ⋯,
    map_comp := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SimplicialComplexCat.chainComplex

/--
info: 'TopComb.SimplicialComplexCat.chainComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.chainComplex

set_option pp.funBinderTypes true in
/--
info: def TopComb.SimplicialComplexCat.chains.{u, v} : (R : Type v) →
  [inst : Ring R] → ℕ → SimplicialComplexCat ⥤ ModuleCat R :=
fun (R : Type v) [Ring R] (n : ℕ) =>
  SimplicialComplexCat.chainComplex R ⋙ HomologicalComplex.eval (ModuleCat R) (ComplexShape.down
    ℕ) n
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SimplicialComplexCat.chains

/--
info: 'TopComb.SimplicialComplexCat.chains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.chains

set_option pp.funBinderTypes true in
/--
info: @[reducible] def RipsApproximation.chains.{u, u_1} : {P : Type u_1} →
  [inst : Preorder P] → (k : Type u) → [inst_1 : Field k] → P ⥤ SCpx → ℕ → P ⥤ ModuleCat k :=
fun {P : Type u_1} [Preorder P] (k : Type u) [Field k] (F : P ⥤ SCpx) (i : ℕ) => F ⋙
    SimplicialComplexCat.chains k i
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.chains

/--
info: 'RipsApproximation.chains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.chains

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.IsFinitelyPresented.{u, u_1} : {P : Type u_1} →
  [inst : Preorder P] → (k : Type u) → [Field k] → P ⥤ SCpx → Prop :=
fun {P : Type u_1} [Preorder P] (k : Type u) [Field k] (F : P ⥤ SCpx) =>
  (∀ (i : ℕ), PersistenceModules.IsFinitelyPresented (chains k F i)) ∧
    ∃ (N : ℕ), ∀ (i : ℕ), N ≤ i → ∀ (p : P), Subsingleton ↑((chains k F i).obj p)
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.IsFinitelyPresented

/--
info: 'RipsApproximation.IsFinitelyPresented' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.IsFinitelyPresented

set_option pp.funBinderTypes true in
/--
info: def TopComb.PersistenceModules.betti₀.{u, u_1} : {P : Type u_1} →
  [inst : Preorder P] → {k : Type u} → [inst_1 : Field k] → P ⥤ ModuleCat k → ℕ :=
fun {P : Type u_1} [Preorder P] {k : Type u} [Field k] (M : P ⥤ ModuleCat k) =>
  sInf {n : ℕ | ∃ (m : ℕ), Nonempty (FreePresentation M (Fin m) (Fin n))}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.betti₀

/--
info: 'TopComb.PersistenceModules.betti₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.betti₀

set_option pp.funBinderTypes true in
/--
info: def TopComb.PersistenceModules.betti₁.{u, u_1} : {P : Type u_1} →
  [inst : Preorder P] → {k : Type u} → [inst_1 : Field k] → P ⥤ ModuleCat k → ℕ :=
fun {P : Type u_1} [Preorder P] {k : Type u} [Field k] (M : P ⥤ ModuleCat k) =>
  sInf {m : ℕ | ∃ (n : ℕ), Nonempty (FreePresentation M (Fin m) (Fin n))}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.betti₁

/--
info: 'TopComb.PersistenceModules.betti₁' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.betti₁

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.size.{u, u_1} : {P : Type u_1} → [inst : Preorder P] → (k : Type u) →
    [Field k] → P ⥤ SCpx → ℕ :=
fun {P : Type u_1} [Preorder P] (k : Type u) [Field k] (F : P ⥤ SCpx) =>
  betti₁ (chains k F 0) + ∑ᶠ (i : ℕ), betti₀ (chains k F i)
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.size

/--
info: 'RipsApproximation.size' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.size

set_option pp.funBinderTypes true in
/--
info: structure RipsApproximation.FiniteMetricSpace : Type 1
number of parameters: 0
fields:
  RipsApproximation.FiniteMetricSpace.carrier : Type
  RipsApproximation.FiniteMetricSpace.metricSpace : MetricSpace self.carrier
  RipsApproximation.FiniteMetricSpace.fintype : Fintype self.carrier
constructor:
  RipsApproximation.FiniteMetricSpace.mk (carrier : Type) [metricSpace : MetricSpace carrier]
    [fintype : Fintype carrier] : FiniteMetricSpace
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.FiniteMetricSpace

/--
info: 'RipsApproximation.FiniteMetricSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.FiniteMetricSpace

set_option pp.funBinderTypes true in
/--
info: @[reducible] def RipsApproximation.FiniteMetricSpace.carrier : FiniteMetricSpace → Type :=
fun (self : FiniteMetricSpace) => self.1
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.FiniteMetricSpace.carrier

/--
info: 'RipsApproximation.FiniteMetricSpace.carrier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.FiniteMetricSpace.carrier

set_option pp.funBinderTypes true in
/--
info: @[reducible] def RipsApproximation.FiniteMetricSpace.metricSpace : (self :
    FiniteMetricSpace) →
  MetricSpace self.carrier :=
fun (self : FiniteMetricSpace) => self.2
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.FiniteMetricSpace.metricSpace

/--
info: 'RipsApproximation.FiniteMetricSpace.metricSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.FiniteMetricSpace.metricSpace

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.ripsComplexAt : (X : FiniteMetricSpace) → NNReal →
    AbstractSimplicialComplex X.carrier :=
fun (X : FiniteMetricSpace) (r : NNReal) =>
  { faces := {σ : Finset X.carrier | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ ↑r},
    isRelLowerSet_faces := ⋯,
    singleton_mem := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.ripsComplexAt

/--
info: 'RipsApproximation.ripsComplexAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.ripsComplexAt

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.cechComplexAt : (X : FiniteMetricSpace) → NNReal →
    AbstractSimplicialComplex X.carrier :=
fun (X : FiniteMetricSpace) (r : NNReal) =>
  { faces := {σ : Finset X.carrier | σ.Nonempty ∧ ∃ (y : X.carrier), ∀ x ∈ σ, y ∈
    Metric.closedBall x ↑r},
    isRelLowerSet_faces := ⋯, singleton_mem := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.cechComplexAt

/--
info: 'RipsApproximation.cechComplexAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.cechComplexAt

set_option pp.funBinderTypes true in
/--
info: structure TopComb.PersistenceModules.Inflation.{u_1} (P : Type u_1) [Preorder P] : Type u_1
number of parameters: 2
parents:
  TopComb.PersistenceModules.Inflation.toOrderHom : P →o P
fields:
  OrderHom.toFun : P → P
  OrderHom.monotone' : Monotone self.toFun
  TopComb.PersistenceModules.Inflation.le_map : ∀ (p : P), p ≤ self.toFun p
constructor:
  TopComb.PersistenceModules.Inflation.mk.{u_1} {P : Type u_1} [Preorder P] (toOrderHom : P →o P)
    (le_map : ∀ (p : P), p ≤ toOrderHom.toFun p) : Inflation P
field notation resolution order:
  TopComb.PersistenceModules.Inflation, OrderHom
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.Inflation

/--
info: 'TopComb.PersistenceModules.Inflation' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.Inflation

set_option pp.funBinderTypes true in
/--
info: structure TopComb.PersistenceModules.InterleavingIndex.{u_1} {P : Type u_1} [Preorder P] (s
    : Inflation P) : Type u_1
number of parameters: 3
fields:
  TopComb.PersistenceModules.InterleavingIndex.index : P
  TopComb.PersistenceModules.InterleavingIndex.side : Bool
constructor:
  TopComb.PersistenceModules.InterleavingIndex.mk.{u_1} {P : Type u_1} [Preorder P] {s :
    Inflation P} (index : P)
    (side : Bool) : InterleavingIndex s
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.InterleavingIndex

/--
info: 'TopComb.PersistenceModules.InterleavingIndex' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.InterleavingIndex

set_option pp.funBinderTypes true in
/--
info: @[reducible] def TopComb.PersistenceModules.Inflation.toOrderHom.{u_1} : {P : Type u_1} →
  [inst : Preorder P] → Inflation P → P →o P :=
fun (P : Type u_1) [Preorder P] (self : Inflation P) => self.1
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.Inflation.toOrderHom

/--
info: 'TopComb.PersistenceModules.Inflation.toOrderHom' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.Inflation.toOrderHom

set_option pp.funBinderTypes true in
/--
info: @[reducible] def TopComb.PersistenceModules.InterleavingIndex.index.{u_1} : {P : Type u_1} →
  [inst : Preorder P] → {s : Inflation P} → InterleavingIndex s → P :=
fun (P : Type u_1) [Preorder P] (s : Inflation P) (self : InterleavingIndex s) => self.1
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.InterleavingIndex.index

/--
info: 'TopComb.PersistenceModules.InterleavingIndex.index' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.InterleavingIndex.index

set_option pp.funBinderTypes true in
/--
info: @[reducible] def TopComb.PersistenceModules.InterleavingIndex.side.{u_1} : {P : Type u_1} →
  [inst : Preorder P] → {s : Inflation P} → InterleavingIndex s → Bool :=
fun (P : Type u_1) [Preorder P] (s : Inflation P) (self : InterleavingIndex s) => self.2
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.InterleavingIndex.side

/--
info: 'TopComb.PersistenceModules.InterleavingIndex.side' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.InterleavingIndex.side

set_option pp.funBinderTypes true in
/--
info: @[instance_reducible] def TopComb.PersistenceModules.instPreorderInterleavingIndex.{u_1} :
    {P : Type u_1} →
  [inst : Preorder P] → (s : Inflation P) → Preorder (InterleavingIndex s) :=
fun {P : Type u_1} [Preorder P] (s : Inflation P) =>
  { le := fun (a b : InterleavingIndex s) => s.toOrderHom a.index ≤ b.index ∨ a.side = b.side ∧
    a.index ≤ b.index,
    le_refl := ⋯, le_trans := ⋯, lt_iff_le_not_ge := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.instPreorderInterleavingIndex

/--
info: 'TopComb.PersistenceModules.instPreorderInterleavingIndex' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.instPreorderInterleavingIndex

set_option pp.funBinderTypes true in
/--
info: def TopComb.PersistenceModules.InterleavingIndex.incl.{u_1} : {P : Type u_1} →
  [inst : Preorder P] → (s : Inflation P) → Bool → P ⥤ InterleavingIndex s :=
fun {P : Type u_1} [Preorder P] (s : Inflation P) (e : Bool) => Monotone.functor ⋯
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.InterleavingIndex.incl

/--
info: 'TopComb.PersistenceModules.InterleavingIndex.incl' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.InterleavingIndex.incl

set_option pp.funBinderTypes true in
/--
info: def TopComb.PersistenceModules.IsInterleaved.{u_1, v_1, u_3} : {P : Type u_1} →
  [inst : Preorder P] → {C : Type u_3} → [inst_1 : Category.{v_1, u_3} C] → Inflation P → P ⥤ C →
    P ⥤ C → Prop :=
fun {P : Type u_1} [Preorder P] {C : Type u_3} [Category.{v_1, u_3} C] (s : Inflation P) (M N : P
    ⥤ C) =>
  ∃ (Z : InterleavingIndex s ⥤ C),
    Nonempty (InterleavingIndex.incl s false ⋙ Z ≅ M) ∧ Nonempty (InterleavingIndex.incl s true ⋙
    Z ≅ N)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.IsInterleaved

/--
info: 'TopComb.PersistenceModules.IsInterleaved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.IsInterleaved

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.scaling : {c : NNReal} → 1 ≤ c → Inflation NNReal :=
fun {c : NNReal} (hc : 1 ≤ c) => { toFun := fun (r : NNReal) => c * r, monotone' := ⋯, le_map :=
    ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.scaling

/--
info: 'RipsApproximation.scaling' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.scaling

set_option pp.funBinderTypes true in
/--
info: def TopComb.SimplicialComplexCat.homology.{u, v} : (R : Type v) →
  [inst : Ring R] → ℕ → SimplicialComplexCat ⥤ ModuleCat R :=
fun (R : Type v) [Ring R] (n : ℕ) =>
  SimplicialComplexCat.chainComplex R ⋙ HomologicalComplex.homologyFunctor (ModuleCat R)
    (ComplexShape.down ℕ) n
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SimplicialComplexCat.homology

/--
info: 'TopComb.SimplicialComplexCat.homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.homology

set_option pp.funBinderTypes true in
/--
info: @[reducible] def RipsApproximation.homology.{u, u_1} : {P : Type u_1} →
  [inst : Preorder P] → (k : Type u) → [inst_1 : Field k] → P ⥤ SCpx → ℕ → P ⥤ ModuleCat k :=
fun {P : Type u_1} [Preorder P] (k : Type u) [Field k] (F : P ⥤ SCpx) (i : ℕ) => F ⋙
    SimplicialComplexCat.homology k i
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.homology

/--
info: 'RipsApproximation.homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.homology

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.structureRank.{u, u_1} : {P : Type u_1} →
  [inst : Preorder P] → {k : Type u} → [inst_1 : Field k] → P ⥤ ModuleCat k → {p q : P} → p ≤ q →
    ℕ :=
fun {P : Type u_1} [Preorder P] {k : Type u} [Field k] (M : P ⥤ ModuleCat k) {p q : P} (h : p ≤
    q) =>
  Module.finrank k ↥(ModuleCat.Hom.hom (M.map (homOfLE h))).range
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.structureRank

/--
info: 'RipsApproximation.structureRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.structureRank

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.IsApproximation.{u} : (k : Type u) →
  [Field k] → {c : NNReal} → 1 ≤ c → NNReal ⥤ SCpx → NNReal ⥤ SCpx → Prop :=
fun (k : Type u) [Field k] {c : NNReal} (hc : 1 ≤ c) (F G : NNReal ⥤ SCpx) =>
  ∀ (i : ℕ), IsInterleaved (scaling hc) (homology k F i) (homology k G i)
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.IsApproximation

/--
info: 'RipsApproximation.IsApproximation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.IsApproximation

set_option pp.funBinderTypes true in
/--
info: def TopComb.SimplicialComplexCat.ofMap.{u} : {X Y : SimplicialComplexCat} →
  [inst : DecidableEq Y.carrier] →
    (f : X.carrier → Y.carrier) → (∀ σ ∈ X.complex, Finset.image f σ ∈ Y.complex) → (X ⟶ Y) :=
fun {X Y : SimplicialComplexCat} [DecidableEq Y.carrier] (f : X.carrier → Y.carrier)
    (hf : ∀ σ ∈ X.complex, Finset.image f σ ∈ Y.complex) =>
  SimplicialComplexCat.Map.mk f hf
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SimplicialComplexCat.ofMap

/--
info: 'TopComb.SimplicialComplexCat.ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.ofMap

set_option pp.funBinderTypes true in
/--
info: def TopComb.SimplicialComplexCat.ofMonotone.{u_1} : {P : Type u_1} →
  [inst : Preorder P] →
    {V : Type} → (K : P → AbstractSimplicialComplex V) → (∀ (p q : P), p ≤ q → K p ≤ K q) → P ⥤
    SimplicialComplexCat :=
fun {P : Type u_1} [Preorder P] {V : Type} (K : P → AbstractSimplicialComplex V)
    (hK : ∀ (p q : P), p ≤ q → K p ≤ K q) =>
  { obj := fun (p : P) => { carrier := V, complex := K p },
    map := fun {p q : P} (h : p ⟶ q) => SimplicialComplexCat.ofMap id ⋯, map_id := ⋯, map_comp :=
    ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SimplicialComplexCat.ofMonotone

/--
info: 'TopComb.SimplicialComplexCat.ofMonotone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.ofMonotone

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.rips : FiniteMetricSpace → NNReal ⥤ SCpx :=
fun (X : FiniteMetricSpace) => SimplicialComplexCat.ofMonotone (ripsComplexAt X) ⋯
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.rips

/--
info: 'RipsApproximation.rips' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.rips

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.cech : FiniteMetricSpace → NNReal ⥤ SCpx :=
fun (X : FiniteMetricSpace) => SimplicialComplexCat.ofMonotone (cechComplexAt X) ⋯
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.cech

/--
info: 'RipsApproximation.cech' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.cech

set_option pp.funBinderTypes true in
/--
info: @[reducible] def RipsApproximation.FiniteMetricSpace.fintype : (self : FiniteMetricSpace) →
    Fintype self.carrier :=
fun (self : FiniteMetricSpace) => self.3
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.FiniteMetricSpace.fintype

/--
info: 'RipsApproximation.FiniteMetricSpace.fintype' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.FiniteMetricSpace.fintype

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.FiniteMetricSpace.card : FiniteMetricSpace → ℕ :=
fun (X : FiniteMetricSpace) => Fintype.card X.carrier
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.FiniteMetricSpace.card

/--
info: 'RipsApproximation.FiniteMetricSpace.card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.FiniteMetricSpace.card

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.graphSpace : {V : Type} → [Fintype V] → (G : SimpleGraph V) →
    G.Connected → FiniteMetricSpace :=
fun {V : Type} [inst : Fintype V] (G : SimpleGraph V) (hG : G.Connected) =>
  { carrier := V,
    metricSpace :=
      { dist := fun (u v : V) => ↑(G.dist u v), dist_self := ⋯, dist_comm := ⋯, dist_triangle :=
    ⋯, edist_dist := ⋯,
        uniformity_dist := ⋯, cobounded_sets := ⋯, eq_of_dist_eq_zero := ⋯ },
    fintype := inst }
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.graphSpace

/--
info: 'RipsApproximation.graphSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.graphSpace

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.cliqueComplex.{u_1} : {V : Type u_1} → SimpleGraph V →
    AbstractSimplicialComplex V :=
fun {V : Type u_1} (G : SimpleGraph V) =>
  { faces := {σ : Finset V | σ.Nonempty ∧ G.IsClique ↑σ}, isRelLowerSet_faces := ⋯, singleton_mem
    := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.cliqueComplex

/--
info: 'RipsApproximation.cliqueComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.cliqueComplex

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.graphPower.{u_1} : {V : Type u_1} → SimpleGraph V → ℕ → SimpleGraph V
    :=
fun {V : Type u_1} (G : SimpleGraph V) (j : ℕ) =>
  { Adj := fun (u v : V) => u ≠ v ∧ G.edist u v ≤ ↑j, symm := ⋯, loopless := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.graphPower

/--
info: 'RipsApproximation.graphPower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.graphPower

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.multipartiteSpace : ℕ → ℕ → FiniteMetricSpace :=
fun (n m : ℕ) => graphSpace (SimpleGraph.completeEquipartiteGraph (n + 2) (m + 1)) ⋯
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.multipartiteSpace

/--
info: 'RipsApproximation.multipartiteSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.multipartiteSpace

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.spaceX : ℕ → FiniteMetricSpace :=
fun (n : ℕ) => multipartiteSpace (n - 2) 4
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.spaceX

/--
info: 'RipsApproximation.spaceX' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.spaceX

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.spaceY : ℕ → ℕ → FiniteMetricSpace :=
fun (i n : ℕ) => multipartiteSpace (i - 1) (n - 1)
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.spaceY

/--
info: 'RipsApproximation.spaceY' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.spaceY

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.IsObjectwiseHomotopyEquivalence.{u_1} : {P : Type u_1} →
  [inst : Preorder P] → {F G : P ⥤ TopCat} → (F ⟶ G) → Prop :=
fun {P : Type u_1} [Preorder P] {F G : P ⥤ TopCat} (η : F ⟶ G) =>
  ∀ (p : P), ∃ (e : ContinuousMap.HomotopyEquiv ↑(F.obj p) ↑(G.obj p)), e.toFun = TopCat.Hom.hom
    (η.app p)
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.IsObjectwiseHomotopyEquivalence

/--
info: 'RipsApproximation.IsObjectwiseHomotopyEquivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.IsObjectwiseHomotopyEquivalence

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.WeaklyEquivalent.{u_1} : {P : Type u_1} → [inst : Preorder P] → P ⥤
    TopCat → P ⥤ TopCat → Prop :=
fun {P : Type u_1} [Preorder P] =>
  Relation.EqvGen fun (F G : P ⥤ TopCat) => ∃ (η : F ⟶ G), IsObjectwiseHomotopyEquivalence η
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.WeaklyEquivalent

/--
info: 'RipsApproximation.WeaklyEquivalent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.WeaklyEquivalent

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.IsHomotopyInterleaved.{u_1} : {P : Type u_1} →
  [inst : Preorder P] → Inflation P → P ⥤ TopCat → P ⥤ TopCat → Prop :=
fun {P : Type u_1} [Preorder P] (s : Inflation P) (F G : P ⥤ TopCat) =>
  ∃ (F' : P ⥤ TopCat) (G' : P ⥤ TopCat), IsInterleaved s F' G' ∧ WeaklyEquivalent F F' ∧
    WeaklyEquivalent G G'
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.IsHomotopyInterleaved

/--
info: 'RipsApproximation.IsHomotopyInterleaved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.IsHomotopyInterleaved

set_option pp.funBinderTypes true in
/--
info: def TopComb.SimplicialComplexCat.realization.{u} : SimplicialComplexCat ⥤ TopCat :=
{ obj := fun (X : SimplicialComplexCat) => ↧X.complex.Realization,
  map := fun {X Y : SimplicialComplexCat} (f : X ⟶ Y) =>
    TopCat.ofHom (PreAbstractSimplicialComplex.SimplicialMap.realizationMap f),
  map_id := ⋯, map_comp := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SimplicialComplexCat.realization

/--
info: 'TopComb.SimplicialComplexCat.realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.realization

set_option pp.funBinderTypes true in
/--
info: @[reducible] def RipsApproximation.realization.{u_1} : {P : Type u_1} → [inst : Preorder P]
    → P ⥤ SCpx → P ⥤ TopCat :=
fun {P : Type u_1} [Preorder P] (F : P ⥤ SCpx) => F ⋙ SimplicialComplexCat.realization
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.realization

/--
info: 'RipsApproximation.realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.realization

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.IsHomotopyApproximation : {c : NNReal} → 1 ≤ c → NNReal ⥤ SCpx →
    NNReal ⥤ SCpx → Prop :=
fun {c : NNReal} (hc : 1 ≤ c) (F G : NNReal ⥤ SCpx) =>
  IsHomotopyInterleaved (scaling hc) (realization F) (realization G)
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.IsHomotopyApproximation

/--
info: 'RipsApproximation.IsHomotopyApproximation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.IsHomotopyApproximation

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.scaling₂.{u_2} : (T : Type u_2) →
  [inst : Preorder T] → {c : NNReal} → 1 ≤ c → Inflation (T × NNReal) :=
fun (T : Type u_2) [Preorder T] {c : NNReal} (hc : 1 ≤ c) =>
  { toFun := fun (p : T × NNReal) => (p.1, c * p.2), monotone' := ⋯, le_map := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.scaling₂

/--
info: 'RipsApproximation.scaling₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.scaling₂

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.IsHomotopyApproximation₂.{u_2} : {T : Type u_2} →
  [inst : Preorder T] → {c : NNReal} → 1 ≤ c → T × NNReal ⥤ SCpx → T × NNReal ⥤ SCpx → Prop :=
fun {T : Type u_2} [Preorder T] {c : NNReal} (hc : 1 ≤ c) (F G : T × NNReal ⥤ SCpx) =>
  IsHomotopyInterleaved (scaling₂ T hc) (realization F) (realization G)
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.IsHomotopyApproximation₂

/--
info: 'RipsApproximation.IsHomotopyApproximation₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.IsHomotopyApproximation₂

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.IsApproximation₂.{u, u_2} : (k : Type u) →
  [Field k] →
    {T : Type u_2} → [inst : Preorder T] → {c : NNReal} → 1 ≤ c → T × NNReal ⥤ SCpx → T × NNReal
    ⥤ SCpx → Prop :=
fun (k : Type u) [Field k] {T : Type u_2} [Preorder T] {c : NNReal} (hc : 1 ≤ c) (F G : T ×
    NNReal ⥤ SCpx) =>
  ∀ (i : ℕ), IsInterleaved (scaling₂ T hc) (homology k F i) (homology k G i)
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.IsApproximation₂

/--
info: 'RipsApproximation.IsApproximation₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.IsApproximation₂

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.sliceMap.{u_1} : {T : Type u_1} → [inst : Preorder T] → T → NNReal →o
    T × NNReal :=
fun {T : Type u_1} [Preorder T] (t₀ : T) => { toFun := fun (r : NNReal) => (t₀, r), monotone' :=
    ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.sliceMap

/--
info: 'RipsApproximation.sliceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.sliceMap

set_option pp.funBinderTypes true in
/--
info: @[reducible] def RipsApproximation.slice.{u_1, v_1, u_2} : {T : Type u_1} →
  [inst : Preorder T] → {C : Type u_2} → [inst_1 : Category.{v_1, u_2} C] → T × NNReal ⥤ C → T →
    NNReal ⥤ C :=
fun {T : Type u_1} [Preorder T] {C : Type u_2} [Category.{v_1, u_2} C] (F : T × NNReal ⥤ C) (t₀ :
    T) => ⋯.functor ⋙ F
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.slice

/--
info: 'RipsApproximation.slice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.slice

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.ContainsSlice.{u_1} : {T : Type u_1} →
  [inst : Preorder T] → T × NNReal ⥤ SCpx → NNReal ⥤ SCpx → Prop :=
fun {T : Type u_1} [Preorder T] (B : T × NNReal ⥤ SCpx) (G : NNReal ⥤ SCpx) =>
  ∃ (t₀ : T), WeaklyEquivalent (realization (slice B t₀)) (realization G)
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.ContainsSlice

/--
info: 'RipsApproximation.ContainsSlice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.ContainsSlice

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.alpha : NNReal → ℝ :=
fun (c : NNReal) =>
  have m := ⌊3 / 2 * ↑⌊c ^ 2⌋₊⌋₊;
  1 / max 3 (↑⌊3 * ↑m / 2⌋₊ - 1)
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.alpha

/--
info: 'RipsApproximation.alpha' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.alpha

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.kc : NNReal → ℕ :=
fun (c : NNReal) => sInf {k : ℕ | Odd k ∧ 1 < k ∧ 3 * ↑⌊c ^ 2⌋₊ - 4 ≤ ↑k}
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.kc

/--
info: 'RipsApproximation.kc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.kc

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.dc : NNReal → ℕ :=
fun (c : NNReal) => kc c - (kc c + 2) / 4 + 1
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.dc

/--
info: 'RipsApproximation.dc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.dc

set_option pp.funBinderTypes true in
/--
info: def RipsApproximation.graphComplex.{u_1} : {V : Type u_1} → SimpleGraph V →
    AbstractSimplicialComplex V :=
fun {V : Type u_1} (G : SimpleGraph V) =>
  { faces := {σ : Finset V | σ.Nonempty ∧ σ.card ≤ 2 ∧ G.IsClique ↑σ}, isRelLowerSet_faces := ⋯,
    singleton_mem := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print RipsApproximation.graphComplex

/--
info: 'RipsApproximation.graphComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.graphComplex

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.IsFinitelyPresented.betti₀_le_size.{u, u_1} {P : Type u_1} [Preorder P]
    {k : Type u} [Field k]
  {F : P ⥤ SCpx} (h : RipsApproximation.IsFinitelyPresented k F) (i : ℕ) : betti₀ (chains k F i)
    ≤ size k F
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.IsFinitelyPresented.betti₀_le_size

/--
info: 'RipsApproximation.IsFinitelyPresented.betti₀_le_size' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.IsFinitelyPresented.betti₀_le_size

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.IsFinitelyPresented.finite_carrier.{u, u_1} {P : Type u_1} [Preorder P]
    {k : Type u} [Field k]
  {F : P ⥤ SCpx} (h : RipsApproximation.IsFinitelyPresented k F) (p : P) : Finite (F.obj
    p).carrier
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.IsFinitelyPresented.finite_carrier

/--
info: 'RipsApproximation.IsFinitelyPresented.finite_carrier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.IsFinitelyPresented.finite_carrier

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.mem_ripsComplexAt {X : FiniteMetricSpace} {r : NNReal} {σ : Finset
    X.carrier} :
  σ ∈ ripsComplexAt X r ↔ σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ ↑r
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.mem_ripsComplexAt

/--
info: 'RipsApproximation.mem_ripsComplexAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.mem_ripsComplexAt

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.mem_cechComplexAt {X : FiniteMetricSpace} {r : NNReal} {σ : Finset
    X.carrier} :
  σ ∈ cechComplexAt X r ↔ σ.Nonempty ∧ ∃ (y : X.carrier), ∀ x ∈ σ, y ∈ Metric.closedBall x ↑r
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.mem_cechComplexAt

/--
info: 'RipsApproximation.mem_cechComplexAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.mem_cechComplexAt

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.lemma_3_1.{u} {k : Type u} [Field k] {c : NNReal} (hc : 1 ≤ c) {F G :
    NNReal ⥤ SCpx}
  (hF : RipsApproximation.IsFinitelyPresented k F) (i : ℕ)
  (h : IsInterleaved (scaling hc) (homology k F i) (homology k G i)) (r : NNReal) :
  structureRank (homology k G i) ⋯ ≤ Module.finrank k ↑((homology k F i).obj (c * r)) ∧
    Module.finrank k ↑((homology k F i).obj (c * r)) ≤ betti₀ (chains k F i) ∧ betti₀ (chains k F
    i) ≤ size k F
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.lemma_3_1

/--
info: 'RipsApproximation.lemma_3_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.lemma_3_1

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.IsApproximation.structureRank_le.{u} {k : Type u} [Field k] {c : NNReal}
    {hc : 1 ≤ c}
  {F G : NNReal ⥤ SCpx} (h : IsApproximation k hc F G) (hF :
    RipsApproximation.IsFinitelyPresented k F) (i : ℕ)
  (r : NNReal) : structureRank (homology k G i) ⋯ ≤ size k F
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.IsApproximation.structureRank_le

/--
info: 'RipsApproximation.IsApproximation.structureRank_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.IsApproximation.structureRank_le

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.size_ofMonotone.{u} (k : Type u) [Field k] {P V : Type} [Preorder P]
    [Finite V]
  {K : P → AbstractSimplicialComplex V} {S : Set (Finset V)} {b : Finset V → P} (hK : ∀ (p q :
    P), p ≤ q → K p ≤ K q)
  (hb : ∀ (p : P) (σ : Finset V), σ ∈ K p ↔ σ ∈ S ∧ b σ ≤ p) {q : P} (hq : ∀ σ ∈ S, b σ ≤ q) :
  size k (SimplicialComplexCat.ofMonotone K hK) = Nat.card ↑S
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.size_ofMonotone

/--
info: 'RipsApproximation.size_ofMonotone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.size_ofMonotone

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.isFinitelyPresented_rips.{u} (k : Type u) [Field k] (X :
    FiniteMetricSpace) :
  RipsApproximation.IsFinitelyPresented k (rips X)
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.isFinitelyPresented_rips

/--
info: 'RipsApproximation.isFinitelyPresented_rips' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.isFinitelyPresented_rips

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.isFinitelyPresented_cech.{u} (k : Type u) [Field k] (X :
    FiniteMetricSpace) :
  RipsApproximation.IsFinitelyPresented k (cech X)
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.isFinitelyPresented_cech

/--
info: 'RipsApproximation.isFinitelyPresented_cech' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.isFinitelyPresented_cech

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.size_rips.{u} (k : Type u) [Field k] (X : FiniteMetricSpace) : size k
    (rips X) = 2 ^ X.card - 1
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.size_rips

/--
info: 'RipsApproximation.size_rips' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.size_rips

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.size_cech.{u} (k : Type u) [Field k] (X : FiniteMetricSpace) : size k
    (cech X) = 2 ^ X.card - 1
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.size_cech

/--
info: 'RipsApproximation.size_cech' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.size_cech

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.isApproximation_refl.{u} (k : Type u) [Field k] {c : NNReal} (hc : 1 ≤ c)
    (F : NNReal ⥤ SCpx) :
  IsApproximation k hc F F
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.isApproximation_refl

/--
info: 'RipsApproximation.isApproximation_refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.isApproximation_refl

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.lemma_2_1 {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
  (∀ (s : NNReal), ripsComplexAt (graphSpace G hG) s = cliqueComplex (graphPower G ⌊s⌋₊)) ∧
    (∀ (s : NNReal), ripsComplexAt (graphSpace G hG) s = ripsComplexAt (graphSpace G hG) ↑⌊s⌋₊) ∧
      ripsComplexAt (graphSpace G hG) 1 = cliqueComplex G
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.lemma_2_1

/--
info: 'RipsApproximation.lemma_2_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.lemma_2_1

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.dist_graphSpace {V : Type} [Fintype V] {G : SimpleGraph V} (hG :
    G.Connected) (u v : V) :
  dist u v = ↑(G.dist u v)
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.dist_graphSpace

/--
info: 'RipsApproximation.dist_graphSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.dist_graphSpace

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.theorem_3_3_i.{u} (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n) :
  (spaceX n).card = 5 * n ∧
    ∀ (c : NNReal) (hc : 1 ≤ c),
      c < NNReal.sqrt 2 →
        4 ^ (↑(spaceX n).card / 5) ≤ ↑(structureRank (homology k (rips (spaceX n)) (n - 1)) ⋯) ∧
          ∀ (F : NNReal ⥤ SCpx),
            RipsApproximation.IsFinitelyPresented k F →
              IsApproximation k hc F (rips (spaceX n)) → 4 ^ (↑(spaceX n).card / 5) ≤ ↑(size k F)
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.theorem_3_3_i

/--
info: 'RipsApproximation.theorem_3_3_i' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.theorem_3_3_i

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.theorem_3_3_ii.{u} (k : Type u) [Field k] {i n : ℕ} (hi : 1 ≤ i) (hn : 1
    ≤ n) :
  (spaceY i n).card = (i + 1) * n ∧
    ∀ (c : NNReal) (hc : 1 ≤ c),
      c < NNReal.sqrt 2 →
        (↑(spaceY i n).card / (↑i + 1) - 1) ^ (i + 1) ≤ ↑(structureRank (homology k (rips (spaceY
    i n)) i) ⋯) ∧
          ∀ (F : NNReal ⥤ SCpx),
            RipsApproximation.IsFinitelyPresented k F →
              IsApproximation k hc F (rips (spaceY i n)) → (↑(spaceY i n).card / (↑i + 1) - 1) ^
    (i + 1) ≤ ↑(size k F)
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.theorem_3_3_ii

/--
info: 'RipsApproximation.theorem_3_3_ii' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.theorem_3_3_ii

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.mul_pow_card_spaceY_le {i n : ℕ} (hi : 1 ≤ i) (hn : 2 ≤ n) :
  (1 / (2 * (↑i + 1))) ^ (i + 1) * ↑(spaceY i n).card ^ (i + 1) ≤ (↑(spaceY i n).card / (↑i + 1)
    - 1) ^ (i + 1)
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.mul_pow_card_spaceY_le

/--
info: 'RipsApproximation.mul_pow_card_spaceY_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.mul_pow_card_spaceY_le

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.corollary_3_11_i.{u} (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n) :
  (spaceX n).card = 5 * n ∧
    ∀ (c : NNReal) (hc : 1 ≤ c),
      c < NNReal.sqrt 2 →
        4 ^ (↑(spaceX n).card / 5) ≤ ↑(structureRank (homology k (cech (spaceX n)) (2 * n - 2))
    ⋯) ∧
          ∀ (F : NNReal ⥤ SCpx),
            RipsApproximation.IsFinitelyPresented k F →
              IsApproximation k hc F (cech (spaceX n)) → 4 ^ (↑(spaceX n).card / 5) ≤ ↑(size k F)
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.corollary_3_11_i

/--
info: 'RipsApproximation.corollary_3_11_i' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.corollary_3_11_i

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.corollary_3_11_ii.{u} (k : Type u) [Field k] {i n : ℕ} (hi : 1 ≤ i) (hn :
    1 ≤ n) :
  (spaceY i n).card = (i + 1) * n ∧
    ∀ (c : NNReal) (hc : 1 ≤ c),
      c < NNReal.sqrt 2 →
        (↑(spaceY i n).card / (↑i + 1) - 1) ^ (i + 1) ≤ ↑(structureRank (homology k (cech (spaceY
    i n)) (2 * i)) ⋯) ∧
          ∀ (F : NNReal ⥤ SCpx),
            RipsApproximation.IsFinitelyPresented k F →
              IsApproximation k hc F (cech (spaceY i n)) → (↑(spaceY i n).card / (↑i + 1) - 1) ^
    (i + 1) ≤ ↑(size k F)
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.corollary_3_11_ii

/--
info: 'RipsApproximation.corollary_3_11_ii' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.corollary_3_11_ii

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.corollary_3_2 (k : Type) [Field k] {c : NNReal} {hc : 1 ≤ c} {F G :
    NNReal ⥤ SCpx}
  (h : IsHomotopyApproximation hc F G) : IsApproximation k hc F G
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.corollary_3_2

/--
info: 'RipsApproximation.corollary_3_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.corollary_3_2

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.corollary_3_2_two_parameters.{u_2} (k : Type) [Field k] {T : Type u_2}
    [Preorder T] {c : NNReal}
  {hc : 1 ≤ c} {F G : T × NNReal ⥤ SCpx} (h : IsHomotopyApproximation₂ hc F G) : IsApproximation₂
    k hc F G
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.corollary_3_2_two_parameters

/--
info: 'RipsApproximation.corollary_3_2_two_parameters' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.corollary_3_2_two_parameters

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.corollary_3_2_size (k : Type) [Field k] {c : NNReal} {hc : 1 ≤ c} {F G :
    NNReal ⥤ SCpx}
  (h : IsHomotopyApproximation hc F G) (hF : RipsApproximation.IsFinitelyPresented k F) (i : ℕ)
    (r : NNReal) :
  structureRank (homology k G i) ⋯ ≤ size k F
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.corollary_3_2_size

/--
info: 'RipsApproximation.corollary_3_2_size' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.corollary_3_2_size

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.lemma_3_13.{u, u_1} {T : Type u_1} [Preorder T] {k : Type u} [Field k] {c
    : NNReal} {hc : 1 ≤ c}
  {F B : T × NNReal ⥤ SCpx} (hF : RipsApproximation.IsFinitelyPresented k F) (h :
    IsApproximation₂ k hc F B) (t₀ : T) :
  RipsApproximation.IsFinitelyPresented k (slice F t₀) ∧
    IsApproximation k hc (slice F t₀) (slice B t₀) ∧ size k (slice F t₀) ≤ size k F
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.lemma_3_13

/--
info: 'RipsApproximation.lemma_3_13' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.lemma_3_13

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.corollary_3_14_X.{u_1} {T : Type u_1} [Preorder T] (k : Type) [Field k]
    {c : NNReal} (hc : 1 ≤ c)
  (hc' : c < NNReal.sqrt 2) {n : ℕ} (hn : 2 ≤ n) {B : T × NNReal ⥤ SCpx}
  (hB : ContainsSlice B (rips (spaceX n)) ∨ ContainsSlice B (cech (spaceX n))) {F : T × NNReal ⥤
    SCpx}
  (hF : RipsApproximation.IsFinitelyPresented k F) (h : IsApproximation₂ k hc F B) :
  4 ^ (↑(spaceX n).card / 5) ≤ ↑(size k F)
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.corollary_3_14_X

/--
info: 'RipsApproximation.corollary_3_14_X' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.corollary_3_14_X

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.corollary_3_14_Y.{u_1} {T : Type u_1} [Preorder T] (k : Type) [Field k]
    {c : NNReal} (hc : 1 ≤ c)
  (hc' : c < NNReal.sqrt 2) {i n : ℕ} (hi : 1 ≤ i) (hn : 1 ≤ n) {B : T × NNReal ⥤ SCpx}
  (hB : ContainsSlice B (rips (spaceY i n)) ∨ ContainsSlice B (cech (spaceY i n))) {F : T ×
    NNReal ⥤ SCpx}
  (hF : RipsApproximation.IsFinitelyPresented k F) (h : IsApproximation₂ k hc F B) :
  (↑(spaceY i n).card / (↑i + 1) - 1) ^ (i + 1) ≤ ↑(size k F)
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.corollary_3_14_Y

/--
info: 'RipsApproximation.corollary_3_14_Y' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.corollary_3_14_Y

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.alpha_eq {c : NNReal} (hc : 1 ≤ c) : alpha c = 1 / ↑(dc c)
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.alpha_eq

/--
info: 'RipsApproximation.alpha_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.alpha_eq

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.lemma_3_7.{u} {c : NNReal} (hc : 1 ≤ c) {q : ℕ} (hq : Nat.Prime q) :
  ∃ (V : Type) (x : Fintype V) (G : SimpleGraph V),
    G.Connected ∧
      G.IsBipartite ∧
        ↑(kc c + 5) ≤ G.egirth ∧
          ↑(3 * ⌊c ^ 2⌋₊ + 1) ≤ G.egirth ∧
            2 * Nat.card ↑G.edgeSet = q * Fintype.card V ∧
              q ≤ Fintype.card V ∧
                Fintype.card V ≤ 2 * q ^ dc c ∧
                  2 ^ (-1 - 1 / ↑(dc c)) * ↑(Fintype.card V) ^ (1 + 1 / ↑(dc c)) ≤ ↑(Nat.card
    ↑G.edgeSet) ∧
                    ∀ (k : Type u) [inst : Field k],
                      Nat.card ↑G.edgeSet + 1 ≤
                          Module.finrank k
                              ↑((SimplicialComplexCat.homology k 1).obj { carrier := V, complex
    := graphComplex G }) +
                            Fintype.card V ∧
                        (3 ≤ q →
                          1 / 12 * ↑(Fintype.card V) ^ (1 + 1 / ↑(dc c)) ≤
                            ↑(Module.finrank k
                                ↑((SimplicialComplexCat.homology k 1).obj { carrier := V, complex
    := graphComplex G })))
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.lemma_3_7

/--
info: 'RipsApproximation.lemma_3_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.lemma_3_7

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.card_edgeSet_add_one_le_finrank_graphComplex.{u} (k : Type u) [Field k]
    {V : Type} [Fintype V]
  {G : SimpleGraph V} (hG : G.Connected) (h : 4 ≤ G.egirth) :
  Nat.card ↑G.edgeSet + 1 ≤
    Module.finrank k ↑((SimplicialComplexCat.homology k 1).obj { carrier := V, complex :=
    graphComplex G }) +
      Fintype.card V
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.card_edgeSet_add_one_le_finrank_graphComplex

/--
info: 'RipsApproximation.card_edgeSet_add_one_le_finrank_graphComplex' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.card_edgeSet_add_one_le_finrank_graphComplex

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.card_edgeSet_add_one_le.{u} (k : Type u) [Field k] {c : NNReal} (hc : 1 ≤
    c) {V : Type} [Fintype V]
  {G : SimpleGraph V} (hG : G.Connected) (h : ↑(3 * ⌊c ^ 2⌋₊ + 1) ≤ G.egirth) :
  Nat.card ↑G.edgeSet + 1 ≤ structureRank (homology k (rips (graphSpace G hG)) 1) ⋯ +
    Fintype.card V
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.card_edgeSet_add_one_le

/--
info: 'RipsApproximation.card_edgeSet_add_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.card_edgeSet_add_one_le

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.theorem_3_8.{u} {c : NNReal} (hc : 1 ≤ c) :
  0 < alpha c ∧
    ∃ (C : ℝ),
      0 < C ∧
        ∃ (X : ℕ → FiniteMetricSpace),
          Filter.Tendsto (fun (n : ℕ) => (X n).card) Filter.atTop Filter.atTop ∧
            ∀ (n : ℕ) (k : Type u) [inst : Field k],
              C * ↑(X n).card ^ (1 + alpha c) ≤ ↑(structureRank (homology k (rips (X n)) 1) ⋯) ∧
                ∀ (F : NNReal ⥤ SCpx),
                  RipsApproximation.IsFinitelyPresented k F →
                    IsApproximation k hc F (rips (X n)) → C * ↑(X n).card ^ (1 + alpha c) ≤
    ↑(size k F)
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.theorem_3_8

/--
info: 'RipsApproximation.theorem_3_8' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.theorem_3_8

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.corollary_3_12.{u} {c : NNReal} (hc : 1 ≤ c) :
  ∃ (C : ℝ),
    0 < C ∧
      ∃ (X : ℕ → FiniteMetricSpace),
        Filter.Tendsto (fun (n : ℕ) => (X n).card) Filter.atTop Filter.atTop ∧
          ∀ (n : ℕ) (k : Type u) [inst : Field k],
            C * ↑(X n).card ^ (1 + alpha (NNReal.sqrt 2 * c)) ≤ ↑(structureRank (homology k (cech
    (X n)) 1) ⋯) ∧
              ∀ (F : NNReal ⥤ SCpx),
                RipsApproximation.IsFinitelyPresented k F →
                  IsApproximation k hc F (cech (X n)) → C * ↑(X n).card ^ (1 + alpha (NNReal.sqrt
    2 * c)) ≤ ↑(size k F)
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.corollary_3_12

/--
info: 'RipsApproximation.corollary_3_12' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.corollary_3_12

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.corollary_3_15_rips.{u} {c : NNReal} (hc : 1 ≤ c) :
  ∃ (C : ℝ),
    0 < C ∧
      ∃ (X : ℕ → FiniteMetricSpace),
        Filter.Tendsto (fun (n : ℕ) => (X n).card) Filter.atTop Filter.atTop ∧
          ∀ (n : ℕ) (k : Type) [inst : Field k] (T : Type u) [inst_1 : Preorder T] (B : T ×
    NNReal ⥤ SCpx),
            ContainsSlice B (rips (X n)) →
              ∀ (F : T × NNReal ⥤ SCpx),
                RipsApproximation.IsFinitelyPresented k F →
                  IsApproximation₂ k hc F B → C * ↑(X n).card ^ (1 + alpha c) ≤ ↑(size k F)
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.corollary_3_15_rips

/--
info: 'RipsApproximation.corollary_3_15_rips' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.corollary_3_15_rips

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.corollary_3_15_cech.{u} {c : NNReal} (hc : 1 ≤ c) :
  ∃ (C : ℝ),
    0 < C ∧
      ∃ (Y : ℕ → FiniteMetricSpace),
        Filter.Tendsto (fun (n : ℕ) => (Y n).card) Filter.atTop Filter.atTop ∧
          ∀ (n : ℕ) (k : Type) [inst : Field k] (T : Type u) [inst_1 : Preorder T] (B : T ×
    NNReal ⥤ SCpx),
            ContainsSlice B (cech (Y n)) →
              ∀ (F : T × NNReal ⥤ SCpx),
                RipsApproximation.IsFinitelyPresented k F →
                  IsApproximation₂ k hc F B → C * ↑(Y n).card ^ (1 + alpha (NNReal.sqrt 2 * c)) ≤
    ↑(size k F)
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.corollary_3_15_cech

/--
info: 'RipsApproximation.corollary_3_15_cech' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.corollary_3_15_cech

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.remark_3_10_k {c : NNReal} (hc : 1 ≤ c) :
  (⌊c ^ 2⌋₊ ≤ 2 → kc c = 3) ∧
    (3 ≤ ⌊c ^ 2⌋₊ → (Odd ⌊c ^ 2⌋₊ → kc c = 3 * ⌊c ^ 2⌋₊ - 4) ∧ (Even ⌊c ^ 2⌋₊ → kc c = 3 * ⌊c ^
    2⌋₊ - 3))
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.remark_3_10_k

/--
info: 'RipsApproximation.remark_3_10_k' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.remark_3_10_k

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.remark_3_10_table {c : NNReal} (hc : 1 ≤ c) :
  (⌊c ^ 2⌋₊ = 1 → kc c = 3 ∧ dc c = 3 ∧ alpha c = 1 / 3) ∧
    (⌊c ^ 2⌋₊ = 2 → kc c = 3 ∧ dc c = 3 ∧ alpha c = 1 / 3) ∧
      (⌊c ^ 2⌋₊ = 3 → kc c = 5 ∧ dc c = 5 ∧ alpha c = 1 / 5) ∧
        (⌊c ^ 2⌋₊ = 4 → kc c = 9 ∧ dc c = 8 ∧ alpha c = 1 / 8) ∧
          (⌊c ^ 2⌋₊ = 5 → kc c = 11 ∧ dc c = 9 ∧ alpha c = 1 / 9) ∧
            (⌊c ^ 2⌋₊ = 6 → kc c = 15 ∧ dc c = 12 ∧ alpha c = 1 / 12)
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.remark_3_10_table

/--
info: 'RipsApproximation.remark_3_10_table' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.remark_3_10_table

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.dc_bounds {c : NNReal} (hc : 2 ≤ ⌊c ^ 2⌋₊) :
  (9 * ↑⌊c ^ 2⌋₊ - 10) / 4 ≤ ↑(dc c) ∧ ↑(dc c) ≤ 9 * ↑⌊c ^ 2⌋₊ / 4 - 1
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.dc_bounds

/--
info: 'RipsApproximation.dc_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.dc_bounds

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.remark_3_10_bounds {c : NNReal} (hc : NNReal.sqrt 2 ≤ c) :
  4 / (9 * ↑⌊c ^ 2⌋₊) ≤ 4 / (9 * ↑⌊c ^ 2⌋₊ - 4) ∧ 4 / (9 * ↑⌊c ^ 2⌋₊ - 4) ≤ alpha c ∧ alpha c ≤ 4
    / (9 * ↑⌊c ^ 2⌋₊ - 10)
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.remark_3_10_bounds

/--
info: 'RipsApproximation.remark_3_10_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.remark_3_10_bounds

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.remark_3_10_asymptotics :
  Asymptotics.IsEquivalent Filter.atTop alpha fun (c : NNReal) => 4 / (9 * ↑c ^ 2)
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.remark_3_10_asymptotics

/--
info: 'RipsApproximation.remark_3_10_asymptotics' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.remark_3_10_asymptotics

set_option pp.funBinderTypes true in
/--
info: RipsApproximation.remark_3_10_asymptotics_cech :
  Asymptotics.IsEquivalent Filter.atTop (fun (c : NNReal) => alpha (NNReal.sqrt 2 * c)) fun (c :
    NNReal) =>
    2 / (9 * ↑c ^ 2)
-/
#guard_msgs (whitespace := lax) in
#check RipsApproximation.remark_3_10_asymptotics_cech

/--
info: 'RipsApproximation.remark_3_10_asymptotics_cech' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RipsApproximation.remark_3_10_asymptotics_cech

set_option pp.funBinderTypes true in
/--
info: def TopComb.PersistenceModules.FreePresentation.IsMinimal.{u, u_1} : {P : Type u_1} →
  [inst : Preorder P] →
    {k : Type u} → [inst_1 : Field k] → {M : P ⥤ ModuleCat k} → {m n : ℕ} → FreePresentation M
    (Fin m) (Fin n) → Prop :=
fun {P : Type u_1} [Preorder P] {k : Type u} [Field k] {M : P ⥤ ModuleCat k} {m n : ℕ}
    (x : FreePresentation M (Fin m) (Fin n)) =>
  ∀ (m' n' : ℕ), Nonempty (FreePresentation M (Fin m') (Fin n')) → m ≤ m' ∧ n ≤ n'
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.FreePresentation.IsMinimal

/--
info: 'TopComb.PersistenceModules.FreePresentation.IsMinimal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.FreePresentation.IsMinimal

set_option pp.funBinderTypes true in
/--
info: TopComb.PersistenceModules.FreePresentation.IsMinimal.betti₀_eq.{u, u_1} {P : Type u_1}
    [Preorder P] {k : Type u}
  [Field k] {M : P ⥤ ModuleCat k} {m n : ℕ} {p : FreePresentation M (Fin m) (Fin n)} (h :
    p.IsMinimal) : betti₀ M = n
-/
#guard_msgs (whitespace := lax) in
#check TopComb.PersistenceModules.FreePresentation.IsMinimal.betti₀_eq

/--
info: 'TopComb.PersistenceModules.FreePresentation.IsMinimal.betti₀_eq' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.FreePresentation.IsMinimal.betti₀_eq

set_option pp.funBinderTypes true in
/--
info: TopComb.PersistenceModules.FreePresentation.IsMinimal.betti₁_eq.{u, u_1} {P : Type u_1}
    [Preorder P] {k : Type u}
  [Field k] {M : P ⥤ ModuleCat k} {m n : ℕ} {p : FreePresentation M (Fin m) (Fin n)} (h :
    p.IsMinimal) : betti₁ M = m
-/
#guard_msgs (whitespace := lax) in
#check TopComb.PersistenceModules.FreePresentation.IsMinimal.betti₁_eq

/--
info: 'TopComb.PersistenceModules.FreePresentation.IsMinimal.betti₁_eq' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.FreePresentation.IsMinimal.betti₁_eq

/-! The two inclusions of the index set in the index set of an interleaving. -/

example {P : Type*} [Preorder P] (s : Inflation P) (e : Bool) (p : P) :
    (InterleavingIndex.incl s e).obj p = ⟨p, e⟩ := rfl

/-! The values of a slice, for the product order on `T × [0, ∞)`. -/

section

attribute [local instance 2000] Preorder.smallCategory

example {T : Type*} [Preorder T] {C : Type*} [Category* C] (F : T × NNReal ⥤ C) (t₀ : T)
    (r : NNReal) : (slice F t₀).obj r = F.obj (t₀, r) := rfl

example {T : Type*} [Preorder T] {C : Type*} [Category* C] (F : T × NNReal ⥤ C) (t₀ : T)
    {r s : NNReal} (h : r ≤ s) :
    (slice F t₀).map (homOfLE h) = F.map (homOfLE (Prod.mk_le_mk.2 ⟨le_rfl, h⟩)) := rfl

end

/-! The values and the structure maps of the two filtrations. -/

example (X : FiniteMetricSpace) (r : NNReal) : (rips X).obj r = .of X (ripsComplexAt X r) := rfl

example (X : FiniteMetricSpace) {r s : NNReal} (h : r ≤ s) :
    SimplicialComplexCat.vertexMap ((rips X).map (homOfLE h)) = id := rfl

example (X : FiniteMetricSpace) (r : NNReal) : (cech X).obj r = .of X (cechComplexAt X r) := rfl

example (X : FiniteMetricSpace) {r s : NNReal} (h : r ≤ s) :
    SimplicialComplexCat.vertexMap ((cech X).map (homOfLE h)) = id := rfl
