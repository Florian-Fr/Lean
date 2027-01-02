module

import TopComb.Girth.DenseGraphs
import TopComb.Girth.ShortWalkSums
import TopComb.Girth.FirstHomology
import TopComb.Girth.CosetGraphs
import TopComb.Girth.TruncatedMatrixGroups
import TopComb.Girth.DenseGraphs

/-! Coset graphs of large girth with many edges, and the first homology of complexes of short
distances in graphs of large girth. -/

open TopComb TopComb.Girth CategoryTheory TauCeti SimpleGraph

set_option pp.funBinderTypes true in
/--
info: def SimpleGraph.Walk.sumDarts.{u, v} : {V : Type u} →
  {G : SimpleGraph V} → {R : Type v} → [CommRing R] → (V → V → R) → {u v : V} → G.Walk u v → R :=
fun {V : Type u} {G : SimpleGraph V} {R : Type v} [CommRing R] (c : V → V → R) {u v : V} (p :
    G.Walk u v) =>
  (List.map (fun (d : G.Dart) => c d.toProd.1 d.toProd.2) p.darts).sum
-/
#guard_msgs (whitespace := lax) in
#print SimpleGraph.Walk.sumDarts

/--
info: 'SimpleGraph.Walk.sumDarts' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SimpleGraph.Walk.sumDarts

set_option pp.funBinderTypes true in
/--
info: def TopComb.geodesicSum.{u, v} : {V : Type u} →
  {R : Type v} → [CommRing R] → SimpleGraph V → (V → V → R) → ℕ → V → V → R :=
fun {V : Type u} {R : Type v} [CommRing R] (G : SimpleGraph V) (c : V → V → R) (j : ℕ) (u v : V)
    =>
  if h : G.edist u v ≤ ↑j then Walk.sumDarts c ⋯.choose else 0
-/
#guard_msgs (whitespace := lax) in
#print TopComb.geodesicSum

/--
info: 'TopComb.geodesicSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.geodesicSum

set_option pp.funBinderTypes true in
/--
info: structure TopComb.IsAlternating.{u, v} {V : Type u} {n : ℕ} {R : Type v} [CommRing R] (F :
    (Fin n → V) → R) : Prop
number of parameters: 5
fields:
  TopComb.IsAlternating.comp_perm : ∀ (w : Fin n → V) (σ : Equiv.Perm (Fin n)), F (w ∘ ⇑σ) =
    ↑↑(Equiv.Perm.sign σ) * F w
  TopComb.IsAlternating.eq_zero : ∀ (w : Fin n → V), ¬Function.Injective w → F w = 0
constructor:
  TopComb.IsAlternating.mk.{u, v} {V : Type u} {n : ℕ} {R : Type v} [CommRing R] {F : (Fin n → V)
    → R}
    (comp_perm : ∀ (w : Fin n → V) (σ : Equiv.Perm (Fin n)), F (w ∘ ⇑σ) = ↑↑(Equiv.Perm.sign σ) *
    F w)
    (eq_zero : ∀ (w : Fin n → V), ¬Function.Injective w → F w = 0) : IsAlternating F
-/
#guard_msgs (whitespace := lax) in
#print TopComb.IsAlternating

/--
info: 'TopComb.IsAlternating' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAlternating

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
info: def TopComb.SimplicialComplexCat.vertexMap.{u} : {X Y : SimplicialComplexCat} → (X ⟶ Y) →
    X.carrier → Y.carrier :=
fun {X Y : SimplicialComplexCat} (f : X ⟶ Y) => SimplicialComplexCat.Map.toFun f
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SimplicialComplexCat.vertexMap

/--
info: 'TopComb.SimplicialComplexCat.vertexMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.vertexMap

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
  { obj := fun (X : SimplicialComplexCat) => orderedSimplicialChainComplex X.complex R,
    map := fun {X Y : SimplicialComplexCat} (f : X ⟶ Y) => orderedSimplicialChainComplexMap R f,
    map_id := ⋯,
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
info: def TopComb.Girth.cosetGraph.{u} : {H : Type u} →
  [inst : Group H] → (S : Bool → Subgroup H) → SimpleGraph ((b : Bool) × H ⧸ S b) :=
fun {H : Type u} [Group H] (S : Bool → Subgroup H) =>
  { Adj := fun (u v : (b : Bool) × H ⧸ S b) => u.fst ≠ v.fst ∧ ∃ (h : H), u.snd = ↑h ∧ v.snd =
    ↑h, symm := ⋯,
    loopless := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Girth.cosetGraph

/--
info: 'TopComb.Girth.cosetGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.cosetGraph

set_option pp.funBinderTypes true in
/--
info: constructor TopComb.Girth.AlternatingWord.nil.{u} : ∀ {H : Type u} [inst : Group H] {S :
    Bool → Subgroup H} (b : Bool),
  AlternatingWord S b 0 1
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Girth.AlternatingWord.nil

/--
info: 'TopComb.Girth.AlternatingWord.nil' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.AlternatingWord.nil

set_option pp.funBinderTypes true in
/--
info: constructor TopComb.Girth.AlternatingWord.cons.{u} : ∀ {H : Type u} [inst : Group H] {S :
    Bool → Subgroup H} {b : Bool}
  {n : ℕ} {h x : H}, x ∈ S b → x ≠ 1 → AlternatingWord S (!b) n h → AlternatingWord S b (n + 1)
    (h * x)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Girth.AlternatingWord.cons

/--
info: 'TopComb.Girth.AlternatingWord.cons' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.AlternatingWord.cons

set_option pp.funBinderTypes true in
/--
info: inductive TopComb.Girth.AlternatingWord.{u} : {H : Type u} →
  [inst : Group H] → (Bool → Subgroup H) → Bool → ℕ → H → Prop
number of parameters: 3
constructors:
TopComb.Girth.AlternatingWord.nil : ∀ {H : Type u} [inst : Group H] {S : Bool → Subgroup H} (b :
    Bool),
  AlternatingWord S b 0 1
TopComb.Girth.AlternatingWord.cons : ∀ {H : Type u} [inst : Group H] {S : Bool → Subgroup H} {b :
    Bool} {n : ℕ}
  {h x : H}, x ∈ S b → x ≠ 1 → AlternatingWord S (!b) n h → AlternatingWord S b (n + 1) (h * x)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Girth.AlternatingWord

/--
info: 'TopComb.Girth.AlternatingWord' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.AlternatingWord

set_option pp.funBinderTypes true in
/--
info: def TopComb.Girth.truncation : (F : Type) →
  [inst : Field F] → ℕ → ℕ → Submodule (Polynomial F) (Polynomial F × Polynomial F) :=
fun (F : Type) [Field F] (α β : ℕ) => Submodule.prod (Ideal.span {Polynomial.X ^ α}) (Ideal.span
    {Polynomial.X ^ β})
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Girth.truncation

/--
info: 'TopComb.Girth.truncation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.truncation

set_option pp.funBinderTypes true in
/--
info: @[reducible] def TopComb.Girth.TruncatedPairs : (F : Type) → [Field F] → ℕ → ℕ → Type :=
fun (F : Type) [Field F] (α β : ℕ) => (Polynomial F × Polynomial F) ⧸ truncation F α β
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Girth.TruncatedPairs

/--
info: 'TopComb.Girth.TruncatedPairs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.TruncatedPairs

set_option pp.funBinderTypes true in
/--
info: def TopComb.Girth.matrixMap : {F : Type} →
  [inst : Field F] →
    Polynomial F →
      Polynomial F →
        Polynomial F → Polynomial F → Polynomial F × Polynomial F →ₗ[Polynomial F] Polynomial F ×
    Polynomial F :=
fun {F : Type} [Field F] (a b c d : Polynomial F) =>
  (a • LinearMap.fst (Polynomial F) (Polynomial F) (Polynomial F) +
        b • LinearMap.snd (Polynomial F) (Polynomial F) (Polynomial F)).prod
    (c • LinearMap.fst (Polynomial F) (Polynomial F) (Polynomial F) +
      d • LinearMap.snd (Polynomial F) (Polynomial F) (Polynomial F))
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Girth.matrixMap

/--
info: 'TopComb.Girth.matrixMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.matrixMap

set_option pp.funBinderTypes true in
/--
info: def TopComb.Girth.matrixEnd : {F : Type} →
  [inst : Field F] →
    {α β : ℕ} →
      α ≤ β →
        β ≤ α + 1 →
          Polynomial F →
            Polynomial F →
              {c : Polynomial F} → Polynomial.X ∣ c → Polynomial F → Module.End (Polynomial F)
    (TruncatedPairs F α β) :=
fun {F : Type} [Field F] {α β : ℕ} (h₁ : α ≤ β) (h₂ : β ≤ α + 1) (a b : Polynomial F) {c :
    Polynomial F}
    (hc : Polynomial.X ∣ c) (d : Polynomial F) =>
  (truncation F α β).mapQ (truncation F α β) (matrixMap a b c d) ⋯
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Girth.matrixEnd

/--
info: 'TopComb.Girth.matrixEnd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.matrixEnd

set_option pp.funBinderTypes true in
/--
info: def TopComb.Girth.unipotent : {F : Type} →
  [inst : Field F] →
    {α β : ℕ} → α ≤ β → β ≤ α + 1 → Bool → Multiplicative F →* (Module.End (Polynomial F)
    (TruncatedPairs F α β))ˣ :=
fun {F : Type} [Field F] {α β : ℕ} (h₁ : α ≤ β) (h₂ : β ≤ α + 1) (b : Bool) =>
  (match b with
    | false =>
      { toFun := fun (x : Multiplicative F) => matrixEnd h₁ h₂ 1 (Polynomial.C
    (Multiplicative.toAdd x)) ⋯ 1,
        map_one' := ⋯, map_mul' := ⋯ }
    | true =>
      { toFun := fun (y : Multiplicative F) => matrixEnd h₁ h₂ 1 0 ⋯ 1, map_one' := ⋯, map_mul'
    := ⋯ }).toHomUnits
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Girth.unipotent

/--
info: 'TopComb.Girth.unipotent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.unipotent

set_option pp.funBinderTypes true in
/--
info: def TopComb.Girth.pairMk : {F : Type} →
  [inst : Field F] → (α β : ℕ) → Polynomial F → Polynomial F → TruncatedPairs F α β :=
fun {F : Type} [Field F] (α β : ℕ) (p r : Polynomial F) => Submodule.Quotient.mk (p, r)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Girth.pairMk

/--
info: 'TopComb.Girth.pairMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.pairMk

set_option pp.funBinderTypes true in
/--
info: def TopComb.Girth.matrixGroup : (F : Type) →
  [inst : Field F] → (α β : ℕ) → Subgroup (Module.End (Polynomial F) (TruncatedPairs F α β))ˣ :=
fun (F : Type) [Field F] (α β : ℕ) =>
  {
    carrier :=
      {u : (Module.End (Polynomial F) (TruncatedPairs F α β))ˣ |
        ∃ (a : Polynomial F) (b : Polynomial F) (c : Polynomial F) (d : Polynomial F),
          Polynomial.X ∣ c ∧
            Polynomial.X ∣ d - 1 ∧
              a * d - b * c = 1 ∧
                ∀ (p r : Polynomial F), ↑u (pairMk α β p r) = pairMk α β (a * p + b * r) (c * p +
    d * r)},
    mul_mem' := ⋯, one_mem' := ⋯, inv_mem' := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Girth.matrixGroup

/--
info: 'TopComb.Girth.matrixGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.matrixGroup

set_option pp.funBinderTypes true in
/--
info: def TopComb.Girth.unipotentGroup : {F : Type} →
  [inst : Field F] → {α β : ℕ} → α ≤ β → β ≤ α + 1 → Subgroup (Module.End (Polynomial F)
    (TruncatedPairs F α β))ˣ :=
fun {F : Type} [Field F] {α β : ℕ} (h₁ : α ≤ β) (h₂ : β ≤ α + 1) =>
  (unipotent h₁ h₂ false).range ⊔ (unipotent h₁ h₂ true).range
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Girth.unipotentGroup

/--
info: 'TopComb.Girth.unipotentGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.unipotentGroup

set_option pp.funBinderTypes true in
/--
info: def TopComb.Girth.unipotentSubgroup : {F : Type} →
  [inst : Field F] → {α β : ℕ} → (h₁ : α ≤ β) → (h₂ : β ≤ α + 1) → Bool → Subgroup
    ↥(unipotentGroup h₁ h₂) :=
fun {F : Type} [Field F] {α β : ℕ} (h₁ : α ≤ β) (h₂ : β ≤ α + 1) (b : Bool) =>
  (unipotent h₁ h₂ b).range.subgroupOf (unipotentGroup h₁ h₂)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Girth.unipotentSubgroup

/--
info: 'TopComb.Girth.unipotentSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.unipotentSubgroup

set_option pp.funBinderTypes true in
/--
info: SimpleGraph.Walk.sumDarts_eq_of_isPath.{u, v} {V : Type u} {G : SimpleGraph V} {R : Type v}
    [CommRing R] {c : V → V → R}
  (hc : ∀ (u v : V), c v u = -c u v) {u v : V} (p q : G.Walk u v) :
  q.IsPath → ↑(p.length + q.length) < G.egirth → Walk.sumDarts c p = Walk.sumDarts c q
-/
#guard_msgs (whitespace := lax) in
#check SimpleGraph.Walk.sumDarts_eq_of_isPath

/--
info: 'SimpleGraph.Walk.sumDarts_eq_of_isPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SimpleGraph.Walk.sumDarts_eq_of_isPath

set_option pp.funBinderTypes true in
/--
info: SimpleGraph.Walk.sumDarts_eq_zero_of_lt_egirth.{u, v} {V : Type u} {G : SimpleGraph V} {R :
    Type v} [CommRing R]
  {c : V → V → R} (hc : ∀ (u v : V), c v u = -c u v) {u : V} (p : G.Walk u u) (h : ↑p.length <
    G.egirth) :
  Walk.sumDarts c p = 0
-/
#guard_msgs (whitespace := lax) in
#check SimpleGraph.Walk.sumDarts_eq_zero_of_lt_egirth

/--
info: 'SimpleGraph.Walk.sumDarts_eq_zero_of_lt_egirth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SimpleGraph.Walk.sumDarts_eq_zero_of_lt_egirth

set_option pp.funBinderTypes true in
/--
info: TopComb.geodesicSum_eq.{u, v} {V : Type u} {R : Type v} [CommRing R] {G : SimpleGraph V} {c
    : V → V → R} {j : ℕ}
  (hc : ∀ (u v : V), c v u = -c u v) (hG : ↑(2 * j) < G.egirth) {u v : V} (p : G.Walk u v) (hp :
    p.length ≤ j) :
  geodesicSum G c j u v = Walk.sumDarts c p
-/
#guard_msgs (whitespace := lax) in
#check TopComb.geodesicSum_eq

/--
info: 'TopComb.geodesicSum_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.geodesicSum_eq

set_option pp.funBinderTypes true in
/--
info: TopComb.isAlternating_geodesicSum.{u, v} {V : Type u} {R : Type v} [CommRing R] {G :
    SimpleGraph V} {c : V → V → R}
  {j : ℕ} (hc : ∀ (u v : V), c v u = -c u v) (hG : ↑(2 * j) < G.egirth) :
  IsAlternating fun (w : Fin 2 → V) => geodesicSum G c j (w 0) (w 1)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.isAlternating_geodesicSum

/--
info: 'TopComb.isAlternating_geodesicSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAlternating_geodesicSum

set_option pp.funBinderTypes true in
/--
info: TopComb.geodesicSum_cocycle.{u, v} {V : Type u} {R : Type v} [CommRing R] {G : SimpleGraph
    V} {c : V → V → R} {j : ℕ}
  (hc : ∀ (u v : V), c v u = -c u v) (hG : ↑(3 * j) < G.egirth) (w : Fin 3 → V)
  (h : ∀ (a b : Fin 3), G.edist (w a) (w b) ≤ ↑j) :
  ∑ i : Fin 3, (-1) ^ ↑i * geodesicSum G c j ((w ∘ i.succAbove) 0) ((w ∘ i.succAbove) 1) = 0
-/
#guard_msgs (whitespace := lax) in
#check TopComb.geodesicSum_cocycle

/--
info: 'TopComb.geodesicSum_cocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.geodesicSum_cocycle

set_option pp.funBinderTypes true in
/--
info: TopComb.eq_zero_of_boundary_eq_map.{u, v} {V : Type u} [LinearOrder V] {R : Type v}
    [CommRing R]
  {K L : AbstractSimplicialComplex V} {G : SimpleGraph V} {j : ℕ} (hj : 1 ≤ j) (hG : ↑(3 * j) <
    G.egirth)
  (hK : ∀ (u v : V), u ≠ v → {u, v} ∈ K → G.Adj u v) (hL : ∀ σ ∈ L, ∀ u ∈ σ, ∀ v ∈ σ, G.edist u v
    ≤ ↑j)
  (f : K.SimplicialMap L.toPreAbstractSimplicialComplex) (hf : ⇑f = id) {z :
    OrderedSimplicialChain K R 1}
  {y : OrderedSimplicialChain L R 2}
  (h : (OrderedSimplicialChain.boundary R 1) y = (OrderedSimplicialChain.map R f 1) z) : z = 0
-/
#guard_msgs (whitespace := lax) in
#check TopComb.eq_zero_of_boundary_eq_map

/--
info: 'TopComb.eq_zero_of_boundary_eq_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_boundary_eq_map

set_option pp.funBinderTypes true in
/--
info: TopComb.SimplicialComplexCat.card_edgeSet_add_one_le.{u, v} (k : Type v) [Field k] {V :
    Type u} [Finite V] [Nonempty V]
  {K L : AbstractSimplicialComplex V} {G : SimpleGraph V} {j : ℕ} (hj : 1 ≤ j) (hG : ↑(3 * j) <
    G.egirth)
  (hK : ∀ (σ : Finset V), σ.card = 2 → (σ ∈ K ↔ ∃ u ∈ σ, ∃ v ∈ σ, G.Adj u v))
  (hL : ∀ σ ∈ L, ∀ u ∈ σ, ∀ v ∈ σ, G.edist u v ≤ ↑j)
  (f : { carrier := V, complex := K } ⟶ { carrier := V, complex := L }) (hf :
    SimplicialComplexCat.vertexMap f = id) :
  Nat.card ↑G.edgeSet + 1 ≤
    Module.finrank k ↥(ModuleCat.Hom.hom ((SimplicialComplexCat.homology k 1).map f)).range +
    Nat.card V
-/
#guard_msgs (whitespace := lax) in
#check TopComb.SimplicialComplexCat.card_edgeSet_add_one_le

/--
info: 'TopComb.SimplicialComplexCat.card_edgeSet_add_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.card_edgeSet_add_one_le

set_option pp.funBinderTypes true in
/--
info: TopComb.Girth.cosetGraph_connected.{u} {H : Type u} [Group H] {S : Bool → Subgroup H} (hS :
    S false ⊔ S true = ⊤) :
  (cosetGraph S).Connected
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Girth.cosetGraph_connected

/--
info: 'TopComb.Girth.cosetGraph_connected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.cosetGraph_connected

set_option pp.funBinderTypes true in
/--
info: TopComb.Girth.cosetGraph_isBipartite.{u} {H : Type u} [Group H] {S : Bool → Subgroup H} :
    (cosetGraph S).IsBipartite
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Girth.cosetGraph_isBipartite

/--
info: 'TopComb.Girth.cosetGraph_isBipartite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.cosetGraph_isBipartite

set_option pp.funBinderTypes true in
/--
info: TopComb.Girth.card_edgeSet_cosetGraph.{u} {H : Type u} [Group H] {S : Bool → Subgroup H}
  (hS : ∀ x ∈ S false, x ∈ S true → x = 1) : Nat.card ↑(cosetGraph S).edgeSet = Nat.card H
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Girth.card_edgeSet_cosetGraph

/--
info: 'TopComb.Girth.card_edgeSet_cosetGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.card_edgeSet_cosetGraph

set_option pp.funBinderTypes true in
/--
info: TopComb.Girth.card_cosetGraph_mul.{u} {H : Type u} [Group H] {S : Bool → Subgroup H}
    [Finite H] {q : ℕ}
  (hq : ∀ (b : Bool), Nat.card ↥(S b) = q) : Nat.card ((b : Bool) × H ⧸ S b) * q = 2 * Nat.card H
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Girth.card_cosetGraph_mul

/--
info: 'TopComb.Girth.card_cosetGraph_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.card_cosetGraph_mul

set_option pp.funBinderTypes true in
/--
info: TopComb.Girth.le_egirth_cosetGraph.{u} {H : Type u} [Group H] {S : Bool → Subgroup H} {m :
    ℕ}
  (hS : ∀ (n : ℕ), 1 ≤ n → n ≤ m → ∀ (h : H), ¬(AlternatingWord S false n h ∧ AlternatingWord S
    true n h)) :
  ↑(2 * m + 2) ≤ (cosetGraph S).egirth
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Girth.le_egirth_cosetGraph

/--
info: 'TopComb.Girth.le_egirth_cosetGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.le_egirth_cosetGraph

set_option pp.funBinderTypes true in
/--
info: TopComb.Girth.unipotent_false_apply {F : Type} [Field F] {α β : ℕ} {h₁ : α ≤ β} {h₂ : β ≤ α
    + 1} (x : Multiplicative F)
  (p r : Polynomial F) :
  ↑((unipotent h₁ h₂ false) x) (pairMk α β p r) = pairMk α β (p + Polynomial.C
    (Multiplicative.toAdd x) * r) r
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Girth.unipotent_false_apply

/--
info: 'TopComb.Girth.unipotent_false_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.unipotent_false_apply

set_option pp.funBinderTypes true in
/--
info: TopComb.Girth.unipotent_true_apply {F : Type} [Field F] {α β : ℕ} {h₁ : α ≤ β} {h₂ : β ≤ α
    + 1} (y : Multiplicative F)
  (p r : Polynomial F) :
  ↑((unipotent h₁ h₂ true) y) (pairMk α β p r) =
    pairMk α β p (r + Polynomial.C (Multiplicative.toAdd y) * Polynomial.X * p)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Girth.unipotent_true_apply

/--
info: 'TopComb.Girth.unipotent_true_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.unipotent_true_apply

set_option pp.funBinderTypes true in
/--
info: TopComb.Girth.card_matrixGroup_le {F : Type} [Field F] {α β : ℕ} [Finite F] (h₁ : α ≤ β)
    (hβ : 1 ≤ β) :
  Finite ↥(matrixGroup F α β) ∧ Nat.card ↥(matrixGroup F α β) ≤ Nat.card F ^ (α + 2 * (β - 1))
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Girth.card_matrixGroup_le

/--
info: 'TopComb.Girth.card_matrixGroup_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.card_matrixGroup_le

set_option pp.funBinderTypes true in
/--
info: TopComb.Girth.card_unipotentSubgroup {F : Type} [Field F] {α β : ℕ} {h₁ : α ≤ β} {h₂ : β ≤
    α + 1} (hα : 1 ≤ α)
  (hβ : 2 ≤ β) (b : Bool) : Nat.card ↥(unipotentSubgroup h₁ h₂ b) = Nat.card F
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Girth.card_unipotentSubgroup

/--
info: 'TopComb.Girth.card_unipotentSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.card_unipotentSubgroup

set_option pp.funBinderTypes true in
/--
info: TopComb.Girth.not_alternatingWord_both {F : Type} [Field F] {α β : ℕ} {h₁ : α ≤ β} {h₂ : β
    ≤ α + 1} {n : ℕ} (hn : 1 ≤ n)
  (hα : n ≤ 2 * α) (hβ : n + 1 ≤ 2 * β) (h : ↥(unipotentGroup h₁ h₂)) :
  ¬(AlternatingWord (unipotentSubgroup h₁ h₂) false n h ∧ AlternatingWord (unipotentSubgroup h₁
    h₂) true n h)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Girth.not_alternatingWord_both

/--
info: 'TopComb.Girth.not_alternatingWord_both' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.not_alternatingWord_both

set_option pp.funBinderTypes true in
/--
info: TopComb.Girth.exists_connected_bipartite_graph (F : Type) [Field F] [Finite F] {m : ℕ} (hm
    : 2 ≤ m) :
  ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    G.Connected ∧
      G.IsBipartite ∧
        ↑(2 * m + 2) ≤ G.egirth ∧
          2 * Nat.card ↑G.edgeSet = Nat.card F * Nat.card V ∧
            Nat.card F ≤ Nat.card V ∧ Nat.card V ≤ 2 * Nat.card F ^ (3 * m / 2 - 1)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Girth.exists_connected_bipartite_graph

/--
info: 'TopComb.Girth.exists_connected_bipartite_graph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Girth.exists_connected_bipartite_graph
