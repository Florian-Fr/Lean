module

import TopComb.Simplicial.ChainsFunctor
import TopComb.Simplicial.ChainsFunctor
import TopComb.Simplicial.AlternatingCochains
import TopComb.Simplicial.FiltrationChains
import TopComb.Simplicial.CrossPolytopeCycles
import TopComb.Simplicial.BoundaryCycles

/-! Chains and homology as functors on simplicial complexes, the chains of filtrations, and lower
bounds for ranks in homology by alternating cocycles. -/

open TopComb TopComb.PersistenceModules CategoryTheory TauCeti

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
info: def TopComb.SimplicialComplexCat.chainsIso.{u, v} : (R : Type v) →
  [inst : Ring R] →
    (n : ℕ) →
      (X : SimplicialComplexCat) → (SimplicialComplexCat.chains R n).obj X ≅
    ↧(OrderedSimplicialChain X.complex R n) :=
fun (R : Type v) [Ring R] (n : ℕ) (X : SimplicialComplexCat) => eqToIso ⋯
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SimplicialComplexCat.chainsIso

/--
info: 'TopComb.SimplicialComplexCat.chainsIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.chainsIso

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
info: def TopComb.SimplicialComplexCat.homologyIsoSingular : (R : Type) →
  [inst : Ring R] →
    (n : ℕ) →
      SimplicialComplexCat.homology R n ≅
        SimplicialComplexCat.realization ⋙ (AlgebraicTopology.singularHomologyFunctor (ModuleCat
    R) n).obj ↧R :=
fun (R : Type) [Ring R] (n : ℕ) =>
  NatIso.ofComponents (fun (X : SimplicialComplexCat) =>
    orderedSimplicialHomologyIsoSingularHomology X.complex R n) ⋯
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SimplicialComplexCat.homologyIsoSingular

/--
info: 'TopComb.SimplicialComplexCat.homologyIsoSingular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.homologyIsoSingular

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
info: def TopComb.cochainPairing.{u, v} : {V : Type u} →
  {n : ℕ} →
    {R : Type v} →
      [inst : CommRing R] →
        [LinearOrder V] →
          {K : AbstractSimplicialComplex V} → ((Fin (n + 1) → V) → R) → OrderedSimplicialChain K
    R n →ₗ[R] R :=
fun {V : Type u} {n : ℕ} {R : Type v} [CommRing R] [LinearOrder V] {K : AbstractSimplicialComplex
    V}
    (F : (Fin (n + 1) → V) → R) =>
  Finsupp.linearCombination R fun (c : K.RealizationCell n) => F ⇑c.vertexEmbedding
-/
#guard_msgs (whitespace := lax) in
#print TopComb.cochainPairing

/--
info: 'TopComb.cochainPairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cochainPairing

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
info: def TopComb.SimplicialComplexCat.cellsEquivBirths.{u_1} : {P : Type u_1} →
  [inst : Preorder P] →
    {V : Type} →
      {K : P → AbstractSimplicialComplex V} →
        {S : Set (Finset V)} →
          {b : Finset V → P} →
            (∀ (p : P) (σ : Finset V), σ ∈ K p ↔ σ ∈ S ∧ b σ ≤ p) →
              (n : ℕ) →
                (p : P) → (K p).RealizationCell n ≃ { σ : { σ : Finset V // σ ∈ S ∧ σ.card = n +
    1 } // b ↑σ ≤ p } :=
fun {P : Type u_1} [Preorder P] {V : Type} {K : P → AbstractSimplicialComplex V} {S : Set (Finset
    V)} {b : Finset V → P}
    (hb : ∀ (p : P) (σ : Finset V), σ ∈ K p ↔ σ ∈ S ∧ b σ ≤ p) (n : ℕ) (p : P) =>
  { toFun := fun (c : (K p).RealizationCell n) => ⟨⟨↑↑c, ⋯⟩, ⋯⟩,
    invFun := fun (σ : { σ : { σ : Finset V // σ ∈ S ∧ σ.card = n + 1 } // b ↑σ ≤ p }) => ⟨⟨↑↑σ,
    ⋯⟩, ⋯⟩, left_inv := ⋯,
    right_inv := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SimplicialComplexCat.cellsEquivBirths

/--
info: 'TopComb.SimplicialComplexCat.cellsEquivBirths' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.cellsEquivBirths

set_option pp.funBinderTypes true in
/--
info: def TopComb.SimplicialComplexCat.ofMonotoneChainsIso.{v, u_1} : {P : Type u_1} →
  [inst : Preorder P] →
    {V : Type} →
      {K : P → AbstractSimplicialComplex V} →
        {S : Set (Finset V)} →
          {b : Finset V → P} →
            (k : Type v) →
              [inst_1 : Field k] →
                (hK : ∀ (p q : P), p ≤ q → K p ≤ K q) →
                  (∀ (p : P) (σ : Finset V), σ ∈ K p ↔ σ ∈ S ∧ b σ ≤ p) →
                    (n : ℕ) →
                      SimplicialComplexCat.ofMonotone K hK ⋙ SimplicialComplexCat.chains k n ≅
                        freeModule k fun (σ : { σ : Finset V // σ ∈ S ∧ σ.card = n + 1 }) => b ↑σ
    :=
fun {P : Type u_1} [Preorder P] {V : Type} {K : P → AbstractSimplicialComplex V} {S : Set (Finset
    V)} {b : Finset V → P}
    (k : Type v) [Field k] (hK : ∀ (p q : P), p ≤ q → K p ≤ K q)
    (hb : ∀ (p : P) (σ : Finset V), σ ∈ K p ↔ σ ∈ S ∧ b σ ≤ p) (n : ℕ) =>
  NatIso.ofComponents
    (fun (p : P) =>
      SimplicialComplexCat.chainsIso k n { carrier := V, complex := K p } ≪≫
        (Finsupp.domLCongr (SimplicialComplexCat.cellsEquivBirths hb n p)).toModuleIso)
    ⋯
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SimplicialComplexCat.ofMonotoneChainsIso

/--
info: 'TopComb.SimplicialComplexCat.ofMonotoneChainsIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.ofMonotoneChainsIso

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
info: def TopComb.choiceTuple.{u} : {n : ℕ} → {V : Type u} → (Fin n → V) → (Fin n → V) → (Fin n →
    Bool) → Fin n → V :=
fun {n : ℕ} {V : Type u} (a b : Fin n → V) (e : Fin n → Bool) (j : Fin n) => if e j = true then b
    j else a j
-/
#guard_msgs (whitespace := lax) in
#print TopComb.choiceTuple

/--
info: 'TopComb.choiceTuple' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.choiceTuple

set_option pp.funBinderTypes true in
/--
info: def TopComb.choiceSign.{v} : {n : ℕ} → (R : Type v) → [CommRing R] → (Fin n → Bool) → R :=
fun {n : ℕ} (R : Type v) [CommRing R] (e : Fin n → Bool) => ∏ j : Fin n, if e j = true then 1
    else -1
-/
#guard_msgs (whitespace := lax) in
#print TopComb.choiceSign

/--
info: 'TopComb.choiceSign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.choiceSign

set_option pp.funBinderTypes true in
/--
info: def TopComb.crossCycle.{u, v} : {V : Type u} →
  [LinearOrder V] →
    {n : ℕ} →
      (K : AbstractSimplicialComplex V) →
        (R : Type v) → [inst : CommRing R] → (Fin (n + 1) → V) → (Fin (n + 1) → V) →
    OrderedSimplicialChain K R n :=
fun {V : Type u} [LinearOrder V] {n : ℕ} (K : AbstractSimplicialComplex V) (R : Type v) [CommRing
    R]
    (a b : Fin (n + 1) → V) =>
  ∑ e : Fin (n + 1) → Bool, choiceSign R e • OrderedSimplicialChain.tupleChain R (choiceTuple a b
    e)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.crossCycle

/--
info: 'TopComb.crossCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.crossCycle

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
info: def TopComb.boundaryCycle.{u, v} : {V : Type u} →
  [LinearOrder V] →
    {n : ℕ} →
      (K : AbstractSimplicialComplex V) →
        (R : Type v) → [inst : CommRing R] → (Fin (n + 2) → V) → OrderedSimplicialChain K R n :=
fun {V : Type u} [LinearOrder V] {n : ℕ} (K : AbstractSimplicialComplex V) (R : Type v) [CommRing
    R]
    (w : Fin (n + 2) → V) =>
  ∑ t : Fin (n + 2), (-1) ^ ↑t • OrderedSimplicialChain.tupleChain R (w ∘ t.succAbove)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.boundaryCycle

/--
info: 'TopComb.boundaryCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundaryCycle

set_option pp.funBinderTypes true in
/--
info: TopComb.SimplicialComplexCat.chains_map.{u, v} (R : Type v) [Ring R] (n : ℕ) {X Y :
    SimplicialComplexCat} (f : X ⟶ Y) :
  (SimplicialComplexCat.chains R n).map f =
    (SimplicialComplexCat.chainsIso R n X).hom ≫
      ModuleCat.ofHom (OrderedSimplicialChain.map R f n) ≫ (SimplicialComplexCat.chainsIso R n
    Y).inv
-/
#guard_msgs (whitespace := lax) in
#check TopComb.SimplicialComplexCat.chains_map

/--
info: 'TopComb.SimplicialComplexCat.chains_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.chains_map

set_option pp.funBinderTypes true in
/--
info: TopComb.SimplicialComplexCat.homologyIsoSingular (R : Type) [Ring R] (n : ℕ) :
  SimplicialComplexCat.homology R n ≅
    SimplicialComplexCat.realization ⋙ (AlgebraicTopology.singularHomologyFunctor (ModuleCat R)
    n).obj ↧R
-/
#guard_msgs (whitespace := lax) in
#check TopComb.SimplicialComplexCat.homologyIsoSingular

/--
info: 'TopComb.SimplicialComplexCat.homologyIsoSingular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.homologyIsoSingular

set_option pp.funBinderTypes true in
/--
info: TopComb.IsAlternating.cochainPairing_tupleChain.{u, v} {V : Type u} {n : ℕ} {R : Type v}
    [CommRing R] [LinearOrder V]
  {K : AbstractSimplicialComplex V} {F : (Fin (n + 1) → V) → R} (hF : IsAlternating F) {w : Fin
    (n + 1) → V}
  (hw : Finset.image w Finset.univ ∈ K) : (cochainPairing F) (OrderedSimplicialChain.tupleChain R
    w) = F w
-/
#guard_msgs (whitespace := lax) in
#check TopComb.IsAlternating.cochainPairing_tupleChain

/--
info: 'TopComb.IsAlternating.cochainPairing_tupleChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAlternating.cochainPairing_tupleChain

set_option pp.funBinderTypes true in
/--
info: TopComb.IsAlternating.cochainPairing_boundary.{u, v} {V : Type u} {n : ℕ} {R : Type v}
    [CommRing R] [LinearOrder V]
  {K : AbstractSimplicialComplex V} {F : (Fin (n + 1) → V) → R} (hF : IsAlternating F)
  (h :
    ∀ (w : Fin (n + 2) → V),
      Function.Injective w → Finset.image w Finset.univ ∈ K → ∑ j : Fin (n + 2), (-1) ^ ↑j * F (w
    ∘ j.succAbove) = 0)
  (y : OrderedSimplicialChain K R (n + 1)) : (cochainPairing F) ((OrderedSimplicialChain.boundary
    R n) y) = 0
-/
#guard_msgs (whitespace := lax) in
#check TopComb.IsAlternating.cochainPairing_boundary

/--
info: 'TopComb.IsAlternating.cochainPairing_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAlternating.cochainPairing_boundary

set_option pp.funBinderTypes true in
/--
info: TopComb.isAlternating_det.{u, v} {V : Type u} {n : ℕ} {R : Type v} [CommRing R] (g : Fin n
    → V → R) :
  IsAlternating fun (w : Fin n → V) => (Matrix.of fun (i j : Fin n) => g i (w j)).det
-/
#guard_msgs (whitespace := lax) in
#check TopComb.isAlternating_det

/--
info: 'TopComb.isAlternating_det' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAlternating_det

set_option pp.funBinderTypes true in
/--
info: TopComb.sum_neg_one_pow_mul_det.{u, v} {V : Type u} {n : ℕ} {R : Type v} [CommRing R] (g :
    Fin n → V → R)
  (a : Fin n → R) (ha : ∀ (v : V), ∑ i : Fin n, a i * g i v = 1) (w : Fin (n + 1) → V) :
  ∑ j : Fin (n + 1), (-1) ^ ↑j * (Matrix.of fun (i k : Fin n) => g i ((w ∘ j.succAbove) k)).det =
    0
-/
#guard_msgs (whitespace := lax) in
#check TopComb.sum_neg_one_pow_mul_det

/--
info: 'TopComb.sum_neg_one_pow_mul_det' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_neg_one_pow_mul_det

set_option pp.funBinderTypes true in
/--
info: TopComb.SimplicialComplexCat.finrank_le_finrank_range_homology_map.{u, v} {k : Type v}
    [Field k]
  {X Y : SimplicialComplexCat} [Finite X.carrier] (f : X ⟶ Y) (n : ℕ)
  (Z : Submodule k (OrderedSimplicialChain X.complex k (n + 1)))
  (hZ : ∀ z ∈ Z, (OrderedSimplicialChain.boundary k n) z = 0)
  (h :
    ∀ z ∈ Z,
      ∀ (y : OrderedSimplicialChain Y.complex k (n + 1 + 1)),
        (OrderedSimplicialChain.boundary k (n + 1)) y = (OrderedSimplicialChain.map k f (n + 1))
    z → z = 0) :
  Module.finrank k ↥Z ≤ Module.finrank k ↥(ModuleCat.Hom.hom ((SimplicialComplexCat.homology k (n
    + 1)).map f)).range
-/
#guard_msgs (whitespace := lax) in
#check TopComb.SimplicialComplexCat.finrank_le_finrank_range_homology_map

/--
info: 'TopComb.SimplicialComplexCat.finrank_le_finrank_range_homology_map' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.finrank_le_finrank_range_homology_map

set_option pp.funBinderTypes true in
/--
info: TopComb.SimplicialComplexCat.card_le_finrank_range_homology_map.{u, v, u_1} {k : Type v}
    [Field k]
  {X Y : SimplicialComplexCat} [Finite X.carrier] (f : X ⟶ Y) (n : ℕ) {ι : Type u_1} [Fintype ι]
    [DecidableEq ι]
  (z : ι → OrderedSimplicialChain X.complex k (n + 1)) (hz : ∀ (i : ι),
    (OrderedSimplicialChain.boundary k n) (z i) = 0)
  (F : ι → (Fin (n + 2) → Y.carrier) → k) (hF : ∀ (i : ι), IsAlternating (F i))
  (hδ :
    ∀ (i : ι) (w : Fin (n + 3) → Y.carrier),
      Function.Injective w →
        Finset.image w Finset.univ ∈ Y.complex → ∑ j : Fin (n + 3), (-1) ^ ↑j * F i (w ∘
    j.succAbove) = 0)
  (h : ∀ (i j : ι), (cochainPairing (F i)) ((OrderedSimplicialChain.map k f (n + 1)) (z j)) = if
    i = j then 1 else 0) :
  Fintype.card ι ≤ Module.finrank k ↥(ModuleCat.Hom.hom ((SimplicialComplexCat.homology k (n +
    1)).map f)).range
-/
#guard_msgs (whitespace := lax) in
#check TopComb.SimplicialComplexCat.card_le_finrank_range_homology_map

/--
info: 'TopComb.SimplicialComplexCat.card_le_finrank_range_homology_map' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.card_le_finrank_range_homology_map

set_option pp.funBinderTypes true in
/--
info: TopComb.SimplicialComplexCat.ofMonotoneChainsIso.{v, u_1} {P : Type u_1} [Preorder P] {V :
    Type}
  {K : P → AbstractSimplicialComplex V} {S : Set (Finset V)} {b : Finset V → P} (k : Type v)
    [Field k]
  (hK : ∀ (p q : P), p ≤ q → K p ≤ K q) (hb : ∀ (p : P) (σ : Finset V), σ ∈ K p ↔ σ ∈ S ∧ b σ ≤
    p) (n : ℕ) :
  SimplicialComplexCat.ofMonotone K hK ⋙ SimplicialComplexCat.chains k n ≅
    freeModule k fun (σ : { σ : Finset V // σ ∈ S ∧ σ.card = n + 1 }) => b ↑σ
-/
#guard_msgs (whitespace := lax) in
#check TopComb.SimplicialComplexCat.ofMonotoneChainsIso

/--
info: 'TopComb.SimplicialComplexCat.ofMonotoneChainsIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.ofMonotoneChainsIso

set_option pp.funBinderTypes true in
/--
info: TopComb.SimplicialComplexCat.isFinitelyPresented_ofMonotone.{v, u_1} {P : Type u_1}
    [Preorder P] {V : Type}
  {K : P → AbstractSimplicialComplex V} {S : Set (Finset V)} {b : Finset V → P} (k : Type v)
    [Field k] [Finite V]
  (hK : ∀ (p q : P), p ≤ q → K p ≤ K q) (hb : ∀ (p : P) (σ : Finset V), σ ∈ K p ↔ σ ∈ S ∧ b σ ≤
    p) (n : ℕ) :
  IsFinitelyPresented (SimplicialComplexCat.ofMonotone K hK ⋙ SimplicialComplexCat.chains k n)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.SimplicialComplexCat.isFinitelyPresented_ofMonotone

/--
info: 'TopComb.SimplicialComplexCat.isFinitelyPresented_ofMonotone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.isFinitelyPresented_ofMonotone

set_option pp.funBinderTypes true in
/--
info: TopComb.SimplicialComplexCat.betti₀_ofMonotone.{v, u_1} {P : Type u_1} [Preorder P] {V :
    Type}
  {K : P → AbstractSimplicialComplex V} {S : Set (Finset V)} {b : Finset V → P} (k : Type v)
    [Field k] [Finite V]
  (hK : ∀ (p q : P), p ≤ q → K p ≤ K q) (hb : ∀ (p : P) (σ : Finset V), σ ∈ K p ↔ σ ∈ S ∧ b σ ≤
    p) {q : P}
  (hq : ∀ σ ∈ S, b σ ≤ q) (n : ℕ) :
  betti₀ (SimplicialComplexCat.ofMonotone K hK ⋙ SimplicialComplexCat.chains k n) =
    Nat.card { σ : Finset V // σ ∈ S ∧ σ.card = n + 1 }
-/
#guard_msgs (whitespace := lax) in
#check TopComb.SimplicialComplexCat.betti₀_ofMonotone

/--
info: 'TopComb.SimplicialComplexCat.betti₀_ofMonotone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.betti₀_ofMonotone

set_option pp.funBinderTypes true in
/--
info: TopComb.SimplicialComplexCat.betti₁_ofMonotone.{v, u_1} {P : Type u_1} [Preorder P] {V :
    Type}
  {K : P → AbstractSimplicialComplex V} {S : Set (Finset V)} {b : Finset V → P} (k : Type v)
    [Field k] [Finite V]
  (hK : ∀ (p q : P), p ≤ q → K p ≤ K q) (hb : ∀ (p : P) (σ : Finset V), σ ∈ K p ↔ σ ∈ S ∧ b σ ≤
    p) (n : ℕ) :
  betti₁ (SimplicialComplexCat.ofMonotone K hK ⋙ SimplicialComplexCat.chains k n) = 0
-/
#guard_msgs (whitespace := lax) in
#check TopComb.SimplicialComplexCat.betti₁_ofMonotone

/--
info: 'TopComb.SimplicialComplexCat.betti₁_ofMonotone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.betti₁_ofMonotone

set_option pp.funBinderTypes true in
/--
info: TopComb.boundary_crossCycle.{u, v} {V : Type u} [LinearOrder V] {K :
    AbstractSimplicialComplex V} {n : ℕ} {R : Type v}
  [CommRing R] {a b : Fin (n + 2) → V}
  (h : ∀ (e : Fin (n + 2) → Bool), Finset.image (choiceTuple a b e) Finset.univ ∈ K) :
  (OrderedSimplicialChain.boundary R n) (crossCycle K R a b) = 0
-/
#guard_msgs (whitespace := lax) in
#check TopComb.boundary_crossCycle

/--
info: 'TopComb.boundary_crossCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundary_crossCycle

set_option pp.funBinderTypes true in
/--
info: TopComb.map_crossCycle.{u, v} {V W : Type u} [LinearOrder V] [LinearOrder W] {K :
    AbstractSimplicialComplex V}
  {L : AbstractSimplicialComplex W} {n : ℕ} {R : Type v} [CommRing R]
  (f : K.SimplicialMap L.toPreAbstractSimplicialComplex) {a b : Fin (n + 1) → V}
  (h : ∀ (e : Fin (n + 1) → Bool), Finset.image (choiceTuple a b e) Finset.univ ∈ K) :
  (OrderedSimplicialChain.map R f n) (crossCycle K R a b) = crossCycle L R (⇑f ∘ a) (⇑f ∘ b)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.map_crossCycle

/--
info: 'TopComb.map_crossCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_crossCycle

set_option pp.funBinderTypes true in
/--
info: TopComb.IsAlternating.cochainPairing_crossCycle.{u, v} {V : Type u} [LinearOrder V] {K :
    AbstractSimplicialComplex V}
  {n : ℕ} {R : Type v} [CommRing R] {F : (Fin (n + 1) → V) → R} (hF : IsAlternating F) {a b : Fin
    (n + 1) → V}
  (h : ∀ (e : Fin (n + 1) → Bool), Finset.image (choiceTuple a b e) Finset.univ ∈ K) :
  (cochainPairing F) (crossCycle K R a b) = ∑ e : Fin (n + 1) → Bool, choiceSign R e * F
    (choiceTuple a b e)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.IsAlternating.cochainPairing_crossCycle

/--
info: 'TopComb.IsAlternating.cochainPairing_crossCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAlternating.cochainPairing_crossCycle

set_option pp.funBinderTypes true in
/--
info: TopComb.SimplicialComplexCat.pow_le_finrank_range_homology_map.{u, v} (k : Type v) [Field
    k] {n m : ℕ}
  {X Y : SimplicialComplexCat} [Finite X.carrier] (f : X ⟶ Y) (v : Fin (n + 2) → Fin (m + 1) →
    X.carrier)
  (p : Y.carrier → Fin (n + 2))
  (hX :
    ∀ (s : Fin (n + 2) → Fin (m + 1)) (σ : Finset X.carrier),
      (↑σ = Set.range fun (j : Fin (n + 2)) => v j (s j)) → σ ∈ X.complex)
  (hY : ∀ σ ∈ Y.complex, Set.InjOn p ↑σ)
  (hp : ∀ (j : Fin (n + 2)) (c : Fin (m + 1)), p (SimplicialComplexCat.vertexMap f (v j c)) = j)
  (hv :
    ∀ (j : Fin (n + 2)) (c d : Fin (m + 1)),
      SimplicialComplexCat.vertexMap f (v j c) = SimplicialComplexCat.vertexMap f (v j d) → c =
    d) :
  m ^ (n + 2) ≤ Module.finrank k ↥(ModuleCat.Hom.hom ((SimplicialComplexCat.homology k (n +
    1)).map f)).range
-/
#guard_msgs (whitespace := lax) in
#check TopComb.SimplicialComplexCat.pow_le_finrank_range_homology_map

/--
info: 'TopComb.SimplicialComplexCat.pow_le_finrank_range_homology_map' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.pow_le_finrank_range_homology_map

set_option pp.funBinderTypes true in
/--
info: TopComb.sum_succAbove_comp_succAbove.{u_1, u_2, u_3} {V : Type u_1} {R : Type u_2}
    [CommRing R] {M : Type u_3}
  [AddCommGroup M] [Module R M] {n : ℕ} (T : (Fin n → V) → M) (w : Fin (n + 2) → V) :
  ∑ i : Fin (n + 2), ∑ j : Fin (n + 1), ((-1) ^ ↑i * (-1) ^ ↑j) • T ((w ∘ i.succAbove) ∘
    j.succAbove) = 0
-/
#guard_msgs (whitespace := lax) in
#check TopComb.sum_succAbove_comp_succAbove

/--
info: 'TopComb.sum_succAbove_comp_succAbove' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_succAbove_comp_succAbove

set_option pp.funBinderTypes true in
/--
info: TopComb.boundary_boundaryCycle.{u, v} {V : Type u} [LinearOrder V] {K :
    AbstractSimplicialComplex V} {n : ℕ}
  {R : Type v} [CommRing R] {w : Fin (n + 3) → V}
  (h : ∀ (t : Fin (n + 3)), Finset.image (w ∘ t.succAbove) Finset.univ ∈ K) :
  (OrderedSimplicialChain.boundary R n) (boundaryCycle K R w) = 0
-/
#guard_msgs (whitespace := lax) in
#check TopComb.boundary_boundaryCycle

/--
info: 'TopComb.boundary_boundaryCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundary_boundaryCycle

set_option pp.funBinderTypes true in
/--
info: TopComb.IsAlternating.cons.{u, v} {V : Type u} {n : ℕ} {R : Type v} [CommRing R] {F : (Fin
    (n + 1) → V) → R}
  (hF : IsAlternating F) (v : V) : IsAlternating fun (w : Fin n → V) => F (Fin.cons v w)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.IsAlternating.cons

/--
info: 'TopComb.IsAlternating.cons' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAlternating.cons

set_option pp.funBinderTypes true in
/--
info: TopComb.sum_cons_comp_succAbove.{u, v} {V : Type u} {n : ℕ} {R : Type v} [CommRing R] {F :
    (Fin (n + 1) → V) → R}
  (v : V) (w : Fin (n + 1) → V) (h : ∑ j : Fin (n + 2), (-1) ^ ↑j * F (Fin.cons v w ∘
    j.succAbove) = 0) :
  ∑ j : Fin (n + 1), (-1) ^ ↑j * F (Fin.cons v (w ∘ j.succAbove)) = F w
-/
#guard_msgs (whitespace := lax) in
#check TopComb.sum_cons_comp_succAbove

/--
info: 'TopComb.sum_cons_comp_succAbove' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_cons_comp_succAbove

set_option pp.funBinderTypes true in
/--
info: TopComb.SimplicialComplexCat.pow_le_finrank_range_homology_map_of_subsingleton.{u, v} (k :
    Type v) [Field k] {n m q : ℕ}
  (hn : 2 * q = n + 3) {X Y : SimplicialComplexCat} [Finite X.carrier] (f : X ⟶ Y) (v : Fin q →
    Fin (m + 1) → X.carrier)
  (p : Y.carrier → Fin q)
  (hX :
    ∀ (σ : Finset X.carrier),
      σ.Nonempty →
        (∃ (l : Fin q),
            ∀ a ∈ σ,
              ∀ b ∈ σ,
                p (SimplicialComplexCat.vertexMap f a) = l → p (SimplicialComplexCat.vertexMap f
    b) = l → a = b) →
          σ ∈ X.complex)
  (hY : ∀ σ ∈ Y.complex, ∃ (l : Fin q), ∀ a ∈ σ, ∀ b ∈ σ, p a = l → p b = l → a = b)
  (hp : ∀ (j : Fin q) (c : Fin (m + 1)), p (SimplicialComplexCat.vertexMap f (v j c)) = j)
  (hv :
    ∀ (j : Fin q) (c d : Fin (m + 1)),
      SimplicialComplexCat.vertexMap f (v j c) = SimplicialComplexCat.vertexMap f (v j d) → c =
    d) :
  m ^ q ≤ Module.finrank k ↥(ModuleCat.Hom.hom ((SimplicialComplexCat.homology k (n + 1)).map
    f)).range
-/
#guard_msgs (whitespace := lax) in
#check TopComb.SimplicialComplexCat.pow_le_finrank_range_homology_map_of_subsingleton

/--
info: 'TopComb.SimplicialComplexCat.pow_le_finrank_range_homology_map_of_subsingleton' depends on
    axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialComplexCat.pow_le_finrank_range_homology_map_of_subsingleton
