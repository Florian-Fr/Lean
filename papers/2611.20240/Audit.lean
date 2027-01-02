module

import SteinEquidissection.MainTheorem
import SteinEquidissection.Flows
import SteinEquidissection.Lattices
import SteinEquidissection.LatticeFlows
import SteinEquidissection.RationalFlows
import SteinEquidissection.ResidueFlows
import TopComb.Algebra.ResidueCharacteristic
import TopComb.Planar.EqualAreaDissections

/-! # Statements and axioms for equidissections of balanced polygons

The statement of every formalized result of arXiv:2611.20240 with a guard on its axioms, and the
definitions of the package. The definitions of the library in these statements are pinned in
`lib/Audit/EqualAreaDissections.lean`. -/

/--
info: SteinEquidissection.theorem_2 {n N : ℕ} {T : Fin N → Fin 3 → EuclideanSpace ℝ (Fin 2)}
    [NeZero n]
  {p : Fin n → EuclideanSpace ℝ (Fin 2)} (hp : TopComb.Planar.IsSimplePolygon p) (hb :
    TopComb.Planar.IsBalanced p)
  (hT : TopComb.Planar.IsEquidissection (TauCeti.filledHull (TopComb.Planar.polygon p)) T) : Even
    N
-/
#guard_msgs (whitespace := lax) in
#check SteinEquidissection.theorem_2

/--
info: 'SteinEquidissection.theorem_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.theorem_2

/--
info: SteinEquidissection.theorem_2_centrallySymmetric {n N : ℕ} {T : Fin N → Fin 3 →
    EuclideanSpace ℝ (Fin 2)} [NeZero n]
  {p : Fin n → EuclideanSpace ℝ (Fin 2)} (hp : TopComb.Planar.IsSimplePolygon p) (k : Fin n)
  (c : EuclideanSpace ℝ (Fin 2)) (hc : ∀ (i : Fin n), p (i + k) = 2 • c - p i)
  (hT : TopComb.Planar.IsEquidissection (TauCeti.filledHull (TopComb.Planar.polygon p)) T) : Even
    N
-/
#guard_msgs (whitespace := lax) in
#check SteinEquidissection.theorem_2_centrallySymmetric

/--
info: 'SteinEquidissection.theorem_2_centrallySymmetric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.theorem_2_centrallySymmetric

/--
info: SteinEquidissection.theorem_2_axisParallel {n N : ℕ} {T : Fin N → Fin 3 → EuclideanSpace ℝ
    (Fin 2)} [NeZero n]
  {p : Fin n → EuclideanSpace ℝ (Fin 2)} (hp : TopComb.Planar.IsSimplePolygon p)
  (h : ∀ (i : Fin n), (p (i + 1)).ofLp 0 = (p i).ofLp 0 ∨ (p (i + 1)).ofLp 1 = (p i).ofLp 1)
  (hT : TopComb.Planar.IsEquidissection (TauCeti.filledHull (TopComb.Planar.polygon p)) T) : Even
    N
-/
#guard_msgs (whitespace := lax) in
#check SteinEquidissection.theorem_2_axisParallel

/--
info: 'SteinEquidissection.theorem_2_axisParallel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.theorem_2_axisParallel

/--
info: SteinEquidissection.theorem_2_polyomino {N : ℕ} {T : Fin N → Fin 3 → EuclideanSpace ℝ (Fin
    2)} {C : Finset (ℤ × ℤ)}
  (hT : TopComb.Planar.IsEquidissection (⋃ c ∈ C, TopComb.Planar.unitSquare c) T) : Even N
-/
#guard_msgs (whitespace := lax) in
#check SteinEquidissection.theorem_2_polyomino

/--
info: 'SteinEquidissection.theorem_2_polyomino' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.theorem_2_polyomino

/--
info: SteinEquidissection.theorem_2_square {N : ℕ} {T : Fin N → Fin 3 → EuclideanSpace ℝ (Fin 2)}
  (hT : TopComb.Planar.IsEquidissection {x | ∀ (i : Fin 2), x.ofLp i ∈ Set.Icc 0 1} T) : Even N
-/
#guard_msgs (whitespace := lax) in
#check SteinEquidissection.theorem_2_square

/--
info: 'SteinEquidissection.theorem_2_square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.theorem_2_square

set_option pp.funBinderTypes true in
/--
info: structure SteinEquidissection.IsFlow.{u_1, u_2, u_3} {V : Type u_1} {E : Type u_2} {A :
    Type u_3} [Fintype E]
  [AddCommGroup A] (Γ : TopComb.Multigraph V E) (f : E × Bool → A) : Prop
number of parameters: 7
fields:
  SteinEquidissection.IsFlow.opposite : ∀ (e : E) (b : Bool), f (e, b) + f (e, !b) = 0
  SteinEquidissection.IsFlow.sum_eq_zero : ∀ (v : V), ∑ x : E × Bool with Γ.ends x.1 x.2 = v, f x
    = 0
constructor:
  SteinEquidissection.IsFlow.mk.{u_1, u_2, u_3} {V : Type u_1} {E : Type u_2} {A : Type u_3}
    [Fintype E]
    [AddCommGroup A] {Γ : TopComb.Multigraph V E} {f : E × Bool → A}
    (opposite : ∀ (e : E) (b : Bool), f (e, b) + f (e, !b) = 0)
    (sum_eq_zero : ∀ (v : V), ∑ x : E × Bool with Γ.ends x.1 x.2 = v, f x = 0) :
    SteinEquidissection.IsFlow Γ f
-/
#guard_msgs (whitespace := lax) in
#print SteinEquidissection.IsFlow

/--
info: 'SteinEquidissection.IsFlow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.IsFlow

set_option pp.funBinderTypes true in
/--
info: def SteinEquidissection.IsVertexDet.{u_1, u_2, u_4} : {V : Type u_1} →
  {E : Type u_2} → {K : Type u_4} → [CommRing K] → TopComb.Multigraph V E → (E × Bool → K × K) →
    (V → K) → Prop :=
fun {V : Type u_1} {E : Type u_2} {K : Type u_4} [CommRing K] (Γ : TopComb.Multigraph V E) (f : E
    × Bool → K × K)
    (A : V → K) =>
  ∀ (v : V),
    ∃ (x : E × Bool) (y : E × Bool),
      x ≠ y ∧ Γ.ends x.1 x.2 = v ∧ Γ.ends y.1 y.2 = v ∧ A v = TopComb.lineAdditivePlaneDet (f x) (f y)
-/
#guard_msgs (whitespace := lax) in
#print SteinEquidissection.IsVertexDet

/--
info: 'SteinEquidissection.IsVertexDet' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.IsVertexDet

/--
info: def SteinEquidissection.order.{u_4} : {K : Type u_4} →
  [inst : Field K] →
    [NumberField K] → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → K →
    WithTop ℤ :=
fun {K} [Field K] [NumberField K] 𝔭 x =>
  if x = 0 then ⊤ else ↑(-((IsDedekindDomain.HeightOneSpectrum.valuation K 𝔭) x).log)
-/
#guard_msgs (whitespace := lax) in
#print SteinEquidissection.order

/--
info: 'SteinEquidissection.order' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.order

/--
info: SteinEquidissection.order_eq_top_iff.{u_4} {K : Type u_4} [Field K] [NumberField K]
  {𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)} {x : K} :
  SteinEquidissection.order 𝔭 x = ⊤ ↔ x = 0
-/
#guard_msgs (whitespace := lax) in
#check SteinEquidissection.order_eq_top_iff

/--
info: 'SteinEquidissection.order_eq_top_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.order_eq_top_iff

/--
info: SteinEquidissection.order_le_order_iff.{u_4} {K : Type u_4} [Field K] [NumberField K]
  {𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)} {x y : K} :
  SteinEquidissection.order 𝔭 x ≤ SteinEquidissection.order 𝔭 y ↔
    (IsDedekindDomain.HeightOneSpectrum.valuation K 𝔭) y ≤
    (IsDedekindDomain.HeightOneSpectrum.valuation K 𝔭) x
-/
#guard_msgs (whitespace := lax) in
#check SteinEquidissection.order_le_order_iff

/--
info: 'SteinEquidissection.order_le_order_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.order_le_order_iff

set_option pp.funBinderTypes true in
/--
info: SteinEquidissection.theorem_3.{u_1, u_2, u_4} {V : Type u_1} {E : Type u_2} {K : Type u_4}
    [Field K] [NumberField K]
  (𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (h2 : 2 ∈ 𝔭.asIdeal)
    [Fintype V] [Fintype E]
  {Γ : TopComb.Multigraph V E} (hΓ : ∀ (v : V), Γ.degree v = 3) {f : E × Bool → K × K}
  (hf : SteinEquidissection.IsFlow Γ f) {A : V → K} (hA : SteinEquidissection.IsVertexDet Γ f A)
    {m : WithTop ℤ}
  (hm : m = Finset.univ.inf fun (v : V) => SteinEquidissection.order 𝔭 (A v)) (hm0 : m < ⊤) :
  m < SteinEquidissection.order 𝔭 (∑ v : V with SteinEquidissection.order 𝔭 (A v) = m, A v)
-/
#guard_msgs (whitespace := lax) in
#check SteinEquidissection.theorem_3

/--
info: 'SteinEquidissection.theorem_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.theorem_3

set_option pp.funBinderTypes true in
/--
info: SteinEquidissection.theorem_3_valuation.{u_1, u_2, u_4, u_5} {V : Type u_1} {E : Type u_2}
    {K : Type u_4} [Field K]
  {Γ₀ : Type u_5} [LinearOrderedCommGroupWithZero Γ₀] (ν : Valuation K Γ₀)
    [IsDiscreteValuationRing ↥ν.valuationSubring]
  (h2 : ν 2 < 1) [Fintype V] [Fintype E] {Γ : TopComb.Multigraph V E} (hΓ : ∀ (v : V), Γ.degree v
    = 3)
  {f : E × Bool → K × K} (hf : SteinEquidissection.IsFlow Γ f) {A : V → K} (hA :
    SteinEquidissection.IsVertexDet Γ f A)
  {M : Γ₀} (hM0 : M ≠ 0) (hM : IsGreatest (Set.range fun (v : V) => ν (A v)) M) : ν (∑ v : V with
    ν (A v) = M, A v) < M
-/
#guard_msgs (whitespace := lax) in
#check SteinEquidissection.theorem_3_valuation

/--
info: 'SteinEquidissection.theorem_3_valuation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.theorem_3_valuation

set_option pp.funBinderTypes true in
/--
info: def SteinEquidissection.IsRankTwoLattice.{u_3, u_4} : {O : Type u_3} →
  {K : Type u_4} → [inst : CommRing O] → [inst_1 : Field K] → [inst_2 : Algebra O K] → Submodule
    O (K × K) → Prop :=
fun {O : Type u_3} {K : Type u_4} [CommRing O] [Field K] [Algebra O K] (L : Submodule O (K × K))
    =>
  ∃ (a : K × K) (b : K × K), TopComb.lineAdditivePlaneDet a b ≠ 0 ∧ L = Submodule.span O {a, b}
-/
#guard_msgs (whitespace := lax) in
#print SteinEquidissection.IsRankTwoLattice

/--
info: 'SteinEquidissection.IsRankTwoLattice' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.IsRankTwoLattice

set_option pp.funBinderTypes true in
/--
info: def SteinEquidissection.latticeDet.{u_3, u_4} : {O : Type u_3} →
  {K : Type u_4} →
    [inst : CommRing O] → [inst_1 : Field K] → [inst_2 : Algebra O K] → Submodule O (K × K) →
    Submodule O K :=
fun {O : Type u_3} {K : Type u_4} [CommRing O] [Field K] [Algebra O K] (L : Submodule O (K × K))
    =>
  Submodule.span O {c : K | ∃ a ∈ L, ∃ b ∈ L, c = TopComb.lineAdditivePlaneDet a b}
-/
#guard_msgs (whitespace := lax) in
#print SteinEquidissection.latticeDet

/--
info: 'SteinEquidissection.latticeDet' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.latticeDet

/--
info: SteinEquidissection.latticeDet_span_pair.{u_3, u_4} {O : Type u_3} {K : Type u_4} [CommRing
    O] [Field K] [Algebra O K]
  (a b : K × K) : SteinEquidissection.latticeDet (Submodule.span O {a, b}) = O ∙ TopComb.lineAdditivePlaneDet
    a b
-/
#guard_msgs (whitespace := lax) in
#check SteinEquidissection.latticeDet_span_pair

/--
info: 'SteinEquidissection.latticeDet_span_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.latticeDet_span_pair

set_option pp.funBinderTypes true in
/--
info: def SteinEquidissection.vertexSpan.{u_1, u_2, u_4, u_5} : {V : Type u_1} →
  {E : Type u_2} →
    {K : Type u_4} →
      [inst : Field K] →
        (O : Type u_5) →
          [inst_1 : CommRing O] →
            [inst_2 : Algebra O K] → TopComb.Multigraph V E → (E × Bool → K × K) → V → Submodule
    O (K × K) :=
fun {V : Type u_1} {E : Type u_2} {K : Type u_4} [Field K] (O : Type u_5) [CommRing O] [Algebra O
    K]
    (Γ : TopComb.Multigraph V E) (f : E × Bool → K × K) (v : V) =>
  Submodule.span O (f '' {x : E × Bool | Γ.ends x.1 x.2 = v})
-/
#guard_msgs (whitespace := lax) in
#print SteinEquidissection.vertexSpan

/--
info: 'SteinEquidissection.vertexSpan' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.vertexSpan

/--
info: def SteinEquidissection.IsMarked.{u_2, u_3, u_4} : {E : Type u_2} →
  {O : Type u_3} →
    {K : Type u_4} →
      [inst : CommRing O] →
        [inst_1 : Field K] →
          [inst_2 : Algebra O K] →
            Submodule O (K × K) → Submodule O (K × K) → O → (E × Bool → K × K) → E × Bool → Prop
    :=
fun {E} {O} {K} [CommRing O] [Field K] [Algebra O K] P L π f x => f x ∈ L ∧ f x ∉ π • P
-/
#guard_msgs (whitespace := lax) in
#print SteinEquidissection.IsMarked

/--
info: 'SteinEquidissection.IsMarked' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.IsMarked

set_option pp.funBinderTypes true in
/--
info: def SteinEquidissection.IsMarkedVertex.{u_1, u_2, u_3, u_4} : {V : Type u_1} →
  {E : Type u_2} →
    {O : Type u_3} →
      {K : Type u_4} →
        [inst : CommRing O] →
          [inst_1 : Field K] →
            [inst_2 : Algebra O K] →
              TopComb.Multigraph V E → Submodule O (K × K) → Submodule O (K × K) → O → (E × Bool
    → K × K) → V → Prop :=
fun {V : Type u_1} {E : Type u_2} {O : Type u_3} {K : Type u_4} [CommRing O] [Field K] [Algebra O
    K]
    (Γ : TopComb.Multigraph V E) (P L : Submodule O (K × K)) (π : O) (f : E × Bool → K × K) (v :
    V) =>
  ∃ (x : E × Bool), Γ.ends x.1 x.2 = v ∧ SteinEquidissection.IsMarked P L π f x
-/
#guard_msgs (whitespace := lax) in
#print SteinEquidissection.IsMarkedVertex

/--
info: 'SteinEquidissection.IsMarkedVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.IsMarkedVertex

set_option pp.funBinderTypes true in
/--
info: SteinEquidissection.IsFlow.isMarked_iff.{u_1, u_2, u_3, u_4} {V : Type u_1} {E : Type u_2}
    {O : Type u_3} {K : Type u_4}
  [CommRing O] [Field K] [Algebra O K] [Fintype E] {Γ : TopComb.Multigraph V E} {f : E × Bool → K
    × K}
  (hf : SteinEquidissection.IsFlow Γ f) {P L : Submodule O (K × K)} {π : O} (e : E) (b : Bool) :
  SteinEquidissection.IsMarked P L π f (e, !b) ↔ SteinEquidissection.IsMarked P L π f (e, b)
-/
#guard_msgs (whitespace := lax) in
#check SteinEquidissection.IsFlow.isMarked_iff

/--
info: 'SteinEquidissection.IsFlow.isMarked_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.IsFlow.isMarked_iff

set_option pp.funBinderTypes true in
/--
info: SteinEquidissection.IsRankTwoLattice.exists_adapted_basis.{u_3, u_4} {O : Type u_3} {K :
    Type u_4} [CommRing O]
  [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] {P L : Submodule O (K × K)} {π
    : O}
  (hP : SteinEquidissection.IsRankTwoLattice P) (hL : SteinEquidissection.IsRankTwoLattice L)
    (hLP : L ≤ P)
  (hπ : Irreducible π) (hLπ : ¬L ≤ π • P) :
  ∃ (a : K × K) (b : K × K) (r : ℕ),
    TopComb.lineAdditivePlaneDet a b ≠ 0 ∧ P = Submodule.span O {a, b} ∧ L = Submodule.span O {a, π ^ r • b}
-/
#guard_msgs (whitespace := lax) in
#check SteinEquidissection.IsRankTwoLattice.exists_adapted_basis

/--
info: 'SteinEquidissection.IsRankTwoLattice.exists_adapted_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.IsRankTwoLattice.exists_adapted_basis

/--
info: SteinEquidissection.isDiscreteValuationRing_localization.{u_4, u_5} {K : Type u_4} [Field
    K] [NumberField K]
  (𝔭 : Ideal (NumberField.RingOfIntegers K)) [𝔭.IsPrime] (h0 : 𝔭 ≠ ⊥) (h2 : 2 ∈ 𝔭) (O : Type u_5)
    [CommRing O]
  [IsDomain O] [Algebra (NumberField.RingOfIntegers K) O] [IsLocalization.AtPrime O 𝔭] [Algebra O
    K]
  [IsScalarTower (NumberField.RingOfIntegers K) O K] : IsDiscreteValuationRing O ∧ IsFractionRing
    O K ∧ ¬IsUnit 2
-/
#guard_msgs (whitespace := lax) in
#check SteinEquidissection.isDiscreteValuationRing_localization

/--
info: 'SteinEquidissection.isDiscreteValuationRing_localization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.isDiscreteValuationRing_localization

/--
info: SteinEquidissection.vertexSpan_eq_span_pair.{u_1, u_2, u_4, u_5} {V : Type u_1} {E : Type
    u_2} {K : Type u_4}
  [Fintype E] [Field K] (O : Type u_5) [CommRing O] [Algebra O K] {Γ : TopComb.Multigraph V E}
  (hΓ : ∀ (v : V), Γ.degree v = 3) {f : E × Bool → K × K} (hf : SteinEquidissection.IsFlow Γ f)
    {v : V} {x y : E × Bool}
  (hxy : x ≠ y) (hx : Γ.ends x.1 x.2 = v) (hy : Γ.ends y.1 y.2 = v) :
  SteinEquidissection.vertexSpan O Γ f v = Submodule.span O {f x, f y}
-/
#guard_msgs (whitespace := lax) in
#check SteinEquidissection.vertexSpan_eq_span_pair

/--
info: 'SteinEquidissection.vertexSpan_eq_span_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.vertexSpan_eq_span_pair

set_option pp.funBinderTypes true in
/--
info: SteinEquidissection.isRankTwoLattice_vertexSpan.{u_1, u_2, u_4, u_5} {V : Type u_1} {E :
    Type u_2} {K : Type u_4}
  [Fintype E] [Field K] (O : Type u_5) [CommRing O] [Algebra O K] {Γ : TopComb.Multigraph V E}
  (hΓ : ∀ (v : V), Γ.degree v = 3) {f : E × Bool → K × K} (hf : SteinEquidissection.IsFlow Γ f)
    {A : V → K}
  (hA : SteinEquidissection.IsVertexDet Γ f A) {v : V} (hv : A v ≠ 0) :
  SteinEquidissection.IsRankTwoLattice (SteinEquidissection.vertexSpan O Γ f v) ∧
    SteinEquidissection.latticeDet (SteinEquidissection.vertexSpan O Γ f v) = O ∙ A v
-/
#guard_msgs (whitespace := lax) in
#check SteinEquidissection.isRankTwoLattice_vertexSpan

/--
info: 'SteinEquidissection.isRankTwoLattice_vertexSpan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.isRankTwoLattice_vertexSpan

set_option pp.funBinderTypes true in
/--
info: SteinEquidissection.proposition_7.{u_1, u_2, u_3, u_4} {V : Type u_1} {E : Type u_2} {O :
    Type u_3} {K : Type u_4}
  [Fintype E] [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] {P L
    : Submodule O (K × K)}
  {π : O} [Fintype V] [IsFractionRing O K] (hπ : Irreducible π) (h2 : ¬IsUnit 2) {Γ :
    TopComb.Multigraph V E}
  (hΓ : ∀ (v : V), Γ.degree v = 3) {f : E × Bool → K × K} (hf : SteinEquidissection.IsFlow Γ f)
    {A : V → K}
  (hA : SteinEquidissection.IsVertexDet Γ f A) (hP : SteinEquidissection.IsRankTwoLattice P)
  (hfP : ∀ (x : E × Bool), f x ∈ P) (hL : SteinEquidissection.IsRankTwoLattice L) (hLP : L ≤ P)
    (hLπ : ¬L ≤ π • P)
  (hmax : ∀ (v : V), ¬L < SteinEquidissection.vertexSpan O Γ f v) :
  (∀ (v : V),
      SteinEquidissection.IsMarkedVertex Γ P L π f v →
        Nat.card { x : E × Bool // Γ.ends x.1 x.2 = v ∧ SteinEquidissection.IsMarked P L π f x }
    ∈ {2, 3}) ∧
    (∀ (x : E × Bool),
        SteinEquidissection.IsMarkedVertex Γ P L π f (Γ.ends x.1 x.2) →
          ¬SteinEquidissection.IsMarked P L π f x → f x ∈ L ⊓ π • P) ∧
      (∀ (v : V), SteinEquidissection.vertexSpan O Γ f v = L → SteinEquidissection.IsMarkedVertex
    Γ P L π f v) ∧
        ∑ v : V with SteinEquidissection.vertexSpan O Γ f v = L, A v ∈ π •
    SteinEquidissection.latticeDet L
-/
#guard_msgs (whitespace := lax) in
#check SteinEquidissection.proposition_7

/--
info: 'SteinEquidissection.proposition_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.proposition_7

set_option pp.funBinderTypes true in
/--
info: SteinEquidissection.remark_4.{u_2, u_3} {V : Type u_2} {E : Type u_3}
  {𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)} (h2 : 2 ∈ 𝔭.asIdeal)
    [Fintype V] [Fintype E]
  {Γ : TopComb.Multigraph V E} (hΓ : ∀ (v : V), Γ.degree v = 3) {f : E × Bool → ℚ × ℚ}
  (hf : SteinEquidissection.IsFlow Γ f) {A : V → ℚ} (hA : SteinEquidissection.IsVertexDet Γ f A)
    {m : WithTop ℤ}
  (hm : m = Finset.univ.inf fun (v : V) => SteinEquidissection.order 𝔭 (A v)) (hm0 : m < ⊤) :
  Even {v : V | SteinEquidissection.order 𝔭 (A v) = m}.card
-/
#guard_msgs (whitespace := lax) in
#check SteinEquidissection.remark_4

/--
info: 'SteinEquidissection.remark_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.remark_4

/--
info: SteinEquidissection.remark_4_iff.{u_1} {ι : Type u_1}
  {𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)} (h2 : 2 ∈ 𝔭.asIdeal) {s
    : Finset ι}
  {A : ι → ℚ} {m : WithTop ℤ} (hm : m < ⊤) (hA : ∀ v ∈ s, SteinEquidissection.order 𝔭 (A v) = m) :
  m < SteinEquidissection.order 𝔭 (∑ v ∈ s, A v) ↔ Even s.card
-/
#guard_msgs (whitespace := lax) in
#check SteinEquidissection.remark_4_iff

/--
info: 'SteinEquidissection.remark_4_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.remark_4_iff

set_option pp.funBinderTypes true in
/--
info: SteinEquidissection.proposition_8.{u_1, u_2, u_3} {V : Type u_1} {E : Type u_2} {A : Type
    u_3} [Fintype V] [Fintype E]
  [AddCommGroup A] (Γ : TopComb.Multigraph V E) (A' : AddSubgroup A) {g : E × Bool → A}
  (hg : ∀ (e : E) (b : Bool), g (e, b) + g (e, !b) = 0)
  (hg' : ∀ (v : V), ∑ x : E × Bool with Γ.ends x.1 x.2 = v, g x ∈ A') :
  ∃ (z : E × Bool → A), SteinEquidissection.IsFlow Γ z ∧ ∀ (x : E × Bool), z x - g x ∈ A'
-/
#guard_msgs (whitespace := lax) in
#check SteinEquidissection.proposition_8

/--
info: 'SteinEquidissection.proposition_8' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SteinEquidissection.proposition_8

set_option pp.funBinderTypes true in
/--
info: TopComb.exists_discreteValuationRing.{u} {F : Type u} [Field F] [CharZero F] {p : ℕ} (hp :
    Nat.Prime p) {S : Set F}
  (hS : S.Finite) :
  ∃ (O : Type u) (x : CommRing O) (x_1 : IsDomain O) (x_2 : IsDiscreteValuationRing O) (f : O →+*
    F),
    Function.Injective ⇑f ∧ ↑p = 0 ∧ ∃ (d : O), d ≠ 0 ∧ ∀ s ∈ S, ∃ (o : O), f o = f d * s
-/
#guard_msgs (whitespace := lax) in
#check TopComb.exists_discreteValuationRing

/--
info: 'TopComb.exists_discreteValuationRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_discreteValuationRing

/--
info: TopComb.Planar.isBalanced_iff_exists_pairing.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ
    E] {n : ℕ} [NeZero n]
  {p : Fin n → E} :
  TopComb.Planar.IsBalanced p ↔
    ∃ (t : Fin n → Fin n → ℝ),
      (∀ (i j : Fin n), 0 ≤ t i j) ∧
        (∀ (i : Fin n), ∑ j : Fin n, t i j = 1) ∧
          ∀ (i j : Fin n), t i j • (p (i + 1) - p i) = -(t j i • (p (j + 1) - p j))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Planar.isBalanced_iff_exists_pairing

/--
info: 'TopComb.Planar.isBalanced_iff_exists_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.isBalanced_iff_exists_pairing

/--
info: TopComb.Planar.IsEquidissection.even_card_of_isPolygonDissection.{u_1, u_2} {ι : Type u_1}
    [Fintype ι]
  {T : ι → Fin 3 → EuclideanSpace ℝ (Fin 2)} {P : Set (EuclideanSpace ℝ (Fin 2))}
  (hT : TopComb.Planar.IsEquidissection P T) {κ : Type u_2} [Finite κ] {n : κ → ℕ} [∀ (k : κ),
    NeZero (n k)]
  {p : (k : κ) → Fin (n k) → EuclideanSpace ℝ (Fin 2)} (hP : TopComb.Planar.IsPolygonDissection P
    p)
  (hp : ∀ (k : κ), TopComb.Planar.IsBalanced (p k)) : Even (Fintype.card ι)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Planar.IsEquidissection.even_card_of_isPolygonDissection

/--
info: 'TopComb.Planar.IsEquidissection.even_card_of_isPolygonDissection' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsEquidissection.even_card_of_isPolygonDissection

/-! ## An example

The hypotheses of `theorem_2` are satisfied by the unit square with the dissection along a diagonal
into two triangles. -/

namespace SteinEquidissection.Example

open Set TauCeti TopComb TopComb.Planar

/-- The two triangles of the unit square. -/
noncomputable def triangles : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![![!₂[0, 0], !₂[1, 0], !₂[1, 1]], ![!₂[0, 0], !₂[1, 1], !₂[0, 1]]]

theorem convexHull_zero : convexHull ℝ (range (triangles 0)) =
    {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1} := by
  apply Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp [triangles]
    · rintro x ⟨h1, h2, h3⟩ y ⟨h4, h5, h6⟩ a b ha hb hab
      simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨by positivity, by nlinarith, by nlinarith⟩
  · rintro x ⟨h1, h2, h3⟩
    have := (convex_convexHull ℝ (range (triangles 0))).sum_mem (t := Finset.univ)
      (w := ![1 - x 0, x 0 - x 1, x 1]) (z := triangles 0)
      (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]) (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
    convert this using 1
    ext j
    fin_cases j <;> simp [Fin.sum_univ_three, triangles]

theorem convexHull_one : convexHull ℝ (range (triangles 1)) =
    {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ 1} := by
  apply Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp [triangles]
    · rintro x ⟨h1, h2, h3⟩ y ⟨h4, h5, h6⟩ a b ha hb hab
      simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨by positivity, by nlinarith, by nlinarith⟩
  · rintro x ⟨h1, h2, h3⟩
    have := (convex_convexHull ℝ (range (triangles 1))).sum_mem (t := Finset.univ)
      (w := ![1 - x 1, x 0, x 1 - x 0]) (z := triangles 1)
      (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]) (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
    convert this using 1
    ext j
    fin_cases j <;> simp [Fin.sum_univ_three, triangles]

theorem affineIndependent_triangles (i : Fin 2) : AffineIndependent ℝ (triangles i) := by
  rw [affineIndependent_iff]
  intro s c h0 h1
  have h2 : ∑ i ∈ s, c i = ∑ i, if i ∈ s then c i else 0 := by simp
  have h3 : ∑ j ∈ s, c j • triangles i j = ∑ j, if j ∈ s then c j • triangles i j else 0 := by simp
  rw [h2, Fin.sum_univ_three] at h0
  rw [h3, Fin.sum_univ_three] at h1
  have a0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
  have a1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
  have key : ∀ j, (if j ∈ s then c j else 0) = 0 := by
    have e : ∀ j (k : Fin 2),
        (if j ∈ s then c j • triangles i j else 0 : EuclideanSpace ℝ (Fin 2)) k =
        (if j ∈ s then c j else 0) * triangles i j k := by intro j k; split_ifs <;> simp
    simp only [PiLp.add_apply, e] at a0 a1
    intro j
    clear h1 h2 h3 e
    revert h0 a0 a1
    generalize hd : (fun j => if j ∈ s then c j else 0) = d
    have hd' : ∀ j, (if j ∈ s then c j else 0) = d j := fun j => congrFun hd j
    simp only [hd']
    intro h0 a0 a1
    fin_cases i <;> simp [triangles] at a0 a1 <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  intro j hj
  simpa [hj] using key j

/-- The linear form that is zero on the diagonal. -/
noncomputable def diagonalForm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj 0 - EuclideanSpace.proj 1

theorem surjective_diagonalForm : Function.Surjective diagonalForm := fun t =>
  ⟨!₂[t, 0], by simp [diagonalForm]⟩

/-- The square is dissected into two triangles of equal area. -/
theorem isEquidissection_square :
    IsEquidissection {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Icc (0 : ℝ) 1} triangles where
  affineIndependent := affineIndependent_triangles
  iUnion_convexHull := by
    ext x
    simp only [mem_iUnion, Fin.exists_fin_two, convexHull_zero, convexHull_one, mem_ofPred_eq,
      Fin.forall_fin_two, mem_Icc]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      rcases le_total (x 0) (x 1) with h | h
      · exact .inr ⟨h1, h, h4⟩
      · exact .inl ⟨h3, h, h2⟩
  disjoint_interior := by
    have key : Disjoint (interior (convexHull ℝ (range (triangles 0))))
        (interior (convexHull ℝ (range (triangles 1)))) := by
      have h0 : interior (convexHull ℝ (range (triangles 0))) ⊆ diagonalForm ⁻¹' Ioi 0 := by
        rw [← interior_Ici, ← diagonalForm.interior_preimage surjective_diagonalForm]
        refine interior_mono ?_
        rw [convexHull_zero]
        rintro x ⟨_, h, _⟩
        simpa [diagonalForm] using h
      have h1 : interior (convexHull ℝ (range (triangles 1))) ⊆ diagonalForm ⁻¹' Iio 0 := by
        rw [← interior_Iic, ← diagonalForm.interior_preimage surjective_diagonalForm]
        refine interior_mono ?_
        rw [convexHull_one]
        rintro x ⟨_, h, _⟩
        simpa [diagonalForm] using h
      exact Disjoint.mono h0 h1 (disjoint_left.2 fun x h h' =>
        lt_asymm (show 0 < diagonalForm x from h) (show diagonalForm x < 0 from h'))
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact key
    · exact key.symm
    · exact absurd rfl hij
  volume_eq i j := by
    rw [volume_convexHull_triangle (affineIndependent_triangles i),
      volume_convexHull_triangle (affineIndependent_triangles j)]
    fin_cases i <;> fin_cases j <;> simp [triangles, doubleArea, lineAdditivePlaneDet]

/-- All hypotheses of `theorem_2` hold for the square. -/
theorem hypotheses_theorem_2 : IsSimplePolygon (squareVertices 0) ∧ IsBalanced (squareVertices 0) ∧
    IsEquidissection (filledHull (polygon (squareVertices 0))) triangles := by
  refine ⟨isSimplePolygon_squareVertices 0, isBalanced_squareVertices 0, ?_⟩
  rw [filledHull_polygon_squareVertices]
  convert isEquidissection_square using 1
  ext x
  simp [unitSquare, Fin.forall_fin_two]

/--
info: '_private.Audit.0.SteinEquidissection.Example.hypotheses_theorem_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hypotheses_theorem_2

end SteinEquidissection.Example
