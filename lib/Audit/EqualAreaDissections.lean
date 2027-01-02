module

import TauCeti.Topology.FilledHull
import TopComb.Planar.SimplePolygon
import TopComb.Algebra.LineAdditiveFunctions
import TopComb.Algebra.ResidueCharacteristic
import TopComb.GraphConfiguration.Realization
import TopComb.Planar.CrossingIndex
import TopComb.Planar.CrossingSums
import TopComb.Planar.TriangleIndex
import TopComb.Planar.SimplePolygonIndex
import TopComb.Planar.TriangleDissections
import TopComb.Planar.BalancedPolygons
import TopComb.Planar.EqualAreaDissections
import TopComb.Planar.PolyominoDissections

/-! Guards the theorem that a balanced polygon has no dissection into an odd number of triangles of
equal area, with the cases of polyominoes and of the square, and pins the definitions in it. It also
guards the results of its proof: functions on a plane that are additive on lines, discrete
valuation rings in fields of characteristic zero, and the crossing index of polygons. -/

/--
info: def TauCeti.filledHull.{u_1} : {E : Type u_1} → [TopologicalSpace E] → [Bornology E] → Set
    E → Set E :=
<not imported>
-/
#guard_msgs (whitespace := lax) in
#print TauCeti.filledHull

/--
info: 'TauCeti.filledHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.filledHull

/--
info: def TopComb.Planar.edge.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → {n : ℕ} → [NeZero n] → (Fin n → E) → Fin n
    → Set E :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {n} [NeZero n] p i => segment ℝ (p i) (p (i + 1))
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Planar.edge

/--
info: 'TopComb.Planar.edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.edge

/--
info: def TopComb.Planar.polygon.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → {n : ℕ} → [NeZero n] → (Fin n → E) → Set E
    :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {n} [NeZero n] p => ⋃ i, TopComb.Planar.edge p i
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Planar.polygon

/--
info: 'TopComb.Planar.polygon' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.polygon

set_option pp.funBinderTypes true in
/--
info: structure TopComb.Planar.IsSimplePolygon.{u_1} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ}
  [NeZero n] (p : Fin n → E) : Prop
number of parameters: 6
fields:
  TopComb.Planar.IsSimplePolygon.three_le : 3 ≤ n
  TopComb.Planar.IsSimplePolygon.injective : Function.Injective p
  TopComb.Planar.IsSimplePolygon.inter_subset : ∀ (i j : Fin n),
      i ≠ j → TopComb.Planar.edge p i ∩ TopComb.Planar.edge p j ⊆ {p i, p (i + 1)} ∩ {p j, p (j +
    1)}
constructor:
  TopComb.Planar.IsSimplePolygon.mk.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} [NeZero n]
    {p : Fin n → E} (three_le : 3 ≤ n) (injective : Function.Injective p)
    (inter_subset :
      ∀ (i j : Fin n),
        i ≠ j → TopComb.Planar.edge p i ∩ TopComb.Planar.edge p j ⊆ {p i, p (i + 1)} ∩ {p j, p (j
    + 1)}) :
    TopComb.Planar.IsSimplePolygon p
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Planar.IsSimplePolygon

/--
info: 'TopComb.Planar.IsSimplePolygon' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsSimplePolygon

/--
info: def TopComb.lineAdditivePlaneDet.{u_1} : {R : Type u_1} → [CommRing R] → R × R → R × R → R :=
fun {R} [CommRing R] a b => a.1 * b.2 - b.1 * a.2
-/
#guard_msgs (whitespace := lax) in
#print TopComb.lineAdditivePlaneDet

/--
info: 'TopComb.lineAdditivePlaneDet' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineAdditivePlaneDet

set_option pp.funBinderTypes true in
/--
info: TopComb.exists_lineAdditive.{u_1} {O : Type u_1} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {π : O}
  (hπ : Irreducible π) (h2 : 2 = 0) (χ : IsLocalRing.ResidueField O →+ AddCircle 1) (m : ℕ) :
  ∃ (φ : O × O → AddCircle 1),
    ∀ (a b : O × O) (t : O), TopComb.lineAdditivePlaneDet a b = π ^ m * t → φ (a + b) = φ a + φ b + χ
    ((IsLocalRing.residue O) t)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.exists_lineAdditive

/--
info: 'TopComb.exists_lineAdditive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lineAdditive

set_option pp.funBinderTypes true in
/--
info: TopComb.sum_residue_eq_zero.{u_1, u_2} {O : Type u_1} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {π : O}
  {ι : Type u_2} [Fintype ι] [DecidableEq O] (hπ : Irreducible π) (h2 : 2 = 0) {v : ι → Fin 3 → O
    × O}
  (hv : ∀ (i : ι), ∑ j : Fin 3, v i j = 0) {m : ℕ} {t : ι → O}
  (ht : ∀ (i : ι), TopComb.lineAdditivePlaneDet (v i 0) (v i 1) = π ^ m * t i)
  (hline : ∀ (d : O × O), d ≠ 0 → ∑ p : ι × Fin 3 with TopComb.lineAdditivePlaneDet d (v p.1 p.2) = 0, v p.1
    p.2 = 0) :
  ∑ i : ι, (IsLocalRing.residue O) (t i) = 0
-/
#guard_msgs (whitespace := lax) in
#check TopComb.sum_residue_eq_zero

/--
info: 'TopComb.sum_residue_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_residue_eq_zero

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
info: structure TopComb.Multigraph.{u, v} (V : Type u) (E : Type v) : Type (max u v)
number of parameters: 2
fields:
  TopComb.Multigraph.ends : E → Bool → V
constructor:
  TopComb.Multigraph.mk.{u, v} {V : Type u} {E : Type v} (ends : E → Bool → V) :
    TopComb.Multigraph V E
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Multigraph

/--
info: 'TopComb.Multigraph' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph

/--
info: def TopComb.Multigraph.degree.{u, v} : {V : Type u} → {E : Type v} → TopComb.Multigraph V E
    → V → ℕ :=
fun {V} {E} Γ v => Nat.card { h // Γ.ends h.1 h.2 = v }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Multigraph.degree

/--
info: 'TopComb.Multigraph.degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multigraph.degree

/--
info: def TopComb.Planar.lineAt : ℝ × ℝ → ℝ × ℝ → ℝ → ℝ :=
fun a b y => a.1 + (y - a.2) * ((b.1 - a.1) / (b.2 - a.2))
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Planar.lineAt

/--
info: 'TopComb.Planar.lineAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.lineAt

/--
info: def TopComb.Planar.crossingSign : ℝ × ℝ → ℝ × ℝ → ℝ → ℤ :=
fun a b y => (if y < b.2 then 1 else 0) - if y < a.2 then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Planar.crossingSign

/--
info: 'TopComb.Planar.crossingSign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.crossingSign

/--
info: def TopComb.Planar.crossing : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℤ :=
fun a b z => TopComb.Planar.crossingSign a b z.2 * if z.1 < TopComb.Planar.lineAt a b z.2 then 1
    else 0
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Planar.crossing

/--
info: 'TopComb.Planar.crossing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.crossing

/--
info: def TopComb.Planar.crossingIndex : {n : ℕ} → [NeZero n] → (Fin n → ℝ × ℝ) → ℝ × ℝ → ℤ :=
fun {n} [NeZero n] q z => ∑ i, TopComb.Planar.crossing (q i) (q (i + 1)) z
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Planar.crossingIndex

/--
info: 'TopComb.Planar.crossingIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.crossingIndex

/--
info: TopComb.Planar.crossingIndex_eq_zero {n : ℕ} [NeZero n] {q : Fin n → ℝ × ℝ} {S : Set (ℝ ×
    ℝ)} (hS : IsPreconnected S)
  (hq : Disjoint S (TopComb.Planar.polygon q)) (hb : ¬Bornology.IsBounded S) {z : ℝ × ℝ} (hz : z
    ∈ S) :
  TopComb.Planar.crossingIndex q z = 0
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Planar.crossingIndex_eq_zero

/--
info: 'TopComb.Planar.crossingIndex_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.crossingIndex_eq_zero

/--
info: TopComb.Planar.sum_fst_sub_eq_zero.{u_1} {ι : Type u_1} [Fintype ι] {a b : ι → ℝ × ℝ} {c :
    ι → ℤ}
  (h : ∀ (z : ℝ × ℝ), (∀ (i : ι), z ∉ segment ℝ (a i) (b i)) → ∑ i, c i * TopComb.Planar.crossing
    (a i) (b i) z = 0) :
  ∑ i with (a i).2 ≠ (b i).2, ↑(c i) * ((b i).1 - (a i).1) = 0
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Planar.sum_fst_sub_eq_zero

/--
info: 'TopComb.Planar.sum_fst_sub_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.sum_fst_sub_eq_zero

/--
info: def TopComb.Planar.doubleArea : (Fin 3 → ℝ × ℝ) → ℝ :=
fun q => TopComb.lineAdditivePlaneDet (q 1 - q 0) (q 2 - q 1)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Planar.doubleArea

/--
info: 'TopComb.Planar.doubleArea' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.doubleArea

/--
info: TopComb.Planar.crossingIndex_triangle {q : Fin 3 → ℝ × ℝ} {z : ℝ × ℝ} (hz : z ∉
    TopComb.Planar.polygon q) :
  TopComb.Planar.crossingIndex q z =
    if ∀ (i : Fin 3), 0 < TopComb.Planar.edgeSide q i z then 1
    else if ∀ (i : Fin 3), TopComb.Planar.edgeSide q i z < 0 then -1 else 0
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Planar.crossingIndex_triangle

/--
info: 'TopComb.Planar.crossingIndex_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.crossingIndex_triangle

set_option pp.funBinderTypes true in
/--
info: TopComb.Planar.IsSimplePolygon.exists_crossingIndex_eq {n : ℕ} [NeZero n] {p : Fin n →
    EuclideanSpace ℝ (Fin 2)}
  (hp : TopComb.Planar.IsSimplePolygon p) (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ) :
  ∃ (c : ℤ),
    |c| = 1 ∧
      ∀ z ∉ TopComb.Planar.polygon p,
        (z ∈ TauCeti.filledHull (TopComb.Planar.polygon p) →
            TopComb.Planar.crossingIndex (fun (i : Fin n) => L (p i)) (L z) = c) ∧
          (z ∉ TauCeti.filledHull (TopComb.Planar.polygon p) →
            TopComb.Planar.crossingIndex (fun (i : Fin n) => L (p i)) (L z) = 0)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Planar.IsSimplePolygon.exists_crossingIndex_eq

/--
info: 'TopComb.Planar.IsSimplePolygon.exists_crossingIndex_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsSimplePolygon.exists_crossingIndex_eq

/--
info: structure TopComb.Planar.IsTriangleDissection.{u_1, u_2} {E : Type u_1} {ι : Type u_2}
    [NormedAddCommGroup E]
  [NormedSpace ℝ E] (P : Set E) (T : ι → Fin 3 → E) : Prop
number of parameters: 6
fields:
  TopComb.Planar.IsTriangleDissection.affineIndependent : ∀ (i : ι), AffineIndependent ℝ (T i)
  TopComb.Planar.IsTriangleDissection.iUnion_convexHull : ⋃ i, (convexHull ℝ) (Set.range (T i)) =
    P
  TopComb.Planar.IsTriangleDissection.disjoint_interior : Pairwise fun i j =>
      Disjoint (interior ((convexHull ℝ) (Set.range (T i)))) (interior ((convexHull ℝ) (Set.range
    (T j))))
constructor:
  TopComb.Planar.IsTriangleDissection.mk.{u_1, u_2} {E : Type u_1} {ι : Type u_2}
    [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Set E} {T : ι → Fin 3 → E} (affineIndependent : ∀ (i : ι),
    AffineIndependent ℝ (T i))
    (iUnion_convexHull : ⋃ i, (convexHull ℝ) (Set.range (T i)) = P)
    (disjoint_interior :
      Pairwise fun i j =>
        Disjoint (interior ((convexHull ℝ) (Set.range (T i)))) (interior ((convexHull ℝ)
    (Set.range (T j))))) :
    TopComb.Planar.IsTriangleDissection P T
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Planar.IsTriangleDissection

/--
info: 'TopComb.Planar.IsTriangleDissection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsTriangleDissection

/--
info: structure TopComb.Planar.IsPolygonDissection.{u_1} {κ : Type u_1} {n : κ → ℕ} [∀ (k : κ),
    NeZero (n k)]
  (P : Set (EuclideanSpace ℝ (Fin 2))) (p : (k : κ) → Fin (n k) → EuclideanSpace ℝ (Fin 2)) : Prop
number of parameters: 5
fields:
  TopComb.Planar.IsPolygonDissection.isSimplePolygon : ∀ (k : κ), TopComb.Planar.IsSimplePolygon
    (p k)
  TopComb.Planar.IsPolygonDissection.iUnion_filledHull : ⋃ k, TauCeti.filledHull
    (TopComb.Planar.polygon (p k)) = P
  TopComb.Planar.IsPolygonDissection.disjoint_interior : Pairwise fun k l =>
      Disjoint (interior (TauCeti.filledHull (TopComb.Planar.polygon (p k))))
        (interior (TauCeti.filledHull (TopComb.Planar.polygon (p l))))
constructor:
  TopComb.Planar.IsPolygonDissection.mk.{u_1} {κ : Type u_1} {n : κ → ℕ} [∀ (k : κ), NeZero (n k)]
    {P : Set (EuclideanSpace ℝ (Fin 2))} {p : (k : κ) → Fin (n k) → EuclideanSpace ℝ (Fin 2)}
    (isSimplePolygon : ∀ (k : κ), TopComb.Planar.IsSimplePolygon (p k))
    (iUnion_filledHull : ⋃ k, TauCeti.filledHull (TopComb.Planar.polygon (p k)) = P)
    (disjoint_interior :
      Pairwise fun k l =>
        Disjoint (interior (TauCeti.filledHull (TopComb.Planar.polygon (p k))))
          (interior (TauCeti.filledHull (TopComb.Planar.polygon (p l))))) :
    TopComb.Planar.IsPolygonDissection P p
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Planar.IsPolygonDissection

/--
info: 'TopComb.Planar.IsPolygonDissection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsPolygonDissection

set_option pp.funBinderTypes true in
/--
info: TopComb.Planar.IsTriangleDissection.exists_sum_parallel_sides.{u_1, u_2} {κ : Type u_1}
    [Fintype κ] {n : κ → ℕ}
  [∀ (k : κ), NeZero (n k)] {ι : Type u_2} [Fintype ι] {P : Set (EuclideanSpace ℝ (Fin 2))}
  {p : (k : κ) → Fin (n k) → EuclideanSpace ℝ (Fin 2)} {T : ι → Fin 3 → EuclideanSpace ℝ (Fin 2)}
  (hP : TopComb.Planar.IsPolygonDissection P p) (hT : TopComb.Planar.IsTriangleDissection P T)
  (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ) {u : ℝ × ℝ} (hu : u ≠ 0) :
  ∃ (c : κ → ℤ),
    (∀ (k : κ), |c k| = 1) ∧
      ∑ x : ι × Fin 3 with TopComb.lineAdditivePlaneDet u (L (T x.1 (x.2 + 1) - T x.1 x.2)) = 0,
          ↑(SignType.sign (TopComb.Planar.doubleArea fun (j : Fin 3) => L (T x.1 j))) •
            L (T x.1 (x.2 + 1) - T x.1 x.2) =
        ∑ k : κ, c k • ∑ i : Fin (n k) with TopComb.lineAdditivePlaneDet u (L (p k (i + 1) - p k i)) = 0, L
    (p k (i + 1) - p k i)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Planar.IsTriangleDissection.exists_sum_parallel_sides

/--
info: 'TopComb.Planar.IsTriangleDissection.exists_sum_parallel_sides' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsTriangleDissection.exists_sum_parallel_sides

set_option pp.funBinderTypes true in
/--
info: def TopComb.Planar.IsBalanced.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [Module ℝ E] → {n : ℕ} → [NeZero n] → (Fin n → E) → Prop :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] {n : ℕ} [NeZero n] (p : Fin n → E) =>
  ∀ (u : E), u ≠ 0 → ∑ i : Fin n with p (i + 1) - p i ∈ ℝ ∙ u, (p (i + 1) - p i) = 0
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Planar.IsBalanced

/--
info: 'TopComb.Planar.IsBalanced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsBalanced

/--
info: TopComb.Planar.isBalanced_add_iff.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] {n :
    ℕ} [NeZero n] {p : Fin n → E}
  (k : Fin n) : (TopComb.Planar.IsBalanced fun i => p (i + k)) ↔ TopComb.Planar.IsBalanced p
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Planar.isBalanced_add_iff

/--
info: 'TopComb.Planar.isBalanced_add_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.isBalanced_add_iff

/--
info: TopComb.Planar.isBalanced_neg_iff.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] {n :
    ℕ} [NeZero n]
  {p : Fin n → E} : (TopComb.Planar.IsBalanced fun i => p (-i)) ↔ TopComb.Planar.IsBalanced p
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Planar.isBalanced_neg_iff

/--
info: 'TopComb.Planar.isBalanced_neg_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.isBalanced_neg_iff

/--
info: TopComb.Planar.isBalanced_snoc_iff.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] {n :
    ℕ} {p : Fin (n + 1) → E}
  {x : E} (hx : x ∈ segment ℝ (p (Fin.last n)) (p 0)) :
  TopComb.Planar.IsBalanced (Fin.snoc p x) ↔ TopComb.Planar.IsBalanced p
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Planar.isBalanced_snoc_iff

/--
info: 'TopComb.Planar.isBalanced_snoc_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.isBalanced_snoc_iff

/--
info: TopComb.Planar.IsBalanced.of_perm.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] {n :
    ℕ} [NeZero n] {p : Fin n → E}
  (σ : Equiv.Perm (Fin n)) (h : ∀ (i : Fin n), p (σ i + 1) - p (σ i) = -(p (i + 1) - p i)) :
    TopComb.Planar.IsBalanced p
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Planar.IsBalanced.of_perm

/--
info: 'TopComb.Planar.IsBalanced.of_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsBalanced.of_perm

/--
info: TopComb.Planar.IsBalanced.of_reflection.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} [NeZero n]
  {p : Fin n → E} (k : Fin n) (c : E) (h : ∀ (i : Fin n), p (i + k) = 2 • c - p i) :
    TopComb.Planar.IsBalanced p
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Planar.IsBalanced.of_reflection

/--
info: 'TopComb.Planar.IsBalanced.of_reflection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsBalanced.of_reflection

/--
info: TopComb.Planar.IsBalanced.of_two_directions.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ
    E] {n : ℕ} [NeZero n]
  {p : Fin n → E} {a b : E} (hab : Disjoint (ℝ ∙ a) (ℝ ∙ b))
  (h : ∀ (i : Fin n), p (i + 1) - p i ∈ ℝ ∙ a ∨ p (i + 1) - p i ∈ ℝ ∙ b) :
    TopComb.Planar.IsBalanced p
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Planar.IsBalanced.of_two_directions

/--
info: 'TopComb.Planar.IsBalanced.of_two_directions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsBalanced.of_two_directions

/--
info: structure TopComb.Planar.IsEquidissection.{u_1} {ι : Type u_1} (P : Set (EuclideanSpace ℝ
    (Fin 2)))
  (T : ι → Fin 3 → EuclideanSpace ℝ (Fin 2)) : Prop
number of parameters: 3
parents:
  TopComb.Planar.IsEquidissection.toIsTriangleDissection : TopComb.Planar.IsTriangleDissection P T
fields:
  TopComb.Planar.IsTriangleDissection.affineIndependent : ∀ (i : ι), AffineIndependent ℝ (T i)
  TopComb.Planar.IsTriangleDissection.iUnion_convexHull : ⋃ i, (convexHull ℝ) (Set.range (T i)) =
    P
  TopComb.Planar.IsTriangleDissection.disjoint_interior : Pairwise fun i j =>
      Disjoint (interior ((convexHull ℝ) (Set.range (T i)))) (interior ((convexHull ℝ) (Set.range
    (T j))))
  TopComb.Planar.IsEquidissection.volume_eq : ∀ (i j : ι),
      MeasureTheory.volume ((convexHull ℝ) (Set.range (T i))) = MeasureTheory.volume ((convexHull
    ℝ) (Set.range (T j)))
constructor:
  TopComb.Planar.IsEquidissection.mk.{u_1} {ι : Type u_1} {P : Set (EuclideanSpace ℝ (Fin 2))}
    {T : ι → Fin 3 → EuclideanSpace ℝ (Fin 2)} (toIsTriangleDissection :
    TopComb.Planar.IsTriangleDissection P T)
    (volume_eq :
      ∀ (i j : ι),
        MeasureTheory.volume ((convexHull ℝ) (Set.range (T i))) =
          MeasureTheory.volume ((convexHull ℝ) (Set.range (T j)))) :
    TopComb.Planar.IsEquidissection P T
field notation resolution order:
  TopComb.Planar.IsEquidissection, TopComb.Planar.IsTriangleDissection
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Planar.IsEquidissection

/--
info: 'TopComb.Planar.IsEquidissection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsEquidissection

/--
info: def TopComb.Planar.planeCoordinates : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
(EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Planar.planeCoordinates

/--
info: 'TopComb.Planar.planeCoordinates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.planeCoordinates

/--
info: TopComb.Planar.volume_convexHull_triangle {q : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hq :
    AffineIndependent ℝ q) :
  MeasureTheory.volume ((convexHull ℝ) (Set.range q)) =
    ENNReal.ofReal (|TopComb.Planar.doubleArea fun j => TopComb.Planar.planeCoordinates (q j)| /
    2)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Planar.volume_convexHull_triangle

/--
info: 'TopComb.Planar.volume_convexHull_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.volume_convexHull_triangle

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

/--
info: TopComb.Planar.IsEquidissection.even_card_of_isBalanced.{u_1} {ι : Type u_1} [Fintype ι]
  {T : ι → Fin 3 → EuclideanSpace ℝ (Fin 2)} {n : ℕ} [NeZero n] {p : Fin n → EuclideanSpace ℝ
    (Fin 2)}
  (hp : TopComb.Planar.IsSimplePolygon p) (hb : TopComb.Planar.IsBalanced p)
  (hT : TopComb.Planar.IsEquidissection (TauCeti.filledHull (TopComb.Planar.polygon p)) T) : Even
    (Fintype.card ι)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Planar.IsEquidissection.even_card_of_isBalanced

/--
info: 'TopComb.Planar.IsEquidissection.even_card_of_isBalanced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsEquidissection.even_card_of_isBalanced

/--
info: def TopComb.Planar.unitSquare : ℤ × ℤ → Set (EuclideanSpace ℝ (Fin 2)) :=
fun c => {x | x.ofLp 0 ∈ Set.Icc (↑c.1) (↑c.1 + 1) ∧ x.ofLp 1 ∈ Set.Icc (↑c.2) (↑c.2 + 1)}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Planar.unitSquare

/--
info: 'TopComb.Planar.unitSquare' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.unitSquare

/--
info: def TopComb.Planar.squareVertices : ℤ × ℤ → Fin 4 → EuclideanSpace ℝ (Fin 2) :=
fun c => ![!₂[↑c.1, ↑c.2], !₂[↑c.1 + 1, ↑c.2], !₂[↑c.1 + 1, ↑c.2 + 1], !₂[↑c.1, ↑c.2 + 1]]
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Planar.squareVertices

/--
info: 'TopComb.Planar.squareVertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.squareVertices

/--
info: TopComb.Planar.filledHull_polygon_squareVertices (c : ℤ × ℤ) :
  TauCeti.filledHull (TopComb.Planar.polygon (TopComb.Planar.squareVertices c)) =
    TopComb.Planar.unitSquare c
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Planar.filledHull_polygon_squareVertices

/--
info: 'TopComb.Planar.filledHull_polygon_squareVertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.filledHull_polygon_squareVertices

/--
info: TopComb.Planar.isPolygonDissection_unitSquares (C : Finset (ℤ × ℤ)) :
  TopComb.Planar.IsPolygonDissection (⋃ c ∈ C, TopComb.Planar.unitSquare c) fun c =>
    TopComb.Planar.squareVertices ↑c
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Planar.isPolygonDissection_unitSquares

/--
info: 'TopComb.Planar.isPolygonDissection_unitSquares' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.isPolygonDissection_unitSquares

/--
info: TopComb.Planar.IsEquidissection.even_card_of_polyomino.{u_1} {ι : Type u_1} [Fintype ι]
  {T : ι → Fin 3 → EuclideanSpace ℝ (Fin 2)} {C : Finset (ℤ × ℤ)}
  (hT : TopComb.Planar.IsEquidissection (⋃ c ∈ C, TopComb.Planar.unitSquare c) T) : Even
    (Fintype.card ι)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Planar.IsEquidissection.even_card_of_polyomino

/--
info: 'TopComb.Planar.IsEquidissection.even_card_of_polyomino' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsEquidissection.even_card_of_polyomino

/--
info: TopComb.Planar.IsEquidissection.even_card_of_square.{u_1} {ι : Type u_1} [Fintype ι]
  {T : ι → Fin 3 → EuclideanSpace ℝ (Fin 2)}
  (hT : TopComb.Planar.IsEquidissection {x | ∀ (i : Fin 2), x.ofLp i ∈ Set.Icc 0 1} T) : Even
    (Fintype.card ι)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Planar.IsEquidissection.even_card_of_square

/--
info: 'TopComb.Planar.IsEquidissection.even_card_of_square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Planar.IsEquidissection.even_card_of_square
