module

import LatticePointBounds.Defs
import LatticePointBounds.MainTheorems
import LatticePointBounds.Reduction
import LatticePointBounds.Cells
import LatticePointBounds.OrderedSequences
import LatticePointBounds.EqualityCase
import LatticePointBounds.InteriorPoints
import LatticePointBounds.SymmetricBound

/-! The statements of the results of arXiv:2610.41125, the definitions in them, and the axioms. -/
open LatticePointBounds TopComb.GeometryOfNumbers MeasureTheory Finset
open scoped Pointwise

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.halfDifference.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → Set E → Set E :=
fun {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) => 2⁻¹ • (K - K)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.halfDifference

/--
info: 'TopComb.GeometryOfNumbers.halfDifference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.halfDifference

set_option pp.funBinderTypes true in
/--
info: def LatticePointBounds.IsConvexBody.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → Set E → Prop :=
fun {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) =>
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty
-/
#guard_msgs (whitespace := lax) in
#print LatticePointBounds.IsConvexBody

/--
info: 'LatticePointBounds.IsConvexBody' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.IsConvexBody

set_option pp.funBinderTypes true in
/--
info: def LatticePointBounds.succMin.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → Submodule ℤ E → Set E → ℕ → ℝ :=
fun {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] (Λ : Submodule ℤ E) (K : Set E) (i :
    ℕ) =>
  ↑(successiveMin Λ (halfDifference K) (i - 1))
-/
#guard_msgs (whitespace := lax) in
#print LatticePointBounds.succMin

/--
info: 'LatticePointBounds.succMin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.succMin

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.isLeast_succMin.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace
    ℝ E] [FiniteDimensional ℝ E]
  {Λ : Submodule ℤ E} [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] {K : Set E} (hK : IsConvexBody K) {i
    : ℕ} (h1 : 1 ≤ i)
  (hi : i ≤ Module.finrank ℝ E) :
  IsLeast {ρ : ℝ | 0 < ρ ∧ i ≤ Module.finrank ℝ ↥(Submodule.span ℝ (ρ • halfDifference K ∩ ↑Λ))}
    (succMin Λ K i)
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.isLeast_succMin

/--
info: 'LatticePointBounds.isLeast_succMin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.isLeast_succMin

set_option pp.funBinderTypes true in
/--
info: def LatticePointBounds.LowerBoundConjecture : ℕ → Prop :=
fun (n : ℕ) =>
  ∀ (K : Set (EuclideanSpace ℝ (Fin n))) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [inst :
    DiscreteTopology ↥Λ]
    [IsZLattice ℝ Λ],
    IsConvexBody K →
      succMin Λ K n ≤ 2 / ↑n →
        volume.real K / ZLattice.covolume Λ volume * ∏ i ∈ Icc 1 n, (1 - ↑i * succMin Λ K i / 2) ≤
          ↑(interior K ∩ ↑Λ).ncard
-/
#guard_msgs (whitespace := lax) in
#print LatticePointBounds.LowerBoundConjecture

/--
info: 'LatticePointBounds.LowerBoundConjecture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.LowerBoundConjecture

set_option pp.funBinderTypes true in
/--
info: def LatticePointBounds.SymmetricBoundConjecture : ℕ → Prop :=
fun (n : ℕ) =>
  ∀ (K : Set (EuclideanSpace ℝ (Fin n))) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [inst :
    DiscreteTopology ↥Λ]
    [IsZLattice ℝ Λ],
    IsConvexBody K →
      K = -K →
        succMin Λ K n ≤ 2 →
          volume.real K / ZLattice.covolume Λ volume * ∏ i ∈ Icc 1 n, (1 - succMin Λ K i / 2) ≤
    ↑(interior K ∩ ↑Λ).ncard
-/
#guard_msgs (whitespace := lax) in
#print LatticePointBounds.SymmetricBoundConjecture

/--
info: 'LatticePointBounds.SymmetricBoundConjecture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.SymmetricBoundConjecture

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.equation_1_1_left {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
  {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (hK :
    IsConvexBody K) :
  2 ^ n / ↑n.factorial ≤ volume.real K / ZLattice.covolume Λ volume * ∏ i ∈ Icc 1 n, succMin Λ K i
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.equation_1_1_left

/--
info: 'LatticePointBounds.equation_1_1_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.equation_1_1_left

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.equation_1_1_right {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
  {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (hK :
    IsConvexBody K) :
  volume.real K / ZLattice.covolume Λ volume * ∏ i ∈ Icc 1 n, succMin Λ K i ≤ 2 ^ n
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.equation_1_1_right

/--
info: 'LatticePointBounds.equation_1_1_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.equation_1_1_right

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.theorem_1_1 {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {Λ : Submodule
    ℤ (EuclideanSpace ℝ (Fin n))}
  [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (hK : IsConvexBody K) :
  ↑(K ∩ ↑Λ).ncard ≤ volume.real K / ZLattice.covolume Λ volume * ∏ i ∈ Icc 1 n, (1 + ↑i * succMin
    Λ K i / 2)
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.theorem_1_1

/--
info: 'LatticePointBounds.theorem_1_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.theorem_1_1

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.theorem_1_1_eq_iff {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
  {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (hK :
    IsConvexBody K) :
  ↑(K ∩ ↑Λ).ncard = volume.real K / ZLattice.covolume Λ volume * ∏ i ∈ Icc 1 n, (1 + ↑i * succMin
    Λ K i / 2) ↔
    ∃ t ∈ Λ,
      ∃ (m : ℕ),
        0 < m ∧
          ∃ (b : Module.Basis (Fin n) ℤ ↥Λ),
            K = t +ᵥ ↑m • (convexHull ℝ) (insert 0 (Set.range fun (i : Fin n) => ↑(b i)))
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.theorem_1_1_eq_iff

/--
info: 'LatticePointBounds.theorem_1_1_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.theorem_1_1_eq_iff

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.upper_bound_by_minima {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
  {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (hK :
    IsConvexBody K) :
  ↑(K ∩ ↑Λ).ncard ≤ ∏ i ∈ Icc 1 n, (2 / succMin Λ K i + ↑i)
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.upper_bound_by_minima

/--
info: 'LatticePointBounds.upper_bound_by_minima' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.upper_bound_by_minima

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.theorem_1_2 {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {Λ : Submodule
    ℤ (EuclideanSpace ℝ (Fin n))}
  [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (hK : IsConvexBody K) :
  volume.real K / ZLattice.covolume Λ volume *
      (1 - ↑n / 4 * ∑ i ∈ Icc 1 (n - 1), succMin Λ K i - ↑n / 2 * succMin Λ K n) ≤
    ↑(interior K ∩ ↑Λ).ncard
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.theorem_1_2

/--
info: 'LatticePointBounds.theorem_1_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.theorem_1_2

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.corollary_1_3 {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
  {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (hK :
    IsConvexBody K) :
  volume.real K / ZLattice.covolume Λ volume * (1 - 1 / 2 * ∑ i ∈ Icc 1 n, ↑i * succMin Λ K i) ≤
    ↑(interior K ∩ ↑Λ).ncard
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.corollary_1_3

/--
info: 'LatticePointBounds.corollary_1_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.corollary_1_3

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.corollary_1_3_bound_le {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
  {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (hK :
    IsConvexBody K) :
  volume.real K / ZLattice.covolume Λ volume * (1 - 1 / 2 * ∑ i ∈ Icc 1 n, ↑i * succMin Λ K i) ≤
    volume.real K / ZLattice.covolume Λ volume *
      (1 - ↑n / 4 * ∑ i ∈ Icc 1 (n - 1), succMin Λ K i - ↑n / 2 * succMin Λ K n)
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.corollary_1_3_bound_le

/--
info: 'LatticePointBounds.corollary_1_3_bound_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.corollary_1_3_bound_le

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.corollary_1_3_bound_eq_iff {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
  {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (hn : 1 ≤ n)
  (hK : IsConvexBody K) :
  volume.real K / ZLattice.covolume Λ volume * (1 - 1 / 2 * ∑ i ∈ Icc 1 n, ↑i * succMin Λ K i) =
      volume.real K / ZLattice.covolume Λ volume *
        (1 - ↑n / 4 * ∑ i ∈ Icc 1 (n - 1), succMin Λ K i - ↑n / 2 * succMin Λ K n) ↔
    ∀ i ∈ Icc 1 (n - 1), ∀ j ∈ Icc 1 (n - 1), succMin Λ K i = succMin Λ K j
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.corollary_1_3_bound_eq_iff

/--
info: 'LatticePointBounds.corollary_1_3_bound_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.corollary_1_3_bound_eq_iff

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.theorem_1_4 {K : Set (EuclideanSpace ℝ (Fin 2))} {Λ : Submodule ℤ
    (EuclideanSpace ℝ (Fin 2))}
  [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (hK : IsConvexBody K) (h : succMin Λ K 2 ≤ 1) :
  volume.real K / ZLattice.covolume Λ volume * (1 - succMin Λ K 1 / 2) * (1 - succMin Λ K 2) ≤
    ↑(interior K ∩ ↑Λ).ncard
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.theorem_1_4

/--
info: 'LatticePointBounds.theorem_1_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.theorem_1_4

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.theorem_1_4_eq {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))}
    [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ]
  (b : Module.Basis (Fin 2) ℤ ↥Λ) {m : ℕ} (hm : 2 ≤ m) {K : Set (EuclideanSpace ℝ (Fin 2))}
  (hK : K = ↑m • (convexHull ℝ) {0, ↑(b 0), ↑(b 1)}) :
  IsConvexBody K ∧
    succMin Λ K 2 ≤ 1 ∧
      ↑(interior K ∩ ↑Λ).ncard =
        volume.real K / ZLattice.covolume Λ volume * (1 - succMin Λ K 1 / 2) * (1 - succMin Λ K 2)
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.theorem_1_4_eq

/--
info: 'LatticePointBounds.theorem_1_4_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.theorem_1_4_eq

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.lowerBoundConjecture_of_le_two {n : ℕ} (hn : n ≤ 2) :
    LowerBoundConjecture n
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.lowerBoundConjecture_of_le_two

/--
info: 'LatticePointBounds.lowerBoundConjecture_of_le_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.lowerBoundConjecture_of_le_two

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.integerPoints.{u_1} : {ι : Type u_1} → Set (ι → ℝ) → Set (ι →
    ℤ) :=
fun {ι : Type u_1} (K : Set (ι → ℝ)) => {z : ι → ℤ | (fun (k : ι) => ↑(z k)) ∈ K}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.integerPoints

/--
info: 'TopComb.GeometryOfNumbers.integerPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.integerPoints

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.coordFiber.{u_1} : {ι : Type u_1} → [DecidableEq ι] → ι → Set
    (ι → ℝ) → (ι → ℝ) → Set ℝ :=
fun {ι : Type u_1} [DecidableEq ι] (i : ι) (K : Set (ι → ℝ)) (x : ι → ℝ) => {t : ℝ |
    Function.update x i t ∈ K}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.coordFiber

/--
info: 'TopComb.GeometryOfNumbers.coordFiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.coordFiber

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.shake.{u_1} : {ι : Type u_1} → [DecidableEq ι] → ι → Set (ι →
    ℝ) → Set (ι → ℝ) :=
fun {ι : Type u_1} [DecidableEq ι] (i : ι) (K : Set (ι → ℝ)) =>
  {x : ι → ℝ | 0 ≤ x i ∧ ∃ (t : ℝ), Function.update x i t ∈ K ∧ Function.update x i (t + x i) ∈ K}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.shake

/--
info: 'TopComb.GeometryOfNumbers.shake' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.shake

/--
info: structure TopComb.GeometryOfNumbers.IsAntiBlocking.{u_1} {ι : Type u_1} (B : Set (ι → ℝ)) :
    Prop
number of parameters: 2
fields:
  TopComb.GeometryOfNumbers.IsAntiBlocking.convex : Convex ℝ B
  TopComb.GeometryOfNumbers.IsAntiBlocking.isCompact : IsCompact B
  TopComb.GeometryOfNumbers.IsAntiBlocking.interior_nonempty : (interior B).Nonempty
  TopComb.GeometryOfNumbers.IsAntiBlocking.nonneg : ∀ x ∈ B, 0 ≤ x
  TopComb.GeometryOfNumbers.IsAntiBlocking.mem_of_le : ∀ x ∈ B, ∀ (y : ι → ℝ), 0 ≤ y → y ≤ x → y
    ∈ B
constructor:
  TopComb.GeometryOfNumbers.IsAntiBlocking.mk.{u_1} {ι : Type u_1} {B : Set (ι → ℝ)} (convex :
    Convex ℝ B)
    (isCompact : IsCompact B) (interior_nonempty : (interior B).Nonempty) (nonneg : ∀ x ∈ B, 0 ≤
    x)
    (mem_of_le : ∀ x ∈ B, ∀ (y : ι → ℝ), 0 ≤ y → y ≤ x → y ∈ B) : IsAntiBlocking B
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.IsAntiBlocking

/--
info: 'TopComb.GeometryOfNumbers.IsAntiBlocking' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.IsAntiBlocking

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.intercept.{u_1} : {ι : Type u_1} → [DecidableEq ι] → Set (ι →
    ℝ) → ι → ℝ :=
fun {ι : Type u_1} [DecidableEq ι] (B : Set (ι → ℝ)) (i : ι) => sSup {t : ℝ | 0 ≤ t ∧ Pi.single i
    t ∈ B}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.intercept

/--
info: 'TopComb.GeometryOfNumbers.intercept' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.intercept

set_option pp.funBinderTypes true in
/--
info: @[reducible] def TopComb.GeometryOfNumbers.integerLattice.{u_2} : (ι : Type u_2) → [Finite
    ι] → Submodule ℤ (ι → ℝ) :=
fun (ι : Type u_2) [Finite ι] => Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ ι))
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.integerLattice

/--
info: 'TopComb.GeometryOfNumbers.integerLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.integerLattice

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.addCoord.{u_1} : {ι : Type u_1} →
  [DecidableEq ι] → {i j : ι} → i ≠ j → (ι → ℝ) ≃ₗ[ℝ] ι → ℝ :=
fun {ι : Type u_1} [DecidableEq ι] {i j : ι} (h : i ≠ j) =>
  { toFun := fun (x : ι → ℝ) => Function.update x i (x i + x j), map_add' := ⋯, map_smul' := ⋯,
    invFun := fun (x : ι → ℝ) => Function.update x i (x i - x j), left_inv := ⋯, right_inv := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.addCoord

/--
info: 'TopComb.GeometryOfNumbers.addCoord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.addCoord

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.compress.{u_1} : {ι : Type u_1} →
  [DecidableEq ι] → {i j : ι} → i ≠ j → Set (ι → ℝ) → Set (ι → ℝ) :=
fun {ι : Type u_1} [DecidableEq ι] {i j : ι} (h : i ≠ j) (K : Set (ι → ℝ)) =>
  ⇑(addCoord h).symm '' shake j (⇑(addCoord h) '' K)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.compress

/--
info: 'TopComb.GeometryOfNumbers.compress' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.compress

/--
info: structure TopComb.GeometryOfNumbers.IsFullyShifted.{u_1} {ι : Type u_1} [LinearOrder ι] (A
    : Set (ι → ℝ)) : Prop
number of parameters: 3
parents:
  TopComb.GeometryOfNumbers.IsFullyShifted.toIsAntiBlocking : IsAntiBlocking A
fields:
  TopComb.GeometryOfNumbers.IsAntiBlocking.convex : Convex ℝ A
  TopComb.GeometryOfNumbers.IsAntiBlocking.isCompact : IsCompact A
  TopComb.GeometryOfNumbers.IsAntiBlocking.interior_nonempty : (interior A).Nonempty
  TopComb.GeometryOfNumbers.IsAntiBlocking.nonneg : ∀ x ∈ A, 0 ≤ x
  TopComb.GeometryOfNumbers.IsAntiBlocking.mem_of_le : ∀ x ∈ A, ∀ (y : ι → ℝ), 0 ≤ y → y ≤ x → y
    ∈ A
  TopComb.GeometryOfNumbers.IsFullyShifted.transfer_mem : ∀ x ∈ A,
      ∀ (i j : ι), i < j → ∀ (τ : ℝ), 0 ≤ τ → τ ≤ x j → x + τ • (Pi.single i 1 - Pi.single j 1) ∈
    A
constructor:
  TopComb.GeometryOfNumbers.IsFullyShifted.mk.{u_1} {ι : Type u_1} [LinearOrder ι] {A : Set (ι →
    ℝ)}
    (toIsAntiBlocking : IsAntiBlocking A)
    (transfer_mem :
      ∀ x ∈ A, ∀ (i j : ι), i < j → ∀ (τ : ℝ), 0 ≤ τ → τ ≤ x j → x + τ • (Pi.single i 1 -
    Pi.single j 1) ∈ A) :
    IsFullyShifted A
field notation resolution order:
  TopComb.GeometryOfNumbers.IsFullyShifted, TopComb.GeometryOfNumbers.IsAntiBlocking
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.IsFullyShifted

/--
info: 'TopComb.GeometryOfNumbers.IsFullyShifted' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.IsFullyShifted

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.cornerSimplex.{u_2} : (ι : Type u_2) → [Fintype ι] → ℝ → Set
    (ι → ℝ) :=
fun (ι : Type u_2) [Fintype ι] (m : ℝ) => {x : ι → ℝ | 0 ≤ x ∧ ∑ i : ι, x i ≤ m}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.cornerSimplex

/--
info: 'TopComb.GeometryOfNumbers.cornerSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.cornerSimplex

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.theorem_2_1 {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {Λ : Submodule
    ℤ (EuclideanSpace ℝ (Fin n))}
  [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (hK : IsConvexBody K) :
  ∃ (B : Set (Fin n → ℝ)),
    IsAntiBlocking B ∧
      volume.real B = volume.real K / ZLattice.covolume Λ volume ∧
        (∀ i ∈ Icc 1 n, succMin (integerLattice (Fin n)) B i ≤ succMin Λ K i) ∧
          (K ∩ ↑Λ).ncard ≤ (integerPoints B).ncard ∧ (integerPoints (interior B)).ncard ≤
    (interior K ∩ ↑Λ).ncard
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.theorem_2_1

/--
info: 'LatticePointBounds.theorem_2_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.theorem_2_1

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.lemma_2_2 {n : ℕ} {B : Set (Fin n → ℝ)} (hB : IsAntiBlocking B) (hb :
    Antitone (intercept B))
  (i : Fin n) : succMin (integerLattice (Fin n)) B (↑i + 1) = 2 / intercept B i
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.lemma_2_2

/--
info: 'LatticePointBounds.lemma_2_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.lemma_2_2

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.lemma_3_1 {n : ℕ} {B : Set (Fin n → ℝ)} (hB : IsAntiBlocking B) {i j :
    Fin n} (h : i < j) :
  IsAntiBlocking (compress ⋯ B) ∧
    volume.real (compress ⋯ B) = volume.real B ∧
      (integerPoints B).ncard ≤ (integerPoints (compress ⋯ B)).ncard ∧
        (integerPoints (interior (compress ⋯ B))).ncard ≤ (integerPoints (interior B)).ncard ∧
          IsGreatest ((fun (x : Fin n → ℝ) => x i + x j) '' B) (intercept (compress ⋯ B) i) ∧
            intercept (compress ⋯ B) j = min (intercept B i) (intercept B j) ∧
              (∀ (k : Fin n), k ≠ i → k ≠ j → intercept (compress ⋯ B) k = intercept B k) ∧
                ∀ (C : Set (Fin n → ℝ)), B ⊆ C → compress ⋯ B ⊆ compress ⋯ C
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.lemma_3_1

/--
info: 'LatticePointBounds.lemma_3_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.lemma_3_1

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.definition_3_2_iff {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsAntiBlocking A)
    :
  IsFullyShifted A ↔ ∀ (i j : Fin n) (h : i < j), compress ⋯ A = A
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.definition_3_2_iff

/--
info: 'LatticePointBounds.definition_3_2_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.definition_3_2_iff

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.isFullyShifted_cornerSimplex {n : ℕ} {m : ℝ} (hm : 0 < m) :
    IsFullyShifted (cornerSimplex (Fin n) m)
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.isFullyShifted_cornerSimplex

/--
info: 'LatticePointBounds.isFullyShifted_cornerSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.isFullyShifted_cornerSimplex

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.not_isFullyShifted_box {n : ℕ} (hn : 2 ≤ n) {c : Fin n → ℝ} (hc : ∀ (i :
    Fin n), 0 < c i) :
  ¬IsFullyShifted (Set.Icc 0 c)
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.not_isFullyShifted_box

/--
info: 'LatticePointBounds.not_isFullyShifted_box' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.not_isFullyShifted_box

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.proposition_3_3 {n : ℕ} {B : Set (Fin n → ℝ)} (hB : IsAntiBlocking B) :
  ∃ (A : Set (Fin n → ℝ)),
    IsFullyShifted A ∧
      volume.real A = volume.real B ∧
        (integerPoints B).ncard ≤ (integerPoints A).ncard ∧
          (integerPoints (interior A)).ncard ≤ (integerPoints (interior B)).ncard ∧
            ∀ (b : Fin n → ℝ),
              Antitone b →
                (∃ (σ : Equiv.Perm (Fin n)), ∀ (i : Fin n), b i = intercept B (σ i)) →
                  ∀ (i : Fin n), b i ≤ intercept A i
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.proposition_3_3

/--
info: 'LatticePointBounds.proposition_3_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.proposition_3_3

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.extendZero.{u_1} : {ι : Type u_1} → [DecidableEq ι] → (S :
    Finset ι) → (↥S → ℝ) → ι → ℝ :=
fun {ι : Type u_1} [DecidableEq ι] (S : Finset ι) (y : ↥S → ℝ) (i : ι) => if h : i ∈ S then y ⟨i,
    h⟩ else 0
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.extendZero

/--
info: 'TopComb.GeometryOfNumbers.extendZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.extendZero

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.coordSection.{u_1} : {ι : Type u_1} →
  [DecidableEq ι] → (S : Finset ι) → Set (ι → ℝ) → Set (↥S → ℝ) :=
fun {ι : Type u_1} [DecidableEq ι] (S : Finset ι) (B : Set (ι → ℝ)) => {y : ↥S → ℝ | extendZero S
    y ∈ B}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.coordSection

/--
info: 'TopComb.GeometryOfNumbers.coordSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.coordSection

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.sectionVolume.{u_1} : {ι : Type u_1} → [DecidableEq ι] →
    Finset ι → Set (ι → ℝ) → ℝ :=
fun {ι : Type u_1} [DecidableEq ι] (S : Finset ι) (B : Set (ι → ℝ)) => volume.real (coordSection
    S B)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.sectionVolume

/--
info: 'TopComb.GeometryOfNumbers.sectionVolume' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.sectionVolume

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.gapStart : Finset ℕ → ℕ → ℕ :=
fun (S : Finset ℕ) (s : ℕ) => {x ∈ S | x < s}.sup fun (x : ℕ) => x + 1
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.gapStart

/--
info: 'TopComb.GeometryOfNumbers.gapStart' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.gapStart

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.gapWeight : Finset ℕ → ℝ :=
fun (S : Finset ℕ) => ∏ s ∈ S, (↑s + 1 - ↑(gapStart S s))⁻¹
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.gapWeight

/--
info: 'TopComb.GeometryOfNumbers.gapWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.gapWeight

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.sectionWeight : {n : ℕ} → Finset (Fin n) → ℝ :=
fun {n : ℕ} (S : Finset (Fin n)) => gapWeight (map Fin.valEmbedding S)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.sectionWeight

/--
info: 'TopComb.GeometryOfNumbers.sectionWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.sectionWeight

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.blockCoeff.{u_1} : {ι : Type u_1} → [LinearOrder ι] → Finset
    ι → Finset ι → ℝ :=
fun {ι : Type u_1} [LinearOrder ι] (S T : Finset ι) =>
  if T ⊆ S ∧ ∀ s ∈ S, ∃ t ∈ T, s ≤ t then ∏ t ∈ T, (↑(#({s ∈ S | s ≤ t ∧ ∀ t' ∈ T, t' < t → t' <
    s})).factorial)⁻¹
  else 0
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.blockCoeff

/--
info: 'TopComb.GeometryOfNumbers.blockCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.blockCoeff

set_option pp.funBinderTypes true in
/--
info: def LatticePointBounds.supportCount : {n : ℕ} → Set (Fin n → ℝ) → Finset (Fin n) → ℕ :=
fun {n : ℕ} (A : Set (Fin n → ℝ)) (T : Finset (Fin n)) =>
  {z : Fin n → ℤ | z ∈ integerPoints A ∧ ∀ (i : Fin n), 0 < z i ↔ i ∈ T}.ncard
-/
#guard_msgs (whitespace := lax) in
#print LatticePointBounds.supportCount

/--
info: 'LatticePointBounds.supportCount' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.supportCount

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.card_eq_one_add_sum_supportCount {n : ℕ} {A : Set (Fin n → ℝ)} (hA :
    IsAntiBlocking A) :
  (integerPoints A).ncard = 1 + ∑ T : Finset (Fin n) with T.Nonempty, supportCount A T
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.card_eq_one_add_sum_supportCount

/--
info: 'LatticePointBounds.card_eq_one_add_sum_supportCount' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.card_eq_one_add_sum_supportCount

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.blockCoeff_eq {n : ℕ} {S T : Finset (Fin n)} (hTS : T ⊆ S) (hmax : ∀ s ∈
    S, ∃ t ∈ T, s ≤ t) :
  blockCoeff S T = ∏ t ∈ T, (↑(#({s ∈ S | s ≤ t ∧ ∀ t' ∈ T, t' < t → t' < s})).factorial)⁻¹
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.blockCoeff_eq

/--
info: 'LatticePointBounds.blockCoeff_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.blockCoeff_eq

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.blockCoeff_eq_zero {n : ℕ} {S T : Finset (Fin n)} (h : ¬(T ⊆ S ∧ ∀ s ∈
    S, ∃ t ∈ T, s ≤ t)) :
  blockCoeff S T = 0
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.blockCoeff_eq_zero

/--
info: 'LatticePointBounds.blockCoeff_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.blockCoeff_eq_zero

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.lemma_4_1 {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsFullyShifted A) {S :
    Finset (Fin n)}
  (hS : S.Nonempty) : ∑ T : Finset (Fin n) with T.Nonempty, blockCoeff S T * ↑(supportCount A T)
    ≤ sectionVolume S A
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.lemma_4_1

/--
info: 'LatticePointBounds.lemma_4_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.lemma_4_1

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.equation_4_5 {n : ℕ} {T : Finset (Fin n)} (hT : T.Nonempty) :
  ∑ S : Finset (Fin n) with S.Nonempty, sectionWeight S * blockCoeff S T = 1
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.equation_4_5

/--
info: 'LatticePointBounds.equation_4_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.equation_4_5

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.proposition_4_2 {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsFullyShifted A) :
  ↑(integerPoints A).ncard ≤ 1 + ∑ S : Finset (Fin n) with S.Nonempty, sectionWeight S *
    sectionVolume S A
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.proposition_4_2

/--
info: 'LatticePointBounds.proposition_4_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.proposition_4_2

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.lemma_4_3 {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsAntiBlocking A) (S :
    Finset (Fin n)) :
  sectionVolume S A ≤ ↑n.factorial / ↑(#S).factorial * volume.real A * ∏ j ∈ Sᶜ, (intercept A j)⁻¹
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.lemma_4_3

/--
info: 'LatticePointBounds.lemma_4_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.lemma_4_3

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.sectionVolume_empty_eq_one {n : ℕ} {A : Set (Fin n → ℝ)} (hA :
    IsAntiBlocking A) :
  sectionVolume ∅ A = 1
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.sectionVolume_empty_eq_one

/--
info: 'LatticePointBounds.sectionVolume_empty_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.sectionVolume_empty_eq_one

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.equation_4_6 {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsFullyShifted A) :
  ↑(integerPoints A).ncard ≤ ∑ S : Finset (Fin n), sectionWeight S * sectionVolume S A ∧
    ∑ S : Finset (Fin n), sectionWeight S * sectionVolume S A ≤
      (↑n.factorial * volume.real A / ∏ i : Fin n, intercept A i) *
        ∑ S : Finset (Fin n), sectionWeight S / ↑(#S).factorial * ∏ i ∈ S, intercept A i
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.equation_4_6

/--
info: 'LatticePointBounds.equation_4_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.equation_4_6

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.proposition_5_1 {n : ℕ} {a : Fin n → ℝ} (ha : Antitone a) (ha0 : ∀ (i :
    Fin n), 0 ≤ a i) (k : ℕ) :
  1 / ↑k.factorial * ∑ S ∈ powersetCard k univ, sectionWeight S * ∏ i ∈ S, a i ≤
    ∑ S ∈ powersetCard k univ, ∏ i ∈ S, a i / (↑↑i + 1)
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.proposition_5_1

/--
info: 'LatticePointBounds.proposition_5_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.proposition_5_1

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.proposition_5_1_max {n : ℕ} {a : Fin n → ℝ} (ha : Antitone a) (ha0 : ∀
    (i : Fin n), 0 ≤ a i) {k : ℕ}
  (hk : 1 ≤ k) (m : Fin n) :
  1 / ↑k.factorial * ∑ S ∈ powersetCard k univ with m ∈ S ∧ ∀ s ∈ S, s ≤ m, sectionWeight S * ∏ i
    ∈ S, a i ≤
    ∑ S ∈ powersetCard k univ with m ∈ S ∧ ∀ s ∈ S, s ≤ m, ∏ i ∈ S, a i / (↑↑i + 1)
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.proposition_5_1_max

/--
info: 'LatticePointBounds.proposition_5_1_max' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.proposition_5_1_max

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.corollary_5_2 {n : ℕ} {a : Fin n → ℝ} (ha : Antitone a) (ha0 : ∀ (i :
    Fin n), 0 ≤ a i) :
  ∑ S : Finset (Fin n), sectionWeight S / ↑(#S).factorial * ∏ i ∈ S, a i ≤ ∏ i : Fin n, (1 + a i
    / (↑↑i + 1))
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.corollary_5_2

/--
info: 'LatticePointBounds.corollary_5_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.corollary_5_2

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.affineLatticeMap.{u_1} : {ι : Type u_1} →
  [inst : Fintype ι] → [inst_1 : DecidableEq ι] → GL ι ℤ → (ι → ℤ) → (ι → ℝ) → ι → ℝ :=
fun {ι : Type u_1} [Fintype ι] [DecidableEq ι] (U : GL ι ℤ) (z : ι → ℤ) (x : ι → ℝ) =>
  ((↑U).map Int.cast).mulVec x + fun (i : ι) => ↑(z i)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.affineLatticeMap

/--
info: 'TopComb.GeometryOfNumbers.affineLatticeMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.affineLatticeMap

set_option pp.funBinderTypes true in
/--
info: def LatticePointBounds.standardSimplex : (n : ℕ) → Set (Fin n → ℝ) :=
fun (n : ℕ) => (convexHull ℝ) (insert 0 (Set.range fun (i : Fin n) => Pi.single i 1))
-/
#guard_msgs (whitespace := lax) in
#print LatticePointBounds.standardSimplex

/--
info: 'LatticePointBounds.standardSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.standardSimplex

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.smul_standardSimplex {n : ℕ} {m : ℝ} (hm : 0 < m) : m • standardSimplex
    n = cornerSimplex (Fin n) m
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.smul_standardSimplex

/--
info: 'LatticePointBounds.smul_standardSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.smul_standardSimplex

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.lemma_6_1 {n : ℕ} {B : Set (Fin n → ℝ)} (hB : IsAntiBlocking B) (hb :
    Antitone (intercept B)) :
  ↑(integerPoints B).ncard = volume.real B * ∏ i : Fin n, (1 + (↑↑i + 1) / intercept B i) ↔
    ∃ (m : ℕ), 0 < m ∧ B = ↑m • standardSimplex n
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.lemma_6_1

/--
info: 'LatticePointBounds.lemma_6_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.lemma_6_1

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.lemma_6_2 {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsConvexBody K) {i : Fin
    n} {m : ℕ} (hm : 0 < m)
  (hP : ∃ (U : GL (Fin n) ℤ) (z : Fin n → ℤ), shake i K = affineLatticeMap U z '' (↑m •
    standardSimplex n))
  (hG : (integerPoints K).ncard = (integerPoints (shake i K)).ncard) :
  ∃ (U : GL (Fin n) ℤ) (z : Fin n → ℤ), K = affineLatticeMap U z '' (↑m • standardSimplex n)
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.lemma_6_2

/--
info: 'LatticePointBounds.lemma_6_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.lemma_6_2

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.lemma_7_1 {k : ℕ} {A : Set (Fin (k + 1) → ℝ)} (hA : IsFullyShifted A) :
  volume.real A - sectionVolume (univ.erase (Fin.last k)) A -
      1 / 2 * ∑ i : Fin k, sectionVolume (univ.erase i.castSucc) A ≤
    ↑(integerPoints (interior A)).ncard
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.lemma_7_1

/--
info: 'LatticePointBounds.lemma_7_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.lemma_7_1

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.interior_simplex_count (n : ℕ) {m : ℕ} (hm : 0 < m) :
  (integerPoints (interior (cornerSimplex (Fin n) ↑m))).ncard = (m - 1).choose n
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.interior_simplex_count

/--
info: 'LatticePointBounds.interior_simplex_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.interior_simplex_count

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.coefficient_one_half_optimal {n : ℕ} (hn : 1 ≤ n) (Λ : Submodule ℤ
    (EuclideanSpace ℝ (Fin n)))
  [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] {c : ℝ} (hc : c < 1 / 2) :
  ∃ (K : Set (EuclideanSpace ℝ (Fin n))),
    IsConvexBody K ∧
      ↑(interior K ∩ ↑Λ).ncard <
        volume.real K / ZLattice.covolume Λ volume * (1 - c * ∑ i ∈ Icc 1 n, ↑i * succMin Λ K i)
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.coefficient_one_half_optimal

/--
info: 'LatticePointBounds.coefficient_one_half_optimal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.coefficient_one_half_optimal

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.lemma_8_1 {p q : ℝ} (hq : 2 ≤ q) (hpq : q ≤ p) :
  (q - 2) * (p - (q - (↑⌈q⌉ - 1))) / 2 ≤ ↑(integerPoints (interior ((convexHull ℝ) {0, ![p, 0],
    ![0, q]}))).ncard
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.lemma_8_1

/--
info: 'LatticePointBounds.lemma_8_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.lemma_8_1

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.planar_product_bound {A : Set (Fin 2 → ℝ)} (hA : IsFullyShifted A) (hq :
    2 ≤ intercept A 1) :
  volume.real A * (1 - 1 / intercept A 0) * (1 - 2 / intercept A 1) ≤ ↑(integerPoints (interior
    A)).ncard
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.planar_product_bound

/--
info: 'LatticePointBounds.planar_product_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.planar_product_bound

set_option pp.funBinderTypes true in
/--
info: def LatticePointBounds.evenLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
{
  carrier :=
    {x : EuclideanSpace ℝ (Fin 3) | ∃ (z : Fin 3 → ℤ), (∀ (i : Fin 3), x.ofLp i = ↑(z i)) ∧ Even
    (∑ i : Fin 3, z i)},
  add_mem' := @evenLattice._proof_1, zero_mem' := evenLattice._proof_4, smul_mem' :=
    evenLattice._proof_5 }
-/
#guard_msgs (whitespace := lax) in
#print LatticePointBounds.evenLattice

/--
info: 'LatticePointBounds.evenLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.evenLattice

set_option pp.funBinderTypes true in
/--
info: def LatticePointBounds.cube : ℝ → Set (EuclideanSpace ℝ (Fin 3)) :=
fun (c : ℝ) => {x : EuclideanSpace ℝ (Fin 3) | ∀ (i : Fin 3), |x.ofLp i| ≤ c}
-/
#guard_msgs (whitespace := lax) in
#print LatticePointBounds.cube

/--
info: 'LatticePointBounds.cube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.cube

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.mem_evenLattice {x : EuclideanSpace ℝ (Fin 3)} :
  x ∈ evenLattice ↔ ∃ (z : Fin 3 → ℤ), (∀ (i : Fin 3), x.ofLp i = ↑(z i)) ∧ Even (∑ i : Fin 3, z
    i)
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.mem_evenLattice

/--
info: 'LatticePointBounds.mem_evenLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.mem_evenLattice

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.covolume_evenLattice : ZLattice.covolume evenLattice volume = 2
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.covolume_evenLattice

/--
info: 'LatticePointBounds.covolume_evenLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.covolume_evenLattice

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.succMin_cube {c : ℝ} (hc : 0 < c) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ 3) :
  succMin evenLattice (cube c) i = 1 / c
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.succMin_cube

/--
info: 'LatticePointBounds.succMin_cube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.succMin_cube

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.remark_8_2_count : (interior (cube 2) ∩ ↑evenLattice).ncard = 13
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.remark_8_2_count

/--
info: 'LatticePointBounds.remark_8_2_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.remark_8_2_count

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.remark_8_2_count_dilate {s : ℝ} (h1 : 1 / 2 < s) (h2 : s < 1) :
  (s • cube 2 ∩ ↑evenLattice).ncard = 13
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.remark_8_2_count_dilate

/--
info: 'LatticePointBounds.remark_8_2_count_dilate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.remark_8_2_count_dilate

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.remark_8_2 :
  ZLattice.covolume evenLattice volume = 2 ∧
    volume.real (cube 2) / ZLattice.covolume evenLattice volume = 32 ∧
      (∀ i ∈ Icc 1 3, succMin evenLattice (cube 2) i = 1 / 2) ∧
        (interior (cube 2) ∩ ↑evenLattice).ncard = 13 ∧
          volume.real (cube 2) / ZLattice.covolume evenLattice volume *
              ∏ i ∈ Icc 1 3, (1 - succMin evenLattice (cube 2) i / 2) =
            27 / 2
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.remark_8_2

/--
info: 'LatticePointBounds.remark_8_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.remark_8_2

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.not_symmetricBoundConjecture : ¬SymmetricBoundConjecture 3
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.not_symmetricBoundConjecture

/--
info: 'LatticePointBounds.not_symmetricBoundConjecture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.not_symmetricBoundConjecture

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.remark_8_2_original :
  (∀ (s : ℝ),
      1 / 2 < s →
        s < 1 →
          IsConvexBody (s • cube 2) ∧
            s • cube 2 = -(s • cube 2) ∧
              (s • cube 2 ∩ ↑evenLattice).ncard = 13 ∧
                succMin evenLattice (s • cube 2) 3 ≤ 2 ∧
                  volume.real (s • cube 2) / ZLattice.covolume evenLattice volume *
                      ∏ i ∈ Icc 1 3, (1 - succMin evenLattice (s • cube 2) i / 2) =
                    32 * (s - 1 / 4) ^ 3) ∧
    ∃ s₀ < 1, ∀ (s : ℝ), s₀ < s → s < 1 → 13 < 32 * (s - 1 / 4) ^ 3
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.remark_8_2_original

/--
info: 'LatticePointBounds.remark_8_2_original' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.remark_8_2_original

set_option pp.funBinderTypes true in
/--
info: def LatticePointBounds.OriginalSymmetricBoundConjecture : ℕ → Prop :=
fun (n : ℕ) =>
  ∀ (K : Set (EuclideanSpace ℝ (Fin n))) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [inst :
    DiscreteTopology ↥Λ]
    [IsZLattice ℝ Λ],
    IsConvexBody K →
      K = -K →
        succMin Λ K n ≤ 2 →
          volume.real K / ZLattice.covolume Λ volume * ∏ i ∈ Icc 1 n, (1 - succMin Λ K i / 2) ≤
    ↑(K ∩ ↑Λ).ncard
-/
#guard_msgs (whitespace := lax) in
#print LatticePointBounds.OriginalSymmetricBoundConjecture

/--
info: 'LatticePointBounds.OriginalSymmetricBoundConjecture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.OriginalSymmetricBoundConjecture

set_option pp.funBinderTypes true in
/--
info: LatticePointBounds.not_originalSymmetricBoundConjecture : ¬OriginalSymmetricBoundConjecture
    3
-/
#guard_msgs (whitespace := lax) in
#check LatticePointBounds.not_originalSymmetricBoundConjecture

/--
info: 'LatticePointBounds.not_originalSymmetricBoundConjecture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticePointBounds.not_originalSymmetricBoundConjecture
