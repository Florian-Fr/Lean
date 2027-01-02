module

import TopComb.GeometryOfNumbers.CoordinateShaking
import TopComb.GeometryOfNumbers.ShakingIntegerPoints
import TopComb.GeometryOfNumbers.AntiBlockingBodies
import TopComb.GeometryOfNumbers.LatticeCoordinates
import TopComb.GeometryOfNumbers.AntiBlockingReduction
import TopComb.GeometryOfNumbers.DiagonalCompression
import TopComb.GeometryOfNumbers.FullyShiftedBodies
import TopComb.GeometryOfNumbers.FullyShiftedReduction
import TopComb.GeometryOfNumbers.CoordinateSections
import TopComb.GeometryOfNumbers.SortedCells
import TopComb.GeometryOfNumbers.CumulativeCoordinates
import TopComb.GeometryOfNumbers.SubsetWeights
import TopComb.GeometryOfNumbers.SubsetWeightSums
import TopComb.GeometryOfNumbers.LatticePointsBySections
import TopComb.GeometryOfNumbers.SectionVolumeBounds
import TopComb.GeometryOfNumbers.AxialSimplices
import TopComb.GeometryOfNumbers.StandardSimplices
import TopComb.GeometryOfNumbers.EqualityInCounting
import TopComb.GeometryOfNumbers.LatticeSimplices
import TopComb.GeometryOfNumbers.ShakingLatticeSimplices
import TopComb.GeometryOfNumbers.LatticeSimplexBases
import TopComb.GeometryOfNumbers.LatticeSimplexImages
import TopComb.GeometryOfNumbers.LatticePointInequality
import TopComb.GeometryOfNumbers.LatticeSimplexCounts
import TopComb.GeometryOfNumbers.SuccessiveMinimaVolume
import TopComb.GeometryOfNumbers.InteriorIntegerPoints
import TopComb.GeometryOfNumbers.PlanarInteriorPoints
import TopComb.GeometryOfNumbers.PlanarProductBound
import TopComb.GeometryOfNumbers.InteriorLatticePoints

/-! Guards the definitions and the main results on shaking, anti-blocking and fully shifted bodies,
and on the number of lattice points in terms of volume and successive minima. -/
open TopComb.GeometryOfNumbers MeasureTheory Finset
open scoped Pointwise NNReal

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

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.volume_shake.{u_1} {ι : Type u_1} [DecidableEq ι] {i : ι} {K :
    Set (ι → ℝ)} [Fintype ι]
  (hc : IsCompact K) (hK : Convex ℝ K) : volume (shake i K) = volume K
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.volume_shake

/--
info: 'TopComb.GeometryOfNumbers.volume_shake' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.volume_shake

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.convex_shake.{u_1} {ι : Type u_1} [DecidableEq ι] {i : ι} {K :
    Set (ι → ℝ)}
  (hK : Convex ℝ K) : Convex ℝ (shake i K)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.convex_shake

/--
info: 'TopComb.GeometryOfNumbers.convex_shake' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.convex_shake

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.isCompact_shake.{u_1} {ι : Type u_1} [DecidableEq ι] {i : ι} {K :
    Set (ι → ℝ)}
  (hK : IsCompact K) : IsCompact (shake i K)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.isCompact_shake

/--
info: 'TopComb.GeometryOfNumbers.isCompact_shake' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.isCompact_shake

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
info: TopComb.GeometryOfNumbers.ncard_integerPoints_le_shake.{u_1} {ι : Type u_1} {i : ι} {K :
    Set (ι → ℝ)} [DecidableEq ι]
  [Fintype ι] (hc : IsCompact K) (hK : Convex ℝ K) : (integerPoints K).ncard ≤ (integerPoints
    (shake i K)).ncard
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.ncard_integerPoints_le_shake

/--
info: 'TopComb.GeometryOfNumbers.ncard_integerPoints_le_shake' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.ncard_integerPoints_le_shake

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.ncard_integerPoints_interior_shake_le.{u_1} {ι : Type u_1} {i :
    ι} {K : Set (ι → ℝ)}
  [DecidableEq ι] [Fintype ι] (hc : IsCompact K) (hK : Convex ℝ K) (hi : (interior K).Nonempty) :
  (integerPoints (interior (shake i K))).ncard ≤ (integerPoints (interior K)).ncard
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.ncard_integerPoints_interior_shake_le

/--
info: 'TopComb.GeometryOfNumbers.ncard_integerPoints_interior_shake_le' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.ncard_integerPoints_interior_shake_le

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
info: TopComb.GeometryOfNumbers.IsAntiBlocking.isGreatest_intercept.{u_1} {ι : Type u_1} {B : Set
    (ι → ℝ)} [DecidableEq ι]
  (hB : IsAntiBlocking B) (i : ι) : IsGreatest {t : ℝ | 0 ≤ t ∧ Pi.single i t ∈ B} (intercept B i)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.IsAntiBlocking.isGreatest_intercept

/--
info: 'TopComb.GeometryOfNumbers.IsAntiBlocking.isGreatest_intercept' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.IsAntiBlocking.isGreatest_intercept

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.IsAntiBlocking.mem_interior_iff.{u_1} {ι : Type u_1} {B : Set (ι
    → ℝ)} {x : ι → ℝ} [Fintype ι]
  (hB : IsAntiBlocking B) : x ∈ interior B ↔ (∀ (i : ι), 0 < x i) ∧ ∃ ε > 0, (fun (i : ι) => x i
    + ε) ∈ B
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.IsAntiBlocking.mem_interior_iff

/--
info: 'TopComb.GeometryOfNumbers.IsAntiBlocking.mem_interior_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.IsAntiBlocking.mem_interior_iff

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
info: TopComb.GeometryOfNumbers.isLeast_successiveMin_halfDifference.{u_1} {E : Type u_1}
    [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology ↥Λ] [IsZLattice
    ℝ Λ] {K : Set E}
  (hc : IsCompact K) (hK : Convex ℝ K) (hi : (interior K).Nonempty) {i : ℕ} (hin : i <
    Module.finrank ℝ E) :
  IsLeast {r : ℝ | 0 < r ∧ i + 1 ≤ Module.finrank ℝ ↥(Submodule.span ℝ (r • halfDifference K ∩
    ↑Λ))}
    ↑(successiveMin Λ (halfDifference K) i)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.isLeast_successiveMin_halfDifference

/--
info: 'TopComb.GeometryOfNumbers.isLeast_successiveMin_halfDifference' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.isLeast_successiveMin_halfDifference

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.volume_real_image_equivFun.{u_1, u_2} {E : Type u_1}
    [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Λ :
    Submodule ℤ E}
  [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] {ι : Type u_2} [Fintype ι] (b : Module.Basis ι ℤ ↥Λ) {S
    : Set E}
  (hS : MeasurableSet S) :
  volume.real (⇑(Module.Basis.ofZLatticeBasis ℝ Λ b).equivFun '' S) = volume.real S /
    ZLattice.covolume Λ volume
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.volume_real_image_equivFun

/--
info: 'TopComb.GeometryOfNumbers.volume_real_image_equivFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.volume_real_image_equivFun

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.ncard_integerPoints_image_equivFun.{u_1, u_2} {E : Type u_1}
    [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology ↥Λ] [IsZLattice
    ℝ Λ] {ι : Type u_2}
  [Fintype ι] (b : Module.Basis ι ℤ ↥Λ) (S : Set E) :
  (integerPoints (⇑(Module.Basis.ofZLatticeBasis ℝ Λ b).equivFun '' S)).ncard = (S ∩ ↑Λ).ncard
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.ncard_integerPoints_image_equivFun

/--
info: 'TopComb.GeometryOfNumbers.ncard_integerPoints_image_equivFun' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.ncard_integerPoints_image_equivFun

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.exists_basis_adapted.{u_1} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] {K : Set E}
    (hc : IsCompact K)
  (hK : Convex ℝ K) (hi : (interior K).Nonempty) {n : ℕ} (hn : Module.finrank ℝ E = n) :
  ∃ (b : Module.Basis (Fin n) ℤ ↥Λ),
    ∀ (j : Fin n),
      ∃ p ∈ ⇑(Module.Basis.ofZLatticeBasis ℝ Λ b).equivFun '' K,
        ∃ q ∈ ⇑(Module.Basis.ofZLatticeBasis ℝ Λ b).equivFun '' K,
          (∀ (h : Fin n), j < h → p h = q h) ∧ 2 / ↑(successiveMin Λ (halfDifference K) ↑j) ≤ q j
    - p j
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.exists_basis_adapted

/--
info: 'TopComb.GeometryOfNumbers.exists_basis_adapted' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.exists_basis_adapted

/--
info: def TopComb.GeometryOfNumbers.shakeSeq : {n : ℕ} → Set (Fin n → ℝ) → ℕ → Set (Fin n → ℝ) :=
fun {n} K x => Nat.brecOn x (shakeSeq._f K)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.shakeSeq

/--
info: 'TopComb.GeometryOfNumbers.shakeSeq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.shakeSeq

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.IsAntiBlocking.successiveMin_eq_two_div_intercept {n : ℕ} {B :
    Set (Fin n → ℝ)}
  (hB : IsAntiBlocking B) (hb : Antitone (intercept B)) (i : Fin n) :
  ↑(successiveMin (integerLattice (Fin n)) (halfDifference B) ↑i) = 2 / intercept B i
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.IsAntiBlocking.successiveMin_eq_two_div_intercept

/--
info: 'TopComb.GeometryOfNumbers.IsAntiBlocking.successiveMin_eq_two_div_intercept' depends on
    axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.IsAntiBlocking.successiveMin_eq_two_div_intercept

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.exists_isAntiBlocking_reduction.{u_1} {n : ℕ} {E : Type u_1}
    [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology ↥Λ] [IsZLattice
    ℝ Λ] {K : Set E}
  (hc : IsCompact K) (hK : Convex ℝ K) (hi : (interior K).Nonempty) (hn : Module.finrank ℝ E = n)
    :
  ∃ (b : Module.Basis (Fin n) ℤ ↥Λ),
    IsAntiBlocking (shakeSeq (⇑(Module.Basis.ofZLatticeBasis ℝ Λ b).equivFun '' K) n) ∧
      ∀ (j : Fin n),
        2 / ↑(successiveMin Λ (halfDifference K) ↑j) ≤
          intercept (shakeSeq (⇑(Module.Basis.ofZLatticeBasis ℝ Λ b).equivFun '' K) n) j
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.exists_isAntiBlocking_reduction

/--
info: 'TopComb.GeometryOfNumbers.exists_isAntiBlocking_reduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.exists_isAntiBlocking_reduction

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

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.IsAntiBlocking.compress.{u_1} {ι : Type u_1} [DecidableEq ι] {i j
    : ι} {B : Set (ι → ℝ)}
  [Fintype ι] (hB : IsAntiBlocking B) (h : i ≠ j) : IsAntiBlocking (compress h B)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.IsAntiBlocking.compress

/--
info: 'TopComb.GeometryOfNumbers.IsAntiBlocking.compress' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.IsAntiBlocking.compress

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.volume_compress.{u_1} {ι : Type u_1} [DecidableEq ι] {i j : ι} {K
    : Set (ι → ℝ)} [Fintype ι]
  (h : i ≠ j) (hc : IsCompact K) (hK : Convex ℝ K) : volume (compress h K) = volume K
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.volume_compress

/--
info: 'TopComb.GeometryOfNumbers.volume_compress' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.volume_compress

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.ncard_integerPoints_le_compress.{u_1} {ι : Type u_1} [DecidableEq
    ι] {i j : ι}
  {K : Set (ι → ℝ)} [Fintype ι] (h : i ≠ j) (hc : IsCompact K) (hK : Convex ℝ K) :
  (integerPoints K).ncard ≤ (integerPoints (compress h K)).ncard
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.ncard_integerPoints_le_compress

/--
info: 'TopComb.GeometryOfNumbers.ncard_integerPoints_le_compress' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.ncard_integerPoints_le_compress

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.ncard_integerPoints_interior_compress_le.{u_1} {ι : Type u_1}
    [DecidableEq ι] {i j : ι}
  {K : Set (ι → ℝ)} [Fintype ι] (h : i ≠ j) (hc : IsCompact K) (hK : Convex ℝ K) (hi : (interior
    K).Nonempty) :
  (integerPoints (interior (compress h K))).ncard ≤ (integerPoints (interior K)).ncard
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.ncard_integerPoints_interior_compress_le

/--
info: 'TopComb.GeometryOfNumbers.ncard_integerPoints_interior_compress_le' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.ncard_integerPoints_interior_compress_le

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
info: def TopComb.GeometryOfNumbers.expWeight.{u_1} : {ι : Type u_1} → [Fintype ι] → (ι → ℝ) → (ι
    → ℝ) → ENNReal :=
fun {ι : Type u_1} [Fintype ι] (c x : ι → ℝ) => ENNReal.ofReal (Real.exp (∑ k : ι, c k * x k))
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.expWeight

/--
info: 'TopComb.GeometryOfNumbers.expWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.expWeight

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.isFullyShifted_iff_compress.{u_1} {ι : Type u_1} [LinearOrder ι]
    {A : Set (ι → ℝ)}
  (hA : IsAntiBlocking A) : IsFullyShifted A ↔ ∀ (i j : ι) (h : i < j), compress ⋯ A = A
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.isFullyShifted_iff_compress

/--
info: 'TopComb.GeometryOfNumbers.isFullyShifted_iff_compress' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.isFullyShifted_iff_compress

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.compress_eq_self_of_lintegral_le.{u_1} {ι : Type u_1}
    [DecidableEq ι] [Fintype ι]
  {B : Set (ι → ℝ)} {i j : ι} (hB : IsAntiBlocking B) (h : i ≠ j) {c : ι → ℝ} (hc : c i < c j)
  (hle : ∫⁻ (x : ι → ℝ) in B, expWeight c x ≤ ∫⁻ (x : ι → ℝ) in compress h B, expWeight c x) :
    compress h B = B
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.compress_eq_self_of_lintegral_le

/--
info: 'TopComb.GeometryOfNumbers.compress_eq_self_of_lintegral_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.compress_eq_self_of_lintegral_le

/--
info: structure TopComb.GeometryOfNumbers.CompressionClass {n : ℕ} (B L : Set (Fin n → ℝ)) : Prop
number of parameters: 3
fields:
  TopComb.GeometryOfNumbers.CompressionClass.isAntiBlocking : IsAntiBlocking L
  TopComb.GeometryOfNumbers.CompressionClass.volume_eq : volume L = volume B
  TopComb.GeometryOfNumbers.CompressionClass.ncard_le : (integerPoints B).ncard ≤ (integerPoints
    L).ncard
  TopComb.GeometryOfNumbers.CompressionClass.ncard_interior_le : (integerPoints (interior
    L)).ncard ≤
      (integerPoints (interior B)).ncard
  TopComb.GeometryOfNumbers.CompressionClass.exists_perm : ∃ τ, ∀ (k : Fin n), intercept B k ≤
    intercept L (τ k)
constructor:
  TopComb.GeometryOfNumbers.CompressionClass.mk {n : ℕ} {B L : Set (Fin n → ℝ)} (isAntiBlocking :
    IsAntiBlocking L)
    (volume_eq : volume L = volume B) (ncard_le : (integerPoints B).ncard ≤ (integerPoints
    L).ncard)
    (ncard_interior_le : (integerPoints (interior L)).ncard ≤ (integerPoints (interior B)).ncard)
    (exists_perm : ∃ τ, ∀ (k : Fin n), intercept B k ≤ intercept L (τ k)) : CompressionClass B L
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.CompressionClass

/--
info: 'TopComb.GeometryOfNumbers.CompressionClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.CompressionClass

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.isCompact_compressionClass {n : ℕ} {B : Set (Fin n → ℝ)} (hB :
    IsAntiBlocking B) :
  IsCompact {C : ConvexBody (EuclideanSpace ℝ (Fin n)) | CompressionClass B (coords C)}
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.isCompact_compressionClass

/--
info: 'TopComb.GeometryOfNumbers.isCompact_compressionClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.isCompact_compressionClass

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.exists_isFullyShifted {n : ℕ} {B : Set (Fin n → ℝ)} (hB :
    IsAntiBlocking B) :
  ∃ (A : Set (Fin n → ℝ)), IsFullyShifted A ∧ CompressionClass B A
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.exists_isFullyShifted

/--
info: 'TopComb.GeometryOfNumbers.exists_isFullyShifted' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.exists_isFullyShifted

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
info: TopComb.GeometryOfNumbers.IsAntiBlocking.sectionVolume_mul_prod_le.{u_1} {ι : Type u_1} {B
    : Set (ι → ℝ)}
  [DecidableEq ι] [Fintype ι] (hB : IsAntiBlocking B) (S : Finset ι) :
  ↑(#S).factorial * sectionVolume S B * ∏ j ∈ Sᶜ, intercept B j ≤ ↑(Fintype.card ι).factorial *
    volume.real B
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.IsAntiBlocking.sectionVolume_mul_prod_le

/--
info: 'TopComb.GeometryOfNumbers.IsAntiBlocking.sectionVolume_mul_prod_le' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.IsAntiBlocking.sectionVolume_mul_prod_le

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.IsAntiBlocking.volume_inter_coord_le_one.{u_1} {ι : Type u_1} {B
    : Set (ι → ℝ)}
  [DecidableEq ι] [Fintype ι] (hB : IsAntiBlocking B) (j : ι) :
  volume.real (B ∩ {x : ι → ℝ | x j ≤ 1}) ≤ sectionVolume (univ.erase j) B
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.IsAntiBlocking.volume_inter_coord_le_one

/--
info: 'TopComb.GeometryOfNumbers.IsAntiBlocking.volume_inter_coord_le_one' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.IsAntiBlocking.volume_inter_coord_le_one

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.IsFullyShifted.coordSection.{u_1} {ι : Type u_1} {B : Set (ι →
    ℝ)} [LinearOrder ι] [Fintype ι]
  (hB : IsFullyShifted B) (S : Finset ι) : IsFullyShifted (coordSection S B)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.IsFullyShifted.coordSection

/--
info: 'TopComb.GeometryOfNumbers.IsFullyShifted.coordSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.IsFullyShifted.coordSection

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.sortedCell.{u_1} : {ι : Type u_1} → [LinearOrder ι] → (ℝ → ℤ)
    → (ι → ℤ) → Set (ι → ℝ) :=
fun {ι : Type u_1} [LinearOrder ι] (r : ℝ → ℤ) (q : ι → ℤ) => {u : ι → ℝ | Antitone u ∧ ∀ (i :
    ι), r (u i) = q i}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.sortedCell

/--
info: 'TopComb.GeometryOfNumbers.sortedCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.sortedCell

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.stabCard.{u_1} : {ι : Type u_1} → [LinearOrder ι] → [Fintype
    ι] → (ι → ℤ) → ℕ :=
fun {ι : Type u_1} [LinearOrder ι] [Fintype ι] (q : ι → ℤ) => Fintype.card { σ : Equiv.Perm ι //
    q ∘ ⇑σ = q }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.stabCard

/--
info: 'TopComb.GeometryOfNumbers.stabCard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.stabCard

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.volume_sortedCell_mul_stabCard.{u_1} {ι : Type u_1} [LinearOrder
    ι] [Fintype ι] {r : ℝ → ℤ}
  (hr : Monotone r) (hr1 : ∀ (k : ℤ), volume (r ⁻¹' {k}) = 1) {q : ι → ℤ} (hq : Antitone q) :
  volume (sortedCell r q) * ↑(stabCard q) = 1
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.volume_sortedCell_mul_stabCard

/--
info: 'TopComb.GeometryOfNumbers.volume_sortedCell_mul_stabCard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.volume_sortedCell_mul_stabCard

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.stabCard_eq_prod.{u_1} {ι : Type u_1} [LinearOrder ι] [Fintype ι]
    (q : ι → ℤ) :
  stabCard q = ∏ k ∈ image q univ, (Fintype.card { i : ι // q i = k }).factorial
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.stabCard_eq_prod

/--
info: 'TopComb.GeometryOfNumbers.stabCard_eq_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.stabCard_eq_prod

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.tailSum.{u_1, u_2} : {ι : Type u_1} →
  [LinearOrder ι] → [Fintype ι] → {R : Type u_2} → [AddCommGroup R] → (ι → R) → ι → R :=
fun {ι : Type u_1} [LinearOrder ι] [Fintype ι] {R : Type u_2} [AddCommGroup R] (x : ι → R) (j :
    ι) =>
  ∑ i : ι with j ≤ i, x i
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.tailSum

/--
info: 'TopComb.GeometryOfNumbers.tailSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.tailSum

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.nextValue.{u_1, u_2} : {ι : Type u_1} →
  [LinearOrder ι] → [Fintype ι] → {R : Type u_2} → [AddCommGroup R] → (ι → R) → ι → R :=
fun {ι : Type u_1} [LinearOrder ι] [Fintype ι] {R : Type u_2} [AddCommGroup R] (u : ι → R) (j :
    ι) =>
  if h : {i : ι | j < i}.Nonempty then u ({i : ι | j < i}.min' h) else 0
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.nextValue

/--
info: 'TopComb.GeometryOfNumbers.nextValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.nextValue

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.tailDiff.{u_1, u_2} : {ι : Type u_1} →
  [LinearOrder ι] → [Fintype ι] → {R : Type u_2} → [AddCommGroup R] → (ι → R) → ι → R :=
fun {ι : Type u_1} [LinearOrder ι] [Fintype ι] {R : Type u_2} [AddCommGroup R] (u : ι → R) (j :
    ι) =>
  u j - nextValue u j
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.tailDiff

/--
info: 'TopComb.GeometryOfNumbers.tailDiff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.tailDiff

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.volume_tailSum_image.{u_1} {ι : Type u_1} [LinearOrder ι]
    [Fintype ι] (K : Set (ι → ℝ)) :
  volume (tailSum '' K) = volume K
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.volume_tailSum_image

/--
info: 'TopComb.GeometryOfNumbers.volume_tailSum_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.volume_tailSum_image

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.IsFullyShifted.mem_of_tailSum_le.{u_1} {ι : Type u_1}
    [LinearOrder ι] [Fintype ι]
  {A : Set (ι → ℝ)} (hA : IsFullyShifted A) {x y : ι → ℝ} (hx : x ∈ A) (hy : 0 ≤ y) (h : tailSum
    y ≤ tailSum x) : y ∈ A
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.IsFullyShifted.mem_of_tailSum_le

/--
info: 'TopComb.GeometryOfNumbers.IsFullyShifted.mem_of_tailSum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.IsFullyShifted.mem_of_tailSum_le

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.IsFullyShifted.sum_inv_stabCard_le.{u_1} {ι : Type u_1}
    [LinearOrder ι] [Fintype ι]
  {A : Set (ι → ℝ)} (hA : IsFullyShifted A) {Z : Finset (ι → ℤ)}
  (hZ : ∀ z ∈ Z, z ∈ integerPoints A ∧ ∀ (j : ι), 0 < tailSum z j) :
  ∑ z ∈ Z, (↑(stabCard (tailSum z)))⁻¹ ≤ volume.real A
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.IsFullyShifted.sum_inv_stabCard_le

/--
info: 'TopComb.GeometryOfNumbers.IsFullyShifted.sum_inv_stabCard_le' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.IsFullyShifted.sum_inv_stabCard_le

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

/--
info: def TopComb.GeometryOfNumbers.layerSum : (ℕ → ℝ) → ℕ → ℕ → ℝ :=
fun a x x_1 => Nat.brecOn (motive := fun x => ℕ → ℝ) x (layerSum._f a) x_1
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.layerSum

/--
info: 'TopComb.GeometryOfNumbers.layerSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.layerSum

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.orderedSum : (ℕ → ℝ) → ℕ → ℕ → ℝ :=
fun (a : ℕ → ℝ) (k n : ℕ) => ∑ S ∈ powersetCard k (range n), gapWeight S * ∏ s ∈ S, a s
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.orderedSum

/--
info: 'TopComb.GeometryOfNumbers.orderedSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.orderedSum

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.harmonicSum : (ℕ → ℝ) → ℕ → ℕ → ℝ :=
fun (a : ℕ → ℝ) (k n : ℕ) => ∑ S ∈ powersetCard k (range n), ∏ s ∈ S, a s / (↑s + 1)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.harmonicSum

/--
info: 'TopComb.GeometryOfNumbers.harmonicSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.harmonicSum

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.orderedSum_div_factorial_le {a : ℕ → ℝ} (ha : Antitone a) (ha0 :
    ∀ (i : ℕ), 0 ≤ a i)
  (k n : ℕ) : orderedSum a k n / ↑k.factorial ≤ harmonicSum a k n
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.orderedSum_div_factorial_le

/--
info: 'TopComb.GeometryOfNumbers.orderedSum_div_factorial_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.orderedSum_div_factorial_le

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.layerSum_div_factorial_le {a : ℕ → ℝ} (ha : Antitone a) (ha0 : ∀
    (i : ℕ), 0 ≤ a i) (k m : ℕ) :
  layerSum a (k + 1) (m + 1) / ↑(k + 1).factorial ≤ a m / (↑m + 1) * harmonicSum a k m
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.layerSum_div_factorial_le

/--
info: 'TopComb.GeometryOfNumbers.layerSum_div_factorial_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.layerSum_div_factorial_le

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.sum_powerset_gapWeight_le {a : ℕ → ℝ} (ha : Antitone a) (ha0 : ∀
    (i : ℕ), 0 ≤ a i) (n : ℕ) :
  ∑ S ∈ (range n).powerset, gapWeight S / ↑(#S).factorial * ∏ s ∈ S, a s ≤ ∏ i ∈ range n, (1 + a
    i / (↑i + 1))
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.sum_powerset_gapWeight_le

/--
info: 'TopComb.GeometryOfNumbers.sum_powerset_gapWeight_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.sum_powerset_gapWeight_le

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.sum_powerset_gapWeight_eq_one (b : ℕ) :
  ∑ S ∈ (range (b + 1)).powerset with b ∈ S, gapWeight S / ↑(#S).factorial = 1
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.sum_powerset_gapWeight_eq_one

/--
info: 'TopComb.GeometryOfNumbers.sum_powerset_gapWeight_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.sum_powerset_gapWeight_eq_one

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.cellWeight.{u_1} : {ι : Type u_1} → [LinearOrder ι] → Finset
    ι → (ι → ℤ) → ℝ :=
fun {ι : Type u_1} [LinearOrder ι] (S : Finset ι) (z : ι → ℤ) =>
  if (∀ i ∉ S, z i = 0) ∧ ∀ (j : ↥S), 0 < tailSum (fun (i : ↥S) => z ↑i) j then
    (↑(stabCard (tailSum fun (i : ↥S) => z ↑i)))⁻¹
  else 0
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.cellWeight

/--
info: 'TopComb.GeometryOfNumbers.cellWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.cellWeight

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
info: TopComb.GeometryOfNumbers.cellWeight_eq_blockCoeff.{u_1} {ι : Type u_1} [LinearOrder ι] {S
    : Finset ι} {z : ι → ℤ}
  (hz : 0 ≤ z) {T : Finset ι} (hT : ∀ (i : ι), i ∈ T ↔ z i ≠ 0) : cellWeight S z = blockCoeff S T
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.cellWeight_eq_blockCoeff

/--
info: 'TopComb.GeometryOfNumbers.cellWeight_eq_blockCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.cellWeight_eq_blockCoeff

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.IsFullyShifted.sum_cellWeight_le.{u_1} {ι : Type u_1}
    [LinearOrder ι] [Fintype ι]
  {A : Set (ι → ℝ)} (hA : IsFullyShifted A) (S : Finset ι) {F : Finset (ι → ℤ)} (hF : ∀ z ∈ F, z
    ∈ integerPoints A) :
  ∑ z ∈ F, cellWeight S z ≤ sectionVolume S A
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.IsFullyShifted.sum_cellWeight_le

/--
info: 'TopComb.GeometryOfNumbers.IsFullyShifted.sum_cellWeight_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.IsFullyShifted.sum_cellWeight_le

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.sum_sectionWeight_mul_cellWeight {n : ℕ} {z : Fin n → ℤ} (hz : 0
    ≤ z) :
  ∑ S : Finset (Fin n), sectionWeight S * cellWeight S z = 1
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.sum_sectionWeight_mul_cellWeight

/--
info: 'TopComb.GeometryOfNumbers.sum_sectionWeight_mul_cellWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.sum_sectionWeight_mul_cellWeight

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.IsFullyShifted.ncard_integerPoints_le {n : ℕ} {A : Set (Fin n →
    ℝ)} (hA : IsFullyShifted A) :
  ↑(integerPoints A).ncard ≤ ∑ S : Finset (Fin n), sectionWeight S * sectionVolume S A
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.IsFullyShifted.ncard_integerPoints_le

/--
info: 'TopComb.GeometryOfNumbers.IsFullyShifted.ncard_integerPoints_le' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.IsFullyShifted.ncard_integerPoints_le

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.sum_sectionWeight_le {n : ℕ} {a : Fin n → ℝ} (ha : Antitone a)
  (ha0 : ∀ (i : Fin n), 0 ≤ a i) :
  ∑ S : Finset (Fin n), sectionWeight S / ↑(#S).factorial * ∏ i ∈ S, a i ≤ ∏ i : Fin n, (1 + a i
    / (↑↑i + 1))
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.sum_sectionWeight_le

/--
info: 'TopComb.GeometryOfNumbers.sum_sectionWeight_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.sum_sectionWeight_le

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.IsFullyShifted.ncard_integerPoints_le_prod {n : ℕ} {A : Set (Fin
    n → ℝ)}
  (hA : IsFullyShifted A) : ↑(integerPoints A).ncard ≤ volume.real A * ∏ i : Fin n, (1 + (↑↑i +
    1) / intercept A i)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.IsFullyShifted.ncard_integerPoints_le_prod

/--
info: 'TopComb.GeometryOfNumbers.IsFullyShifted.ncard_integerPoints_le_prod' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.IsFullyShifted.ncard_integerPoints_le_prod

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.axialSimplex.{u_1} : {ι : Type u_1} → [Fintype ι] → (ι → ℝ) →
    Set (ι → ℝ) :=
fun {ι : Type u_1} [Fintype ι] (a : ι → ℝ) => {x : ι → ℝ | 0 ≤ x ∧ ∑ i : ι, x i / a i ≤ 1}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.axialSimplex

/--
info: 'TopComb.GeometryOfNumbers.axialSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.axialSimplex

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.convexHull_eq_axialSimplex.{u_1} {ι : Type u_1} [Fintype ι] {a :
    ι → ℝ} [DecidableEq ι]
  (ha : ∀ (i : ι), 0 < a i) : (convexHull ℝ) (insert 0 (Set.range fun (i : ι) => Pi.single i (a
    i))) = axialSimplex a
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.convexHull_eq_axialSimplex

/--
info: 'TopComb.GeometryOfNumbers.convexHull_eq_axialSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.convexHull_eq_axialSimplex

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
info: TopComb.GeometryOfNumbers.convexHull_eq_cornerSimplex.{u_1} {ι : Type u_1} [Fintype ι] {m :
    ℝ} [DecidableEq ι]
  (hm : 0 < m) : (convexHull ℝ) (insert 0 (Set.range fun (i : ι) => Pi.single i m)) =
    cornerSimplex ι m
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.convexHull_eq_cornerSimplex

/--
info: 'TopComb.GeometryOfNumbers.convexHull_eq_cornerSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.convexHull_eq_cornerSimplex

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.volume_real_cornerSimplex.{u_1} {ι : Type u_1} [Fintype ι] {m :
    ℝ} (hm : 0 < m) :
  volume.real (cornerSimplex ι m) = m ^ Fintype.card ι / ↑(Fintype.card ι).factorial
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.volume_real_cornerSimplex

/--
info: 'TopComb.GeometryOfNumbers.volume_real_cornerSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.volume_real_cornerSimplex

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.ncard_integerPoints_cornerSimplex.{u_2} (ι : Type u_2) [Fintype
    ι] (m : ℕ) :
  (integerPoints (cornerSimplex ι ↑m)).ncard = (m + Fintype.card ι).choose (Fintype.card ι)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.ncard_integerPoints_cornerSimplex

/--
info: 'TopComb.GeometryOfNumbers.ncard_integerPoints_cornerSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.ncard_integerPoints_cornerSimplex

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.IsAntiBlocking.exists_eq_cornerSimplex {n : ℕ} {B : Set (Fin n →
    ℝ)} {r : Fin n → ℝ}
  (hB : IsAntiBlocking B) (hr : Antitone r) (hr0 : ∀ (i : Fin n), 0 < r i) (hrB : ∀ (i : Fin n),
    r i ≤ intercept B i)
  (h : volume.real B * ∏ i : Fin n, (1 + (↑↑i + 1) / r i) ≤ ↑(integerPoints B).ncard) :
  ∃ (m : ℕ), 0 < m ∧ B = cornerSimplex (Fin n) ↑m ∧ ∀ (i : Fin n), r i = ↑m
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.IsAntiBlocking.exists_eq_cornerSimplex

/--
info: 'TopComb.GeometryOfNumbers.IsAntiBlocking.exists_eq_cornerSimplex' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.IsAntiBlocking.exists_eq_cornerSimplex

/--
info: structure TopComb.GeometryOfNumbers.LatticeSimplex.{u_1, u_2} (κ : Type u_1) (ι : Type u_2)
    [Fintype κ] [Fintype ι]
  [DecidableEq κ] [DecidableEq ι] (m : ℕ) : Type (max u_1 u_2)
number of parameters: 7
fields:
  TopComb.GeometryOfNumbers.LatticeSimplex.vertex : κ → ι → ℤ
  TopComb.GeometryOfNumbers.LatticeSimplex.coef : κ → ι → ℤ
  TopComb.GeometryOfNumbers.LatticeSimplex.const : κ → ℤ
  TopComb.GeometryOfNumbers.LatticeSimplex.sum_coef : ∀ (i : ι), ∑ q, self.coef q i = 0
  TopComb.GeometryOfNumbers.LatticeSimplex.sum_const : ∑ q, self.const q = ↑m
  TopComb.GeometryOfNumbers.LatticeSimplex.sum_coef_mul : ∀ (i k : ι),
      ∑ q, self.coef q i * self.vertex q k = if i = k then ↑m else 0
  TopComb.GeometryOfNumbers.LatticeSimplex.sum_const_mul : ∀ (k : ι), ∑ q, self.const q *
    self.vertex q k = 0
  TopComb.GeometryOfNumbers.LatticeSimplex.eval_vertex : ∀ (q p : κ),
      ∑ i, self.coef q i * self.vertex p i + self.const q = if q = p then ↑m else 0
  TopComb.GeometryOfNumbers.LatticeSimplex.dvd_sub : ∀ (q p : κ) (k : ι), ↑m ∣ self.vertex q k -
    self.vertex p k
constructor:
  TopComb.GeometryOfNumbers.LatticeSimplex.mk.{u_1, u_2} {κ : Type u_1} {ι : Type u_2} [Fintype
    κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {m : ℕ} (vertex coef : κ → ι → ℤ) (const : κ → ℤ)
    (sum_coef : ∀ (i : ι), ∑ q, coef q i = 0) (sum_const : ∑ q, const q = ↑m)
    (sum_coef_mul : ∀ (i k : ι), ∑ q, coef q i * vertex q k = if i = k then ↑m else 0)
    (sum_const_mul : ∀ (k : ι), ∑ q, const q * vertex q k = 0)
    (eval_vertex : ∀ (q p : κ), ∑ i, coef q i * vertex p i + const q = if q = p then ↑m else 0)
    (dvd_sub : ∀ (q p : κ) (k : ι), ↑m ∣ vertex q k - vertex p k) : LatticeSimplex κ ι m
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.LatticeSimplex

/--
info: 'TopComb.GeometryOfNumbers.LatticeSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.LatticeSimplex

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.LatticeSimplex.height.{u_1, u_2} : {κ : Type u_1} →
  {ι : Type u_2} →
    [inst : Fintype κ] →
      [inst_1 : Fintype ι] →
        [inst_2 : DecidableEq κ] → [inst_3 : DecidableEq ι] → {m : ℕ} → LatticeSimplex κ ι m → κ
    → (ι → ℝ) → ℝ :=
fun {κ : Type u_1} {ι : Type u_2} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {m : ℕ}
    (D : LatticeSimplex κ ι m) (q : κ) (x : ι → ℝ) =>
  ∑ i : ι, ↑(D.coef q i) * x i + ↑(D.const q)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.LatticeSimplex.height

/--
info: 'TopComb.GeometryOfNumbers.LatticeSimplex.height' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.LatticeSimplex.height

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.LatticeSimplex.carrier.{u_1, u_2} : {κ : Type u_1} →
  {ι : Type u_2} →
    [inst : Fintype κ] →
      [inst_1 : Fintype ι] →
        [inst_2 : DecidableEq κ] → [inst_3 : DecidableEq ι] → {m : ℕ} → LatticeSimplex κ ι m →
    Set (ι → ℝ) :=
fun {κ : Type u_1} {ι : Type u_2} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {m : ℕ}
    (D : LatticeSimplex κ ι m) =>
  {x : ι → ℝ | ∀ (q : κ), 0 ≤ D.height q x}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.LatticeSimplex.carrier

/--
info: 'TopComb.GeometryOfNumbers.LatticeSimplex.carrier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.LatticeSimplex.carrier

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.LatticeSimplex.realVertex.{u_1, u_2} : {κ : Type u_1} →
  {ι : Type u_2} →
    [inst : Fintype κ] →
      [inst_1 : Fintype ι] →
        [inst_2 : DecidableEq κ] → [inst_3 : DecidableEq ι] → {m : ℕ} → LatticeSimplex κ ι m → κ
    → ι → ℝ :=
fun {κ : Type u_1} {ι : Type u_2} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {m : ℕ}
    (D : LatticeSimplex κ ι m) (q : κ) (i : ι) =>
  ↑(D.vertex q i)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.LatticeSimplex.realVertex

/--
info: 'TopComb.GeometryOfNumbers.LatticeSimplex.realVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.LatticeSimplex.realVertex

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.LatticeSimplex.exists_of_shake.{u_1, u_2} {κ : Type u_1} {ι :
    Type u_2} [Fintype κ]
  [Fintype ι] [DecidableEq κ] [DecidableEq ι] {m : ℕ} (D : LatticeSimplex κ ι m) {i : ι} {K : Set
    (ι → ℝ)} (hm : 0 < m)
  (hc : IsCompact K) (hK : Convex ℝ K) (hP : shake i K = D.carrier)
  (hcard : (integerPoints K).ncard = (integerPoints (shake i K)).ncard) : ∃ (D' : LatticeSimplex
    κ ι m), K = D'.carrier
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.LatticeSimplex.exists_of_shake

/--
info: 'TopComb.GeometryOfNumbers.LatticeSimplex.exists_of_shake' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.LatticeSimplex.exists_of_shake

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.LatticeSimplex.exists_basis.{u_1} {ι : Type u_1} [Fintype ι]
    [DecidableEq ι] {m : ℕ}
  (hm : 0 < m) (D : LatticeSimplex (Option ι) ι m) :
  ∃ (u : Module.Basis ι ℤ (ι → ℤ)), ∀ (j : ι), D.vertex (some j) = D.vertex none + ↑m • u j
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.LatticeSimplex.exists_basis

/--
info: 'TopComb.GeometryOfNumbers.LatticeSimplex.exists_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.LatticeSimplex.exists_basis

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.eq_vadd_smul_convexHull.{u_1, u_2} {E : Type u_1}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] {ι : Type
    u_2} [Fintype ι]
  [DecidableEq ι] {K : Set E} (hK : Convex ℝ K) {m : ℕ} (hm : 0 < m) (b₀ : Module.Basis ι ℤ ↥Λ)
  (D : LatticeSimplex (Option ι) ι m) (h : ⇑(Module.Basis.ofZLatticeBasis ℝ Λ b₀).equivFun '' K =
    D.carrier) :
  ∃ t ∈ Λ, ∃ (b : Module.Basis ι ℤ ↥Λ), K = t +ᵥ ↑m • (convexHull ℝ) (insert 0 (Set.range fun (i
    : ι) => ↑(b i)))
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.eq_vadd_smul_convexHull

/--
info: 'TopComb.GeometryOfNumbers.eq_vadd_smul_convexHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.eq_vadd_smul_convexHull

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
info: TopComb.GeometryOfNumbers.exists_latticeSimplex_iff_exists_image.{u_1} {ι : Type u_1}
    [Fintype ι] [DecidableEq ι]
  {m : ℕ} (hm : 0 < m) {P : Set (ι → ℝ)} :
  (∃ (D : LatticeSimplex (Option ι) ι m), P = D.carrier) ↔
    ∃ (U : GL ι ℤ) (z : ι → ℤ), P = affineLatticeMap U z '' cornerSimplex ι ↑m
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.exists_latticeSimplex_iff_exists_image

/--
info: 'TopComb.GeometryOfNumbers.exists_latticeSimplex_iff_exists_image' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.exists_latticeSimplex_iff_exists_image

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.exists_isFullyShifted_reduction.{u_1} {E : Type u_1}
    [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Set E}
    {n : ℕ}
  (hc : IsCompact K) (hK : Convex ℝ K) (hi : (interior K).Nonempty) (hn : Module.finrank ℝ E = n)
    (Λ : Submodule ℤ E)
  [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] :
  ∃ (A : Set (Fin n → ℝ)),
    IsFullyShifted A ∧
      volume.real A = volume.real K / ZLattice.covolume Λ volume ∧
        (K ∩ ↑Λ).ncard ≤ (integerPoints A).ncard ∧
          (integerPoints (interior A)).ncard ≤ (interior K ∩ ↑Λ).ncard ∧
            ∀ (j : Fin n), 2 / ↑(successiveMin Λ (halfDifference K) ↑j) ≤ intercept A j
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.exists_isFullyShifted_reduction

/--
info: 'TopComb.GeometryOfNumbers.exists_isFullyShifted_reduction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.exists_isFullyShifted_reduction

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.ncard_inter_lattice_le.{u_1} {E : Type u_1} [NormedAddCommGroup
    E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Set E} {n : ℕ} (hc : IsCompact
    K) (hK : Convex ℝ K)
  (hi : (interior K).Nonempty) (hn : Module.finrank ℝ E = n) (Λ : Submodule ℤ E)
    [DiscreteTopology ↥Λ]
  [IsZLattice ℝ Λ] :
  ↑(K ∩ ↑Λ).ncard ≤
    volume.real K / ZLattice.covolume Λ volume *
      ∏ j : Fin n, (1 + (↑↑j + 1) * ↑(successiveMin Λ (halfDifference K) ↑j) / 2)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.ncard_inter_lattice_le

/--
info: 'TopComb.GeometryOfNumbers.ncard_inter_lattice_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.ncard_inter_lattice_le

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.ncard_inter_lattice_eq_iff.{u_1} {E : Type u_1}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Set E} {n : ℕ} (hc : IsCompact
    K) (hK : Convex ℝ K)
  (hi : (interior K).Nonempty) (hn : Module.finrank ℝ E = n) (Λ : Submodule ℤ E)
    [DiscreteTopology ↥Λ]
  [IsZLattice ℝ Λ] :
  ↑(K ∩ ↑Λ).ncard =
      volume.real K / ZLattice.covolume Λ volume *
        ∏ j : Fin n, (1 + (↑↑j + 1) * ↑(successiveMin Λ (halfDifference K) ↑j) / 2) ↔
    ∃ t ∈ Λ,
      ∃ (m : ℕ),
        0 < m ∧
          ∃ (b : Module.Basis (Fin n) ℤ ↥Λ),
            K = t +ᵥ ↑m • (convexHull ℝ) (insert 0 (Set.range fun (i : Fin n) => ↑(b i)))
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.ncard_inter_lattice_eq_iff

/--
info: 'TopComb.GeometryOfNumbers.ncard_inter_lattice_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.ncard_inter_lattice_eq_iff

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.ncard_integerPoints_interior_cornerSimplex.{u_1} (ι : Type u_1)
    [Fintype ι] {m : ℕ}
  (hm : 0 < m) : (integerPoints (interior (cornerSimplex ι ↑m))).ncard = (m - 1).choose
    (Fintype.card ι)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.ncard_integerPoints_interior_cornerSimplex

/--
info: 'TopComb.GeometryOfNumbers.ncard_integerPoints_interior_cornerSimplex' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.ncard_integerPoints_interior_cornerSimplex

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.successiveMin_simplex.{u_1} {E : Type u_1} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] {n : ℕ}
  (b : Module.Basis (Fin n) ℤ ↥Λ) (t : E) {m : ℕ} (hm : 0 < m) (j : Fin n) :
  ↑(successiveMin Λ (halfDifference (t +ᵥ ↑m • (convexHull ℝ) (insert 0 (Set.range fun (i : Fin
    n) => ↑(b i))))) ↑j) =
    2 / ↑m
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.successiveMin_simplex

/--
info: 'TopComb.GeometryOfNumbers.successiveMin_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.successiveMin_simplex

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.volume_simplex.{u_1} {E : Type u_1} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] {n : ℕ}
  (b : Module.Basis (Fin n) ℤ ↥Λ) (t : E) {m : ℕ} [MeasurableSpace E] [BorelSpace E] (hm : 0 < m)
    :
  volume.real (t +ᵥ ↑m • (convexHull ℝ) (insert 0 (Set.range fun (i : Fin n) => ↑(b i)))) /
    ZLattice.covolume Λ volume =
    ↑m ^ n / ↑n.factorial
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.volume_simplex

/--
info: 'TopComb.GeometryOfNumbers.volume_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.volume_simplex

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.ncard_simplex.{u_1} {E : Type u_1} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] {n : ℕ}
  (b : Module.Basis (Fin n) ℤ ↥Λ) {t : E} {m : ℕ} (ht : t ∈ Λ) (hm : 0 < m) :
  ((t +ᵥ ↑m • (convexHull ℝ) (insert 0 (Set.range fun (i : Fin n) => ↑(b i)))) ∩ ↑Λ).ncard = (m +
    n).choose n
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.ncard_simplex

/--
info: 'TopComb.GeometryOfNumbers.ncard_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.ncard_simplex

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.ncard_interior_simplex.{u_1} {E : Type u_1} [NormedAddCommGroup
    E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] {n : ℕ}
  (b : Module.Basis (Fin n) ℤ ↥Λ) {t : E} {m : ℕ} (ht : t ∈ Λ) (hm : 0 < m) :
  (interior (t +ᵥ ↑m • (convexHull ℝ) (insert 0 (Set.range fun (i : Fin n) => ↑(b i)))) ∩
    ↑Λ).ncard = (m - 1).choose n
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.ncard_interior_simplex

/--
info: 'TopComb.GeometryOfNumbers.ncard_interior_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.ncard_interior_simplex

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.volume_real_le_halfDifference.{u_1} {E : Type u_1}
    [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Set E}
    (hc : IsCompact K)
  (hne : K.Nonempty) : volume.real K ≤ volume.real (halfDifference K)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.volume_real_le_halfDifference

/--
info: 'TopComb.GeometryOfNumbers.volume_real_le_halfDifference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.volume_real_le_halfDifference

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.volume_mul_prod_successiveMin_le.{u_1} {E : Type u_1}
    [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Set E}
    {n : ℕ}
  (hc : IsCompact K) (hK : Convex ℝ K) (hi : (interior K).Nonempty) (hn : Module.finrank ℝ E = n)
    (Λ : Submodule ℤ E)
  [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] :
  volume.real K / ZLattice.covolume Λ volume * ∏ j : Fin n, ↑(successiveMin Λ (halfDifference K)
    ↑j) ≤ 2 ^ n
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.volume_mul_prod_successiveMin_le

/--
info: 'TopComb.GeometryOfNumbers.volume_mul_prod_successiveMin_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.volume_mul_prod_successiveMin_le

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.le_volume_mul_prod_successiveMin.{u_1} {E : Type u_1}
    [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Set E}
    {n : ℕ}
  (hc : IsCompact K) (hK : Convex ℝ K) (hi : (interior K).Nonempty) (hn : Module.finrank ℝ E = n)
    (Λ : Submodule ℤ E)
  [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] :
  2 ^ n / ↑n.factorial ≤
    volume.real K / ZLattice.covolume Λ volume * ∏ j : Fin n, ↑(successiveMin Λ (halfDifference
    K) ↑j)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.le_volume_mul_prod_successiveMin

/--
info: 'TopComb.GeometryOfNumbers.le_volume_mul_prod_successiveMin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.le_volume_mul_prod_successiveMin

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.ncard_inter_lattice_le_prod_add.{u_1} {E : Type u_1}
    [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Set E}
    {n : ℕ}
  (hc : IsCompact K) (hK : Convex ℝ K) (hi : (interior K).Nonempty) (hn : Module.finrank ℝ E = n)
    (Λ : Submodule ℤ E)
  [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] :
  ↑(K ∩ ↑Λ).ncard ≤ ∏ j : Fin n, (2 / ↑(successiveMin Λ (halfDifference K) ↑j) + (↑↑j + 1))
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.ncard_inter_lattice_le_prod_add

/--
info: 'TopComb.GeometryOfNumbers.ncard_inter_lattice_le_prod_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.ncard_inter_lattice_le_prod_add

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.IsFullyShifted.volume_le_ncard_interior.{u_1} {ι : Type u_1}
    [LinearOrder ι] [Fintype ι]
  {A : Set (ι → ℝ)} (hA : IsFullyShifted A) {l : ι} (hl : ∀ (i : ι), i ≤ l) :
  volume.real A ≤
    ↑(integerPoints (interior A)).ncard + sectionVolume (univ.erase l) A +
      1 / 2 * ∑ i ∈ univ.erase l, sectionVolume (univ.erase i) A
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.IsFullyShifted.volume_le_ncard_interior

/--
info: 'TopComb.GeometryOfNumbers.IsFullyShifted.volume_le_ncard_interior' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.IsFullyShifted.volume_le_ncard_interior

set_option pp.funBinderTypes true in
/--
info: def TopComb.GeometryOfNumbers.levelWidth : Set (Fin 2 → ℝ) → ℝ → ℝ :=
fun (A : Set (Fin 2 → ℝ)) (t : ℝ) => sSup {x : ℝ | ![x, t] ∈ A}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.GeometryOfNumbers.levelWidth

/--
info: 'TopComb.GeometryOfNumbers.levelWidth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.levelWidth

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.IsFullyShifted.volume_sub_le_ncard_interior {A : Set (Fin 2 → ℝ)}
    (hA : IsFullyShifted A)
  {h : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hq : intercept A 1 = ↑h + δ) :
  volume.real A - (intercept A 0 + intercept A 1 / 2 - δ * (3 - δ) / 2) ≤ ↑(integerPoints
    (interior A)).ncard
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.IsFullyShifted.volume_sub_le_ncard_interior

/--
info: 'TopComb.GeometryOfNumbers.IsFullyShifted.volume_sub_le_ncard_interior' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.IsFullyShifted.volume_sub_le_ncard_interior

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.IsAntiBlocking.triangle_le_ncard_interior {A : Set (Fin 2 → ℝ)}
    (hA : IsAntiBlocking A)
  {h : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hq : intercept A 1 = ↑h + δ) (hpq : intercept A 1
    ≤ intercept A 0) :
  (intercept A 1 - 2) * (intercept A 0 - δ) / 2 ≤ ↑(integerPoints (interior A)).ncard
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.IsAntiBlocking.triangle_le_ncard_interior

/--
info: 'TopComb.GeometryOfNumbers.IsAntiBlocking.triangle_le_ncard_interior' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.IsAntiBlocking.triangle_le_ncard_interior

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.IsFullyShifted.volume_mul_le_ncard_interior_of_planar {A : Set
    (Fin 2 → ℝ)}
  (hA : IsFullyShifted A) (h2 : 2 ≤ intercept A 1) :
  volume.real A * (1 - 1 / intercept A 0) * (1 - 2 / intercept A 1) ≤ ↑(integerPoints (interior
    A)).ncard
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.IsFullyShifted.volume_mul_le_ncard_interior_of_planar

/--
info: 'TopComb.GeometryOfNumbers.IsFullyShifted.volume_mul_le_ncard_interior_of_planar' depends on
    axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.IsFullyShifted.volume_mul_le_ncard_interior_of_planar

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.ncard_interior_inter_lattice_ge.{u_1} {E : Type u_1}
    [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Set E}
    {n : ℕ}
  (hc : IsCompact K) (hK : Convex ℝ K) (hi : (interior K).Nonempty) (hn : Module.finrank ℝ E = n)
    (Λ : Submodule ℤ E)
  [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] :
  volume.real K / ZLattice.covolume Λ volume *
      (1 - ↑n / 4 * ∑ j ∈ range (n - 1), ↑(successiveMin Λ (halfDifference K) j) -
        ↑n / 2 * ↑(successiveMin Λ (halfDifference K) (n - 1))) ≤
    ↑(interior K ∩ ↑Λ).ncard
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.ncard_interior_inter_lattice_ge

/--
info: 'TopComb.GeometryOfNumbers.ncard_interior_inter_lattice_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.ncard_interior_inter_lattice_ge

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.ncard_interior_inter_lattice_ge_sum.{u_1} {E : Type u_1}
    [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Set E}
    {n : ℕ}
  (hc : IsCompact K) (hK : Convex ℝ K) (hi : (interior K).Nonempty) (hn : Module.finrank ℝ E = n)
    (Λ : Submodule ℤ E)
  [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] :
  volume.real K / ZLattice.covolume Λ volume *
      (1 - 1 / 2 * ∑ j ∈ range n, (↑j + 1) * ↑(successiveMin Λ (halfDifference K) j)) ≤
    ↑(interior K ∩ ↑Λ).ncard
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.ncard_interior_inter_lattice_ge_sum

/--
info: 'TopComb.GeometryOfNumbers.ncard_interior_inter_lattice_ge_sum' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.ncard_interior_inter_lattice_ge_sum

set_option pp.funBinderTypes true in
/--
info: TopComb.GeometryOfNumbers.ncard_interior_inter_lattice_ge_planar.{u_1} {E : Type u_1}
    [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Set E}
    (hc : IsCompact K)
  (hK : Convex ℝ K) (hi : (interior K).Nonempty) (hn : Module.finrank ℝ E = 2) (Λ : Submodule ℤ
    E) [DiscreteTopology ↥Λ]
  [IsZLattice ℝ Λ] (h : successiveMin Λ (halfDifference K) 1 ≤ 1) :
  volume.real K / ZLattice.covolume Λ volume * (1 - ↑(successiveMin Λ (halfDifference K) 0) / 2) *
      (1 - ↑(successiveMin Λ (halfDifference K) 1)) ≤
    ↑(interior K ∩ ↑Λ).ncard
-/
#guard_msgs (whitespace := lax) in
#check TopComb.GeometryOfNumbers.ncard_interior_inter_lattice_ge_planar

/--
info: 'TopComb.GeometryOfNumbers.ncard_interior_inter_lattice_ge_planar' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometryOfNumbers.ncard_interior_inter_lattice_ge_planar
