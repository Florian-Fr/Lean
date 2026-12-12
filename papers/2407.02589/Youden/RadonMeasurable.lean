module

public import Youden.CoverRadon
public import Youden.ConvexPosition

/-! # Topology of Radon and convex-position events

A fixed affine functional strictly separating two labeled sides continues to separate them
after a sufficiently small perturbation of the points. Its complementary event, the existence
of a Radon intersection for those sides, is therefore closed. -/

@[expose] public section

namespace Youden
open Set

/-- Strict affine separability for a prescribed labeling is open in the configuration. -/
theorem isOpen_affineSeparation {n d : ℕ} (A : Finset (Fin n)) :
    IsOpen {x : Fin n → Pt d | Cover.StrictAffineSeparation x A} := by
  simp only [Cover.StrictAffineSeparation, ofPred_exists, ofPred_and, ofPred_forall]
  apply isOpen_iUnion
  intro u
  apply isOpen_iUnion
  intro b
  have h (i : Fin n) : Continuous (fun x : Fin n → Pt d => u (x i) + b) :=
    (u.continuous_of_finiteDimensional.comp (continuous_apply i)).add continuous_const
  exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const (h i)).inter
      (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => isOpen_lt (h i) continuous_const)

/-- For every fixed labeling, the two convex hulls intersect on a closed set of configurations. -/
theorem isClosed_radonPartition {n d : ℕ} (A : Finset (Fin n)) :
    IsClosed {x : Fin n → Pt d | IsRadonPartition x A} := by
  apply isOpen_compl_iff.mp
  have heq : {x : Fin n → Pt d | IsRadonPartition x A}ᶜ = {x | Cover.StrictAffineSeparation x A} :=
    Set.ext fun x => Cover.not_radon_iff_affineSeparation x A
  rw [heq]
  exact isOpen_affineSeparation A

theorem measurableSet_radonPartition {n d : ℕ} (A : Finset (Fin n)) :
    MeasurableSet {x : Fin n → Pt d | IsRadonPartition x A} := (isClosed_radonPartition A).measurableSet

/-- The event that some Radon partition has smaller side `k` is a finite union of closed events. -/
theorem isClosed_smallSideEq (d k : ℕ) : IsClosed (smallSideEq d k) := by
  classical
  let sides := Finset.univ.filter (fun A : Finset (Fin (d+2)) => min A.card (d+2-A.card) = k)
  have heq : smallSideEq d k = ⋃ A ∈ sides, {x | IsRadonPartition x A} := by
    ext x
    simp [smallSideEq, sides, and_comm]
  rw [heq]
  exact isClosed_biUnion_finset fun A _ => isClosed_radonPartition A

theorem measurableSet_smallSideEq (d k : ℕ) : MeasurableSet (smallSideEq d k) :=
  (isClosed_smallSideEq d k).measurableSet

/-- Convex position is open for any finite number of labeled Euclidean points. -/
theorem isOpen_convexPosition (n d : ℕ) : IsOpen {x : Fin n → Pt d | ConvexPosition x} := by
  have heq : {x : Fin n → Pt d | ConvexPosition x} = ⋂ i, {x | IsRadonPartition x {i}}ᶜ := by
    ext x
    simp only [mem_iInter, mem_compl_iff, mem_ofPred_eq, ConvexPosition, singleton_radon_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => (isClosed_radonPartition {i}).isOpen_compl

theorem measurableSet_convexPosition (n d : ℕ) : MeasurableSet {x : Fin n → Pt d | ConvexPosition x} :=
  (isOpen_convexPosition n d).measurableSet

end Youden
