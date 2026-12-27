module

import TopComb.ConvexEquipartitions.FairPartitions
import TopComb.ConvexEquipartitions.PartitionTheorems
import TopComb.ConvexEquipartitions.PrimePowerZeros

/-!
# Axiom audit: equivariant maps from configuration spaces for prime powers

The statements on equivariant maps from the space of `n` different points of `ℝ^d` to
`W_n^{⊕(d-1)} ∖ 0`, on the zero property for prime powers, and a check that they depend on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound`. Two examples check that they are the
hypotheses of the theorems on convex partitions.
-/

open TopComb TopComb.ConvexEquipartitions

/-- The hypothesis of the theorems of `PartitionTheorems`. -/
example {d n : ℕ} (hn : IsPrimePow n) (hd : 2 ≤ d)
    {g : {x : Fin n → EuclideanSpace ℝ (Fin d) // Function.Injective x} →
      Fin n → Fin (d - 1) → ℝ} (hg : Continuous g)
    (hge : ∀ (σ : Equiv.Perm (Fin n)) x, g (permuteSites σ x) = tupAct σ (g x)) :
    ∃ x, ∀ i i', g x i = g x i' :=
  exists_sites_forall_eq hn hd hg hge

/-- The hypothesis of the theorems of `FairPartitions`. -/
example {d : ℕ} (hd : 2 ≤ d) : ∀ p, p.Prime → ZeroProperty d p :=
  fun _ hp => zeroProperty_of_isPrimePow hd hp.isPrimePow

#check @TopComb.ConvexEquipartitions.exists_eq_zero_of_family
/--
info: 'TopComb.ConvexEquipartitions.exists_eq_zero_of_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_eq_zero_of_family

#check @TopComb.ConvexEquipartitions.not_exists_isSrMap_cellComplex_Wne
/--
info: 'TopComb.ConvexEquipartitions.not_exists_isSrMap_cellComplex_Wne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.not_exists_isSrMap_cellComplex_Wne

#check @TopComb.ConvexEquipartitions.not_exists_isSrMap_injective_Wne
/--
info: 'TopComb.ConvexEquipartitions.not_exists_isSrMap_injective_Wne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.not_exists_isSrMap_injective_Wne

#check @TopComb.ConvexEquipartitions.not_exists_isSrMap_conf_Wne
/--
info: 'TopComb.ConvexEquipartitions.not_exists_isSrMap_conf_Wne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.not_exists_isSrMap_conf_Wne

#check @TopComb.ConvexEquipartitions.not_exists_isSrMap_conf_SW
/--
info: 'TopComb.ConvexEquipartitions.not_exists_isSrMap_conf_SW' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.not_exists_isSrMap_conf_SW

#check @TopComb.ConvexEquipartitions.exists_isSrMap_conf_SW_iff
/--
info: 'TopComb.ConvexEquipartitions.exists_isSrMap_conf_SW_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_isSrMap_conf_SW_iff

#check @TopComb.ConvexEquipartitions.exists_isSrMap_conf_Wne_iff
/--
info: 'TopComb.ConvexEquipartitions.exists_isSrMap_conf_Wne_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_isSrMap_conf_Wne_iff

#check @TopComb.ConvexEquipartitions.exists_isSrMap_injective_Wne_iff
/--
info: 'TopComb.ConvexEquipartitions.exists_isSrMap_injective_Wne_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_isSrMap_injective_Wne_iff

#check @TopComb.ConvexEquipartitions.exists_isSrMap_injective_SW_iff
/--
info: 'TopComb.ConvexEquipartitions.exists_isSrMap_injective_SW_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_isSrMap_injective_SW_iff

#check @TopComb.ConvexEquipartitions.zeroProperty_of_isPrimePow
/--
info: 'TopComb.ConvexEquipartitions.zeroProperty_of_isPrimePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.zeroProperty_of_isPrimePow
