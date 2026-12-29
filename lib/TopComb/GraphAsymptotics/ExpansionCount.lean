module

public import TopComb.GraphBraid.DiscreteOrderHomology

/-!
# Dimensions in the exact sequence of a vertex expansion

Let `P` be a vertex expansion (`TopComb.IsVertexExpansion`) with finite posets `X` and `Y`, monotone
maps `e_h : Y → X` for `h` in a finite set `H`, and coefficients in a field. The *corank*
`TopComb.expansionCorank` is the dimension of the cokernel of the map `H_i(Y)^H → H_i(X) ⊕ H_i(Y)`
in the exact sequence `TopComb.IsVertexExpansion.exists_exact`. The dimension of the homology of `P`
is a linear function of the coranks and of the dimensions of the homology of `X` and `Y`. The corank
is at most the dimension of the homology of `P`, and it does not increase if further maps `e_h` are
added. So the corank for a set `H` is bounded by the dimension of the homology of the vertex
expansion for a subset of `H`.

## Main results

* `TopComb.IsVertexExpansion.finrank_orderHomology_zero`,
  `TopComb.IsVertexExpansion.finrank_orderHomology_succ`: the dimensions of the homology of a vertex
  expansion.
* `TopComb.IsVertexExpansion.expansionCorank_le`: the corank is at most the dimension of the
  homology.
* `TopComb.expansionCorank_le_comp`: the corank does not increase if maps are added.
* `TopComb.ker_expansionMap_eq_bot`: the map `H_i(Y)^H → H_i(X) ⊕ H_i(Y)` is injective for two maps
  with an injective difference in homology.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 3.
-/

@[expose] public section

noncomputable section

open Module

universe w

namespace TopComb

variable {H H' X Y P : Type w} [PartialOrder X] [PartialOrder Y] [PartialOrder P]
  [Fintype H] [Fintype H'] {F : Type w} [Field F] {i : ℕ}

theorem expansionMap_single [DecidableEq H] (e : H → Y →o X) (h : H) (m : orderHomology F i Y) :
    expansionMap F i e (Pi.single h m) = (orderHomologyMap F i (e h) m, m) := by
  rw [expansionMap_apply, Finset.sum_eq_single h, Finset.sum_eq_single h]
  · simp
  · exact fun k _ hk => Pi.single_eq_of_ne hk _
  · exact fun h' => absurd (Finset.mem_univ h) h'
  · exact fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero]
  · exact fun h' => absurd (Finset.mem_univ h) h'

/-- The relations for a part of the maps `e_h` are relations for all maps. -/
theorem range_expansionMap_comp_le (e : H → Y →o X) (f : H' → H) :
    LinearMap.range (expansionMap F i fun h => e (f h)) ≤ LinearMap.range (expansionMap F i e) := by
  classical
  rintro _ ⟨m, rfl⟩
  refine ⟨∑ h, Pi.single (f h) (m h), ?_⟩
  rw [map_sum, expansionMap_apply]
  simp only [expansionMap_single]
  exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])

variable (F i) in
/-- The dimension of the cokernel of the map `H_i(Y)^H → H_i(X) ⊕ H_i(Y)` in the exact sequence of a
vertex expansion. -/
def expansionCorank (e : H → Y →o X) : ℕ :=
  finrank F ((orderHomology F i X × orderHomology F i Y) ⧸ LinearMap.range (expansionMap F i e))

section Finite

variable [Finite X] [Finite Y]

/-- The corank does not increase if maps are added. -/
theorem expansionCorank_le_comp (e : H → Y →o X) (f : H' → H) :
    expansionCorank F i e ≤ expansionCorank F i fun h => e (f h) :=
  LinearMap.finrank_le_finrank_of_surjective
    (Submodule.factor_surjective (range_expansionMap_comp_le e f))

theorem expansionCorank_add_finrank_range (e : H → Y →o X) :
    expansionCorank F i e + finrank F (LinearMap.range (expansionMap F i e)) =
      finrank F (orderHomology F i X) + finrank F (orderHomology F i Y) := by
  rw [expansionCorank, Submodule.finrank_quotient_add_finrank, finrank_prod]

theorem expansionCorank_le_add (e : H → Y →o X) : expansionCorank F i e ≤
    finrank F (orderHomology F i X) + finrank F (orderHomology F i Y) :=
  (Nat.le_add_right _ _).trans (expansionCorank_add_finrank_range e).le

/-- The dimension of the kernel of the map `H_i(Y)^H → H_i(X) ⊕ H_i(Y)`. -/
theorem finrank_ker_expansionMap [Nonempty H] (e : H → Y →o X) :
    finrank F (LinearMap.ker (expansionMap F i e)) + finrank F (orderHomology F i X) =
      expansionCorank F i e + (Fintype.card H - 1) * finrank F (orderHomology F i Y) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (expansionMap F i e)
  have h2 := expansionCorank_add_finrank_range (F := F) (i := i) e
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card H = n + 1 := ⟨_, (Nat.succ_pred Fintype.card_ne_zero).symm⟩
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, hn, add_mul, one_mul]
    at h1
  rw [hn, Nat.add_sub_cancel]
  omega

end Finite

namespace IsVertexExpansion

variable {e : H → Y →o X} {a : X →o P} {b : Y →o P} {c : H → Y →o P}
  (hP : IsVertexExpansion e a b c)
include hP

theorem finrank_orderHomology_zero : finrank F (orderHomology F 0 P) = expansionCorank F 0 e := by
  obtain ⟨π, δ, h1, -, -, h4⟩ := hP.exists_exact F
  rw [expansionCorank, ← h1]
  exact ((π 0).quotKerEquivOfSurjective h4).finrank_eq.symm

variable [Finite P]

/-- The corank is at most the dimension of the homology of the vertex expansion. -/
theorem expansionCorank_le (i : ℕ) :
    expansionCorank F i e ≤ finrank F (orderHomology F i P) := by
  obtain ⟨π, δ, h1, -, -, -⟩ := hP.exists_exact F
  rw [expansionCorank, ← h1, (π i).quotKerEquivRange.finrank_eq]
  exact Submodule.finrank_le _

/-- The dimension of the homology of a vertex expansion in a positive degree, in terms of the
kernel of the map `H_i(Y)^H → H_i(X) ⊕ H_i(Y)`. -/
theorem finrank_orderHomology_succ_eq (i : ℕ) : finrank F (orderHomology F (i + 1) P) =
    expansionCorank F (i + 1) e + finrank F (LinearMap.ker (expansionMap F i e)) := by
  obtain ⟨π, δ, h1, h2, h3, -⟩ := hP.exists_exact F
  rw [← h3, ← LinearMap.finrank_range_add_finrank_ker (δ i), h2, add_comm, expansionCorank, ← h1,
    (π (i + 1)).quotKerEquivRange.finrank_eq]

/-- **The dimension of the homology of a vertex expansion** in a positive degree. -/
theorem finrank_orderHomology_succ [Finite X] [Finite Y] [Nonempty H] (i : ℕ) :
    finrank F (orderHomology F (i + 1) P) + finrank F (orderHomology F i X) =
      expansionCorank F (i + 1) e + expansionCorank F i e +
        (Fintype.card H - 1) * finrank F (orderHomology F i Y) := by
  rw [hP.finrank_orderHomology_succ_eq, add_assoc, finrank_ker_expansionMap, add_assoc]

end IsVertexExpansion

/-- For two maps, the map `H_i(Y)^H → H_i(X) ⊕ H_i(Y)` is injective if the difference of the two
maps in homology is injective. -/
theorem ker_expansionMap_eq_bot (e : H → Y →o X) {a b : H} (hab : a ≠ b)
    (hu : ∀ h, h = a ∨ h = b)
    (hi : Function.Injective (orderHomologyMap F i (e a) - orderHomologyMap F i (e b))) :
    LinearMap.ker (expansionMap F i e) = ⊥ := by
  classical
  have hs : (Finset.univ : Finset H) = {a, b} := by
    ext h
    simpa using hu h
  refine LinearMap.ker_eq_bot'.2 fun m hm => ?_
  rw [expansionMap_apply, hs, Finset.sum_pair hab, Finset.sum_pair hab, Prod.mk_eq_zero] at hm
  have h1 : m b = -m a := (neg_eq_of_add_eq_zero_right hm.2).symm
  have h2 : m a = 0 := hi (by
    rw [map_zero, LinearMap.sub_apply, sub_eq_add_neg, ← map_neg, ← h1, hm.1])
  ext h
  rcases hu h with rfl | rfl
  · exact h2
  · rw [h1, h2, neg_zero, Pi.zero_apply]

end TopComb
