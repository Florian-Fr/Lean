import SkeletonBarycenters.Defs
import SkeletonBarycenters.Simplex
import SkeletonBarycenters.Inhomogeneous
import SkeletonBarycenters.Weights

/-!
# Statement and axiom audit for arXiv:1809.01613

The definitions and the statement of every result, and a check that each result depends only
on the axioms `propext`, `Classical.choice` and `Quot.sound`.
-/

#check SkeletonBarycenters.BarycenterProp
#check SkeletonBarycenters.Lambda
#check SkeletonBarycenters.ctr
#check SkeletonBarycenters.lemma24Point
#check SkeletonBarycenters.inhomTuple
#check SkeletonBarycenters.unbalanced

-- Theorem 1.1
#check SkeletonBarycenters.theorem_1_1

/--
info: 'SkeletonBarycenters.theorem_1_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkeletonBarycenters.theorem_1_1

-- Theorem 2.1 (Dobbins, cited)
#check SkeletonBarycenters.theorem_2_1

/--
info: 'SkeletonBarycenters.theorem_2_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkeletonBarycenters.theorem_2_1

-- Theorem 2.2
#check SkeletonBarycenters.theorem_2_2

/--
info: 'SkeletonBarycenters.theorem_2_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkeletonBarycenters.theorem_2_2

-- Proposition 2.3(a)
#check SkeletonBarycenters.proposition_2_3_a

/--
info: 'SkeletonBarycenters.proposition_2_3_a' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkeletonBarycenters.proposition_2_3_a

-- Proposition 2.3(b)
#check SkeletonBarycenters.proposition_2_3_b

/--
info: 'SkeletonBarycenters.proposition_2_3_b' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkeletonBarycenters.proposition_2_3_b

-- Lemma 2.4
#check SkeletonBarycenters.lemma_2_4

/--
info: 'SkeletonBarycenters.lemma_2_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkeletonBarycenters.lemma_2_4

-- Lemma 2.4, counting form for d ≤ n
#check SkeletonBarycenters.lemma_2_4_card

/--
info: 'SkeletonBarycenters.lemma_2_4_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkeletonBarycenters.lemma_2_4_card

-- the argument of Proposition 2.3(a)
#check SkeletonBarycenters.le_card_supp_of_barycenter_ctr

/--
info: 'SkeletonBarycenters.le_card_supp_of_barycenter_ctr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkeletonBarycenters.le_card_supp_of_barycenter_ctr

-- (1/n, …, 1/n) ∈ Λ(n, k)
#check SkeletonBarycenters.uniform_mem_lambda

/--
info: 'SkeletonBarycenters.uniform_mem_lambda' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkeletonBarycenters.uniform_mem_lambda

-- Theorem 3.1
#check SkeletonBarycenters.theorem_3_1

/--
info: 'SkeletonBarycenters.theorem_3_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkeletonBarycenters.theorem_3_1

-- Λ(n, 1) has more than one element for n ≥ 3
#check SkeletonBarycenters.exists_mem_lambda_one_ne_uniform

/--
info: 'SkeletonBarycenters.exists_mem_lambda_one_ne_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkeletonBarycenters.exists_mem_lambda_one_ne_uniform

-- Lemma 3.2
#check SkeletonBarycenters.lemma_3_2

/--
info: 'SkeletonBarycenters.lemma_3_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkeletonBarycenters.lemma_3_2

-- the weighted form of the bound of Lemma 3.2
#check SkeletonBarycenters.weight_mul_le_card_supp

/--
info: 'SkeletonBarycenters.weight_mul_le_card_supp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkeletonBarycenters.weight_mul_le_card_supp

-- Theorem 3.3
#check SkeletonBarycenters.theorem_3_3

/--
info: 'SkeletonBarycenters.theorem_3_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkeletonBarycenters.theorem_3_3

-- Corollary 3.4
#check SkeletonBarycenters.corollary_3_4

/--
info: 'SkeletonBarycenters.corollary_3_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkeletonBarycenters.corollary_3_4

-- the intersection of the Λ(n, k)
#check SkeletonBarycenters.iInter_lambda

/--
info: 'SkeletonBarycenters.iInter_lambda' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkeletonBarycenters.iInter_lambda

-- Λ(2, k) = {(1/2, 1/2)}
#check SkeletonBarycenters.lambda_two

/--
info: 'SkeletonBarycenters.lambda_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkeletonBarycenters.lambda_two

-- the point of Lemma 2.4 lies in Δ^d
#check SkeletonBarycenters.lemma24Point_mem

/--
info: 'SkeletonBarycenters.lemma24Point_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkeletonBarycenters.lemma24Point_mem
