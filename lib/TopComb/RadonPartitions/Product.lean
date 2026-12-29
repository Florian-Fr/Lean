module

public import TopComb.AbstractConvexity.BoxConvexity
public import TopComb.AbstractConvexity.PartitionNumber
public import TopComb.RadonPartitions.Count
import TopComb.AbstractConvexity.Euclidean
import TopComb.Subdivisions.Representation

/-!
# Radon partitions in products of convexity spaces

The product of convexity spaces `X i` has the products of nonempty convex sets and the empty set as
convex sets. The hull of a nonempty set is the product of the hulls of its projections. So a
partition of a family of points into two parts is a Radon partition for the product if and only if
it is a Radon partition for all projections.

* `piConvexity`: the product of a family of convexity spaces.
* `hull_piConvexity`: the hull for the product.
* `euclideanProduct`: the product of the usual convexities of real vector spaces.
* `radonNumber_euclideanProduct_le_iff`: the Radon number in terms of common Radon partitions of the
  projections.
* `radonNumber_euclideanProduct_le_finrank`: the upper bound by the sum of the dimensions.
* `boxConvexity_eq`: axis-parallel boxes as a product of lines.
* `IsRadonPart.exists_dependence`: the affine dependence of a Radon partition.

In the convention of the library, the Radon number of a convexity space is the least `N` such that
every set of `N` points has a Radon partition. For the usual convexity of `ℝ^n` it is `n + 2`. In
the reference below, the Radon number is smaller by two.

## References

* J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen I*, Monatsh. Math. 72 (1968),
  303–314.
* J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*, Monatsh. Math. 73 (1969), 7–30.
-/

@[expose] public section

open Finset Module

namespace TopComb.RadonPartitions

section Product

variable {κ : Type*} {X : κ → Type*} (C : ∀ i, Convex.ClosureSpace (X i))

/-- The product of convexity spaces: the convex sets are the empty set and the products of convex
sets. -/
def piConvexity : Convex.ClosureSpace (∀ i, X i) where
  sets := {B | B = ∅ ∨ ∃ A : ∀ i, Set (X i), (∀ i, A i ∈ (C i).sets) ∧ B = Set.univ.pi A}
  empty_mem := .inl rfl
  univ_mem := .inr ⟨fun _ ↦ Set.univ, fun i ↦ (C i).univ_mem, (Set.pi_univ _).symm⟩
  sInter_mem D hD := by
    by_cases h : ∃ B ∈ D, B = ∅
    · obtain ⟨B, hB, rfl⟩ := h
      exact .inl (Set.subset_empty_iff.1 (Set.sInter_subset_of_mem hB))
    push Not at h
    choose! A hA hBA using fun B (hB : B ∈ D) ↦ (hD hB).resolve_left (h B hB).ne_empty
    refine .inr ⟨fun i ↦ ⋂ B ∈ D, A B i, fun i ↦
      (C i).iInter_mem fun B ↦ (C i).iInter_mem fun hB ↦ hA B hB i, ?_⟩
    ext x
    simp only [Set.mem_sInter, Set.mem_univ_pi, Set.mem_iInter]
    refine ⟨fun hx i B hB ↦ ?_, fun hx B hB ↦ ?_⟩
    · have := hx B hB
      rw [hBA B hB] at this
      exact this i trivial
    · rw [hBA B hB]
      exact fun i _ ↦ hx i B hB

variable {C} in
theorem mem_sets_piConvexity {B : Set (∀ i, X i)} : B ∈ (piConvexity C).sets ↔
    B = ∅ ∨ ∃ A : ∀ i, Set (X i), (∀ i, A i ∈ (C i).sets) ∧ B = Set.univ.pi A := Iff.rfl

/-- The hull of a nonempty set in a product is the product of the hulls of the projections. -/
theorem hull_piConvexity {S : Set (∀ i, X i)} (hS : S.Nonempty) :
    (piConvexity C).hull S = Set.univ.pi fun i ↦ (C i).hull ((fun x ↦ x i) '' S) := by
  have h1 : (Set.univ.pi fun i ↦ (C i).hull ((fun x ↦ x i) '' S)) ∈ (piConvexity C).sets :=
    Or.inr ⟨_, fun i ↦ (C i).hull_mem _, rfl⟩
  have h2 : S ⊆ Set.univ.pi fun i ↦ (C i).hull ((fun x ↦ x i) '' S) := fun x hx i _ ↦
    (C i).subset_hull _ (Set.mem_image_of_mem (fun x : ∀ i, X i ↦ x i) hx)
  refine ((piConvexity C).hull_min h2 h1).antisymm fun x hx ↦ ?_
  have h := (piConvexity C).subset_hull S
  rcases (piConvexity C).hull_mem S with h0 | ⟨A, hA, h0⟩
  · rw [h0] at h
    exact absurd (Set.subset_empty_iff.1 h) hS.ne_empty
  · rw [h0] at h ⊢
    refine fun i _ ↦ (C i).hull_min ?_ (hA i) (hx i trivial)
    rintro _ ⟨y, hy, rfl⟩
    exact h hy i trivial

/-- **Common Radon partitions**: the Radon number of a product is at most `N` if and only if for
every family of `N` points there is a set `A` of indices such that in each factor the hulls of the
points with indices in `A` and in the complement intersect. -/
theorem radonNumber_piConvexity_le_iff [Nonempty κ] {N : ℕ} :
    (piConvexity C).radonNumber 2 ≤ N ↔ ∀ x : Fin N → ∀ i, X i, ∃ A : Finset (Fin N), ∀ i,
      ((C i).hull ((fun k ↦ x k i) '' (A : Set (Fin N))) ∩
        (C i).hull ((fun k ↦ x k i) '' (A : Set (Fin N))ᶜ)).Nonempty := by
  classical
  have himage : ∀ (x : Fin N → ∀ i, X i) (i : κ) (S : Set (Fin N)),
      (fun y : ∀ i, X i ↦ y i) '' (x '' S) = (fun k ↦ x k i) '' S := fun x i S ↦ by
    rw [Set.image_image]
  rw [← AbstractConvexity.partitionBound_two_iff]
  refine forall_congr' fun x ↦ ⟨?_, ?_⟩
  · rintro ⟨π, z, hz⟩
    have h1 : ∀ j, ((π ⁻¹' {j}) : Set (Fin N)).Nonempty := fun j ↦ by
      by_contra h
      have h2 := Set.mem_iInter.1 hz j
      rw [Set.not_nonempty_iff_eq_empty.1 h, Set.image_empty, Convex.ClosureSpace.hull_empty] at h2
      exact h2
    have h2 : ∀ j i, z i ∈ (C i).hull ((fun k ↦ x k i) '' (π ⁻¹' {j})) := fun j i ↦ by
      have := Set.mem_iInter.1 hz j
      rw [hull_piConvexity C ((h1 j).image x)] at this
      simpa only [himage] using this i trivial
    refine ⟨univ.filter fun k ↦ π k = 0, fun i ↦ ⟨z i, ?_, ?_⟩⟩
    · convert h2 0 i using 3
      ext k
      simp
    · convert h2 1 i using 3
      ext k
      simp only [coe_filter, mem_univ, true_and, Set.mem_compl_iff, Set.mem_ofPred_eq,
        Set.mem_preimage, Set.mem_singleton_iff]
      lia
  · rintro ⟨A, hA⟩
    choose z hz hz' using hA
    refine ⟨fun k ↦ if k ∈ A then 0 else 1, z, Set.mem_iInter.2 fun j ↦ ?_⟩
    obtain ⟨S, hS, hzS⟩ : ∃ S : Set (Fin N),
        ((fun k ↦ if k ∈ A then (0 : Fin 2) else 1) ⁻¹' {j}) = S ∧
          ∀ i, z i ∈ (C i).hull ((fun k ↦ x k i) '' S) := by
      fin_cases j
      · refine ⟨A, ?_, hz⟩
        ext k
        by_cases h : k ∈ A <;> simp [h]
      · refine ⟨(A : Set (Fin N))ᶜ, ?_, hz'⟩
        ext k
        by_cases h : k ∈ A <;> simp [h]
    rw [hS]
    have hne : S.Nonempty := by
      by_contra h
      have h1 := hzS (Classical.arbitrary κ)
      rw [Set.not_nonempty_iff_eq_empty.1 h, Set.image_empty, Convex.ClosureSpace.hull_empty] at h1
      exact h1
    rw [hull_piConvexity C (hne.image x)]
    intro i _
    simpa only [himage] using hzS i

end Product

/-! ### Products of real vector spaces -/

section Euclidean

variable {κ : Type*} (E : κ → Type*) [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- The product of the usual convexities of real vector spaces `E i`: the convex sets are the
products of convex sets of the factors. -/
noncomputable def euclideanProduct : Convex.ClosureSpace (∀ i, E i) :=
  piConvexity fun i ↦ (Convex.ConvexStructure.ofModule (E i)).toClosureSpace

/-- The Radon number of the product is at most `N` if and only if the projections of any `N` points
have a common Radon partition. -/
theorem radonNumber_euclideanProduct_le_iff [Nonempty κ] {N : ℕ} :
    (euclideanProduct E).radonNumber 2 ≤ N ↔
      ∀ x : Fin N → ∀ i, E i, ∃ A : Finset (Fin N), ∀ i, IsRadonPart (fun k ↦ x k i) A := by
  rw [euclideanProduct, radonNumber_piConvexity_le_iff]
  simp only [Convex.ConvexStructure.ofModule_hull, IsRadonPart]

variable {E}

/-- The projections of a family of at least as many points as the Radon number have a common Radon
partition, for every index set. -/
theorem exists_common_isRadonPart [Nonempty κ] {N : ℕ}
    (h : (euclideanProduct E).radonNumber 2 ≤ N) {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = N) (x : ι → ∀ i, E i) :
    ∃ A : Finset ι, ∀ i, IsRadonPart (fun k ↦ x k i) A := by
  classical
  let e := Fintype.equivFinOfCardEq hι
  obtain ⟨A, hA⟩ := (radonNumber_euclideanProduct_le_iff E).1 h (fun k ↦ x (e.symm k))
  refine ⟨A.map e.symm.toEmbedding, fun i ↦ ?_⟩
  have h1 := hA i
  rw [IsRadonPart] at h1 ⊢
  convert h1 using 3
  · rw [coe_map, Set.image_image]
    rfl
  · rw [coe_map, Equiv.coe_toEmbedding, ← Set.image_compl_eq e.symm.bijective, Set.image_image]

/-- A family of `N` points whose projections have no common Radon partition gives a lower bound for
the Radon number. -/
theorem lt_radonNumber_euclideanProduct [Nonempty κ] {ι : Type*} [Fintype ι]
    (x : ι → ∀ i, E i) (hx : ∀ A : Finset ι, ∃ i, ¬ IsRadonPart (fun k ↦ x k i) A) :
    ((Fintype.card ι + 1 : ℕ) : ℕ∞) ≤ (euclideanProduct E).radonNumber 2 := by
  by_contra! h
  have h1 : (euclideanProduct E).radonNumber 2 ≤ (Fintype.card ι : ℕ) := by
    rw [Nat.cast_add, Nat.cast_one] at h
    exact Order.le_of_lt_add_one h
  obtain ⟨A, hA⟩ := exists_common_isRadonPart h1 rfl x
  obtain ⟨i, hi⟩ := hx A
  exact hi (hA i)

variable (E) in
/-- **The upper bound by Radon's theorem** (J. Eckhoff, *Der Satz von Radon in konvexen
Produktstrukturen II*, formula (6.2)): the Radon number of the product convexity is at most that of
the usual convexity of the product space. -/
theorem radonNumber_euclideanProduct_le_finrank [Fintype κ] [Nonempty κ]
    [∀ i, FiniteDimensional ℝ (E i)] :
    (euclideanProduct E).radonNumber 2 ≤ (∑ i, finrank ℝ (E i) + 2 : ℕ) := by
  rw [radonNumber_euclideanProduct_le_iff]
  intro x
  have h := (AbstractConvexity.radonNumber_two_ofModule (∀ i, E i)).le
  rw [finrank_pi_fintype, ← AbstractConvexity.partitionBound_two_iff] at h
  obtain ⟨π, z, hz⟩ := h x
  have h0 : ((univ.filter fun k ↦ π k = 0 : Finset (Fin _)) : Set (Fin _)) = π ⁻¹' {0} := by
    ext k
    simp
  have h1 : (π ⁻¹' {0})ᶜ = π ⁻¹' {1} := by
    ext k
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff]
    lia
  have h2 : ∀ j i, z i ∈ convexHull ℝ ((fun k ↦ x k i) '' (π ⁻¹' {j})) := fun j i ↦ by
    have h3 := Set.mem_image_of_mem (LinearMap.proj (R := ℝ) i) (Set.mem_iInter.1 hz j)
    rwa [Convex.ConvexStructure.ofModule_hull, LinearMap.image_convexHull, Set.image_image] at h3
  refine ⟨univ.filter fun k ↦ π k = 0, fun i ↦ ⟨z i, ?_, ?_⟩⟩
  · rw [h0]
    exact h2 0 i
  · rw [h0, h1]
    exact h2 1 i

/-- **Boxes**: box convexity on `ℝ^n` is the product of `n` lines. -/
theorem boxConvexity_eq (κ : Type*) :
    AbstractConvexity.boxConvexity κ = euclideanProduct fun _ : κ ↦ ℝ := by
  ext B
  rw [AbstractConvexity.mem_boxConvexity_sets, euclideanProduct, mem_sets_piConvexity]
  simp only [Convex.ConvexStructure.mem_ofModule_sets, convex_iff_ordConnected]

/-- **Comparison of products**: if every factor `F j` is a linear image of a factor `E (f j)`, such
that every point of the product of the `F j` comes from a point of the product of the `E i`, then
the Radon number for `F` is at most that for `E`. This applies if factors are left out, and if a
factor is divided into several factors. -/
theorem radonNumber_euclideanProduct_mono {κ' : Type*} [Nonempty κ] [Nonempty κ']
    {F : κ' → Type*} [∀ j, AddCommGroup (F j)] [∀ j, Module ℝ (F j)] (f : κ' → κ)
    (g : (∀ j, F j) → ∀ i, E i) (h : ∀ j, E (f j) →ₗ[ℝ] F j)
    (hg : ∀ (x : ∀ j, F j) j, h j (g x (f j)) = x j) :
    (euclideanProduct F).radonNumber 2 ≤ (euclideanProduct E).radonNumber 2 := by
  by_cases htop : (euclideanProduct E).radonNumber 2 = ⊤
  · exact htop ▸ le_top
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 htop
  rw [← hN, radonNumber_euclideanProduct_le_iff]
  intro x
  obtain ⟨A, hA⟩ := (radonNumber_euclideanProduct_le_iff E).1 hN.ge fun k ↦ g (x k)
  refine ⟨A, fun j ↦ ?_⟩
  obtain ⟨z, hz, hz'⟩ := hA (f j)
  have h1 : ∀ S : Set (Fin N), z ∈ convexHull ℝ ((fun k ↦ g (x k) (f j)) '' S) →
      h j z ∈ convexHull ℝ ((fun k ↦ x k j) '' S) := fun S hS ↦ by
    have := Set.mem_image_of_mem (h j) hS
    rw [LinearMap.image_convexHull, Set.image_image] at this
    simpa only [hg] using this
  exact ⟨h j z, h1 _ hz, h1 _ hz'⟩

end Euclidean

/-! ### Affine dependences -/

/-- The affine dependence of a Radon partition `{A, Aᶜ}`: there are real numbers `w k`, not all
zero, that are nonnegative on `A` and nonpositive on the complement, with sum zero and
`∑ w k • p k = 0`. -/
theorem IsRadonPart.exists_dependence {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    {p : ι → E} {A : Finset ι} (h : IsRadonPart p A) :
    ∃ w : ι → ℝ, w ≠ 0 ∧ ∑ k, w k = 0 ∧ ∑ k, w k • p k = 0 ∧ (∀ k ∈ A, 0 ≤ w k) ∧
      ∀ k ∉ A, w k ≤ 0 := by
  classical
  obtain ⟨x, hx, hx'⟩ := h
  rw [← coe_compl] at hx'
  obtain ⟨u, hu, huA⟩ := Subdivisions.mem_convexHull_image_iff.1 hx
  obtain ⟨v, hv, hvA⟩ := Subdivisions.mem_convexHull_image_iff.1 hx'
  have h1 : ∀ k ∈ A, v k = 0 := fun k hk ↦ by
    by_contra h0
    exact mem_compl.1 (hvA k h0) hk
  have h2 : ∀ k ∉ A, u k = 0 := fun k hk ↦ by
    by_contra h0
    exact hk (huA k h0)
  refine ⟨u - v, fun h0 ↦ ?_, ?_, ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hu.exists_ne_zero
    have h3 := congrFun h0 k
    rw [Pi.sub_apply, h1 k (huA k hk), sub_zero] at h3
    exact hk h3
  · simp only [Pi.sub_apply, sum_sub_distrib, hu.sum_eq, hv.sum_eq, sub_self]
  · simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, hu.sum_smul, hv.sum_smul, sub_self]
  · rw [Pi.sub_apply, h1 k hk, sub_zero]
    exact hu.nonneg k
  · rw [Pi.sub_apply, h2 k hk, zero_sub, neg_nonpos]
    exact hv.nonneg k

end TopComb.RadonPartitions
