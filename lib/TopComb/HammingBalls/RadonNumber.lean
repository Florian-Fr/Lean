module

public import TopComb.AbstractConvexity.Helly
public import TopComb.HammingBalls.PointPairs

/-!
# The Radon number of the convexity space of the Hamming balls

The intersections of Hamming balls of radius `t` in `X^n`, together with the empty set, form a
convexity space. For `n > t` and `|X| ≥ 2` its Helly number is `2^{t + 1}` and its Radon number is
`2^{t + 1} + 1`.

* `TopComb.HammingBalls.hammingConvexity`: the convexity space;
* `TopComb.HammingBalls.hellyNumber_hammingConvexity`: its Helly number;
* `TopComb.HammingBalls.radonNumber_hammingConvexity`: its Radon number.

## References

* N. Alon, Z. Jin, B. Sudakov, *The Helly number of Hamming balls and related problems*,
  arXiv:2405.10275.
-/

@[expose] public section

open Finset TopComb.AbstractConvexity TopComb.ColorfulHelly

namespace TopComb.HammingBalls

variable {n t : ℕ}

/-- The convexity space on `X^n` whose convex sets are the empty set and all intersections of
Hamming balls of radius `t`. For `n > t` and `|X| ≥ 2` the empty set is such an intersection. -/
def hammingConvexity (X : Type*) [DecidableEq X] (n t : ℕ) : Convex.ClosureSpace (Fin n → X) where
  sets := {A | A = ∅ ∨ ∃ S : Set (Fin n → X), A = {x | ∀ a ∈ S, hammingDist a x ≤ t}}
  empty_mem := Or.inl rfl
  univ_mem := Or.inr ⟨∅, by simp⟩
  sInter_mem D hD := by
    by_cases h0 : ∅ ∈ D
    · exact Or.inl (Set.subset_empty_iff.1 (Set.sInter_subset_of_mem h0))
    · refine Or.inr ⟨{a | ∃ A ∈ D, ∀ x ∈ A, hammingDist a x ≤ t}, ?_⟩
      ext x
      refine ⟨fun hx a ⟨A, hA, ha⟩ => ha x (hx A hA), fun hx A hA => ?_⟩
      obtain rfl | ⟨S, rfl⟩ := hD hA
      · exact absurd hA h0
      · exact fun a ha => hx a ⟨_, hA, fun y hy => hy a ha⟩

variable {X : Type*} [DecidableEq X]

theorem hammingBalls_subset_hammingConvexity :
    hammingBalls X n t ⊆ (hammingConvexity X n t).sets := by
  rintro _ ⟨a, rfl⟩
  exact Or.inr ⟨{a}, by simp⟩

/-- Among more than `2^{t + 1}` points in `X^n` there are two disjoint parts whose hulls have a
common point. -/
theorem partitionBound_hammingConvexity (X : Type*) [DecidableEq X] (n t : ℕ) :
    PartitionBound (hammingConvexity X n t) 2 (2 ^ (t + 1) + 1) := by
  classical
  intro p
  obtain ⟨I, hI, hint⟩ := exists_card_le_iInter_eq p t
  obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by
    by_contra! h
    have := card_le_card (fun j _ => h j : univ ⊆ I)
    rw [card_univ, Fintype.card_fin] at this
    omega
  -- a part that contains `I` and not `j`
  refine ⟨fun i => if i = j then 1 else 0, p j, Set.mem_iInter.2 fun c => ?_⟩
  fin_cases c
  · refine Set.mem_sInter.2 fun A hA => ?_
    obtain ⟨hA, hpA⟩ := hA
    have hpA' : ∀ i, i ≠ j → p i ∈ A := fun i hi => hpA ⟨i, by simp [hi], rfl⟩
    obtain rfl | ⟨S, rfl⟩ := hA
    · have h1 : 1 < Fintype.card (Fin (2 ^ (t + 1) + 1)) := by simp
      obtain ⟨i, hi⟩ := Fintype.exists_ne_of_one_lt_card h1 j
      exact absurd (hpA' i hi) (Set.notMem_empty _)
    · intro a ha
      have h1 : a ∈ ⋂ i ∈ I, {x | hammingDist (p i) x ≤ t} :=
        Set.mem_iInter₂.2 fun i hi => by
          have := hpA' i (fun h => hj (h ▸ hi)) a ha
          rwa [hammingDist_comm] at this
      rw [hint] at h1
      have := Set.mem_iInter.1 h1 j
      rwa [Set.mem_ofPred_eq, hammingDist_comm] at this
  · exact Convex.ClosureSpace.subset_hull _ _ ⟨j, by simp, rfl⟩

variable [Nontrivial X]

private theorem two_pow_le_of_hellyBound (ht : t < n) {h : ℕ}
    (hh : HellyBound (hammingConvexity X n t) h) : 2 ^ (t + 1) ≤ h := by
  have h1 : HasHelly (hammingBalls X n t) h := fun F hF hG =>
    hh F (fun A hA => hammingBalls_subset_hammingConvexity (hF hA)) hG
  have h2 := hellyNumber_le_iff.2 h1
  rw [hellyNumber_hammingBalls X ht] at h2
  exact_mod_cast h2

/-- **The Radon number of the Hamming balls** (Section 1.1 of N. Alon, Z. Jin and B. Sudakov, *The
Helly number of Hamming balls and related problems*, arXiv:2405.10275). For `n > t` and `|X| ≥ 2`
the convexity space of the intersections of Hamming balls of radius `t` in `X^n` has the Radon
number `2^{t + 1} + 1`. -/
theorem radonNumber_hammingConvexity (X : Type*) [DecidableEq X] [Nontrivial X] (ht : t < n) :
    (hammingConvexity X n t).radonNumber 2 = (2 ^ (t + 1) + 1 : ℕ) := by
  refine le_antisymm (partitionBound_two_iff.1 (partitionBound_hammingConvexity X n t)) ?_
  by_contra! hlt
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 hlt.ne_top
  rw [← hr, Nat.cast_lt] at hlt
  have h1 := two_pow_le_of_hellyBound (X := X) ht (hellyBound_of_radonNumber_le hr.ge)
  have h2 := Nat.one_le_two_pow (n := t + 1)
  omega

/-- **The Helly number of the convexity space of the Hamming balls** (Section 1.1 of
arXiv:2405.10275): for `n > t` and `|X| ≥ 2` it is `2^{t + 1}`. -/
theorem hellyNumber_hammingConvexity (X : Type*) [DecidableEq X] [Nontrivial X] (ht : t < n) :
    AbstractConvexity.hellyNumber (hammingConvexity X n t) = (2 ^ (t + 1) : ℕ) := by
  refine le_antisymm (AbstractConvexity.hellyNumber_le_iff.2 ?_) (le_iInf₂ fun h hh =>
    Nat.cast_le.2 (two_pow_le_of_hellyBound ht hh))
  simpa using hellyBound_of_radonNumber_le (radonNumber_hammingConvexity X ht).le

end TopComb.HammingBalls
