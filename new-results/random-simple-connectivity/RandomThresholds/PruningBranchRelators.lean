import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Rational-cycle redundancy in the rank-one branch case.
A genus-zero sheet relator is a product of conjugates of powers of
one branch element. The total absolute boundary winding budget is at most
three. This file proves actual normal-closure redundancy, not just an
abelianized consequence. The graph-of-spaces sheet presentation itself
remains a separate topological input. -/
namespace RandomThresholds.Pruning

open scoped BigOperators

variable {G : Type*} [Group G]

def windingWeight (l : List (G × ℤ)) : ℕ := (l.map fun p => p.2.natAbs).sum

def windingRelator (g : G) : List (G × ℤ) → G
  | [] => 1
  | (a,k)::l => a*g^k*a⁻¹ * windingRelator g l

/-- A genus-zero sheet with no nonzero boundary windings has literally
trivial relator. -/
theorem windingRelator_eq_one_of_zero (g : G) :
    ∀ l : List (G × ℤ), windingWeight l = 0 → windingRelator g l = 1
  | [], _ => rfl
  | (a,k)::l, h => by
      simp only [windingWeight,List.map_cons,List.sum_cons,Nat.add_eq_zero_iff] at h
      have hk : k = 0 := by omega
      simp [windingRelator,hk,windingRelator_eq_one_of_zero g l h.2]

/-- A genus-zero sheet with absolute winding one is a conjugate of the
branch generator or its inverse. -/
theorem windingRelator_conj_of_one (g : G) :
    ∀ l : List (G × ℤ), windingWeight l = 1 →
      ∃ a : G, windingRelator g l = a*g*a⁻¹ ∨ windingRelator g l = a*g⁻¹*a⁻¹
  | [], h => by simp [windingWeight] at h
  | (a,k)::l, h => by
      have hs : k.natAbs + windingWeight l = 1 := h
      by_cases hn : k = 0
      · have hl : windingWeight l = 1 := by simpa [hn] using hs
        obtain ⟨b,hb⟩ := windingRelator_conj_of_one g l hl
        exact ⟨b,by simpa [windingRelator,hn] using hb⟩
      · have hk : k.natAbs = 1 := by omega
        have hl : windingWeight l = 0 := by omega
        have hki : k = 1 ∨ k = -1 := by omega
        have he := windingRelator_eq_one_of_zero g l hl
        exact ⟨a,hki.elim (fun h => Or.inl (by simp [windingRelator,h,he]))
          (fun h => Or.inr (by simp [windingRelator,h,he]))⟩

/-- Once the branch element belongs to a normal subgroup, every
genus-zero sheet relator belongs to it. -/
theorem windingRelator_mem_normal (N : Subgroup G) [N.Normal] (g : G) (hg : g ∈ N) :
    ∀ l : List (G × ℤ), windingRelator g l ∈ N
  | [] => N.one_mem
  | (a,k)::l =>
      N.mul_mem (Subgroup.Normal.conj_mem _ (N.zpow_mem hg k) a)
        (windingRelator_mem_normal N g hg l)

/-- A winding-one relator kills the branch element in every normal
quotient in which that relation is imposed. -/
theorem generator_mem_of_winding_one (N : Subgroup G) [N.Normal] (g : G)
    (l : List (G × ℤ)) (hw : windingWeight l = 1) (hl : windingRelator g l ∈ N) :
    g ∈ N := by
  obtain ⟨a,h|h⟩ := windingRelator_conj_of_one g l hw
  · rw [h] at hl
    have hconj := Subgroup.Normal.conj_mem' (H := N) inferInstance _ hl a
    simpa [mul_assoc] using hconj
  · rw [h] at hl
    have hconj := Subgroup.Normal.conj_mem' (H := N) inferInstance _ hl a
    have hinv : g⁻¹ ∈ N := by simpa [mul_assoc] using hconj
    exact N.inv_mem_iff.mp hinv

variable {I : Type*} [DecidableEq I]

omit [DecidableEq I] in
/-- An upper budget of three distributed over at least two nonnegative
integer rows yields a row of weight at most one. -/
theorem exists_light_winding_row (S : Finset I) (w : I → ℕ)
    (hcard : 2 ≤ S.card) (hbudget : ∑ i ∈ S, w i ≤ 3) :
    ∃ i ∈ S, w i ≤ 1 := by
  by_contra! h
  have hsum : 2*S.card ≤ ∑ i ∈ S, w i := by
    calc
      _ = ∑ _i ∈ S, (2:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i hi => by have hh := h i hi; omega
  omega

/-- From a set of at least two indices, select another distinct index. -/
theorem exists_other_row (S : Finset I) (hcard : 2 ≤ S.card) {i : I} (hi : i ∈ S) :
    ∃ j ∈ S, j ≠ i := by
  have h : 0 < (S.erase i).card := by
    rw [Finset.card_erase_of_mem hi]
    omega
  obtain ⟨j,hj⟩ := Finset.card_pos.mp h
  exact ⟨j,(Finset.mem_erase.mp hj).2,(Finset.mem_erase.mp hj).1⟩

/-- The rank-one branch winding argument, in a form valid inside arbitrary
additional unrelated relations. There is a sheet whose relator belongs to
any normal subgroup containing all the other genus-zero sheet relators. -/
theorem redundant_winding_relator (g : G) (R : I → List (G × ℤ)) (S : Finset I)
    (hcard : 2 ≤ S.card) (hbudget : ∑ i ∈ S, windingWeight (R i) ≤ 3) :
    ∃ j ∈ S, ∀ N : Subgroup G, N.Normal →
      (∀ i ∈ S, i ≠ j → windingRelator g (R i) ∈ N) →
      windingRelator g (R j) ∈ N := by
  obtain ⟨i,hi,hw⟩ := exists_light_winding_row S (fun i => windingWeight (R i)) hcard hbudget
  by_cases hz : windingWeight (R i) = 0
  · refine ⟨i,hi,?_⟩
    intro N _ _
    rw [windingRelator_eq_one_of_zero g (R i) hz]
    exact N.one_mem
  · have hw1 : windingWeight (R i) = 1 := by omega
    obtain ⟨j,hj,hji⟩ := exists_other_row S hcard hi
    refine ⟨j,hj,?_⟩
    intro N hnormal hmem
    let _ : N.Normal := hnormal
    have hkill := generator_mem_of_winding_one N g (R i) hw1 (hmem i hi hji.symm)
    exact windingRelator_mem_normal N g hkill (R j)

/-- One actual relator can be deleted without changing the normal closure
of the full set, so the presented group is unchanged. -/
theorem redundant_winding_normalClosure (g : G) (R : I → List (G × ℤ)) (S : Finset I)
    (hcard : 2 ≤ S.card) (hbudget : ∑ i ∈ S, windingWeight (R i) ≤ 3) :
    ∃ j ∈ S,
      Subgroup.normalClosure ((fun i => windingRelator g (R i)) '' (S : Set I)) =
        Subgroup.normalClosure ((fun i => windingRelator g (R i)) '' ((S.erase j : Finset I) : Set I)) := by
  obtain ⟨j,hj,hred⟩ := redundant_winding_relator g R S hcard hbudget
  refine ⟨j,hj,le_antisymm ?_ ?_⟩
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,hi,rfl⟩
    by_cases hij : i = j
    · subst i
      apply hred _ inferInstance
      intro k hk hkj
      exact Subgroup.subset_normalClosure ⟨k,Finset.mem_erase.mpr ⟨hkj,hk⟩,rfl⟩
    · exact Subgroup.subset_normalClosure ⟨i,Finset.mem_erase.mpr ⟨hij,hi⟩,rfl⟩
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,hi,rfl⟩
    exact Subgroup.subset_normalClosure ⟨i,(Finset.mem_erase.mp hi).2,rfl⟩

omit [DecidableEq I] in
/-- A forest branch graph gives zero winding for every boundary loop,
so any one of its genus-zero sheet relators is redundant. -/
theorem forest_winding_relator_redundant (g : G) (R : I → List (G × ℤ))
    (S : Finset I) (hcard : 0 < S.card)
    (hzero : ∀ i ∈ S, windingWeight (R i) = 0) :
    ∃ i ∈ S, windingRelator g (R i) = 1 := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hcard
  exact ⟨i,hi,windingRelator_eq_one_of_zero g _ (hzero i hi)⟩

omit [DecidableEq I] in
/-- The Euler/genus budget supplies at least t+I+1 genus-zero sheets.
Here the graph-of-spaces Euler identity is an explicit input. -/
theorem genus_zero_count (S : Finset I) (genus : I → ℕ) (t incidenceRank : ℕ)
    (hEuler : S.card = t + incidenceRank + (∑ i ∈ S, genus i) + 1) :
    t+incidenceRank+1 ≤ (S.filter fun i => genus i = 0).card := by
  let nz := S.filter fun i => genus i ≠ 0
  have hle : nz.card ≤ ∑ i ∈ S, genus i := by
    calc
      _ = ∑ _i ∈ nz, (1:ℕ) := by simp
      _ ≤ ∑ i ∈ nz, genus i := by
        apply Finset.sum_le_sum
        intro i hi
        have hh := (Finset.mem_filter.mp hi).2
        omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => Nat.zero_le _)
  have hpart : nz.card + (S.filter fun i => genus i = 0).card = S.card := by
    have h : (S.filter fun i => genus i = 0).card + nz.card = S.card :=
      Finset.card_filter_add_card_filter_not (s := S) (p := fun i => genus i = 0)
    exact (Nat.add_comm _ _).trans h
  omega

/-- Full rank-one presentation redundancy with arbitrary nonzero-genus
sheet relators retained. The zero-genus cardinality follows from the
Euler identity, and only their windings need satisfy the budget. -/
theorem rankOne_sheet_relator_redundancy (g : G) (S : Finset I)
    (genus : I → ℕ) (incidenceRank : ℕ) (R : I → List (G × ℤ)) (r : I → G)
    (hEuler : S.card = 1 + incidenceRank + (∑ i ∈ S, genus i) + 1)
    (hzero : ∀ i ∈ S, genus i = 0 → r i = windingRelator g (R i))
    (hbudget : ∑ i ∈ S.filter (fun i => genus i = 0), windingWeight (R i) ≤ 3) :
    ∃ j ∈ S, genus j = 0 ∧
      Subgroup.normalClosure (r '' (S : Set I)) =
        Subgroup.normalClosure (r '' ((S.erase j : Finset I) : Set I)) := by
  let Z := S.filter fun i => genus i = 0
  have hc := genus_zero_count S genus 1 incidenceRank hEuler
  change 1+incidenceRank+1 ≤ Z.card at hc
  have hZ : 2 ≤ Z.card := by omega
  obtain ⟨j,hj,hred⟩ := redundant_winding_relator g R Z hZ hbudget
  have hjS := (Finset.mem_filter.mp hj).1
  have hj0 := (Finset.mem_filter.mp hj).2
  refine ⟨j,hjS,hj0,le_antisymm ?_ ?_⟩
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,hi,rfl⟩
    by_cases hij : i = j
    · subst i
      rw [hzero j hjS hj0]
      apply hred _ inferInstance
      intro k hk hkj
      have hk' := Finset.mem_filter.mp hk
      rw [← hzero k hk'.1 hk'.2]
      exact Subgroup.subset_normalClosure ⟨k,Finset.mem_erase.mpr ⟨hkj,hk'.1⟩,rfl⟩
    · exact Subgroup.subset_normalClosure ⟨i,Finset.mem_erase.mpr ⟨hij,hi⟩,rfl⟩
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,hi,rfl⟩
    exact Subgroup.subset_normalClosure ⟨i,(Finset.mem_erase.mp hi).2,rfl⟩

#print axioms windingRelator_conj_of_one
#print axioms generator_mem_of_winding_one
#print axioms redundant_winding_normalClosure
#print axioms forest_winding_relator_redundant
#print axioms genus_zero_count
#print axioms rankOne_sheet_relator_redundancy

end RandomThresholds.Pruning
