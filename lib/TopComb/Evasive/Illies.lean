module

public import TopComb.Evasive.DecisionTree
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.GroupTheory.GroupAction.Transitive
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.GroupTheory.OrderOfElement

/-!
# Illies' system of sets

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 13.1.2, pp. 231–233, Figures 13.2
and 13.3.

Illies' system consists of 56 subsets of a set with 12 elements. It contains the empty set but not
the whole set, and it is invariant under a cyclic permutation of the 12 elements, but it is not
evasive. The elements are numbered `0, …, 11` here, and `1, …, 12` in the book.

* `TopComb.DecisionTree.IsPairing`: a certificate for families that are not evasive. It is a tree of
  questions whose leaves name an element `a` that has not been asked for and does not matter: `S`
  belongs to the family if and only if `S ∪ {a}` does. The test is a computation with the members of
  the family (`TopComb.not_isEvasiveFamily_of_isPairing`).
* `TopComb.illiesSystem`: the system, with `TopComb.card_illiesSystem`,
  `TopComb.empty_mem_illiesSystem`, `TopComb.univ_notMem_illiesSystem`,
  `TopComb.smul_mem_illiesSystem` and the description by orbits `TopComb.mem_illiesSystem_iff`.
* `TopComb.illiesTree`: the strategy of Figure 13.3; `TopComb.not_isEvasiveFamily_illiesSystem`.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace TopComb

/-! ### Certificates -/

section Certificate

variable {ι : Type*} [DecidableEq ι]

/-- **Certificates.** The leaves of the tree `T` carry elements of `ι`. The condition is that on
each branch the elements of `U` are asked for at most once, that the element `a` at the leaf is
another element of `U`, and that the members of `𝒜` that agree with the replies on the branch are paired by
adding and removing `a`. -/
def DecisionTree.IsPairing : DecisionTree ι ι → Finset ι → Finset (Finset ι) → Bool
  | .answer a, U, 𝒜 => decide (a ∈ U) && decide (∀ S ∈ 𝒜, insert a S ∈ 𝒜 ∧ S.erase a ∈ 𝒜)
  | .query v no yes, U, 𝒜 => decide (v ∈ U) &&
      (no.IsPairing (U.erase v) {S ∈ 𝒜 | v ∉ S} && yes.IsPairing (U.erase v) {S ∈ 𝒜 | v ∈ S})

theorem DecisionTree.IsPairing.nonempty {T : DecisionTree ι ι} {U : Finset ι}
    {𝒜 : Finset (Finset ι)} (h : T.IsPairing U 𝒜 = true) : U.Nonempty := by
  cases T <;> simp only [IsPairing, Bool.and_eq_true, decide_eq_true_eq] at h
  exacts [⟨_, h.1⟩, ⟨_, h.1⟩]

theorem DecisionTree.IsPairing.decidedWithin {T : DecisionTree ι ι} {U Y : Finset ι}
    {𝒜 : Finset (Finset ι)} (h : T.IsPairing U 𝒜 = true) (hY : Disjoint Y U) :
    DecidedWithin askFinset {S | S ∩ U ∪ Y ∈ 𝒜} (U.card - 1) := by
  induction T generalizing U Y 𝒜 with
  | answer a =>
    simp only [IsPairing, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨haU, h⟩ := h
    have haY : a ∉ Y := fun ha => disjoint_left.1 hY ha haU
    rw [← card_erase_of_mem haU]
    refine decidedWithin_card_of_inter fun S => ?_
    change S ∩ U.erase a ∩ U ∪ Y ∈ 𝒜 ↔ S ∩ U ∪ Y ∈ 𝒜
    have e : S ∩ U.erase a ∩ U ∪ Y = (S ∩ U ∪ Y).erase a := by
      ext w
      by_cases hw : w = a <;> simp [hw, haY]
    rw [e]
    refine ⟨fun hS => ?_, fun hS => (h _ hS).2⟩
    by_cases haS : a ∈ S ∩ U ∪ Y
    · rw [← insert_erase haS]
      exact (h _ hS).1
    · rwa [erase_eq_of_notMem haS] at hS
  | query v no yes ih₀ ih₁ =>
    simp only [IsPairing, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hvU, h₀, h₁⟩ := h
    have hvY : v ∉ Y := fun hv => disjoint_left.1 hY hv hvU
    have hk : U.card - 1 = (U.erase v).card - 1 + 1 := by
      have h₂ := card_pos.2 (nonempty h₀)
      have h₃ := card_erase_of_mem hvU
      omega
    rw [hk, decidedWithin_family_succ]
    refine Or.inr ⟨v, ?_, ?_⟩
    · convert ih₀ h₀ (Y := Y) (hY.mono_right (erase_subset _ _)) using 1
      refine Set.ext fun S => ?_
      change S.erase v ∩ U ∪ Y ∈ 𝒜 ↔ S ∩ U.erase v ∪ Y ∈ {S ∈ 𝒜 | v ∉ S}
      rw [erase_inter, ← inter_erase, mem_filter]
      exact (and_iff_left (by simp [hvY])).symm
    · convert ih₁ h₁ (Y := insert v Y) ?_ using 1
      · refine Set.ext fun S => ?_
        change insert v S ∩ U ∪ Y ∈ 𝒜 ↔ S ∩ U.erase v ∪ insert v Y ∈ {S ∈ 𝒜 | v ∈ S}
        have e : insert v S ∩ U ∪ Y = S ∩ U.erase v ∪ insert v Y := by
          ext w
          by_cases hw : w = v <;> simp [hw, hvU]
        rw [e, mem_filter]
        exact (and_iff_left (by simp)).symm
      · rw [disjoint_insert_left]
        exact ⟨notMem_erase v U, hY.mono_right (erase_subset _ _)⟩

/-- A family of subsets of a finite set with a certificate is not evasive. -/
theorem not_isEvasiveFamily_of_isPairing [Fintype ι] {T : DecisionTree ι ι}
    {𝒜 : Finset (Finset ι)} (h : T.IsPairing univ 𝒜 = true) :
    ¬ IsEvasiveFamily (𝒜 : Set (Finset ι)) := by
  obtain ⟨x, -⟩ := DecisionTree.IsPairing.nonempty h
  have : Nonempty ι := ⟨x⟩
  rw [not_isEvasiveFamily_iff, Nat.card_eq_fintype_card, ← card_univ]
  convert DecisionTree.IsPairing.decidedWithin h (Y := ∅) (disjoint_empty_left _) using 1
  exact Set.ext fun S => by simp

end Certificate

/-! ### The system -/

/-- The four-element sets `{i, i + 3, i + 6, i + 9}`: the squares in Figure 13.2. -/
def illiesSquares : Finset (Finset (Fin 12)) :=
  {{0, 3, 6, 9}, {1, 4, 7, 10}, {2, 5, 8, 11}}

/-- The two-element sets `{i, i + 6}`: the diagonals in Figure 13.2. -/
def illiesDiagonals : Finset (Finset (Fin 12)) :=
  {{0, 6}, {1, 7}, {2, 8}, {3, 9}, {4, 10}, {5, 11}}

/-- The three-element sets `{i, i + 4, i + 8}`: the triangles in Figure 13.2. -/
def illiesTriangles : Finset (Finset (Fin 12)) :=
  {{0, 4, 8}, {1, 5, 9}, {2, 6, 10}, {3, 7, 11}}

/-- **Illies' system**: the subsets of the squares that are not subsets of diagonals, together with
the subsets of the triangles. -/
def illiesSystem : Finset (Finset (Fin 12)) :=
  (illiesSquares.biUnion powerset \ illiesDiagonals.biUnion powerset) ∪
    illiesTriangles.biUnion powerset

/-- The strategy of Figure 13.3. A leaf with the element `a` means: ask for all remaining elements
except `a`. -/
def illiesTree : DecisionTree (Fin 12) (Fin 12) :=
  .query 0 (.query 1 (.query 2 (.query 3 (.query 4
    (.query 8 (.query 5 (.query 11 (.query 7 (.answer 6) (.answer 10)) (.answer 7)) (.answer 9))
      (.answer 11))
    (.query 7 (.answer 8) (.answer 10)))
    (.query 6 (.answer 7) (.answer 9)))
    (.query 5 (.query 11 (.answer 6) (.answer 8)) (.answer 8)))
    (.query 4 (.query 10 (.answer 5) (.answer 7)) (.answer 7)))
    (.query 3 (.query 9 (.answer 4) (.answer 6)) (.answer 6))

/-- Illies' system has 56 members. -/
theorem card_illiesSystem : illiesSystem.card = 56 := by
  decide +kernel

theorem empty_mem_illiesSystem : ∅ ∈ illiesSystem := by
  decide +kernel

theorem univ_notMem_illiesSystem : univ ∉ illiesSystem := by
  decide +kernel

/-- **Illies' system is not evasive.** -/
theorem not_isEvasiveFamily_illiesSystem :
    ¬ IsEvasiveFamily (illiesSystem : Set (Finset (Fin 12))) :=
  not_isEvasiveFamily_of_isPairing (T := illiesTree) (by decide +kernel)

/-! ### The cyclic symmetry -/

/-- The cyclic group of order 12 that is generated by the cycle `(0 1 2 ⋯ 11)`. -/
abbrev illiesGroup : Subgroup (Equiv.Perm (Fin 12)) :=
  Subgroup.zpowers (finRotate 12)

private theorem finRotate_pow_apply (n : ℕ) (x : Fin 12) :
    (finRotate 12 ^ n) x = x + Fin.ofNat 12 n := by
  induction n with
  | zero => exact (add_zero x).symm
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply]
    ext
    simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one]
    omega

private theorem finRotate_pow_smul (n : Fin 12) (S : Finset (Fin 12)) :
    finRotate 12 ^ (n : ℕ) • S = S.image fun x => x + n := by
  refine image_congr fun x _ => ?_
  change (finRotate 12 ^ (n : ℕ)) x = x + n
  rw [finRotate_pow_apply, Fin.ofNat_val_eq_self]

/-- The cyclic group acts transitively on the 12 elements. -/
instance isPretransitive_illiesGroup : MulAction.IsPretransitive illiesGroup (Fin 12) := by
  refine (MulAction.isPretransitive_iff_base (0 : Fin 12)).2 fun x => ?_
  refine ⟨⟨finRotate 12 ^ (x : ℕ), Subgroup.npow_mem_zpowers _ _⟩, ?_⟩
  change (finRotate 12 ^ (x : ℕ)) 0 = x
  rw [finRotate_pow_apply, Fin.ofNat_val_eq_self, zero_add]

private theorem smul_mem_of_rotate {𝒞 : Finset (Finset (Fin 12))}
    (h : 𝒞.image (fun R => R.image fun x => x + 1) ⊆ 𝒞) (g : illiesGroup) {R : Finset (Fin 12)}
    (hR : R ∈ 𝒞) : g • R ∈ 𝒞 := by
  obtain ⟨g, hg⟩ := g
  obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 hg
  change finRotate 12 ^ n • R ∈ 𝒞
  clear hg
  induction n with
  | zero => rwa [pow_zero, one_smul]
  | succ n ih =>
    have h₁ : ∀ Q : Finset (Fin 12), finRotate 12 • Q = Q.image fun x => x + 1 := fun Q => by
      rw [← finRotate_pow_smul 1, show ((1 : Fin 12) : ℕ) = 1 from rfl, pow_one]
    rw [pow_succ', mul_smul, h₁]
    exact h (mem_image_of_mem _ ih)

private theorem mem_biUnion_powerset_iff {𝒞 : Finset (Finset (Fin 12))} {R₀ : Finset (Fin 12)}
    (h : 𝒞.image (fun R => R.image fun x => x + 1) ⊆ 𝒞) (h₀ : R₀ ∈ 𝒞)
    (h₁ : 𝒞 ⊆ univ.image fun n : Fin 12 => R₀.image fun x => x + n) {S : Finset (Fin 12)} :
    S ∈ 𝒞.biUnion powerset ↔ ∃ g : illiesGroup, S ⊆ g • R₀ := by
  simp only [mem_biUnion, mem_powerset]
  constructor
  · rintro ⟨R, hR, hS⟩
    obtain ⟨n, -, rfl⟩ := mem_image.1 (h₁ hR)
    refine ⟨⟨finRotate 12 ^ (n : ℕ), Subgroup.npow_mem_zpowers _ _⟩, ?_⟩
    change S ⊆ finRotate 12 ^ (n : ℕ) • R₀
    rwa [finRotate_pow_smul]
  · rintro ⟨g, hS⟩
    exact ⟨_, smul_mem_of_rotate h g h₀, hS⟩

/-- **The description of Illies' system by orbits.** Let `𝒜`, `ℬ` and `𝒞` consist of all subsets of
the sets in the orbits of `{0, 3, 6, 9}`, `{0, 6}` and `{0, 4, 8}` under the cyclic group. The
system is `(𝒜 ∖ ℬ) ∪ 𝒞`. -/
theorem mem_illiesSystem_iff {S : Finset (Fin 12)} : S ∈ illiesSystem ↔
    (∃ g : illiesGroup, S ⊆ g • ({0, 3, 6, 9} : Finset (Fin 12))) ∧
        (¬ ∃ g : illiesGroup, S ⊆ g • ({0, 6} : Finset (Fin 12))) ∨
      ∃ g : illiesGroup, S ⊆ g • ({0, 4, 8} : Finset (Fin 12)) := by
  rw [illiesSystem, mem_union, mem_sdiff,
    mem_biUnion_powerset_iff (𝒞 := illiesSquares) (R₀ := {0, 3, 6, 9}) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    mem_biUnion_powerset_iff (𝒞 := illiesDiagonals) (R₀ := {0, 6}) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    mem_biUnion_powerset_iff (𝒞 := illiesTriangles) (R₀ := {0, 4, 8}) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)]

/-- Illies' system is invariant under the cyclic group. -/
theorem smul_mem_illiesSystem (g : illiesGroup) {S : Finset (Fin 12)} (hS : S ∈ illiesSystem) :
    g • S ∈ illiesSystem := by
  have key : ∀ R : Finset (Fin 12), (∃ g' : illiesGroup, g • S ⊆ g' • R) ↔
      ∃ g' : illiesGroup, S ⊆ g' • R := fun R => by
    constructor
    · rintro ⟨g', h⟩
      refine ⟨g⁻¹ * g', ?_⟩
      rwa [mul_smul, ← smul_finset_subset_iff]
    · rintro ⟨g', h⟩
      refine ⟨g * g', ?_⟩
      rwa [mul_smul, smul_finset_subset_smul_finset_iff]
  rw [mem_illiesSystem_iff] at hS ⊢
  simpa only [key] using hS

/-- **The answer to the generalized question of Aanderaa and Rosenberg.** There is a set `ι` with 12
elements, a group that acts transitively on `ι`, and an invariant family of subsets of `ι` that
contains the empty set but not `ι` and is not evasive. For prime powers instead of 12 there is no
such family, see `TopComb.isEvasiveFamily_of_isPretransitive`. -/
theorem exists_invariant_not_isEvasiveFamily :
    ∃ (Γ : Subgroup (Equiv.Perm (Fin 12))) (𝒜 : Finset (Finset (Fin 12))),
      MulAction.IsPretransitive Γ (Fin 12) ∧ (∀ (g : Γ), ∀ S ∈ 𝒜, g • S ∈ 𝒜) ∧
        ∅ ∈ 𝒜 ∧ univ ∉ 𝒜 ∧ ¬ IsEvasiveFamily (𝒜 : Set (Finset (Fin 12))) :=
  ⟨illiesGroup, illiesSystem, inferInstance, fun g _ hS => smul_mem_illiesSystem g hS,
    empty_mem_illiesSystem, univ_notMem_illiesSystem, not_isEvasiveFamily_illiesSystem⟩

end TopComb
