module

public import TopComb.BierSymmetry.CentralSymmetry
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Polytopal Bier spheres from the parity of three elements

Let `a`, `b`, `c` be distinct elements of a set with `n` elements. The complex
`TopComb.BierSymmetry.parityComplex a b c` consists of the sets with fewer than `n / 2` elements and
of the sets with `n / 2` elements that contain an odd number of the elements `a`, `b`, `c`. It
contains exactly one set of each complementary pair.

Its Bier sphere is the boundary of a simplicial polytope. The polytope is described by its polar
dual: the vectors `z` with `9 ∑ z i + z a + z b + z c = 0` such that

* `|z a| ≤ 1 + z c / 4`, `|z b| ≤ 1 + z c / 4` and `|z c| ≤ 1 - (z a + z b) / 4`,
* `|z i| ≤ 1` for the other indices.

If only the inequalities with prescribed signs are considered and replaced by equations, there is
one vector `z`, and the sign of `9 ∑ z i + z a + z b + z c` at this vector tells if the set of the
indices with positive sign is in the complex.

## Main results

* `TopComb.BierSymmetry.parityComplex_selfDual`: the complex is equal to its Alexander dual.
* `TopComb.BierSymmetry.isPolarSupport_parityPoint`,
  `TopComb.BierSymmetry.isPolytopal_parityComplex`:
  **the Bier sphere is polytopal**.

## References

* T. Holleben, Y. Yang, *Polytopal Bier spheres and nonrealizable central symmetries*,
  arXiv:2608.07233.
-/

@[expose] public section

open Finset Module PreAbstractSimplicialComplex TauCeti.SetLike TauCeti.PreAbstractSimplicialComplex

namespace TopComb.BierSymmetry

open Bier

/-- Linear forms on a finite-dimensional space `M`, seen as points of its dual, support `K`, if the
conditions hold for the vectors in `M`. -/
theorem isPolarSupport_of_forms {V : Type*} {K : PreAbstractSimplicialComplex V} {M : Type*}
    [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M] {l : V → Dual ℝ M}
    (h₁ : ∀ z, (∀ v ∈ K.vertices, l v z ≤ 0) → ∀ v ∈ K.vertices, l v z = 0)
    (h₂ : ∀ z, (∀ v ∈ K.vertices, l v z ≤ 1) → ∀ σ : Finset V, σ.Nonempty →
      (∀ v ∈ σ, v ∈ K.vertices ∧ l v z = 1) → σ ∈ K)
    (h₃ : ∀ σ ∈ K, ∃ z, (∀ v ∈ σ, l v z = 1) ∧ ∀ v ∈ K.vertices, v ∉ σ → l v z < 1) :
    IsPolarSupport K l := by
  have e : ∀ (g : Dual ℝ (Dual ℝ M)) v, g (l v) = l v ((evalEquiv ℝ M).symm g) := fun g v =>
    (apply_evalEquiv_symm_apply ℝ M (l v) g).symm
  refine ⟨fun g => ?_, fun g => ?_, fun σ hσ => ?_⟩
  · simpa only [e] using h₁ ((evalEquiv ℝ M).symm g)
  · simpa only [e] using h₂ ((evalEquiv ℝ M).symm g)
  · obtain ⟨z, hz⟩ := h₃ σ hσ
    exact ⟨evalEquiv ℝ M z, hz⟩

variable {α : Type*} [Fintype α] [DecidableEq α] {a b c : α}

/-- The sets with fewer than `n / 2` elements, and the sets with `n / 2` elements that contain an
odd number of the elements `a`, `b`, `c`. -/
def parityComplex (a b c : α) : Set (Finset α) :=
  {A | 2 * A.card < Fintype.card α ∨ 2 * A.card = Fintype.card α ∧ Odd (A ∩ {a, b, c}).card}

theorem mem_parityComplex {A : Finset α} : A ∈ parityComplex a b c ↔
    2 * A.card < Fintype.card α ∨ 2 * A.card = Fintype.card α ∧ Odd (A ∩ {a, b, c}).card := Iff.rfl

theorem isLowerSet_parityComplex : IsLowerSet (parityComplex a b c) := by
  intro A B hBA hA
  rcases eq_or_ne B A with rfl | hne
  · exact hA
  · have := card_lt_card (hBA.lt_of_ne hne)
    exact .inl (by rcases hA with h | h <;> omega)

theorem card_inter_add_card_compl_inter (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (A : Finset α) :
    (A ∩ {a, b, c}).card + (Aᶜ ∩ {a, b, c}).card = 3 := by
  have h₃ : ({a, b, c} : Finset α).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  rw [← h₃, ← card_union_of_disjoint, ← union_inter_distrib_right, union_compl, univ_inter]
  exact (disjoint_compl_right (a := A)).mono inter_subset_left inter_subset_left

/-- **The complex is self-dual.** It contains exactly one set of each complementary pair. -/
theorem parityComplex_selfDual (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (A : Finset α) :
    A ∈ parityComplex a b c ↔ Aᶜ ∉ parityComplex a b c := by
  have h₁ := card_inter_add_card_compl_inter hab hac hbc A
  have h₂ := card_add_card_compl A
  simp only [mem_parityComplex, Nat.odd_iff]
  omega

/-- The sets with fewer than `n / 2` elements are faces. -/
theorem mem_parityComplex_of_card_lt {A : Finset α} (h : 2 * A.card < Fintype.card α) :
    A ∈ parityComplex a b c := .inl h

/-! ### The linear forms -/

/-- The coordinate `z i` as a linear form. -/
abbrev coordForm (i : α) : Dual ℝ (α → ℝ) := LinearMap.proj i

/-- The linear form `9 ∑ i, z i + z a + z b + z c`. -/
def parityTotal (a b c : α) : Dual ℝ (α → ℝ) :=
  (9 : ℝ) • ∑ i, coordForm i + coordForm a + coordForm b + coordForm c

/-- The deviation of the upper bound for `|z i|` from one: `z c / 4` for `i = a, b`, and
`-(z a + z b) / 4` for `i = c`. -/
noncomputable def parityBound (a b c i : α) : Dual ℝ (α → ℝ) :=
  if i = c then (-1 / 4 : ℝ) • (coordForm a + coordForm b)
  else if i = a ∨ i = b then (1 / 4 : ℝ) • coordForm c else 0

/-- The linear forms that are bounded by one: `± z i` minus the deviation. -/
noncomputable def parityForm (a b c : α) : α ⊕ α → Dual ℝ (α → ℝ)
  | .inl i => coordForm i - parityBound a b c i
  | .inr i => -coordForm i - parityBound a b c i

omit [DecidableEq α] in
theorem parityTotal_apply (z : α → ℝ) :
    parityTotal a b c z = 9 * ∑ i, z i + z a + z b + z c := by
  simp [parityTotal]

/-- The points in the dual of the hyperplane. -/
noncomputable def parityPoint (a b c : α) (v : α ⊕ α) :
    Dual ℝ (LinearMap.ker (parityTotal a b c)) :=
  (parityForm a b c v).domRestrict _

section Vectors

omit [Fintype α]

theorem parityBound_left (hac : a ≠ c) (z : α → ℝ) : parityBound a b c a z = z c / 4 := by
  simp [parityBound, hac]
  ring

theorem parityBound_middle (hbc : b ≠ c) (z : α → ℝ) : parityBound a b c b z = z c / 4 := by
  simp [parityBound, hbc]
  ring

theorem parityBound_right (z : α → ℝ) : parityBound a b c c z = -(z a + z b) / 4 := by
  simp [parityBound]
  ring

theorem parityBound_of_notMem {i : α} (hi : i ∉ ({a, b, c} : Finset α)) (z : α → ℝ) :
    parityBound a b c i z = 0 := by
  simp only [mem_insert, mem_singleton, not_or] at hi
  simp [parityBound, hi]

/-- The sign of `i` for the set `A`. -/
def sgn (A : Finset α) (i : α) : ℝ := if i ∈ A then 1 else -1

theorem sgn_of_mem {A : Finset α} {i : α} (h : i ∈ A) : sgn A i = 1 := ite_eq_left h

theorem sgn_of_notMem {A : Finset α} {i : α} (h : i ∉ A) : sgn A i = -1 := ite_eq_right h

/-- The value at `c` of the vector with prescribed signs. -/
noncomputable def parityHeight (a b c : α) (A : Finset α) : ℝ :=
  sgn A c * (1 - (sgn A a + sgn A b) / 4) / (1 + sgn A c * (sgn A a + sgn A b) / 16)

/-- The vector at which the inequality for `z i` holds with equality for all `i ∈ A`, and the
inequality for `-z i` for all `i ∉ A`. -/
noncomputable def parityVector (a b c : α) (A : Finset α) (i : α) : ℝ :=
  if i = c then parityHeight a b c A
  else if i = a ∨ i = b then sgn A i * (1 + parityHeight a b c A / 4) else sgn A i

theorem parityVector_spec (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (A : Finset α) (i : α) :
    sgn A i * parityVector a b c A i - parityBound a b c i (parityVector a b c A) = 1 ∧
      -(sgn A i * parityVector a b c A i) - parityBound a b c i (parityVector a b c A) < 1 := by
  have hva : parityVector a b c A a = sgn A a * (1 + parityHeight a b c A / 4) := by
    simp [parityVector, hac]
  have hvb : parityVector a b c A b = sgn A b * (1 + parityHeight a b c A / 4) := by
    simp [parityVector, hbc]
  have hvc : parityVector a b c A c = parityHeight a b c A := by simp [parityVector]
  by_cases hi : i ∈ ({a, b, c} : Finset α)
  · simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · rw [parityBound_left hac, hva, hvc, parityHeight]
      by_cases h₁ : i ∈ A <;> by_cases h₂ : b ∈ A <;> by_cases h₃ : c ∈ A <;>
        norm_num [sgn, h₁, h₂, h₃]
    · rw [parityBound_middle hbc, hvb, hvc, parityHeight]
      by_cases h₁ : a ∈ A <;> by_cases h₂ : i ∈ A <;> by_cases h₃ : c ∈ A <;>
        norm_num [sgn, h₁, h₂, h₃]
    · rw [parityBound_right, hva, hvb, hvc, parityHeight]
      by_cases h₁ : a ∈ A <;> by_cases h₂ : b ∈ A <;> by_cases h₃ : i ∈ A <;>
        norm_num [sgn, h₁, h₂, h₃]
  · rw [parityBound_of_notMem hi]
    have hi' := hi
    simp only [mem_insert, mem_singleton, not_or] at hi'
    have : parityVector a b c A i = sgn A i := by simp [parityVector, hi']
    rw [this]
    by_cases h₁ : i ∈ A <;> norm_num [sgn, h₁]

theorem odd_card_inter_iff (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (A : Finset α) :
    Odd (A ∩ {a, b, c}).card ↔ sgn A a * sgn A b * sgn A c = 1 := by
  have h : ∀ s : Finset α, A ∩ s = s.filter (· ∈ A) := fun s => by ext; simp [and_comm]
  rw [h]
  by_cases h₁ : a ∈ A <;> by_cases h₂ : b ∈ A <;> by_cases h₃ : c ∈ A <;>
    norm_num [sgn, h₁, h₂, h₃, filter_insert, filter_singleton, hab, hac, hbc, Nat.odd_iff]

end Vectors

/-- The sum over the elements other than `a`, `b`, `c`. -/
theorem sum_eq_sum_compl_add (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (z : α → ℝ) :
    ∑ i, z i = ∑ i ∈ ({a, b, c} : Finset α)ᶜ, z i + (z a + z b + z c) := by
  rw [← sum_compl_add_sum ({a, b, c} : Finset α), sum_insert (by simp [hab, hac]), sum_pair hbc,
    add_assoc]

theorem sum_sgn (A : Finset α) : ∑ i, sgn A i = 2 * A.card - Fintype.card α := by
  have h : ∀ i, sgn A i = 2 * (if i ∈ A then 1 else 0) - 1 := fun i => by
    by_cases hi : i ∈ A <;> norm_num [sgn, hi]
  simp only [h, sum_sub_distrib, ← mul_sum]
  simp

/-- The value of the total at the vector with prescribed signs. -/
theorem parityTotal_parityVector (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (A : Finset α) :
    parityTotal a b c (parityVector a b c A) = 9 * (2 * A.card - Fintype.card α) +
      (10 * ((sgn A a + sgn A b) * (1 + parityHeight a b c A / 4) + parityHeight a b c A) -
        9 * (sgn A a + sgn A b + sgn A c)) := by
  have h₁ : ∑ i ∈ ({a, b, c} : Finset α)ᶜ, parityVector a b c A i =
      ∑ i ∈ ({a, b, c} : Finset α)ᶜ, sgn A i := sum_congr rfl fun i hi => by
    simp only [mem_compl, mem_insert, mem_singleton, not_or] at hi
    simp [parityVector, hi]
  have h₂ := sum_eq_sum_compl_add hab hac hbc (sgn A)
  rw [parityTotal_apply, sum_eq_sum_compl_add hab hac hbc, h₁, ← sum_sgn, h₂]
  simp only [parityVector, hac, hbc, ite_true, ite_false, true_or, or_true]
  ring

/-- **The sign of the total** at the vector with prescribed signs decides if the set is a face. -/
theorem parityTotal_neg (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {A : Finset α}
    (hA : A ∈ parityComplex a b c) : parityTotal a b c (parityVector a b c A) < 0 := by
  rw [parityTotal_parityVector hab hac hbc, parityHeight]
  rcases hA with hA | ⟨hA, ho⟩
  · have h₁ : (2 * A.card : ℝ) + 1 ≤ Fintype.card α := by exact_mod_cast hA
    by_cases h₁ : a ∈ A <;> by_cases h₂ : b ∈ A <;> by_cases h₃ : c ∈ A <;>
      norm_num [sgn, h₁, h₂, h₃] <;> linarith
  · have h₁ : (2 * A.card : ℝ) = Fintype.card α := by exact_mod_cast hA
    rw [odd_card_inter_iff hab hac hbc] at ho
    revert ho
    by_cases h₁ : a ∈ A <;> by_cases h₂ : b ∈ A <;> by_cases h₃ : c ∈ A <;>
      norm_num [sgn, h₁, h₂, h₃] <;> linarith

theorem parityTotal_pos (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {A : Finset α}
    (hA : A ∉ parityComplex a b c) : 0 < parityTotal a b c (parityVector a b c A) := by
  rw [parityTotal_parityVector hab hac hbc, parityHeight]
  rw [mem_parityComplex, not_or, not_and, odd_card_inter_iff hab hac hbc] at hA
  obtain ⟨hA, ho⟩ := hA
  rcases (not_lt.mp hA).eq_or_lt with hA | hA
  · have h₁ : (2 * A.card : ℝ) = Fintype.card α := by exact_mod_cast hA.symm
    have ho := ho hA.symm
    revert ho
    by_cases h₁ : a ∈ A <;> by_cases h₂ : b ∈ A <;> by_cases h₃ : c ∈ A <;>
      norm_num [sgn, h₁, h₂, h₃] <;> linarith
  · have h₁ : (Fintype.card α : ℝ) + 1 ≤ 2 * A.card := by exact_mod_cast hA
    by_cases h₁ : a ∈ A <;> by_cases h₂ : b ∈ A <;> by_cases h₃ : c ∈ A <;>
      norm_num [sgn, h₁, h₂, h₃] <;> linarith

/-! ### The inequalities -/

omit [Fintype α] in
/-- The inequalities for a vector `z`, in coordinates. -/
theorem parityForm_le_iff (hac : a ≠ c) (hbc : b ≠ c) {z : α → ℝ} {r : ℝ}
    (h : ∀ v, parityForm a b c v z ≤ r) :
    (z a - z c / 4 ≤ r ∧ -z a - z c / 4 ≤ r) ∧ (z b - z c / 4 ≤ r ∧ -z b - z c / 4 ≤ r) ∧
      (z c + (z a + z b) / 4 ≤ r ∧ -z c + (z a + z b) / 4 ≤ r) ∧
        ∀ i ∉ ({a, b, c} : Finset α), z i ≤ r ∧ -z i ≤ r := by
  have hl : ∀ i, z i - parityBound a b c i z ≤ r := fun i => h (.inl i)
  have hr : ∀ i, -z i - parityBound a b c i z ≤ r := fun i => h (.inr i)
  have a₁ := hl a
  have a₂ := hr a
  have b₁ := hl b
  have b₂ := hr b
  have c₁ := hl c
  have c₂ := hr c
  rw [parityBound_left hac] at a₁ a₂
  rw [parityBound_middle hbc] at b₁ b₂
  rw [parityBound_right] at c₁ c₂
  refine ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨by linarith, by linarith⟩, fun i hi => ⟨?_, ?_⟩⟩
  · simpa [parityBound_of_notMem hi] using hl i
  · simpa [parityBound_of_notMem hi] using hr i

/-- If the inequalities hold and the upper bounds are attained for all `i ∈ A`, then `A` is a face,
if the total is not positive. -/
theorem mem_parityComplex_of_tight (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {z : α → ℝ}
    (h : ∀ v, parityForm a b c v z ≤ 1) (hz : parityTotal a b c z ≤ 0) {A : Finset α}
    (hA : ∀ i ∈ A, parityForm a b c (.inl i) z = 1) : A ∈ parityComplex a b c := by
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩, hi⟩ := parityForm_le_iff hac hbc h
  have hA' : ∀ i ∈ A, z i - parityBound a b c i z = 1 := hA
  have ha := hA' a
  have hb := hA' b
  have hc := hA' c
  rw [parityBound_left hac] at ha
  rw [parityBound_middle hbc] at hb
  rw [parityBound_right] at hc
  have h₁ : ∑ i ∈ ({a, b, c} : Finset α)ᶜ, sgn A i ≤ ∑ i ∈ ({a, b, c} : Finset α)ᶜ, z i := by
    refine sum_le_sum fun i hiT => ?_
    rw [mem_compl] at hiT
    by_cases hiA : i ∈ A
    · have := hA' i hiA
      rw [parityBound_of_notMem hiT, sub_zero] at this
      rw [sgn_of_mem hiA, this]
    · rw [sgn_of_notMem hiA]
      linarith [(hi i hiT).2]
  have h₂ := sum_eq_sum_compl_add hab hac hbc (sgn A)
  rw [sum_sgn] at h₂
  rw [parityTotal_apply, sum_eq_sum_compl_add hab hac hbc] at hz
  generalize ∑ i ∈ ({a, b, c} : Finset α)ᶜ, sgn A i = s₁ at h₁ h₂
  generalize ∑ i ∈ ({a, b, c} : Finset α)ᶜ, z i = s₂ at h₁ hz
  by_contra hcon
  rw [mem_parityComplex, not_or, not_and, odd_card_inter_iff hab hac hbc] at hcon
  obtain ⟨hlt, ho⟩ := hcon
  rcases (not_lt.mp hlt).eq_or_lt with hlt | hlt
  · have h₃ : (2 * A.card : ℝ) = Fintype.card α := by exact_mod_cast hlt.symm
    have ho := ho hlt.symm
    revert ho h₂
    by_cases h₁ : a ∈ A <;> by_cases h₂ : b ∈ A <;> by_cases h₃ : c ∈ A <;>
      norm_num [sgn, h₁, h₂, h₃] <;> simp only [h₁, h₂, h₃, true_implies] at ha hb hc <;>
      intro h₂ <;> linarith
  · have h₃ : (Fintype.card α : ℝ) + 1 ≤ 2 * A.card := by exact_mod_cast hlt
    revert h₂
    by_cases h₁ : a ∈ A <;> by_cases h₂ : b ∈ A <;> by_cases h₃ : c ∈ A <;>
      norm_num [sgn, h₁, h₂, h₃] <;> simp only [h₁, h₂, h₃, true_implies] at ha hb hc <;>
      intro h₂ <;> linarith

/-- If the inequalities hold and the lower bounds are attained for all `i ∈ A`, then `A` is a face,
if the total is not negative. -/
theorem mem_parityComplex_of_tight_neg (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {z : α → ℝ}
    (h : ∀ v, parityForm a b c v z ≤ 1) (hz : 0 ≤ parityTotal a b c z) {A : Finset α}
    (hA : ∀ i ∈ A, parityForm a b c (.inr i) z = 1) : A ∈ parityComplex a b c := by
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩, hi⟩ := parityForm_le_iff hac hbc h
  have hA' : ∀ i ∈ A, -z i - parityBound a b c i z = 1 := hA
  have ha := hA' a
  have hb := hA' b
  have hc := hA' c
  rw [parityBound_left hac] at ha
  rw [parityBound_middle hbc] at hb
  rw [parityBound_right] at hc
  have h₁ : ∑ i ∈ ({a, b, c} : Finset α)ᶜ, sgn A i ≤ ∑ i ∈ ({a, b, c} : Finset α)ᶜ, -z i := by
    refine sum_le_sum fun i hiT => ?_
    rw [mem_compl] at hiT
    by_cases hiA : i ∈ A
    · have := hA' i hiA
      rw [parityBound_of_notMem hiT, sub_zero] at this
      rw [sgn_of_mem hiA, this]
    · rw [sgn_of_notMem hiA]
      linarith [(hi i hiT).1]
  have h₂ := sum_eq_sum_compl_add hab hac hbc (sgn A)
  rw [sum_sgn] at h₂
  rw [sum_neg_distrib] at h₁
  rw [parityTotal_apply, sum_eq_sum_compl_add hab hac hbc] at hz
  generalize ∑ i ∈ ({a, b, c} : Finset α)ᶜ, sgn A i = s₁ at h₁ h₂
  generalize ∑ i ∈ ({a, b, c} : Finset α)ᶜ, z i = s₂ at h₁ hz
  by_contra hcon
  rw [mem_parityComplex, not_or, not_and, odd_card_inter_iff hab hac hbc] at hcon
  obtain ⟨hlt, ho⟩ := hcon
  rcases (not_lt.mp hlt).eq_or_lt with hlt | hlt
  · have h₃ : (2 * A.card : ℝ) = Fintype.card α := by exact_mod_cast hlt.symm
    have ho := ho hlt.symm
    revert ho h₂
    by_cases h₁ : a ∈ A <;> by_cases h₂ : b ∈ A <;> by_cases h₃ : c ∈ A <;>
      norm_num [sgn, h₁, h₂, h₃] <;> simp only [h₁, h₂, h₃, true_implies] at ha hb hc <;>
      intro h₂ <;> linarith
  · have h₃ : (Fintype.card α : ℝ) + 1 ≤ 2 * A.card := by exact_mod_cast hlt
    revert h₂
    by_cases h₁ : a ∈ A <;> by_cases h₂ : b ∈ A <;> by_cases h₃ : c ∈ A <;>
      norm_num [sgn, h₁, h₂, h₃] <;> simp only [h₁, h₂, h₃, true_implies] at ha hb hc <;>
      intro h₂ <;> linarith

omit [Fintype α] in
/-- If the inequalities hold, `z i` and `-z i` do not both attain the bound. -/
theorem not_both_tight (hac : a ≠ c) (hbc : b ≠ c) {z : α → ℝ}
    (h : ∀ v, parityForm a b c v z ≤ 1) {i : α} (h₁ : parityForm a b c (.inl i) z = 1)
    (h₂ : parityForm a b c (.inr i) z = 1) : False := by
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩, hi⟩ := parityForm_le_iff hac hbc h
  replace h₁ : z i - parityBound a b c i z = 1 := h₁
  replace h₂ : -z i - parityBound a b c i z = 1 := h₂
  by_cases hiT : i ∈ ({a, b, c} : Finset α)
  · simp only [mem_insert, mem_singleton] at hiT
    rcases hiT with rfl | rfl | rfl
    · rw [parityBound_left hac] at h₁ h₂
      linarith
    · rw [parityBound_middle hbc] at h₁ h₂
      linarith
    · rw [parityBound_right] at h₁ h₂
      linarith
  · rw [parityBound_of_notMem hiT] at h₁ h₂
    linarith

/-- **The faces of the polytope.** The linear forms, restricted to the hyperplane, support the Bier
sphere of the complex. -/
theorem isPolarSupport_parityPoint (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsing : ∀ i, {i} ∈ parityComplex a b c) :
    IsPolarSupport (bierPre (parityComplex a b c) isLowerSet_parityComplex)
      (parityPoint a b c) := by
  have hsd := parityComplex_selfDual hab hac hbc
  have hv := vertices_bierPre_eq_univ (hΔ := isLowerSet_parityComplex) hsd hsing
  refine isPolarSupport_of_forms ?_ ?_ ?_
  · intro ⟨z, _⟩ h v _
    have h' : ∀ v, parityForm a b c v z ≤ 0 := fun v => h v (hv ▸ Set.mem_univ v)
    obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩, hi⟩ := parityForm_le_iff hac hbc h'
    have ha : z a = 0 := by linarith
    have hb : z b = 0 := by linarith
    have hc : z c = 0 := by linarith
    have hw : ∀ i, z i = 0 ∧ parityBound a b c i z = 0 := fun i => by
      by_cases hiT : i ∈ ({a, b, c} : Finset α)
      · simp only [mem_insert, mem_singleton] at hiT
        rcases hiT with rfl | rfl | rfl
        · rw [parityBound_left hac, hc]
          exact ⟨ha, by norm_num⟩
        · rw [parityBound_middle hbc, hc]
          exact ⟨hb, by norm_num⟩
        · rw [parityBound_right, ha, hb]
          exact ⟨hc, by norm_num⟩
      · exact ⟨by linarith [hi i hiT], parityBound_of_notMem hiT z⟩
    rcases v with i | i
    · change z i - parityBound a b c i z = 0
      rw [(hw i).1, (hw i).2, sub_zero]
    · change -z i - parityBound a b c i z = 0
      rw [(hw i).1, (hw i).2, neg_zero, sub_zero]
  · intro ⟨z, hz⟩ h σ hσ hσz
    have h' : ∀ v, parityForm a b c v z ≤ 1 := fun v => h v (hv ▸ Set.mem_univ v)
    have h₁ : ∀ i ∈ σ.toLeft, parityForm a b c (.inl i) z = 1 := fun i hi =>
      (hσz _ (mem_toLeft.mp hi)).2
    have h₂ : ∀ i ∈ σ.toRight, parityForm a b c (.inr i) z = 1 := fun i hi =>
      (hσz _ (mem_toRight.mp hi)).2
    have hz : parityTotal a b c z = 0 := hz
    exact mem_bierPre.mpr ⟨hσ, mem_parityComplex_of_tight hab hac hbc h' hz.le h₁,
      (hsd _).mp (mem_parityComplex_of_tight_neg hab hac hbc h' hz.ge h₂),
      disjoint_left.mpr fun i hi hi' => not_both_tight hac hbc h' (h₁ i hi) (h₂ i hi')⟩
  · intro σ hσ
    obtain ⟨-, hF, hG, hd⟩ := mem_bierPre.mp hσ
    let u₁ := parityVector a b c σ.toLeft
    let u₂ := parityVector a b c σ.toRightᶜ
    have t₁ : parityTotal a b c u₁ < 0 := parityTotal_neg hab hac hbc hF
    have t₂ : 0 < parityTotal a b c u₂ := parityTotal_pos hab hac hbc hG
    have key : ∀ A i, (i ∈ A → parityForm a b c (.inl i) (parityVector a b c A) = 1 ∧
        parityForm a b c (.inr i) (parityVector a b c A) < 1) ∧
        (i ∉ A → parityForm a b c (.inr i) (parityVector a b c A) = 1 ∧
        parityForm a b c (.inl i) (parityVector a b c A) < 1) := fun A i => by
      have := parityVector_spec hab hac hbc A i
      change (_ → parityVector a b c A i - parityBound a b c i (parityVector a b c A) = 1 ∧
        -parityVector a b c A i - parityBound a b c i (parityVector a b c A) < 1) ∧
        (_ → -parityVector a b c A i - parityBound a b c i (parityVector a b c A) = 1 ∧
        parityVector a b c A i - parityBound a b c i (parityVector a b c A) < 1)
      constructor
      · intro hi
        rwa [sgn_of_mem hi, one_mul] at this
      · intro hi
        rwa [sgn_of_notMem hi, neg_one_mul, neg_neg] at this
    let s := parityTotal a b c u₂ / (parityTotal a b c u₂ - parityTotal a b c u₁)
    let t := -parityTotal a b c u₁ / (parityTotal a b c u₂ - parityTotal a b c u₁)
    have hden : 0 < parityTotal a b c u₂ - parityTotal a b c u₁ := by linarith
    have hs : 0 < s := div_pos t₂ hden
    have ht : 0 < t := div_pos (by linarith) hden
    have hst : s + t = 1 := by
      rw [← add_div, ← sub_eq_add_neg, div_self hden.ne']
    refine ⟨⟨s • u₁ + t • u₂, ?_⟩, fun v hvσ => ?_, fun v _ hvσ => ?_⟩
    · rw [LinearMap.mem_ker, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      simp only [s, t]
      field_simp
      ring
    · change parityForm a b c v (s • u₁ + t • u₂) = 1
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rcases v with i | i
      · have hi : i ∈ σ.toLeft := mem_toLeft.mpr hvσ
        rw [((key _ i).1 hi).1, ((key _ i).1 (mem_compl.mpr (disjoint_left.mp hd hi))).1, mul_one,
          mul_one, hst]
      · have hi : i ∈ σ.toRight := mem_toRight.mpr hvσ
        rw [((key _ i).2 (disjoint_right.mp hd hi)).1,
          ((key _ i).2 (fun h => mem_compl.mp h hi)).1, mul_one, mul_one, hst]
    · change parityForm a b c v (s • u₁ + t • u₂) < 1
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hle : ∀ A, parityForm a b c v (parityVector a b c A) ≤ 1 := fun A => by
        rcases v with i | i <;> by_cases hi : i ∈ A
        · exact ((key A i).1 hi).1.le
        · exact ((key A i).2 hi).2.le
        · exact ((key A i).1 hi).2.le
        · exact ((key A i).2 hi).1.le
      have h₁ := hle σ.toLeft
      have h₂ := hle σ.toRightᶜ
      rcases v with i | i
      · have h₃ := ((key σ.toLeft i).2 (fun h => hvσ (mem_toLeft.mp h))).2
        nlinarith
      · have h₃ := ((key σ.toRightᶜ i).1
          (mem_compl.mpr fun h => hvσ (mem_toRight.mp h))).2
        nlinarith

/-- **The Bier sphere of the parity complex is polytopal**, for sets with at least three elements.
For even `n ≥ 6` it is not cs-polytopal, by
`TopComb.BierSymmetry.not_isCsPolytopal_parityComplex`. -/
theorem isPolytopal_parityComplex (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsPolytopal (bierPre (parityComplex a b c) isLowerSet_parityComplex) := by
  refine (isPolarSupport_parityPoint hab hac hbc fun i => .inl ?_).isPolytopal
  rw [card_singleton]
  have : ({a, b, c} : Finset α).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  have := card_le_univ ({a, b, c} : Finset α)
  omega

end TopComb.BierSymmetry
