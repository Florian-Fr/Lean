module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Coverings of the pairs of disjoint sets by rectangles

A set `R` of pairs of disjoint subsets of a set with `n` elements is valid if `|a ∩ b'| ≠ 1` for all
`(a, b)`, `(a', b')` in `R`. A valid set has at most `2^n` elements. As there are `3^n` pairs of
disjoint sets, at least `(3/2)^n` valid sets are needed to cover all of them. In terms of the
unique-disjointness matrix, whose entry at `(a, b)` is `1` if `|a ∩ b| = 0`, `0` if `|a ∩ b| = 1`,
and undefined otherwise, this is a lower bound for the number of rectangles without an entry `0`
that cover all entries `1`.

* `TopComb.UniqueDisjointness.IsValid.card_le`: a valid set has at most `2^n` elements.
* `TopComb.UniqueDisjointness.card_disjointPairs`: there are `3^n` pairs of disjoint sets.
* `TopComb.UniqueDisjointness.le_card_of_covering`: a covering by valid sets has at least `(3/2)^n`
  members.
* `TopComb.UniqueDisjointness.le_rectangleCoverNumber`,
  `TopComb.UniqueDisjointness.le_logb_rectangleCoverNumber`: the rectangle covering number of the
  unique-disjointness matrix is at least `(3/2)^n`, and its logarithm is at least `0.58 n`.

## References

* V. Kaibel, S. Weltge, *A Short Proof that the Extension Complexity of the Correlation Polytope
  Grows Exponentially*, arXiv:1307.3543.
-/

@[expose] public section

open Finset

namespace TopComb.UniqueDisjointness

variable {α : Type*} [DecidableEq α]

/-- **Valid sets of pairs**: `|a ∩ b'| ≠ 1` for all `(a, b)` and `(a', b')` in `R`. -/
def IsValid (R : Finset (Finset α × Finset α)) : Prop :=
  ∀ p ∈ R, ∀ q ∈ R, #(p.1 ∩ q.2) ≠ 1

theorem IsValid.mono {R R' : Finset (Finset α × Finset α)} (h : IsValid R) (hR : R' ⊆ R) :
    IsValid R' := fun p hp q hq => h p (hR hp) q (hR hq)

/-- **The bound for valid sets**, for subsets of a finite set `s`: the induction step removes an
element `x` of the ground set and divides `R` into two parts on which the removal is injective. -/
theorem IsValid.card_le_two_pow (s : Finset α) :
    ∀ R : Finset (Finset α × Finset α), IsValid R →
      (∀ p ∈ R, p.1 ⊆ s ∧ p.2 ⊆ s ∧ Disjoint p.1 p.2) → #R ≤ 2 ^ #s := by
  induction s using Finset.induction_on with
  | empty =>
    intro R _ hs
    refine card_le_one.2 fun p hp q hq => ?_
    have h1 := hs p hp
    have h2 := hs q hq
    rw [subset_empty, subset_empty] at h1 h2
    exact Prod.ext (h1.1.trans h2.1.symm) (h1.2.1.trans h2.2.1.symm)
  | @insert x s hx ih =>
    intro R hR hs
    let f : Finset α × Finset α → Finset α × Finset α := fun p => (p.1.erase x, p.2.erase x)
    let R₁ := R.filter fun p => x ∉ p.2 ∧ (x ∈ p.1 ∨ (insert x p.1, p.2) ∉ R)
    let R₂ := R.filter fun p => x ∉ p.1 ∧ (x ∈ p.2 ∨ (p.1, insert x p.2) ∉ R)
    have hfs : ∀ R' ⊆ R, ∀ p ∈ R'.image f, p.1 ⊆ s ∧ p.2 ⊆ s ∧ Disjoint p.1 p.2 := by
      intro R' hR' p hp
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      obtain ⟨h1, h2, h3⟩ := hs q (hR' hq)
      exact ⟨by rwa [← subset_insert_iff], by rwa [← subset_insert_iff],
        h3.mono (erase_subset _ _) (erase_subset _ _)⟩
    -- a set whose members agree at `x` in one coordinate is determined by its image under `f`
    have hins : ∀ {a a' : Finset α}, a.erase x = a'.erase x → x ∈ a → insert x a' = a := by
      intro a a' h ha
      rw [← insert_erase ha, h, insert_erase_eq_insert]
    have hcard₁ : #R₁ ≤ 2 ^ #s := by
      rw [← card_image_of_injOn (f := f) (s := R₁)]
      · refine ih _ ?_ (hfs _ (filter_subset _ _))
        intro p' hp' q' hq'
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hp'
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hq'
        obtain ⟨hp, -⟩ := mem_filter.1 hp
        obtain ⟨hq, hxq, -⟩ := mem_filter.1 hq
        have : p.1.erase x ∩ q.2.erase x = p.1 ∩ q.2 := by
          rw [erase_eq_of_notMem hxq, erase_inter, erase_eq_of_notMem]
          exact fun h => hxq (mem_inter.1 h).2
        exact this ▸ hR p hp q hq
      · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq h
        obtain ⟨hp, hb, hp'⟩ := mem_filter.1 (mem_coe.1 hp)
        obtain ⟨hq, hb', hq'⟩ := mem_filter.1 (mem_coe.1 hq)
        dsimp only at hb hp' hb' hq'
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        dsimp only [f] at h1 h2
        rw [erase_eq_of_notMem hb, erase_eq_of_notMem hb'] at h2
        subst h2
        by_cases ha : x ∈ a <;> by_cases ha' : x ∈ a'
        · rw [← insert_erase ha, h1, insert_erase ha']
        · exact absurd (hins h1 ha ▸ hp) (hq'.resolve_left ha')
        · exact absurd (hins h1.symm ha' ▸ hq) (hp'.resolve_left ha)
        · rw [erase_eq_of_notMem ha, erase_eq_of_notMem ha'] at h1
          rw [h1]
    have hcard₂ : #R₂ ≤ 2 ^ #s := by
      rw [← card_image_of_injOn (f := f) (s := R₂)]
      · refine ih _ ?_ (hfs _ (filter_subset _ _))
        intro p' hp' q' hq'
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hp'
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hq'
        obtain ⟨hp, hxp, -⟩ := mem_filter.1 hp
        obtain ⟨hq, -⟩ := mem_filter.1 hq
        have : p.1.erase x ∩ q.2.erase x = p.1 ∩ q.2 := by
          rw [erase_eq_of_notMem hxp, inter_erase, erase_eq_of_notMem]
          exact fun h => hxp (mem_inter.1 h).1
        exact this ▸ hR p hp q hq
      · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq h
        obtain ⟨hp, ha, hp'⟩ := mem_filter.1 (mem_coe.1 hp)
        obtain ⟨hq, ha', hq'⟩ := mem_filter.1 (mem_coe.1 hq)
        dsimp only at ha hp' ha' hq'
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        dsimp only [f] at h1 h2
        rw [erase_eq_of_notMem ha, erase_eq_of_notMem ha'] at h1
        subst h1
        by_cases hb : x ∈ b <;> by_cases hb' : x ∈ b'
        · rw [← insert_erase hb, h2, insert_erase hb']
        · exact absurd (hins h2 hb ▸ hp) (hq'.resolve_left hb')
        · exact absurd (hins h2.symm hb' ▸ hq) (hp'.resolve_left hb)
        · rw [erase_eq_of_notMem hb, erase_eq_of_notMem hb'] at h2
          rw [h2]
    have hsub : R ⊆ R₁ ∪ R₂ := by
      intro p hp
      have hd := (hs p hp).2.2
      by_cases h1 : x ∈ p.1
      · exact mem_union_left _ (mem_filter.2 ⟨hp, disjoint_left.1 hd h1, .inl h1⟩)
      by_cases h2 : x ∈ p.2
      · exact mem_union_right _ (mem_filter.2 ⟨hp, h1, .inl h2⟩)
      by_cases h3 : (insert x p.1, p.2) ∈ R
      · refine mem_union_right _ (mem_filter.2 ⟨hp, h1, .inr fun h4 => hR _ h3 _ h4 ?_⟩)
        rw [← insert_inter_distrib, disjoint_iff_inter_eq_empty.1 hd]
        rfl
      · exact mem_union_left _ (mem_filter.2 ⟨hp, h2, .inr h3⟩)
    calc #R ≤ #R₁ + #R₂ := (card_le_card hsub).trans (card_union_le _ _)
      _ ≤ 2 ^ #s + 2 ^ #s := add_le_add hcard₁ hcard₂
      _ = 2 ^ #(insert x s) := by rw [card_insert_of_notMem hx, pow_succ]; ring

variable (n : ℕ)

/-- The pairs of disjoint subsets of a set with `n` elements. -/
def disjointPairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
  univ.filter fun p => Disjoint p.1 p.2

variable {n}

@[simp] theorem mem_disjointPairs {p : Finset (Fin n) × Finset (Fin n)} :
    p ∈ disjointPairs n ↔ Disjoint p.1 p.2 := by simp [disjointPairs]

/-- **A valid set of pairs of disjoint sets has at most `2^n` elements** (the bound `ϱ(n) ≤ 2^n` in
the proof of Theorem 1 of V. Kaibel and S. Weltge, arXiv:1307.3543). -/
theorem IsValid.card_le {R : Finset (Finset (Fin n) × Finset (Fin n))} (h : IsValid R)
    (hR : R ⊆ disjointPairs n) : #R ≤ 2 ^ n := by
  simpa using h.card_le_two_pow univ R fun p hp =>
    ⟨subset_univ _, subset_univ _, mem_disjointPairs.1 (hR hp)⟩

/-- There are `3^n` pairs of disjoint subsets of a set with `n` elements. -/
theorem card_disjointPairs (n : ℕ) : #(disjointPairs n) = 3 ^ n := by
  have h1 : #(disjointPairs n) = ∑ a : Finset (Fin n), #(univ.filter fun b => Disjoint a b) := by
    rw [disjointPairs, card_filter, ← univ_product_univ, sum_product]
    exact sum_congr rfl fun a _ => (card_filter _ _).symm
  have h2 : ∀ a : Finset (Fin n), #(univ.filter fun b => Disjoint a b) = 2 ^ (n - #a) := by
    intro a
    have : (univ.filter fun b => Disjoint a b) = aᶜ.powerset := by
      ext b
      simp [subset_compl_iff_disjoint_left]
    rw [this, card_powerset, card_compl, Fintype.card_fin]
  have h3 := sum_pow_mul_eq_add_pow (1 : ℕ) 2 (univ : Finset (Fin n))
  rw [powerset_univ, card_univ, Fintype.card_fin] at h3
  rw [h1, sum_congr rfl fun a _ => h2 a]
  simpa using h3

/-- **Every covering of the pairs of disjoint sets by valid sets has at least `(3/2)^n` members**
(V. Kaibel and S. Weltge, arXiv:1307.3543, proof of Theorem 1). -/
theorem le_card_of_covering {ι : Type*} [Fintype ι]
    (R : ι → Finset (Finset (Fin n) × Finset (Fin n))) (hR : ∀ i, IsValid (R i))
    (hsub : ∀ i, R i ⊆ disjointPairs n) (hcov : ∀ p ∈ disjointPairs n, ∃ i, p ∈ R i) :
    (3 / 2 : ℝ) ^ n ≤ Fintype.card ι := by
  have h1 : 3 ^ n ≤ Fintype.card ι * 2 ^ n := by
    rw [← card_disjointPairs, ← card_univ]
    refine (card_le_card fun p hp => ?_).trans
      (card_biUnion_le_card_mul univ R _ fun i _ => (hR i).card_le (hsub i))
    obtain ⟨i, hi⟩ := hcov p hp
    exact mem_biUnion.2 ⟨i, mem_univ i, hi⟩
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact_mod_cast h1

/-! ### Rectangles in the unique-disjointness matrix -/

/-- **A covering by rectangles**: the rectangles `A i × B i` contain no pair with `|a ∩ b| = 1`, and
every pair of disjoint sets lies in one of them. -/
structure IsRectangleCovering {ι : Type*} (A B : ι → Finset (Finset (Fin n))) : Prop where
  card_ne_one : ∀ i, ∀ a ∈ A i, ∀ b ∈ B i, #(a ∩ b) ≠ 1
  covers : ∀ a b : Finset (Fin n), Disjoint a b → ∃ i, a ∈ A i ∧ b ∈ B i

/-- A covering of the entries `1` of the unique-disjointness matrix by rectangles without an entry
`0` has at least `(3/2)^n` members. -/
theorem IsRectangleCovering.le_card {ι : Type*} [Fintype ι] {A B : ι → Finset (Finset (Fin n))}
    (h : IsRectangleCovering A B) : (3 / 2 : ℝ) ^ n ≤ Fintype.card ι := by
  refine le_card_of_covering (fun i => (A i ×ˢ B i).filter fun p => Disjoint p.1 p.2)
    (fun i p hp q hq => ?_) (fun i p hp => mem_disjointPairs.2 (mem_filter.1 hp).2) fun p hp => ?_
  · exact h.card_ne_one i _ (mem_product.1 (mem_filter.1 hp).1).1 _
      (mem_product.1 (mem_filter.1 hq).1).2
  · obtain ⟨i, hi⟩ := h.covers p.1 p.2 (mem_disjointPairs.1 hp)
    exact ⟨i, mem_filter.2 ⟨mem_product.2 hi, mem_disjointPairs.1 hp⟩⟩

variable (n) in
/-- **The rectangle covering number of the unique-disjointness matrix**: the smallest number of
rectangles without an entry `0` that cover all entries `1`. -/
noncomputable def rectangleCoverNumber : ℕ :=
  sInf {k | ∃ A B : Fin k → Finset (Finset (Fin n)), IsRectangleCovering A B}

/-- The rectangle covering number is attained. -/
theorem exists_isRectangleCovering (n : ℕ) :
    ∃ A B : Fin (rectangleCoverNumber n) → Finset (Finset (Fin n)), IsRectangleCovering A B := by
  refine Nat.sInf_mem (s := {k | ∃ A B : Fin k → Finset (Finset (Fin n)), IsRectangleCovering A B})
    ⟨_, fun i => {((disjointPairs n).equivFin.symm i).1.1},
      fun i => {((disjointPairs n).equivFin.symm i).1.2}, fun i a ha b hb => ?_, fun a b h => ?_⟩
  · rw [mem_singleton.1 ha, mem_singleton.1 hb, disjoint_iff_inter_eq_empty.1
      (mem_disjointPairs.1 ((disjointPairs n).equivFin.symm i).2)]
    simp
  · refine ⟨(disjointPairs n).equivFin ⟨(a, b), mem_disjointPairs.2 h⟩, ?_⟩
    simp

/-- **The rectangle covering number of the unique-disjointness matrix is at least `1.5^n`**
(V. Kaibel and S. Weltge, arXiv:1307.3543, abstract and Section 3). -/
theorem le_rectangleCoverNumber (n : ℕ) : (3 / 2 : ℝ) ^ n ≤ rectangleCoverNumber n := by
  obtain ⟨A, B, h⟩ := exists_isRectangleCovering n
  simpa using h.le_card

/-- **The nondeterministic communication complexity of unique disjointness**: the binary logarithm
of the rectangle covering number is at least `0.58 n` (V. Kaibel and S. Weltge, arXiv:1307.3543,
abstract and Section 3). -/
theorem le_logb_rectangleCoverNumber (n : ℕ) :
    0.58 * (n : ℝ) ≤ Real.logb 2 (rectangleCoverNumber n) := by
  have h1 : (0.58 : ℝ) ≤ Real.logb 2 (3 / 2) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
    have h2 : ((2 : ℝ) ^ (0.58 : ℝ)) ^ (50 : ℕ) ≤ (3 / 2) ^ (50 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h2
  calc 0.58 * (n : ℝ) ≤ Real.logb 2 (3 / 2) * n := by gcongr
    _ = Real.logb 2 ((3 / 2) ^ n) := by rw [Real.logb_pow, mul_comm]
    _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by positivity) (le_rectangleCoverNumber n)

end TopComb.UniqueDisjointness
