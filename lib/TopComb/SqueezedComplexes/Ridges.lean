module

public import Mathlib.Data.Finset.Max
public import TopComb.SqueezedComplexes.Tuples

/-!
# Two unions of pairs with a common ridge

Let `a : Fin t → ℕ` be a tuple with differences at least two. The set `facet a` is the union of the
pairs `{a i, a i + 1}`.

* `TopComb.Squeezed.eq_or_eq_pushRight`, `TopComb.Squeezed.eq_or_eq_pushLeft`: **if one element is
  removed from `facet a`, the resulting set is contained in exactly one other union of pairs.** For
  the element `a i` this is `facet (pushRight a i)`, and for `a i + 1` it is `facet (pushLeft a i)`.
* `TopComb.Squeezed.exists_pushLeft_pushRight`, `TopComb.Squeezed.exists_pushRight_pushLeft`: the
  relation between the two kinds of ridges. The ridge `facet a ∖ {a i}` of `facet a` is the ridge
  `facet b ∖ {b j + 1}` of `b = pushRight a i` for an index `j ≥ i`.

## References

* C. W. Lee, *Kalai's squeezed spheres are shellable*, Discrete Comput. Geom. 24 (2000), 391–396.
-/

public section

open Finset

namespace TopComb.Squeezed

variable {t : ℕ} {a b : Fin t → ℕ} {i : Fin t}

/-- A union of pairs that contains `facet a` without `a i` is `facet a` or
`facet (pushRight a i)`. -/
theorem eq_or_eq_pushRight (ha : IsSpaced a) (hb : IsSpaced b) (i : Fin t)
    (h : (facet a).erase (a i) ⊆ facet b) : b = a ∨ b = pushRight a i := by
  have hR : ∀ p, a p + 1 ∈ facet b := fun p => h (mem_erase.2 ⟨fun e => by
    rcases lt_trichotomy p i with hp | rfl | hp
    · have := ha p i hp
      omega
    · omega
    · have := ha i p hp
      omega, right_mem_facet a p⟩)
  have hL : ∀ p, p ≠ i → a p ∈ facet b := fun p hp =>
    h (mem_erase.2 ⟨fun e => hp (ha.strictMono.injective e), left_mem_facet a p⟩)
  have h1 := le_and_le_of_forall_mem_facet (x := fun p => a p + 1)
    (fun p q hpq => Nat.add_lt_add_right (ha p q hpq) 1) hb hR
  have h2 : ∀ p < i, b p = a p := fun p hp => by
    have h3 := le_of_forall_mem_facet (x := a) hb p (fun p q _ => ha p q)
      fun q hq => hL q (hq.trans_lt hp).ne
    have h4 := h1 p
    omega
  -- an element above `i` whose left element is given by a smaller pair
  have h3 : ∀ p, i < p → b p ≠ a p → ∃ q, i ≤ q ∧ q < p ∧ b q + 1 = a p := fun p hp hne => by
    obtain ⟨q, hq⟩ := mem_facet.1 (hL p hp.ne')
    have h4 := h1 p
    have h5 := h1 q
    have h6 : q < p := hb.strictMono.lt_iff_lt.1 (by omega)
    refine ⟨q, not_lt.1 fun h7 => ?_, h6, ?_⟩
    · have h8 := h2 q h7
      have := ha q p h6
      omega
    · have := ha q p h6
      omega
  have h4 := h1 i
  rcases (show b i = a i ∨ b i = a i + 1 by omega) with h5 | h5
  · left
    funext p
    rcases lt_trichotomy p i with hp | rfl | hp
    · exact h2 p hp
    · exact h5
    · induction p using WellFoundedLT.induction with
      | ind p ih =>
        by_contra hne
        obtain ⟨q, h6, h7, h8⟩ := h3 p hp hne
        have h9 : b q = a q := by
          rcases h6.eq_or_lt with rfl | h6
          · exact h5
          · exact ih q h7 h6
        have := ha q p h7
        omega
  · right
    -- the pairs that are not adjacent to the pair `i`
    have hnr : ∀ p, i < p → a p ≠ a i + 2 * (p - i : ℕ) → b p = a p := fun p hp hr => by
      induction p using WellFoundedLT.induction with
      | ind p ih =>
        by_contra hne
        obtain ⟨q, h6, h7, h8⟩ := h3 p hp hne
        have h9 := Fin.lt_def.1 h7
        have h10 := Fin.le_def.1 h6
        have h11 := ha.add_le hp.le
        have h12 := h1 q
        by_cases hq : a q = a i + 2 * (q - i : ℕ)
        · omega
        · have h13 := ih q h7 (h6.lt_of_ne fun e => hq (by rw [← e]; omega)) hq
          have := ha q p h7
          omega
    funext p
    rcases lt_trichotomy p i with hp | rfl | hp
    · rw [h2 p hp, pushRight_of_lt a hp]
    · rw [h5, pushRight_self]
    · have h6 := ha.add_le hp.le
      have h7 := hb.add_le hp.le
      have h8 := h1 p
      have h9 := Fin.lt_def.1 hp
      rw [pushRight]
      split_ifs with hr
      · have := hr.2
        omega
      · exact hnr p hp fun e => hr ⟨hp.le, e⟩

/-- A union of pairs that contains `facet a` without `a i + 1` is `facet a` or
`facet (pushLeft a i)`. -/
theorem eq_or_eq_pushLeft (ha : IsSpaced a) (hb : IsSpaced b) (i : Fin t)
    (h : (facet a).erase (a i + 1) ⊆ facet b) : b = a ∨ b = pushLeft a i := by
  have hL : ∀ p, a p ∈ facet b := fun p => h (mem_erase.2 ⟨fun e => by
    rcases lt_trichotomy p i with hp | rfl | hp
    · have := ha p i hp
      omega
    · omega
    · have := ha i p hp
      omega, left_mem_facet a p⟩)
  have hR : ∀ p, p ≠ i → a p + 1 ∈ facet b := fun p hp =>
    h (mem_erase.2 ⟨fun e => hp (ha.strictMono.injective (Nat.succ_injective e)),
      right_mem_facet a p⟩)
  have h1 := le_and_le_of_forall_mem_facet (x := a) ha hb hL
  have h2 : ∀ p, i < p → b p = a p := fun p hp => by
    have h3 := le_add_one_of_forall_mem_facet (x := fun p => a p + 1) hb p
      (fun p q _ hpq => Nat.add_lt_add_right (ha p q hpq) 1)
      fun q hq => hR q (hp.trans_le hq).ne'
    have h4 := h1 p
    omega
  have h3 : ∀ p, p < i → b p ≠ a p → ∃ q, q ≤ i ∧ p < q ∧ b q = a p + 1 := fun p hp hne => by
    obtain ⟨q, hq⟩ := mem_facet.1 (hR p hp.ne)
    have h4 := h1 p
    have h5 := h1 q
    have h6 : p < q := hb.strictMono.lt_iff_lt.1 (by omega)
    refine ⟨q, not_lt.1 fun h7 => ?_, h6, ?_⟩
    · have h8 := h2 q h7
      have := ha p q h6
      omega
    · have := ha p q h6
      omega
  have h4 := h1 i
  rcases (show b i = a i ∨ b i + 1 = a i by omega) with h5 | h5
  · left
    funext p
    rcases lt_trichotomy i p with hp | rfl | hp
    · exact h2 p hp
    · exact h5
    · induction p using WellFoundedGT.induction with
      | ind p ih =>
        by_contra hne
        obtain ⟨q, h6, h7, h8⟩ := h3 p hp hne
        have h9 : b q = a q := by
          rcases h6.eq_or_lt with rfl | h6
          · exact h5
          · exact ih q h7 h6
        have := ha p q h7
        omega
  · right
    -- the pairs that are not adjacent to the pair `i`
    have hnr : ∀ p, p < i → a p + 2 * (i - p : ℕ) ≠ a i → b p = a p := fun p hp hr => by
      induction p using WellFoundedGT.induction with
      | ind p ih =>
        by_contra hne
        obtain ⟨q, h6, h7, h8⟩ := h3 p hp hne
        have h9 := Fin.lt_def.1 h7
        have h10 := Fin.le_def.1 h6
        have h11 := ha.add_le hp.le
        have h12 := h1 q
        by_cases hq : a q + 2 * (i - q : ℕ) = a i
        · omega
        · have h13 := ih q h7 (h6.lt_of_ne fun e => hq (by rw [e]; omega)) hq
          have := ha p q h7
          omega
    funext p
    rcases lt_trichotomy i p with hp | rfl | hp
    · rw [h2 p hp, pushLeft_of_lt a hp]
    · rw [pushLeft_self]
      omega
    · have h6 := ha.add_le hp.le
      have h7 := hb.add_le hp.le
      have h8 := h1 p
      have h9 := Fin.lt_def.1 hp
      rw [pushLeft]
      split_ifs with hr
      · have := hr.2
        omega
      · exact hnr p hp fun e => hr ⟨hp.le, e⟩

/-! ### The two descriptions of a ridge -/

/-- The ridge `facet a ∖ {a i}` is the ridge `facet b ∖ {b j + 1}` of `b = pushRight a i`, for the
index `j ≥ i` of the last pair that is moved. -/
theorem exists_pushLeft_pushRight (ha : IsSpaced a) (i : Fin t) :
    ∃ j, i ≤ j ∧ pushLeft (pushRight a i) j = a ∧
      (facet (pushRight a i)).erase (pushRight a i j + 1) = (facet a).erase (a i) := by
  let S := univ.filter fun p => i ≤ p ∧ a p = a i + 2 * (p - i : ℕ)
  have hiS : i ∈ S := by simp [S]
  obtain ⟨j, hj, hmax⟩ := S.exists_max_image id ⟨i, hiS⟩
  obtain ⟨-, hij, hj⟩ := mem_filter.1 hj
  have hmax' : ∀ p, j < p → pushRight a i p = a p := fun p hp => ite_eq_right fun h =>
    (hmax p (mem_filter.2 ⟨mem_univ _, h⟩)).not_gt hp
  have hij' := Fin.le_def.1 hij
  have hrun : ∀ p, i ≤ p → p ≤ j → a p = a i + 2 * (p - i : ℕ) := fun p h1 h2 => by
    have := ha.add_le h1
    have := ha.add_le h2
    have := Fin.le_def.1 h1
    have := Fin.le_def.1 h2
    omega
  have hb := ha.pushRight i
  have hbj : pushRight a i j = a j + 1 := ite_eq_left ⟨hij, hj⟩
  refine ⟨j, hij, ?_, ?_⟩
  · funext p
    rcases lt_or_ge j p with hp | hp
    · rw [pushLeft_of_lt _ hp, hmax' p hp]
    · have h2 := Fin.le_def.1 hp
      rcases lt_or_ge p i with h1 | h1
      · rw [pushLeft, ite_eq_right, pushRight_of_lt a h1]
        rintro ⟨-, h3⟩
        rw [pushRight_of_lt a h1, hbj] at h3
        have := ha.add_le hp
        omega
      · have h3 := hrun p h1 hp
        have h4 : pushRight a i p = a p + 1 := ite_eq_left ⟨h1, h3⟩
        have h5 := Fin.le_def.1 h1
        rw [pushLeft, h4, hbj, ite_eq_left ⟨hp, by omega⟩]
        omega
  · refine (eq_of_subset_of_card_le (fun x hx => mem_erase.2 ⟨fun e => ?_,
      erase_subset_facet_pushRight ha i hx⟩) ?_).symm
    · rw [hbj] at e
      obtain ⟨p, hp⟩ := mem_facet.1 (mem_erase.1 hx).2
      rcases lt_trichotomy p j with h1 | rfl | h1
      · have := ha p j h1
        omega
      · omega
      · have h2 := ha j p h1
        have h3 := hmax' p h1
        have h4 := hb j p h1
        omega
    · rw [card_erase_of_mem (right_mem_facet _ j), card_erase_of_mem (left_mem_facet a i),
        hb.card_facet, ha.card_facet]

/-- The ridge `facet a ∖ {a i + 1}` is the ridge `facet b ∖ {b j}` of `b = pushLeft a i`, for the
index `j ≤ i` of the first pair that is moved. -/
theorem exists_pushRight_pushLeft (ha : IsSpaced a) (h1 : ∀ i, 1 ≤ a i) (i : Fin t) :
    ∃ j, j ≤ i ∧ pushRight (pushLeft a i) j = a ∧
      (facet (pushLeft a i)).erase (pushLeft a i j) = (facet a).erase (a i + 1) := by
  let S := univ.filter fun p => p ≤ i ∧ a p + 2 * (i - p : ℕ) = a i
  have hiS : i ∈ S := by simp [S]
  obtain ⟨j, hj, hmin⟩ := S.exists_min_image id ⟨i, hiS⟩
  obtain ⟨-, hij, hj⟩ := mem_filter.1 hj
  have hmin' : ∀ p, p < j → pushLeft a i p = a p := fun p hp => ite_eq_right fun h =>
    (hmin p (mem_filter.2 ⟨mem_univ _, h⟩)).not_gt hp
  have hij' := Fin.le_def.1 hij
  have hrun : ∀ p, j ≤ p → p ≤ i → a p + 2 * (i - p : ℕ) = a i := fun p h1 h2 => by
    have := ha.add_le h1
    have := ha.add_le h2
    have := Fin.le_def.1 h1
    have := Fin.le_def.1 h2
    omega
  have hb := ha.pushLeft h1 i
  have hbj : pushLeft a i j = a j - 1 := ite_eq_left ⟨hij, hj⟩
  have hj1 := h1 j
  refine ⟨j, hij, ?_, ?_⟩
  · funext p
    rcases lt_or_ge p j with hp | hp
    · rw [pushRight_of_lt _ hp, hmin' p hp]
    · have h2 := Fin.le_def.1 hp
      have hp1 := h1 p
      rcases lt_or_ge i p with h3 | h3
      · rw [pushRight, ite_eq_right, pushLeft_of_lt a h3]
        rintro ⟨-, h4⟩
        rw [pushLeft_of_lt a h3, hbj] at h4
        have := ha.add_le hp
        omega
      · have h4 := hrun p hp h3
        have h5 : pushLeft a i p = a p - 1 := ite_eq_left ⟨h3, h4⟩
        have h6 := Fin.le_def.1 h3
        rw [pushRight, h5, hbj, ite_eq_left ⟨hp, by omega⟩]
        omega
  · refine (eq_of_subset_of_card_le (fun x hx => mem_erase.2 ⟨fun e => ?_,
      erase_subset_facet_pushLeft ha h1 i hx⟩) ?_).symm
    · rw [hbj] at e
      obtain ⟨p, hp⟩ := mem_facet.1 (mem_erase.1 hx).2
      rcases lt_trichotomy p j with h2 | rfl | h2
      · have := ha p j h2
        have h3 := hmin' p h2
        have h4 := hb p j h2
        omega
      · omega
      · have := ha j p h2
        omega
    · rw [card_erase_of_mem (left_mem_facet _ j), card_erase_of_mem (right_mem_facet a i),
        hb.card_facet, ha.card_facet]

end TopComb.Squeezed
