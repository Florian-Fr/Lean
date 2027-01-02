module

public import Mathlib.Data.Nat.Find
public import TopComb.SqueezedComplexes.SphereOrder

/-!
# Initial sets of unions of pairs

The facets of a squeezed ball are the unions of pairs `facet a` for the tuples `a` of an initial set
`D`: if `a ∈ D`, then `D` contains all admissible tuples with smaller entries.

* `TopComb.Squeezed.IsInitialSet`: the finite initial sets.
* `TopComb.Squeezed.pushLeft_mem_iff`: if `a ∈ D`, then `pushLeft a i` belongs to `D` unless `a i`
  has the least possible value `2 * i + 1`.
* `TopComb.Squeezed.exists_left_ridge`: a union of `t - 1` pairs that is bounded by a tuple of `D`
  lies in a ridge `facet b ∖ {b j + 1}` of the boundary.

## References

* G. Kalai, *Many triangulated spheres*, Discrete Comput. Geom. 3 (1988), 1–14.
* C. W. Lee, *Kalai's squeezed spheres are shellable*, Discrete Comput. Geom. 24 (2000), 391–396.
-/

@[expose] public section

open Finset

namespace TopComb.Squeezed

variable {t : ℕ}

/-- A finite set of admissible tuples is an initial set if it contains every admissible tuple whose
entries are bounded by those of one of its members. -/
structure IsInitialSet (D : Finset (Fin t → ℕ)) : Prop where
  /-- The members are admissible. -/
  isAdmissible : ∀ a ∈ D, IsAdmissible a
  /-- Admissible tuples below a member are members. -/
  mem_of_le : ∀ a ∈ D, ∀ b, IsAdmissible b → b ≤ a → b ∈ D

variable {a b : Fin t → ℕ} {i : Fin t} {D : Finset (Fin t → ℕ)}

theorem IsAdmissible.two_mul_lt (ha : IsAdmissible a) (i : Fin t) : 2 * (i : ℕ) < a i :=
  ha.isSpaced.two_mul_lt ha.one_le i

theorem IsAdmissible.pushRight (ha : IsAdmissible a) (i : Fin t) :
    IsAdmissible (pushRight a i) :=
  ⟨ha.isSpaced.pushRight i, fun p => (ha.one_le p).trans (le_pushRight a i p)⟩

/-- If `a i` has the least possible value, then so have the entries before it. -/
theorem IsAdmissible.eq_of_le (ha : IsAdmissible a) {p : Fin t} (hp : p ≤ i)
    (hi : a i = 2 * i + 1) : a p = 2 * p + 1 := by
  have h1 := ha.isSpaced.add_le hp
  have h2 := ha.two_mul_lt p
  have h3 := Fin.le_def.1 hp
  omega

theorem IsAdmissible.pushLeft (ha : IsAdmissible a) (hi : a i ≠ 2 * i + 1) :
    IsAdmissible (pushLeft a i) := by
  refine ⟨ha.isSpaced.pushLeft ha.one_le i, fun p => ?_⟩
  have h1 := ha.one_le p
  have h2 := ha.two_mul_lt i
  rw [Squeezed.pushLeft]
  split_ifs with h
  · have h3 := h.2
    have h4 := Fin.le_def.1 h.1
    omega
  · exact h1

/-- **Pushing to the left in an initial set.** -/
theorem IsInitialSet.pushLeft_mem_iff (hD : IsInitialSet D) (ha : a ∈ D) (i : Fin t) :
    pushLeft a i ∈ D ↔ a i ≠ 2 * i + 1 := by
  refine ⟨fun h hi => ?_, fun hi => hD.mem_of_le a ha _ ((hD.isAdmissible a ha).pushLeft hi)
    (pushLeft_le a i)⟩
  have h1 := (hD.isAdmissible a ha).eq_of_le (p := ⟨0, i.pos⟩) (Fin.le_def.2 (Nat.zero_le _)) hi
  have h2 := (hD.isAdmissible _ h).one_le ⟨0, i.pos⟩
  rw [pushLeft, ite_eq_left ⟨Fin.le_def.2 (Nat.zero_le _), by rw [h1, hi]; simp only; omega⟩,
    h1] at h2
  simp at h2

theorem IsInitialSet.mem_boundaryRidges_true (hD : IsInitialSet D) :
    (a, i, true) ∈ boundaryRidges D ↔ a ∈ D ∧ a i = 2 * i + 1 := by
  rw [mem_boundaryRidges]
  refine and_congr_right fun ha => ?_
  rw [show neighbor (a, i, true) = pushLeft a i from rfl, hD.pushLeft_mem_iff ha, not_not]

theorem mem_boundaryRidges_false :
    (a, i, false) ∈ boundaryRidges D ↔ a ∈ D ∧ pushRight a i ∉ D := mem_boundaryRidges

/-- **Ridges with the two least missing elements.** Let `c 0, …, c (t - 1)` be admissible with
`c q ≤ a (q + 1)` for a tuple `a` of the initial set `D`. If the least missing element of the union
of the pairs of `c` is added, the result is a ridge `facet b ∖ {b j + 1}` of the boundary. -/
theorem IsInitialSet.exists_left_ridge {D : Finset (Fin (t + 1) → ℕ)} (hD : IsInitialSet D)
    {a : Fin (t + 1) → ℕ} (ha : a ∈ D) {c : Fin t → ℕ} (hc : IsAdmissible c)
    (hca : ∀ q : Fin t, c q ≤ a q.succ) :
    ∃ b j, (b, j, true) ∈ boundaryRidges D ∧ facet c ⊆ ridge (b, j, true) := by
  classical
  have hP : ∃ j : ℕ, ∀ h : j < t, 2 * j + 2 < c ⟨j, h⟩ := ⟨t, fun h => absurd h (lt_irrefl t)⟩
  let j := Nat.find hP
  have hj : ∀ h : j < t, 2 * j + 2 < c ⟨j, h⟩ := Nat.find_spec hP
  have hjt : j ≤ t := Nat.find_min' hP fun h => absurd h (lt_irrefl t)
  have hlt : ∀ q : Fin t, (q : ℕ) < j → c q ≤ 2 * q + 2 := fun q hq => by
    have h1 := Nat.find_min hP hq
    push Not at h1
    exact h1.2
  let b : Fin (t + 1) → ℕ := fun q =>
    if h : (q : ℕ) ≤ j then 2 * q + 1 else c ⟨q - 1, by have := q.2; omega⟩
  have hb1 : ∀ q : Fin (t + 1), (q : ℕ) ≤ j → b q = 2 * q + 1 := fun q hq => dite_eq_left hq
  have hb2 : ∀ q : Fin t, j ≤ q → b q.succ = c q := fun q hq => by
    have h1 : ¬ ((q.succ : Fin (t + 1)) : ℕ) ≤ j := by rw [Fin.val_succ]; omega
    simp only [b, dite_eq_right h1]
    rfl
  have hc' : ∀ q : Fin t, j ≤ q → 2 * (q : ℕ) + 2 < c q := fun q hq => by
    have h1 := hj (hq.trans_lt q.2)
    have h2 := hc.isSpaced.add_le (i := ⟨j, hq.trans_lt q.2⟩) (j := q) (Fin.le_def.2 hq)
    simp only at h2
    omega
  have hadm : IsAdmissible b := by
    refine ⟨fun p q hpq => ?_, fun q => ?_⟩
    · have h1 := Fin.lt_def.1 hpq
      cases q using Fin.cases with
      | zero => exact absurd h1 (Nat.not_lt_zero _)
      | succ q =>
        rw [Fin.val_succ] at h1
        by_cases hq : j ≤ q
        · rw [hb2 q hq]
          have h2 := hc' q hq
          by_cases hp : (p : ℕ) ≤ j
          · rw [hb1 p hp]
            omega
          · cases p using Fin.cases with
            | zero => exact absurd (Nat.zero_le _) hp
            | succ p =>
              rw [Fin.val_succ] at h1 hp
              rw [hb2 p (by omega)]
              exact hc.isSpaced p q (Fin.lt_def.2 (by omega))
        · rw [hb1 p (by omega), hb1 _ (by rw [Fin.val_succ]; omega), Fin.val_succ]
          omega
    · by_cases hq : (q : ℕ) ≤ j
      · rw [hb1 q hq]
        omega
      · cases q using Fin.cases with
        | zero => exact absurd (Nat.zero_le _) hq
        | succ q =>
          rw [Fin.val_succ] at hq
          rw [hb2 q (by omega)]
          exact hc.one_le q
  have hba : b ≤ a := fun q => by
    by_cases hq : (q : ℕ) ≤ j
    · rw [hb1 q hq]
      exact (hD.isAdmissible a ha).two_mul_lt q
    · cases q using Fin.cases with
      | zero => exact absurd (Nat.zero_le _) hq
      | succ q =>
        rw [Fin.val_succ] at hq
        rw [hb2 q (by omega)]
        exact hca q
  let j' : Fin (t + 1) := ⟨j, by omega⟩
  have hj' : b j' = 2 * j + 1 := hb1 j' le_rfl
  refine ⟨b, j', hD.mem_boundaryRidges_true.2 ⟨hD.mem_of_le a ha b hadm hba, hj'⟩,
    fun v hv => ?_⟩
  obtain ⟨q, hq⟩ := mem_facet.1 hv
  refine mem_erase.2 ?_
  simp only [vertex_true, hj']
  by_cases hqj : j ≤ q
  · have h1 := hc' q hqj
    exact ⟨by omega, mem_facet.2 ⟨q.succ, by rwa [hb2 q hqj]⟩⟩
  · have h1 := hlt q (by omega)
    have h2 := hc.two_mul_lt q
    have h3 := hb1 q.castSucc (by rw [Fin.val_castSucc]; omega)
    have h4 := hb1 q.succ (by rw [Fin.val_succ]; omega)
    rw [Fin.val_castSucc] at h3
    rw [Fin.val_succ] at h4
    refine ⟨by omega, mem_facet.2 ?_⟩
    by_cases h5 : v ≤ 2 * q + 2
    · exact ⟨q.castSucc, by rw [h3]; omega⟩
    · exact ⟨q.succ, by rw [h4]; omega⟩

end TopComb.Squeezed
