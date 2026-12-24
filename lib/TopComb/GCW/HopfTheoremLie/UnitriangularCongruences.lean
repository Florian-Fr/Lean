module

public import TopComb.EquivariantHomotopy.HomotopyRepDegree.TriangularCongruences
public import TopComb.GCW.HopfTheorem.TriangularIndex

/-!
# Subgroups of `ℤ^ι` of a given index which satisfy unitriangular congruences

Let `ι` be a finite set with an order relation `r`, let `w i > 0` be integers and `S` a subgroup of
`ℤ^ι` of index `∏ w i`. Suppose that the elements `z` of `S` satisfy congruences
`∑ⱼ n i j z j ≡ 0` modulo `w i` with `n i i = 1` and `n i j = 0` unless `r i j`. Then `S` is the set
of all solutions of the congruences, and `S` has a triangular basis `e i` with `e i i = w i` whose
elements `e i` are divisible by `w i`. This is the last step of the proof of T. tom Dieck,
*Transformation Groups*, Theorem II(4.19).

* `TopComb.congruenceSubgroup`: the solutions of the congruences.
* `TopComb.exists_triangularSystem_of_congruences`: the result above.
-/

@[expose] public section

open Finset Matrix

namespace TopComb

variable {ι : Type*} [Fintype ι]

/-- The integral solutions of the congruences `∑ⱼ n i j z j ≡ 0` modulo `w i`. -/
def congruenceSubgroup (n : ι → ι → ℤ) (w : ι → ℕ) : AddSubgroup (ι → ℤ) where
  carrier := {z | ∀ i, ∑ j, n i j * z j ≡ 0 [ZMOD w i]}
  zero_mem' i := by simp
  add_mem' {a b} ha hb i := by
    have h := (ha i).add (hb i)
    rw [add_zero, ← sum_add_distrib] at h
    simpa only [Pi.add_apply, mul_add] using h
  neg_mem' {a} ha i := by
    have h := (ha i).neg
    rw [neg_zero, ← sum_neg_distrib] at h
    simpa only [Pi.neg_apply, mul_neg] using h

theorem mem_congruenceSubgroup {n : ι → ι → ℤ} {w : ι → ℕ} {z : ι → ℤ} :
    z ∈ congruenceSubgroup n w ↔ ∀ i, ∑ j, n i j * z j ≡ 0 [ZMOD w i] := Iff.rfl

/-- **Triangular systems from congruences.** A subgroup `S` of `ℤ^ι` of index `∏ w i` which
satisfies unitriangular congruences modulo the integers `w i` is the group of all solutions, and it
has a triangular system of elements. -/
theorem exists_triangularSystem_of_congruences {S : AddSubgroup (ι → ℤ)} {w : ι → ℕ}
    {r : ι → ι → Prop} {N : ι → ℕ} (hrefl : ∀ i, r i i) (htrans : ∀ i j k, r i j → r j k → r i k)
    (hr : ∀ i j, r i j → j = i ∨ N i < N j) (hw : ∀ i, 0 < w i) {n : ι → ι → ℤ}
    (hn1 : ∀ i, n i i = 1) (hn : ∀ i j, n i j ≠ 0 → r i j) (hS : S ≤ congruenceSubgroup n w)
    (hidx : S.index = ∏ i, w i) :
    S = congruenceSubgroup n w ∧ ∃ e, TriangularSystem S w r N e := by
  classical
  -- the inverse of the matrix `n`
  have h1 : TriangularSystem (⊤ : AddSubgroup (ι → ℤ)) (fun _ ↦ 1) r N fun i j ↦ n j i :=
    { refl := hrefl
      trans := htrans
      eq_or_lt := hr
      pos := fun _ ↦ one_pos
      mem := fun _ ↦ AddSubgroup.mem_top _
      diag := fun i ↦ (hn1 i).trans Nat.cast_one.symm
      upper := fun i j ↦ hn j i
      dvd := fun _ _ ↦ by simp
      dvd_of_vanishing := fun _ _ _ _ ↦ by simp }
  obtain ⟨v, u, hvu, huv, hv, hu1, hu⟩ := h1.exists_inverse
  have hv' (i j : ι) : v i j = n j i := by
    have := hv i j
    rwa [Nat.cast_one, one_mul, eq_comm] at this
  let e : ι → ι → ℤ := fun i j ↦ w i * u i j
  have hT : TriangularSystem (congruenceSubgroup n w) w r N e :=
    { refl := hrefl
      trans := htrans
      eq_or_lt := hr
      pos := hw
      mem := fun i k ↦ by
        have h2 : ∑ j, n k j * e i j = w i * (1 : Matrix ι ι ℤ) i k := by
          rw [← huv, Matrix.mul_apply, mul_sum]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [hv']
          ring
        rw [h2]
        by_cases hik : i = k
        · subst hik
          rw [Matrix.one_apply_eq, mul_one]
          exact Int.modEq_zero_iff_dvd.2 dvd_rfl
        · rw [Matrix.one_apply_ne hik, mul_zero]
      diag := fun i ↦ by
        change (w i : ℤ) * u i i = w i
        rw [hu1, mul_one]
      upper := fun i j h ↦ hu i j (right_ne_zero_of_mul h)
      dvd := fun i j ↦ dvd_mul_right _ _
      dvd_of_vanishing := fun z hz i h ↦ by
        have h2 := hz i
        rw [sum_eq_single i (fun j _ hj ↦ ?_) (fun h ↦ (h (mem_univ i)).elim), hn1, one_mul] at h2
        · exact Int.modEq_zero_iff_dvd.1 h2
        · by_cases hij : n i j = 0
          · rw [hij, zero_mul]
          · rw [h j hj (hn i j hij), mul_zero] }
  have hidx' : (congruenceSubgroup n w).index = ∏ i, w i :=
    index_eq_prod_of_triangular _ w r N hr hT.dvd_of_vanishing fun i ↦
      ⟨e i, hT.mem i, hT.diag i, fun j hj ↦ by
        by_contra h
        exact hj (hT.upper i j h)⟩
  have hpos : 0 < ∏ i, w i := prod_pos fun i _ ↦ hw i
  have h2 := AddSubgroup.relIndex_mul_index hS
  rw [hidx, hidx'] at h2
  have h3 : S.relIndex (congruenceSubgroup n w) = 1 :=
    Nat.eq_of_mul_eq_mul_right hpos (h2.trans (one_mul _).symm)
  have h4 : S = congruenceSubgroup n w := le_antisymm hS (AddSubgroup.relIndex_eq_one.1 h3)
  exact ⟨h4, e, h4 ▸ hT⟩

end TopComb
