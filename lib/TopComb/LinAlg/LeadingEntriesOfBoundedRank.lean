module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TopComb.Combinatorics.MatchingsAndLines

/-!
# Leading entries in a space of matrices of bounded rank

Let `W` be a linear space of matrices over a field, all of rank at most `r`. The *leading position*
of a nonzero matrix is the lexicographically first position with a nonzero entry. By a theorem of
R. Meshulam, the leading positions of the matrices in `W` are contained in at most `r` lines, where
a line is a row or a column.

* `TopComb.IsLeadingPosition`: the position `(i, j)` is the leading position of a matrix;
* `TopComb.exists_det_submatrix_sum_ne_zero`: if matrices `w x` have leading positions in different
  rows and different columns, then the sum of some of them has a nonzero minor with these rows and
  columns;
* `TopComb.exists_lines_isLeadingPosition`: **the theorem of Meshulam**.

## Implementation notes

By König's theorem it is enough to consider leading positions `(u x, v x)` of matrices `w x` with
different rows and different columns. The minor of `∑ x ∈ S, w x` with rows `u` and columns `v` is
expanded by rows. In the alternating sum over all subsets `S` only the terms remain in which every
`w x` provides one row, and all of these vanish except the one in which `w x` provides row `u x`.
Its only nonzero summand is the product of the leading entries. This argument works over every
field, also a finite one.

## References

* R. Meshulam, *On the maximal rank in a subspace of matrices*, Quart. J. Math. 36 (1985),
  225–229.
* J. S. Ellenberg, *Sumsets as unions of sumsets of subsets*, Discrete Analysis 2017:14,
  arXiv:1612.01929.
-/

@[expose] public section

open Finset

namespace TopComb

variable {m n κ K : Type*} [LinearOrder m] [LinearOrder n]

/-- The position `(i, j)` is the *leading position* of the matrix `A`: its entry is nonzero, and all
entries at lexicographically smaller positions are zero. -/
def IsLeadingPosition [Zero K] (A : Matrix m n K) (i : m) (j : n) : Prop :=
  A i j ≠ 0 ∧ ∀ i' j', toLex (i', j') < toLex (i, j) → A i' j' = 0

theorem IsLeadingPosition.eq_zero_of_lt_row [Zero K] {A : Matrix m n K} {i : m} {j : n}
    (h : IsLeadingPosition A i j) {i' : m} (hi : i' < i) (j' : n) : A i' j' = 0 :=
  h.2 _ _ (Prod.Lex.toLex_lt_toLex.2 (Or.inl hi))

theorem IsLeadingPosition.eq_zero_of_lt_col [Zero K] {A : Matrix m n K} {i : m} {j : n}
    (h : IsLeadingPosition A i j) {j' : n} (hj : j' < j) : A i j' = 0 :=
  h.2 _ _ (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hj⟩))

/-- Every nonzero matrix has a leading position. -/
theorem exists_isLeadingPosition [Finite m] [Finite n] [Zero K] {A : Matrix m n K} (hA : A ≠ 0) :
    ∃ i j, IsLeadingPosition A i j := by
  have hne : {p : m ×ₗ n | A (ofLex p).1 (ofLex p).2 ≠ 0}.Nonempty := by
    by_contra h
    refine hA (Matrix.ext fun i j => ?_)
    by_contra hij
    exact h ⟨toLex (i, j), hij⟩
  have : Finite (m ×ₗ n) := inferInstanceAs (Finite (m × n))
  obtain ⟨p, hp, hmin⟩ := (Set.toFinite _).exists_minimal hne
  refine ⟨(ofLex p).1, (ofLex p).2, hp, fun i' j' h => ?_⟩
  by_contra h0
  exact (hmin (y := toLex (i', j')) h0 h.le).not_gt h

/-- A permutation that does not increase the values of an injective function is the identity. -/
private theorem perm_eq_one_of_forall_le {α : Type*} [LinearOrder α] [Finite κ] {u : κ → α}
    (hu : Function.Injective u) {τ : Equiv.Perm κ} (h : ∀ x, u (τ x) ≤ u x) : τ = 1 := by
  let _ : LinearOrder κ := LinearOrder.lift' u hu
  refine Equiv.ext fun x => ?_
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_contra hx
    have hlt : τ x < x := lt_of_le_of_ne (h x) hx
    exact hx (τ.injective (ih _ hlt))

/-- An alternating sum over all sets that contain a set different from the whole type. -/
private theorem sum_ite_subset_neg_one_pow [Fintype κ] [DecidableEq κ] [CommRing K] (T : Finset κ) :
    ∑ S : Finset κ, (if T ⊆ S then (-1 : K) ^ #S else 0) =
      if T = univ then (-1) ^ Fintype.card κ else 0 := by
  split_ifs with hT
  · subst hT
    rw [Fintype.sum_eq_single univ fun S hS => ite_eq_right fun h => hS (univ_subset_iff.1 h)]
    simp
  · obtain ⟨a, ha⟩ : ∃ a, a ∉ T := by simpa [Finset.eq_univ_iff_forall] using hT
    rw [← Finset.powerset_univ, ← insert_erase (mem_univ a), sum_powerset_insert
      (notMem_erase a _), ← sum_add_distrib]
    refine sum_eq_zero fun S hS => ?_
    have haS : a ∉ S := fun h => notMem_erase a _ (mem_powerset.1 hS h)
    simp only [subset_insert_iff_of_notMem ha, card_insert_of_notMem haS]
    split_ifs <;> ring

variable [Field K]

/-- Let `w x` be matrices with leading positions `(u x, v x)` in pairwise different rows and
pairwise different columns. Then some sum of these matrices has a nonzero minor with the rows `u`
and the columns `v`. -/
theorem exists_det_submatrix_sum_ne_zero [Fintype κ] [DecidableEq κ] {w : κ → Matrix m n K}
    {u : κ → m} {v : κ → n} (hu : Function.Injective u) (hv : Function.Injective v)
    (h : ∀ x, IsLeadingPosition (w x) (u x) (v x)) :
    ∃ S : Finset κ, ((∑ x ∈ S, w x).submatrix u v).det ≠ 0 := by
  by_contra! h0
  -- the determinant in which row `y` comes from the matrix `w (τ y)`
  let D : (κ → κ) → K := fun τ => Matrix.det (Matrix.of fun y z => w (τ y) (u y) (v z))
  have hexp : ∀ S : Finset κ, ((∑ x ∈ S, w x).submatrix u v).det =
      ∑ τ : κ → κ, if univ.image τ ⊆ S then D τ else 0 := by
    intro S
    have h1 := (Matrix.detRowAlternating (n := κ) (R := K)).toMultilinearMap.map_sum_finset
      (fun y x => fun z => w x (u y) (v z)) fun _ => S
    have h2 : ((∑ x ∈ S, w x).submatrix u v) = fun y => ∑ x ∈ S, fun z => w x (u y) (v z) := by
      ext y z
      simp [Matrix.sum_apply, Finset.sum_apply]
    rw [h2, ← sum_filter]
    refine h1.trans (sum_congr ?_ fun τ _ => rfl)
    ext τ
    simp [image_subset_iff]
  have hsum : ∑ τ : κ → κ,
      (if univ.image τ = univ then (-1) ^ Fintype.card κ else 0) * D τ = 0 := by
    simp_rw [← sum_ite_subset_neg_one_pow, sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun S _ => ?_
    have := (hexp S).symm.trans (h0 S)
    calc _ = (-1) ^ #S * ∑ τ : κ → κ, (if univ.image τ ⊆ S then D τ else 0) := by
          rw [mul_sum]
          exact sum_congr rfl fun τ _ => by split_ifs <;> simp
      _ = 0 := by rw [this, mul_zero]
  rw [Fintype.sum_eq_single id] at hsum
  · rw [image_id, ite_eq_left rfl, mul_eq_zero] at hsum
    refine absurd (hsum.resolve_left (by simp)) ?_
    change Matrix.det _ ≠ 0
    rw [Matrix.det_apply, Fintype.sum_eq_single 1]
    · simp only [Equiv.Perm.sign_one, one_smul, id, Equiv.Perm.one_apply, Matrix.of_apply]
      exact prod_ne_zero_iff.2 fun x _ => (h x).1
    · intro σ hσ
      obtain ⟨x, hx⟩ : ∃ x, v x < v (σ x) := by
        by_contra! hle
        exact hσ (perm_eq_one_of_forall_le hv hle)
      rw [prod_eq_zero (mem_univ x) ((h (σ x)).eq_zero_of_lt_col hx), smul_zero]
  · intro τ hτ
    split_ifs with hs
    · have hinj : Function.Injective τ := Finite.injective_iff_surjective.2 fun y => by
        have hy : y ∈ univ.image τ := by rw [hs]; exact mem_univ y
        simpa using hy
      have hlt : ∃ y, u y < u (τ y) := by
        by_contra! hle
        have := perm_eq_one_of_forall_le (τ := Equiv.ofBijective τ
          ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩) hu hle
        exact hτ (funext fun y => congrArg (fun e : Equiv.Perm κ => e y) this)
      obtain ⟨y, hy⟩ := hlt
      rw [show D τ = 0 from Matrix.det_eq_zero_of_row_eq_zero y fun z =>
        (h (τ y)).eq_zero_of_lt_row hy _, mul_zero]
    · rw [zero_mul]

/-- **The theorem of Meshulam** (R. Meshulam, *On the maximal rank in a subspace of matrices*,
Theorem 1; Theorem 5 of J. S. Ellenberg, *Sumsets as unions of sumsets of subsets*,
arXiv:1612.01929). Let `W` be a linear space of matrices of rank at most `r` over a field. Then the
leading positions of the matrices in `W` are contained in the union of a set `R` of rows and a set
`C` of columns with `|R| + |C| ≤ r`. -/
theorem exists_lines_isLeadingPosition [Finite m] [Fintype n] (W : Submodule K (Matrix m n K))
    {r : ℕ} (hW : ∀ A ∈ W, A.rank ≤ r) :
    ∃ (R : Finset m) (C : Finset n), #R + #C ≤ r ∧
      ∀ A ∈ W, ∀ i j, IsLeadingPosition A i j → i ∈ R ∨ j ∈ C := by
  classical
  have := Fintype.ofFinite m
  obtain ⟨R, C, u, v, hcov, hu, hv, hE⟩ := exists_lines_and_matching
    ({p | ∃ A ∈ W, IsLeadingPosition A p.1 p.2} : Finset (m × n))
  refine ⟨R, C, ?_, fun A hA i j h => hcov (i, j) (mem_filter.2 ⟨mem_univ _, A, hA, h⟩)⟩
  choose w hwW hw using fun x => (mem_filter.1 (hE x)).2
  obtain ⟨S, hS⟩ := exists_det_submatrix_sum_ne_zero hu hv hw
  have h1 := Matrix.rank_of_det_ne_zero hS
  have h2 := (Matrix.rank_submatrix_le (∑ x ∈ S, w x) u v).trans
    (hW _ (Submodule.sum_mem _ fun x _ => hwW x))
  rw [h1] at h2
  simpa using h2

end TopComb
