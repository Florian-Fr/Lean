module

public import TopComb.Configuration.DesignMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Configurations with many collinear triples

For a finite family of vectors, no two of which are proportional, call the pair `i ≠ j` *special* if
the plane spanned by `x i` and `x j` contains a third vector of the family. If every index is in at
least `s` special pairs, the `n` vectors span a space of dimension at most `4 n / (s + 4)`.

## Main results

* `IsSpecial`: special pairs.
* `finrank_span_mul_le`: `(s + 4) * finrank (span x) ≤ 4 * n` over every field of characteristic
  zero.
* `finrank_span_image_mul_le`: the same bound for a finite subfamily.
* `exists_subset_forall_le_card`: if many pairs of a finite family are special, there is a subfamily
  in which every index is in many special pairs.

The rows of the matrix in the proof are all ordered triples of indices whose vectors are dependent,
with weights that depend on the number of vectors in the plane of the triple. The rank bound with
weights of `TopComb.Configuration.card_sq_le_rank_mul` replaces the choice of a system of triples in
each plane.

## References

* Z. Dvir, S. Saraf, A. Wigderson, *Improved rank bounds for design matrices and a new proof of
  Kelly's theorem*, Forum of Mathematics, Sigma 2 (2014), e4, arXiv:1211.0330.
-/

@[expose] public section

open Finset Module

namespace TopComb.Configuration

variable {K E κ : Type*} [Field K] [AddCommGroup E] [Module K E]

variable (K) in
/-- The pair `i ≠ j` is special for the family `x` if the span of `x i` and `x j` contains a third
vector of the family. -/
def IsSpecial (x : κ → E) (i j : κ) : Prop :=
  i ≠ j ∧ ∃ l, l ≠ i ∧ l ≠ j ∧ x l ∈ Submodule.span K {x i, x j}

variable (K) in
/-- Three distinct indices whose vectors are linearly dependent. -/
def IsTriple (x : κ → E) (i j l : κ) : Prop :=
  i ≠ j ∧ l ≠ i ∧ l ≠ j ∧ x l ∈ Submodule.span K {x i, x j}

section Triples

variable {x : κ → E}

theorem isSpecial_iff {i j : κ} : IsSpecial K x i j ↔ ∃ l, IsTriple K x i j l :=
  ⟨fun ⟨h, l, h1, h2, h3⟩ => ⟨l, h, h1, h2, h3⟩, fun ⟨l, h, h1, h2, h3⟩ => ⟨h, l, h1, h2, h3⟩⟩

/-- The three vectors of a dependent triple satisfy a linear relation with nonzero coefficients. -/
theorem IsTriple.exists_coeff (hx : ∀ i j, i ≠ j → ∀ c : K, x i ≠ c • x j) {i j l : κ}
    (h : IsTriple K x i j l) : ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a • x i + b • x j = x l := by
  obtain ⟨-, hi, hj, hl⟩ := h
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hl
  refine ⟨a, b, ?_, ?_, hab⟩
  · rintro rfl
    exact hx l j hj b (by rw [← hab, zero_smul, zero_add])
  · rintro rfl
    exact hx l i hi a (by rw [← hab, zero_smul, add_zero])

theorem IsTriple.swap {i j l : κ} (h : IsTriple K x i j l) : IsTriple K x j i l :=
  ⟨h.1.symm, h.2.2.1, h.2.1, by rw [Set.pair_comm]; exact h.2.2.2⟩

theorem IsTriple.span_eq (hx : ∀ i j, i ≠ j → ∀ c : K, x i ≠ c • x j) {i j l : κ}
    (h : IsTriple K x i j l) : Submodule.span K {x i, x l} = Submodule.span K {x i, x j} := by
  obtain ⟨a, b, -, hb, hab⟩ := h.exists_coeff hx
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact h.2.2.2
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · refine Submodule.mem_span_pair.2 ⟨-(b⁻¹ * a), b⁻¹, ?_⟩
      rw [← hab, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul, neg_smul,
        neg_add_cancel_left]

theorem IsTriple.rotate (hx : ∀ i j, i ≠ j → ∀ c : K, x i ≠ c • x j) {i j l : κ}
    (h : IsTriple K x i j l) : IsTriple K x i l j :=
  ⟨h.2.1.symm, h.1.symm, h.2.2.1.symm, by
    rw [h.span_eq hx]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩

end Triples

variable [Fintype κ]

open scoped Classical in
variable (K) in
/-- The number of indices that form a dependent triple with `i` and `j`. -/
noncomputable def tripleCount (x : κ → E) (i j : κ) : ℕ :=
  (univ.filter fun l => IsTriple K x i j l).card

open scoped Classical in
variable (K) in
/-- The weight of a triple: `1 / tripleCount` for a dependent triple, and `0` otherwise. -/
noncomputable def tripleWeight (x : κ → E) (i j l : κ) : ℝ :=
  if IsTriple K x i j l then ((tripleCount K x i j : ℝ))⁻¹ else 0

open scoped Classical in
variable (K) in
/-- The number of special pairs that contain `i`. -/
noncomputable def specialDegree (x : κ → E) (i : κ) : ℕ :=
  (univ.filter fun j => IsSpecial K x i j).card

section Weights

variable {x : κ → E}

theorem tripleCount_swap (i j : κ) : tripleCount K x i j = tripleCount K x j i := by
  classical
  unfold tripleCount
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨IsTriple.swap, IsTriple.swap⟩

theorem IsTriple.tripleCount_eq (hx : ∀ i j, i ≠ j → ∀ c : K, x i ≠ c • x j) {i j l : κ}
    (h : IsTriple K x i j l) : tripleCount K x i l = tripleCount K x i j := by
  classical
  have key : ∀ {i j l : κ}, IsTriple K x i j l → (univ.filter fun m => IsTriple K x i j m) =
      ((univ.filter fun m => x m ∈ Submodule.span K {x i, x j}).erase i).erase j := by
    intro i j l h
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    exact ⟨fun h' => ⟨h'.2.2.1, h'.2.1, h'.2.2.2⟩, fun h' => ⟨h.1, h'.2.1, h'.1, h'.2.2⟩⟩
  have hi : x i ∈ Submodule.span K {x i, x j} := Submodule.subset_span (Set.mem_insert _ _)
  have hj : x j ∈ Submodule.span K {x i, x j} :=
    Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  unfold tripleCount
  rw [key h, key (h.rotate hx), h.span_eq hx, Finset.card_erase_of_mem, Finset.card_erase_of_mem,
    Finset.card_erase_of_mem, Finset.card_erase_of_mem]
  · simpa using hi
  · simp [hj, h.1.symm]
  · simpa using hi
  · simp [h.2.2.2, h.2.1]

theorem tripleWeight_nonneg (i j l : κ) : 0 ≤ tripleWeight K x i j l := by
  unfold tripleWeight
  split_ifs
  · exact inv_nonneg.2 (Nat.cast_nonneg _)
  · exact le_rfl

theorem tripleWeight_swap (i j l : κ) : tripleWeight K x i j l = tripleWeight K x j i l := by
  classical
  unfold tripleWeight
  rw [tripleCount_swap]
  exact if_congr ⟨IsTriple.swap, IsTriple.swap⟩ rfl rfl

theorem tripleWeight_rotate (hx : ∀ i j, i ≠ j → ∀ c : K, x i ≠ c • x j) (i j l : κ) :
    tripleWeight K x i j l = tripleWeight K x i l j := by
  unfold tripleWeight
  by_cases h : IsTriple K x i j l
  · rw [ite_eq_left h, ite_eq_left (h.rotate hx), h.tripleCount_eq hx]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (h'.rotate hx)]

theorem IsTriple.tripleCount_pos {i j l : κ} (h : IsTriple K x i j l) :
    0 < tripleCount K x i j := by
  classical
  exact Finset.card_pos.2 ⟨l, by simpa using h⟩

open scoped Classical in
theorem sum_tripleWeight (i j : κ) :
    ∑ l, tripleWeight K x i j l = if IsSpecial K x i j then 1 else 0 := by
  unfold tripleWeight
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  split_ifs with h
  · obtain ⟨l, hl⟩ := isSpecial_iff.1 h
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hl.tripleCount_pos.ne')
  · rw [Finset.filter_eq_empty_iff.2 fun l _ hl => h (isSpecial_iff.2 ⟨l, hl⟩), Finset.card_empty,
      Nat.cast_zero, zero_mul]

theorem sum_sum_tripleWeight (i : κ) :
    ∑ j, ∑ l, tripleWeight K x i j l = specialDegree K x i := by
  classical
  simp only [sum_tripleWeight, specialDegree, Finset.sum_boole]

/-- Sums over triples, weighted by a function of one of the three indices. -/
theorem sum_tripleWeight_mul (hx : ∀ i j, i ≠ j → ∀ c : K, x i ≠ c • x j) (f : κ → ℝ) :
    ∑ i, ∑ j, ∑ l, tripleWeight K x i j l * (f i + f j + f l) =
      3 * ∑ i, specialDegree K x i * f i := by
  have h1 : ∑ i, ∑ j, ∑ l, tripleWeight K x i j l * f i = ∑ i, specialDegree K x i * f i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← sum_sum_tripleWeight, Finset.sum_mul]
  have h2 : ∑ i, ∑ j, ∑ l, tripleWeight K x i j l * f j = ∑ i, specialDegree K x i * f i := by
    rw [Finset.sum_comm, ← h1]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by rw [tripleWeight_swap]
  have h3 : ∑ i, ∑ j, ∑ l, tripleWeight K x i j l * f l = ∑ i, specialDegree K x i * f i := by
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
      rw [tripleWeight_rotate hx]
  simp only [mul_add, Finset.sum_add_distrib, h1, h2, h3]
  ring

/-- Sums over triples, weighted by a function of two of the three indices. -/
theorem sum_tripleWeight_mul₂ (hx : ∀ i j, i ≠ j → ∀ c : K, x i ≠ c • x j) (f : κ → κ → ℝ) :
    ∑ i, ∑ j, ∑ l, tripleWeight K x i j l *
        (f i j + f j i + (f i l + f l i) + (f j l + f l j)) =
      6 * ∑ i, ∑ j, (∑ l, tripleWeight K x i j l) * f i j := by
  have h1 : ∀ f : κ → κ → ℝ, ∑ i, ∑ j, ∑ l, tripleWeight K x i j l * f i j =
      ∑ i, ∑ j, (∑ l, tripleWeight K x i j l) * f i j := fun f => by
    simp only [Finset.sum_mul]
  have h2 : ∀ f : κ → κ → ℝ, ∑ i, ∑ j, ∑ l, tripleWeight K x i j l * f j i =
      ∑ i, ∑ j, (∑ l, tripleWeight K x i j l) * f i j := fun f => by
    rw [Finset.sum_comm, ← h1]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by rw [tripleWeight_swap]
  have h3 : ∀ f : κ → κ → ℝ, ∑ i, ∑ j, ∑ l, tripleWeight K x i j l * f i l =
      ∑ i, ∑ j, (∑ l, tripleWeight K x i j l) * f i j := fun f => by
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
      rw [tripleWeight_rotate hx]
  have h4 : ∀ f : κ → κ → ℝ, ∑ i, ∑ j, (∑ l, tripleWeight K x i j l) * f j i =
      ∑ i, ∑ j, (∑ l, tripleWeight K x i j l) * f i j := fun f => by
    rw [← h1 fun i j => f j i, h2]
  have h5 : ∀ f : κ → κ → ℝ, ∑ i, ∑ j, ∑ l, tripleWeight K x i j l * f j l =
      ∑ i, ∑ j, (∑ l, tripleWeight K x i j l) * f i j := fun f => by
    rw [Finset.sum_comm, ← h3]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by rw [tripleWeight_swap]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h1, h2, h3, h3 fun i j => f j i, h5, h5 fun i j => f j i, h4]
  ring

end Weights

section Rank

variable {x : κ → E}

/-- If the rows of `A` are linear relations between the vectors `x j`, the rank of `A` and the
dimension of the span of the vectors add up to at most the number of vectors. -/
theorem finrank_span_add_rank_le {ι : Type*} [Fintype ι] (A : Matrix ι κ K) (x : κ → E)
    (hA : ∀ i, ∑ j, A i j • x j = 0) :
    finrank K (Submodule.span K (Set.range x)) + A.rank ≤ Fintype.card κ := by
  classical
  let φ : (κ → K) →ₗ[K] E := Fintype.linearCombination K x
  have h1 : LinearMap.range A.transpose.mulVecLin ≤ LinearMap.ker φ := by
    rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Fintype.linearCombination_apply]
    exact hA i
  have h2 := Submodule.finrank_mono h1
  have h3 := φ.finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination, finrank_fintype_fun_eq_card] at h3
  have h4 : A.rank = finrank K (LinearMap.range A.transpose.mulVecLin) :=
    (Matrix.rank_transpose A).symm
  omega

/-- **Many special pairs force a small dimension** (Theorem 1.9 of arXiv:1211.0330, with the
constant `4` in place of `12`): let `x` be a family of `n` vectors over a field of characteristic
zero, no two of them proportional. If every index is in at least `s` special pairs, that is, pairs
whose span contains a third vector of the family, then `(s + 4) * dim (span x) ≤ 4 * n`. -/
theorem finrank_span_mul_le [CharZero K] (hx : ∀ i j, i ≠ j → ∀ c : K, x i ≠ c • x j) {s : ℕ}
    (hs : ∀ i, s ≤ specialDegree K x i) :
    (s + 4) * finrank K (Submodule.span K (Set.range x)) ≤ 4 * Fintype.card κ := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · rw [zero_add]
    exact Nat.mul_le_mul_left 4 (finrank_range_le_card x)
  have hs' : (0 : ℝ) < s := Nat.cast_pos.2 hs0
  have hd : ∀ i, (s : ℝ) ≤ specialDegree K x i := fun i => Nat.cast_le.2 (hs i)
  have hd0 : ∀ i, (0 : ℝ) < specialDegree K x i := fun i => hs'.trans_le (hd i)
  choose! a b ha hb hab using fun (i j l : κ) (h : IsTriple K x i j l) => h.exists_coeff hx
  -- the matrix of the relations and its weights
  let A : Matrix (κ × κ × κ) κ K := Matrix.of fun p m => if IsTriple K x p.1 p.2.1 p.2.2 then
    (if m = p.1 then a p.1 p.2.1 p.2.2 else 0) + (if m = p.2.1 then b p.1 p.2.1 p.2.2 else 0) +
      (if m = p.2.2 then -1 else 0) else 0
  let e : κ → κ × κ × κ → ℝ := fun m p =>
    (if m = p.1 then 1 else 0) + (if m = p.2.1 then 1 else 0) + if m = p.2.2 then 1 else 0
  have he : ∀ m p, IsTriple K x p.1 p.2.1 p.2.2 →
      e m p = if m = p.1 ∨ m = p.2.1 ∨ m = p.2.2 then 1 else 0 := by
    rintro m ⟨i, j, l⟩ ⟨h1, h2, h3, -⟩
    dsimp only at h1 h2 h3
    simp only [e]
    by_cases hi : m = i
    · subst hi
      simp [h1, h2.symm]
    · by_cases hj : m = j
      · subst hj
        simp [hi, h3.symm]
      · simp [hi, hj]
  let w : κ × κ × κ → ℝ := fun p => tripleWeight K x p.1 p.2.1 p.2.2
  have hw0 : ∀ p, 0 ≤ w p := fun p => tripleWeight_nonneg _ _ _
  have hw : ∀ p, w p ≠ 0 ↔ IsTriple K x p.1 p.2.1 p.2.2 := fun p => by
    simp only [w, tripleWeight]
    split_ifs with h
    · simp [h, h.tripleCount_pos.ne']
    · simp [h]
  let Q : Matrix (κ × κ × κ) κ ℝ := Matrix.of fun p m =>
    w p * e m p * (3 * (specialDegree K x m : ℝ))⁻¹
  let τ : κ × κ × κ → ℝ := fun p => 6 * (w p)⁻¹
  have hA0 : ∀ p m, A p m ≠ 0 ↔
      IsTriple K x p.1 p.2.1 p.2.2 ∧ (m = p.1 ∨ m = p.2.1 ∨ m = p.2.2) := by
    rintro ⟨i, j, l⟩ m
    simp only [A, Matrix.of_apply]
    by_cases h : IsTriple K x i j l
    · have h1 := h.1
      have h2 := h.2.1
      have h3 := h.2.2.1
      rw [ite_eq_left h]
      by_cases hi : m = i
      · subst hi
        simp [h1, h2.symm, h, ha m j l h]
      · by_cases hj : m = j
        · subst hj
          simp [hi, h3.symm, h, hb i m l h]
        · by_cases hl : m = l
          · subst hl
            simp [hi, hj, h]
          · simp [hi, hj, hl]
    · simp [h]
  have hrel : ∀ p, ∑ m, A p m • x m = 0 := by
    rintro ⟨i, j, l⟩
    simp only [A, Matrix.of_apply]
    by_cases h : IsTriple K x i j l
    · simp only [h, ite_true, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, neg_smul, one_smul]
      rw [hab i j l h, add_neg_cancel]
    · simp [h]
  have hQ0 : ∀ p m, 0 ≤ Q p m := fun p m => by
    refine mul_nonneg (mul_nonneg (hw0 p) ?_) (inv_nonneg.2 (by positivity))
    simp only [e]
    positivity
  have hsumw : ∀ g : κ × κ × κ → ℝ, ∑ p, w p * g p =
      ∑ i, ∑ j, ∑ l, tripleWeight K x i j l * g (i, j, l) := fun g => by
    simp only [Fintype.sum_prod_type, w]
  have hQ1 : ∀ m, ∑ p, Q p m = 1 := by
    intro m
    simp only [Q, Matrix.of_apply]
    rw [← Finset.sum_mul, hsumw]
    simp only [e]
    rw [sum_tripleWeight_mul hx fun i => if m = i then 1 else 0]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact mul_inv_cancel₀ (mul_pos three_pos (hd0 m)).ne'
  have hrow : ∀ p, ∑ m, Q p m = w p * ((specialDegree K x p.1 : ℝ)⁻¹ +
      (specialDegree K x p.2.1 : ℝ)⁻¹ + (specialDegree K x p.2.2 : ℝ)⁻¹) / 3 := by
    intro p
    simp only [Q, Matrix.of_apply, e, mul_add, add_mul, mul_ite, ite_mul, mul_one, mul_zero,
      zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_inv]
    ring
  have hτle : ∑ p, τ p * (∑ m, Q p m) ^ 2 ≤ 6 * (Fintype.card κ / s) := by
    calc ∑ p, τ p * (∑ m, Q p m) ^ 2
        ≤ ∑ p, w p * (2 * ((specialDegree K x p.1 : ℝ)⁻¹ ^ 2 +
            (specialDegree K x p.2.1 : ℝ)⁻¹ ^ 2 + (specialDegree K x p.2.2 : ℝ)⁻¹ ^ 2)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [hrow]
          generalize (specialDegree K x p.1 : ℝ)⁻¹ = g₁
          generalize (specialDegree K x p.2.1 : ℝ)⁻¹ = g₂
          generalize (specialDegree K x p.2.2 : ℝ)⁻¹ = g₃
          have h1 : τ p * (w p * (g₁ + g₂ + g₃) / 3) ^ 2 =
              w p * (2 / 3 * (g₁ + g₂ + g₃) ^ 2) := by
            rcases eq_or_ne (w p) 0 with h0 | h0
            · simp [h0]
            · simp only [τ]
              field_simp
              ring
          rw [h1]
          refine mul_le_mul_of_nonneg_left ?_ (hw0 p)
          nlinarith [sq_nonneg (g₁ - g₂), sq_nonneg (g₁ - g₃), sq_nonneg (g₂ - g₃)]
      _ = 2 * (3 * ∑ i, specialDegree K x i * (specialDegree K x i : ℝ)⁻¹ ^ 2) := by
          rw [hsumw, ← sum_tripleWeight_mul hx]
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun l _ => by ring
      _ ≤ 2 * (3 * ∑ _i : κ, (s : ℝ)⁻¹) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => ?_) three_pos.le) two_pos.le
          rw [sq, mul_inv_cancel_left₀ (hd0 i).ne']
          exact inv_anti₀ hs' (hd i)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hmain := card_sq_le_rank_mul A Q τ (q := 3) (fun p => by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine (Finset.card_le_card (t := {p.1, p.2.1, p.2.2}) fun m hm => ?_).trans
        Finset.card_le_three
      simpa using ((hA0 p m).1 (Finset.mem_filter.1 hm).2).2)
    hQ0 (fun p m => by
      rw [← not_iff_not, ← ne_eq, ← ne_eq, hA0, ← hw]
      simp only [Q, Matrix.of_apply]
      by_cases h : w p = 0
      · simp [h]
      · rw [he m p ((hw p).1 h)]
        by_cases h' : m = p.1 ∨ m = p.2.1 ∨ m = p.2.2 <;> simp [h, h', (hd0 m).ne'])
    hQ1 (fun p => mul_nonneg (by norm_num) (inv_nonneg.2 (hw0 p)))
    (fun p j₁ j₂ _ h _ => mul_pos (by norm_num)
      (inv_pos.2 (lt_of_le_of_ne (hw0 p) ((hw p).2 ((hA0 p j₁).1 h).1).symm)))
    fun j₁ j₂ hj => by
      calc _ ≤ ∑ p with A p j₁ ≠ 0 ∧ A p j₂ ≠ 0, w p * (e j₁ p * e j₂ p) / 6 := by
            refine Finset.sum_le_sum fun p hp => le_of_eq ?_
            obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hp).2
            rw [he j₁ p ((hA0 p j₁).1 h1).1, he j₂ p ((hA0 p j₂).1 h2).1,
              ite_eq_left ((hA0 p j₁).1 h1).2, ite_eq_left ((hA0 p j₂).1 h2).2]
            simp only [τ, mul_inv, inv_inv, mul_one]
            ring
        _ ≤ ∑ p, w p * (e j₁ p * e j₂ p) / 6 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => ?_
            have h1 : ∀ m, 0 ≤ e m p := fun m => by
              simp only [e]
              positivity
            exact div_nonneg (mul_nonneg (hw0 p) (mul_nonneg (h1 _) (h1 _))) (by norm_num)
        _ = (∑ i, ∑ j, ∑ l, tripleWeight K x i j l *
              ((fun i j => (if j₁ = i then 1 else 0) * if j₂ = j then (1 : ℝ) else 0) i j +
              (fun i j => (if j₁ = i then 1 else 0) * if j₂ = j then (1 : ℝ) else 0) j i +
              ((fun i j => (if j₁ = i then 1 else 0) * if j₂ = j then (1 : ℝ) else 0) i l +
              (fun i j => (if j₁ = i then 1 else 0) * if j₂ = j then (1 : ℝ) else 0) l i) +
              ((fun i j => (if j₁ = i then 1 else 0) * if j₂ = j then (1 : ℝ) else 0) j l +
              (fun i j => (if j₁ = i then 1 else 0) * if j₂ = j then (1 : ℝ) else 0) l j))) /
                6 := by
            rw [← Finset.sum_div, hsumw]
            congr 1
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun l _ => ?_
            congr 1
            have h0 : ∀ i, (if j₁ = i then (1 : ℝ) else 0) * (if j₂ = i then 1 else 0) = 0 := by
              intro i
              by_cases h : j₁ = i
              · rw [ite_eq_right (c := j₂ = i) fun h' => hj (h.trans h'.symm), mul_zero]
              · rw [ite_eq_right h, zero_mul]
            simp only [e]
            linear_combination h0 i + h0 j + h0 l
        _ = ∑ l, tripleWeight K x j₁ j₂ l := by
            rw [sum_tripleWeight_mul₂ hx, mul_div_cancel_left₀ _ (by norm_num : (6 : ℝ) ≠ 0)]
            simp [Finset.sum_ite_eq]
        _ ≤ 1 := by
            rw [sum_tripleWeight]
            split_ifs <;> norm_num
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have h := finrank_range_le_card (R := K) x
    rw [Fintype.card_eq_zero] at h
    rw [Set.finrank] at h
    rw [Nat.le_zero.1 h, mul_zero]
    exact Nat.zero_le _
  have hn : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hr := finrank_span_add_rank_le A x hrel
  have hr' : (finrank K (Submodule.span K (Set.range x)) : ℝ) + A.rank ≤ Fintype.card κ := by
    exact_mod_cast hr
  set n : ℝ := (Fintype.card κ : ℝ) with hndef
  set d : ℝ := (finrank K (Submodule.span K (Set.range x)) : ℝ) with hddef
  have h1 : n ^ 2 ≤ (n - d) * (n + 4 * (n / s)) := by
    refine hmain.trans ?_
    have h2 : n + (1 - 1 / ((3 : ℕ) : ℝ)) * ∑ p, τ p * (∑ m, Q p m) ^ 2 ≤ n + 4 * (n / s) := by
      push_cast
      linarith
    exact mul_le_mul (by linarith) h2
      (add_nonneg hn.le (mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => mul_nonneg
        (mul_nonneg (by norm_num) (inv_nonneg.2 (hw0 p))) (sq_nonneg _))))
      (by linarith [Nat.cast_nonneg (α := ℝ) A.rank])
  have h3 : n * (s * n) ≤ n * ((n - d) * (s + 4)) := by
    have h4 : (n - d) * (n + 4 * (n / s)) * s = n * ((n - d) * (s + 4)) := by field_simp
    rw [← h4]
    calc n * (s * n) = n ^ 2 * s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hs'.le
  have h5 := le_of_mul_le_mul_left h3 hn
  have h6 : ((s : ℝ) + 4) * d ≤ 4 * n := by linarith
  rw [hddef, hndef] at h6
  exact_mod_cast h6

end Rank

section Subfamilies

variable {κ : Type*} {x : κ → E}

open scoped Classical in
variable (K) in
/-- The indices `j ∈ T` such that `i, j` is a special pair of the subfamily with index set `T`. -/
noncomputable def specialIn (x : κ → E) (T : Finset κ) (i : κ) : Finset κ :=
  T.filter fun j => ∃ l ∈ T, IsTriple K x i j l

theorem mem_specialIn {T : Finset κ} {i j : κ} :
    j ∈ specialIn K x T i ↔ j ∈ T ∧ ∃ l ∈ T, IsTriple K x i j l := by
  classical
  exact Finset.mem_filter

/-- The bound of `finrank_span_mul_le` for the subfamily with index set `T`. -/
theorem finrank_span_image_mul_le [CharZero K] (hx : ∀ i j, i ≠ j → ∀ c : K, x i ≠ c • x j)
    (T : Finset κ) {s : ℕ} (hs : ∀ i ∈ T, s ≤ (specialIn K x T i).card) :
    (s + 4) * finrank K (Submodule.span K (x '' T)) ≤ 4 * T.card := by
  classical
  have h := finrank_span_mul_le (K := K) (κ := T) (x := fun i => x i) (s := s)
    (fun i j hij c => hx i j (fun h => hij (Subtype.ext h)) c) fun i => by
      refine (hs i i.2).trans ?_
      unfold specialDegree
      refine Finset.card_le_card_of_injOn
        (fun j => if h : j ∈ T then (⟨j, h⟩ : T) else i) (fun j hj => ?_) fun j hj j' hj' h => ?_
      · obtain ⟨hjT, l, hl, h⟩ := mem_specialIn.1 hj
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hjT, dite_true]
        exact isSpecial_iff.2 ⟨⟨l, hl⟩, fun h' => h.1 (congrArg Subtype.val h'),
          fun h' => h.2.1 (congrArg Subtype.val h'), fun h' => h.2.2.1 (congrArg Subtype.val h'),
          h.2.2.2⟩
      · have h1 := (mem_specialIn.1 hj).1
        have h2 := (mem_specialIn.1 hj').1
        simpa [h1, h2] using h
  rw [Fintype.card_coe] at h
  have hr : Set.range (fun i : T => x i) = x '' T := by
    ext y
    simp
  rwa [hr] at h

/-- **Deletion of indices with few special pairs.** For every `r` a finite index set `T` has a
subset `T'` in which every index is in at least `r + 1` special pairs, such that among the special
pairs of `T` in a given set `G` at most `3 r |T|` are not special pairs of `T'`. Pairs are ordered.
-/
theorem exists_subset_forall_le_card (hx : ∀ i j, i ≠ j → ∀ c : K, x i ≠ c • x j) (r : ℕ)
    (G : Set (κ × κ)) (T : Finset κ) :
    ∃ T' ⊆ T, (∀ i ∈ T', r + 1 ≤ (specialIn K x T' i).card) ∧
      Set.ncard {p ∈ G | p.1 ∈ T ∧ p.2 ∈ specialIn K x T p.1} ≤
        Set.ncard {p ∈ G | p.1 ∈ T' ∧ p.2 ∈ specialIn K x T' p.1} + 3 * r * T.card := by
  classical
  have hfin : ∀ T : Finset κ, {p ∈ G | p.1 ∈ T ∧ p.2 ∈ specialIn K x T p.1}.Finite := fun T =>
    (T ×ˢ T).finite_toSet.subset fun p hp =>
      Finset.mem_product.2 ⟨hp.2.1, (mem_specialIn.1 hp.2.2).1⟩
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases h : ∀ i ∈ T, r + 1 ≤ (specialIn K x T i).card
    · exact ⟨T, Finset.Subset.refl _, h, Nat.le_add_right _ _⟩
    push Not at h
    obtain ⟨v, hv, hvr⟩ := h
    obtain ⟨T', hT', h1, h2⟩ := ih (T.erase v) (Finset.erase_ssubset hv)
    refine ⟨T', hT'.trans (Finset.erase_subset _ _), h1, ?_⟩
    have hdeg : (specialIn K x T v).card ≤ r := by omega
    -- the third index of a triple with `v` that is not special without `v`
    let S := specialIn K x T v
    let U : Set (κ × κ) := {p | p.1 ∈ T.erase v ∧ p.2 ∈ T.erase v ∧ IsTriple K x p.1 p.2 v ∧
      ∀ l ∈ T.erase v, ¬ IsTriple K x p.1 p.2 l}
    have hU : U ⊆ ↑(T ×ˢ T) := fun p hp =>
      Finset.mem_product.2 ⟨Finset.mem_of_mem_erase hp.1, Finset.mem_of_mem_erase hp.2.1⟩
    have hUfin : U.Finite := (Finset.finite_toSet _).subset hU
    have hUcard : U.ncard ≤ S.card := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq hpq => ?_)
        S.finite_toSet
      · have h3 := (hp.2.2.1.rotate hx).swap
        exact Finset.mem_coe.2 (mem_specialIn.2 ⟨Finset.mem_of_mem_erase hp.1, p.2,
          Finset.mem_of_mem_erase hp.2.1, h3⟩)
      · obtain ⟨i, j⟩ := p
        obtain ⟨i', j'⟩ := q
        obtain rfl : i = i' := hpq
        by_contra hne
        have hjj : j ≠ j' := fun h' => hne (by rw [h'])
        refine hp.2.2.2 j' hq.2.1 ⟨hp.2.2.1.1, hq.2.2.1.1.symm, hjj.symm, ?_⟩
        rw [← hp.2.2.1.span_eq hx, hq.2.2.1.span_eq hx]
        exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    have hsub : {p ∈ G | p.1 ∈ T ∧ p.2 ∈ specialIn K x T p.1} ⊆
        {p ∈ G | p.1 ∈ T.erase v ∧ p.2 ∈ specialIn K x (T.erase v) p.1} ∪
          ((fun j => (v, j)) '' S ∪ ((fun i => (i, v)) '' S ∪ U)) := by
      rintro ⟨i, j⟩ ⟨hG, hi, hj⟩
      dsimp only at hi hj
      obtain ⟨hjT, l, hl, h3⟩ := mem_specialIn.1 hj
      by_cases hiv : i = v
      · subst hiv
        exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
      by_cases hjv : j = v
      · subst hjv
        exact Or.inr (Or.inr (Or.inl ⟨i, mem_specialIn.2 ⟨hi, l, hl, h3.swap⟩, rfl⟩))
      by_cases h4 : ∃ l ∈ T.erase v, IsTriple K x i j l
      · exact Or.inl ⟨hG, Finset.mem_erase.2 ⟨hiv, hi⟩,
          mem_specialIn.2 ⟨Finset.mem_erase.2 ⟨hjv, hjT⟩, h4⟩⟩
      · push Not at h4
        have hlv : l = v := by
          by_contra hlv
          exact h4 l (Finset.mem_erase.2 ⟨hlv, hl⟩) h3
        subst hlv
        exact Or.inr (Or.inr (Or.inr ⟨Finset.mem_erase.2 ⟨hiv, hi⟩,
          Finset.mem_erase.2 ⟨hjv, hjT⟩, h3, h4⟩))
    have hc1 : ((fun j => (v, j)) '' (S : Set κ)).ncard ≤ S.card :=
      (Set.ncard_image_le S.finite_toSet).trans (Set.ncard_coe_finset S).le
    have hc2 : ((fun i => (i, v)) '' (S : Set κ)).ncard ≤ S.card :=
      (Set.ncard_image_le S.finite_toSet).trans (Set.ncard_coe_finset S).le
    have h3 := (Set.ncard_le_ncard hsub (((hfin _).union ((S.finite_toSet.image _).union
      ((S.finite_toSet.image _).union hUfin))))).trans (Set.ncard_union_le _ _)
    have h4 := Set.ncard_union_le ((fun j => (v, j)) '' (S : Set κ))
      ((fun i => (i, v)) '' (S : Set κ) ∪ U)
    have h5 := Set.ncard_union_le ((fun i => (i, v)) '' (S : Set κ)) U
    have h6 : (T.erase v).card + 1 = T.card := Finset.card_erase_add_one hv
    have h7 : 3 * r * T.card = 3 * r * (T.erase v).card + 3 * r := by rw [← h6]; ring
    have h8 : S.card ≤ r := hdeg
    omega

end Subfamilies

end TopComb.Configuration
