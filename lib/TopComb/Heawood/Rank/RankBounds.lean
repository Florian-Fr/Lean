module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic

/-!
# Rank inequalities and a numerical recurrence

Elementary rank estimates for matrices over a field and the numerical induction behind the rank
bound for admissible tensors.

* `TopComb.Heawood.rank_weighted_le`: multiplying a square matrix entrywise by the products of
  differences `∏ i ∈ s, (t i x - t i y)` multiplies its rank by at most `2 ^ |s|`.
* `TopComb.Heawood.rank_restriction_codimension`: restricting a square matrix to the image of an
  injective linear map of codimension `c` lowers its rank by at most `2 c`.
* `TopComb.Heawood.rank_blockDiagonal`: the rank of a block diagonal matrix is the sum of the
  ranks of the blocks.
* `TopComb.Heawood.rank_recurrence_bound_exact`, `TopComb.Heawood.rank_recurrence_large`,
  `TopComb.Heawood.rank_inductive_step`: closed forms of the recurrence
  `n ^ (d+1) ≤ 2 ^ ((d+1)^2 - 1) (R + (2 d + 3) n ^ d)`.
* `TopComb.Heawood.rank_offdiag_lower`: the matrix with zeros on the diagonal and ones elsewhere
  has rank at least its size minus one.
-/

@[expose] public section

open scoped BigOperators
namespace TopComb.Heawood
open Matrix
variable {K I J A C : Type*} [Field K]

/-- Rank subadditivity. -/
theorem rank_add_le [Fintype J] (M N : Matrix I J K) :
    (M + N).rank ≤ M.rank + N.rank := by
  rw [Matrix.rank, Matrix.mulVecLin_add]
  have h := Submodule.finrank_mono (LinearMap.range_add_le M.mulVecLin N.mulVecLin)
  have h' := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range M.mulVecLin) (LinearMap.range N.mulVecLin)
  unfold Matrix.rank
  omega

theorem rank_neg_le [Fintype I] [Fintype J] (M : Matrix I J K) :
    (-M).rank ≤ M.rank := by
  classical
  simpa using (Matrix.rank_mul_le_right (-(1 : Matrix I I K)) M)

theorem rank_sub_le [Fintype I] [Fintype J] (M N : Matrix I J K) :
    (M - N).rank ≤ M.rank + N.rank := by
  calc
    (M - N).rank = (M + -N).rank := by rw [sub_eq_add_neg]
    _ ≤ M.rank + (-N).rank := rank_add_le M (-N)
    _ ≤ M.rank + N.rank := Nat.add_le_add_left (rank_neg_le N) _

theorem rank_commutator_le [Fintype I] (D M : Matrix I I K) :
    (D * M - M * D).rank ≤ 2 * M.rank := by
  have h := rank_sub_le (D * M) (M * D)
  have h₁ := Matrix.rank_mul_le_right D M
  have h₂ := Matrix.rank_mul_le_left M D
  omega

/-- The entrywise product of `M` with the differences `∏ i ∈ s, (t i x - t i y)`. -/
def weighted (s : Finset A) (t : A → I → K) (M : Matrix I I K) :
    Matrix I I K := fun x y => M x y * ∏ i ∈ s, (t i x - t i y)

/-- Multiplying entrywise by the differences `∏ i ∈ s, (t i x - t i y)` multiplies the rank by at
most `2 ^ |s|`. -/
theorem rank_weighted_le [Fintype I] (s : Finset A) (t : A → I → K)
    (M : Matrix I I K) : (weighted s t M).rank ≤ 2 ^ s.card * M.rank := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : weighted (∅ : Finset A) t M = M := by ext x y; simp [weighted]
    rw [heq]
    simp
  | @insert a s ha ih =>
    have heq : weighted (insert a s) t M =
        diagonal (t a) * weighted s t M - weighted s t M * diagonal (t a) := by
      ext x y
      simp [weighted, Finset.prod_insert ha, Matrix.diagonal_mul, Matrix.mul_diagonal]
      ring
    rw [heq]
    calc
      _ ≤ 2 * (weighted s t M).rank := rank_commutator_le _ _
      _ ≤ 2 * (2 ^ s.card * M.rank) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (insert a s).card * M.rank := by
        rw [Finset.card_insert_of_notMem ha, pow_succ]
        ring

/-- Restricting a square matrix along a matrix `T` of full column rank lowers its rank by at most
twice the codimension. -/
theorem rank_restriction_codimension [Fintype I] [Fintype J]
    (M : Matrix I I K) (T : Matrix I J K) (hT : T.rank = Fintype.card J) :
    M.rank ≤ (T.transpose * M * T).rank +
      2 * (Fintype.card I - Fintype.card J) := by
  have ht := Matrix.rank_mul_ge T.transpose M
  have hm := Matrix.rank_mul_ge (T.transpose * M) T
  have hle : Fintype.card J ≤ Fintype.card I := by
    rw [← hT, ← Matrix.rank_transpose T]
    exact Matrix.rank_le_card_width T.transpose
  rw [Matrix.rank_transpose, hT] at ht
  rw [hT] at hm
  omega

theorem blockDiagonal_mulVec_apply [Fintype J] [Fintype A]
    [DecidableEq A] (M : A → Matrix I J K) (v : J × A → K) (i : I) (a : A) :
    (Matrix.blockDiagonal M).mulVec v (i, a) =
      (M a).mulVec (fun j => v (j, a)) i := by
  simp [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply,
    Fintype.sum_prod_type, ite_mul]

/-- The rank of a block diagonal matrix is the sum of the ranks of its blocks. -/
theorem rank_blockDiagonal [Fintype J] [Fintype A]
    [DecidableEq A] (M : A → Matrix I J K) :
    (Matrix.blockDiagonal M).rank = ∑ a, (M a).rank := by
  classical
  let f : (∀ a, LinearMap.range (M a).mulVecLin) →ₗ[K]
      LinearMap.range (Matrix.blockDiagonal M).mulVecLin :=
    { toFun := fun x =>
        ⟨fun p => (x p.2).val p.1, by
          choose v hv using fun a => (x a).property
          refine ⟨fun p => v p.2 p.1, ?_⟩
          ext p
          obtain ⟨i,a⟩ := p
          simp only [Matrix.mulVecLin_apply, blockDiagonal_mulVec_apply]
          exact congr_fun (hv a) i⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      funext a
      apply Subtype.ext
      funext i
      exact congr_fun (congr_arg Subtype.val h) (i,a)
    · intro x
      obtain ⟨v, hv⟩ := x.property
      let y : ∀ a, LinearMap.range (M a).mulVecLin :=
        fun a => ⟨(M a).mulVec (fun j => v (j,a)), ⟨fun j => v (j,a), rfl⟩⟩
      refine ⟨y, ?_⟩
      apply Subtype.ext
      ext p
      obtain ⟨i,a⟩ := p
      change (M a).mulVec (fun j => v (j,a)) i = x.val (i,a)
      rw [← blockDiagonal_mulVec_apply]
      exact congr_fun hv (i,a)
  have he := (LinearEquiv.ofBijective f hf).finrank_eq
  rw [Module.finrank_pi_fintype] at he
  exact he.symm

theorem consecutive_power_bound (n d : ℕ) :
    (n + 1) ^ (d + 1) ≤ n ^ (d + 1) + (d + 1) * (n + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hp : n ^ (d + 1) ≤ (n + 1) ^ (d + 1) :=
      Nat.pow_le_pow_left (Nat.le_succ n) (d + 1)
    calc
      (n + 1) ^ (d + 1 + 1) = (n + 1) * (n + 1) ^ (d + 1) := by ring
      _ ≤ (n + 1) * (n ^ (d + 1) + (d + 1) * (n + 1) ^ d) :=
        Nat.mul_le_mul_left _ ih
      _ = n ^ (d + 1 + 1) + n ^ (d + 1) +
          (d + 1) * (n + 1) ^ (d + 1) := by ring
      _ ≤ n ^ (d + 1 + 1) + (n + 1) ^ (d + 1) +
          (d + 1) * (n + 1) ^ (d + 1) := by omega
      _ = n ^ (d + 1 + 1) + (d + 1 + 1) * (n + 1) ^ (d + 1) := by ring

/-- The bound `n ^ (d+1) - (n-1) ^ (d+1) ≤ (d+1) n ^ d`. -/
theorem power_codimension_le (n d : ℕ) :
    n ^ (d + 1) - (n - 1) ^ (d + 1) ≤ (d + 1) * n ^ d := by
  cases n with
  | zero => simp
  | succ n =>
    simpa only [Nat.succ_sub_one] using
      (Nat.sub_le_iff_le_add.mpr (by simpa [Nat.add_comm] using consecutive_power_bound n d))

/-- The cross-multiplied closed form of the numerical rank induction. -/
theorem rank_recurrence_bound (n : ℕ) (R : ℕ → ℕ)
    (hbase : n ≤ R 1 + 2)
    (hstep : ∀ d : ℕ, n * R (d + 1) ≤
      2 ^ (2 * d + 3) * (R (d + 2) + 2 * (d + 2) * n ^ (d + 1))) :
    ∀ d : ℕ, n ^ (d + 1) ≤
      2 ^ ((d + 1) ^ 2 - 1) * (R (d + 1) + (2 * (d + 1) + 1) * n ^ d) := by
  intro d
  induction d with
  | zero => simpa using (hbase.trans (by omega : R 1 + 2 ≤ R 1 + 3))
  | succ d ih =>
    have he : (d + 2) ^ 2 - 1 =
        ((d + 1) ^ 2 - 1) + (2 * d + 3) := by
      have h₁ : 1 ≤ (d + 1) ^ 2 := by nlinarith
      have h₂ : 1 ≤ (d + 2) ^ 2 := by nlinarith
      have hx : (d + 2) ^ 2 = (d + 1) ^ 2 + (2 * d + 3) := by ring
      omega
    have hp : 2 ^ ((d + 2) ^ 2 - 1) =
        2 ^ ((d + 1) ^ 2 - 1) * 2 ^ (2 * d + 3) := by rw [he, pow_add]
    have hc : 2 * (d + 1) + 1 ≤ 2 ^ (2 * d + 3) := by
      have := (Nat.lt_two_pow_self (n := 2 * d + 3)).le
      omega
    change n ^ (d + 2) ≤
      2 ^ ((d + 2) ^ 2 - 1) * (R (d + 2) + (2 * (d + 2) + 1) * n ^ (d + 1))
    calc
      n ^ (d + 2) = n * n ^ (d + 1) := by ring
      _ ≤ n * (2 ^ ((d + 1) ^ 2 - 1) *
          (R (d + 1) + (2 * (d + 1) + 1) * n ^ d)) := Nat.mul_le_mul_left n ih
      _ = 2 ^ ((d + 1) ^ 2 - 1) *
          (n * R (d + 1) + (2 * (d + 1) + 1) * n ^ (d + 1)) := by ring
      _ ≤ 2 ^ ((d + 1) ^ 2 - 1) *
          (2 ^ (2 * d + 3) * (R (d + 2) + 2 * (d + 2) * n ^ (d + 1)) +
            2 ^ (2 * d + 3) * n ^ (d + 1)) := by
        exact Nat.mul_le_mul_left _ (Nat.add_le_add (hstep d) (Nat.mul_le_mul_right _ hc))
      _ = 2 ^ ((d + 2) ^ 2 - 1) *
          (R (d + 2) + (2 * (d + 2) + 1) * n ^ (d + 1)) := by rw [hp]; ring

/-- Closed form directly from the exact ambient-codimension recurrence. -/
theorem rank_recurrence_bound_exact (n : ℕ) (R : ℕ → ℕ)
    (hbase : n ≤ R 1 + 2)
    (hstep : ∀ d : ℕ, n * R (d + 1) ≤
      2 ^ (2 * d + 3) *
        (R (d + 2) + 2 * (n ^ (d + 2) - (n - 1) ^ (d + 2)))) :
    ∀ d : ℕ, n ^ (d + 1) ≤
      2 ^ ((d + 1) ^ 2 - 1) * (R (d + 1) + (2 * (d + 1) + 1) * n ^ d) := by
  apply rank_recurrence_bound n R hbase
  intro d
  apply (hstep d).trans
  apply Nat.mul_le_mul_left
  have h := power_codimension_le n (d + 1)
  have h' := Nat.mul_le_mul_left 2 h
  simpa [Nat.mul_assoc] using Nat.add_le_add_left h' (R (d + 2))

/-- Above the explicit threshold, the leading term dominates the loss. -/
theorem rank_recurrence_large (n d : ℕ) (R : ℕ → ℕ)
    (hbound : n ^ (d + 1) ≤
      2 ^ ((d + 1) ^ 2 - 1) * (R (d + 1) + (2 * (d + 1) + 1) * n ^ d))
    (hlarge : (2 * (d + 1) + 1) * 2 ^ ((d + 1) ^ 2) ≤ n) :
    n ^ (d + 1) ≤ 2 ^ ((d + 1) ^ 2) * R (d + 1) := by
  have he : (d + 1) ^ 2 = ((d + 1) ^ 2 - 1) + 1 := by
    have : 1 ≤ (d + 1) ^ 2 := by nlinarith
    omega
  have hp : 2 ^ ((d + 1) ^ 2) = 2 * 2 ^ ((d + 1) ^ 2 - 1) := by
    conv_lhs => rw [he]
    rw [pow_succ]
    omega
  have hl : 2 * 2 ^ ((d + 1) ^ 2 - 1) *
      ((2 * (d + 1) + 1) * n ^ d) ≤ n ^ (d + 1) := by
    calc
      _ = ((2 * (d + 1) + 1) * 2 ^ ((d + 1) ^ 2)) * n ^ d := by rw [hp]; ring
      _ ≤ n * n ^ d := Nat.mul_le_mul_right _ hlarge
      _ = n ^ (d + 1) := by ring
  rw [hp]
  nlinarith

/-- Assemble the blockwise lower bound and the commutator upper bound. -/
theorem rank_block_step [Fintype A] (ell R c r : ℕ) (y : A → ℕ)
    (hblocks : ∑ a, y a ≤ 2 ^ ell * (R + 2 * c))
    (hlower : ∀ a, r ≤ 2 ^ (ell + 1) * y a) :
    Fintype.card A * r ≤ 2 ^ (2 * ell + 1) * (R + 2 * c) := by
  classical
  calc
    _ = ∑ _a : A, r := by simp
    _ ≤ ∑ a, 2 ^ (ell + 1) * y a := Finset.sum_le_sum (fun a _ => hlower a)
    _ = 2 ^ (ell + 1) * ∑ a, y a := by rw [Finset.mul_sum]
    _ ≤ 2 ^ (ell + 1) * (2 ^ ell * (R + 2 * c)) :=
      Nat.mul_le_mul_left _ hblocks
    _ = 2 ^ (2 * ell + 1) * (R + 2 * c) := by
      rw [← Nat.mul_assoc, ← pow_add]
      congr 2
      omega
/-- A direct induction step, summing the lower bounds on the varying
block ranks, rather than selecting a minimal rank in a changing field. -/
theorem rank_inductive_step [Fintype A] (ell n R : ℕ) (y : A → ℕ)
    (hell : 1 ≤ ell) (hcard : Fintype.card A = n)
    (hblocks : ∑ a, y a ≤ 2 ^ ell *
      (R + 2 * (n ^ (ell+1) - (n-1) ^ (ell+1))))
    (hlower : ∀ v, n ^ ell ≤ 2 ^ (ell^2-1) *
      (2 ^ (ell+1) * y v + (2*ell+1) * n ^ (ell-1))) :
    n ^ (ell+1) ≤ 2 ^ ((ell+1)^2-1) *
      (R + (2*(ell+1)+1) * n ^ ell) := by
  classical
  have he : (ell+1)^2-1 = (ell^2-1) + (2*ell+1) := by
    have h₁ : 1 ≤ ell^2 := by nlinarith
    have h₂ : 1 ≤ (ell+1)^2 := by nlinarith
    have hx : (ell+1)^2 = ell^2 + (2*ell+1) := by ring
    omega
  have hp : 2 ^ ((ell+1)^2-1) = 2 ^ (ell^2-1) * 2 ^ (2*ell+1) := by
    rw [he, pow_add]
  have hc : 2*ell+1 ≤ 2 ^ (2*ell+1) := (Nat.lt_two_pow_self (n := 2*ell+1)).le
  have hn : n * n^(ell-1) = n^ell := by
    conv_rhs => rw [show ell = (ell-1)+1 by omega]
    rw [pow_succ, Nat.mul_comm]
  have hb := (hblocks.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left 2 (power_codimension_le n ell)) R)))
  calc
    _ = ∑ _v : A, n^ell := by simp [hcard, pow_succ, Nat.mul_comm]
    _ ≤ ∑ v, 2 ^ (ell^2-1) *
        (2 ^ (ell+1) * y v + (2*ell+1) * n ^ (ell-1)) :=
      Finset.sum_le_sum (fun v _ => hlower v)
    _ = 2 ^ (ell^2-1) *
        (2 ^ (ell+1) * ∑ v, y v + (2*ell+1) * n^ell) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Nat.cast_id]
      rw [show n * ((2*ell+1) * n^(ell-1)) = (2*ell+1) * n^ell by
        rw [← hn]; ring]
    _ ≤ 2 ^ (ell^2-1) *
        (2 ^ (ell+1) * (2^ell * (R+2*((ell+1)*n^ell))) +
         2^(2*ell+1)*n^ell) := by
      exact Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_left _ hb) (Nat.mul_le_mul_right _ hc))
    _ = _ := by
      rw [hp, ← Nat.mul_assoc (2^(ell+1)), ← pow_add]
      rw [show ell+1+ell = 2*ell+1 by omega]
      ring

/-- The matrix with 0 on the diagonal and 1 everywhere else has rank at
least its size minus one, over any field. -/
theorem rank_offdiag_lower [Fintype I] [DecidableEq I] :
    Fintype.card I ≤ Matrix.rank (fun i j : I => if i=j then (0:K) else 1) + 1 := by
  classical
  let J : Matrix I I K := fun _ _ => 1
  let M : Matrix I I K := fun i j => if i=j then 0 else 1
  have hJ : J.rank ≤ 1 := by
    let U : Matrix I Unit K := fun _ _ => 1
    let V : Matrix Unit I K := fun _ _ => 1
    have heq : J = U*V := by
      ext i j
      rw [Matrix.mul_apply]
      simp [J,U,V]
    rw [heq]
    exact (Matrix.rank_mul_le_left U V).trans (by simpa using
      (Matrix.rank_le_card_width U))
  have hM : (1 : Matrix I I K) = J-M := by
    ext i j
    rw [Matrix.sub_apply]
    by_cases h : i=j <;> simp [J,M,Matrix.one_apply,h]
  have h := rank_sub_le J M
  rw [← hM, Matrix.rank_one] at h
  change Fintype.card I ≤ M.rank + 1
  omega

end TopComb.Heawood
