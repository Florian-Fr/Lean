module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import TopComb.Combinatorics.MatrixPatterns
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Permutations that avoid a pattern

A permutation `π` of `n` elements contains a permutation `σ` of `k` elements if there are indices
`i 0 < … < i (k - 1)` such that the values `π (i u)` are in the same order as the values `σ u`. The
number of permutations of `n` elements that do not contain `σ` is at most `C ^ n`, where `C` depends
only on `k`. This was a conjecture of R. Stanley and H. Wilf.

M. Klazar derived it from the linear bound for the number of ones of a matrix that does not contain
a given permutation matrix. The nonzero blocks of side `2` of such a matrix with `2 m` rows and
columns form a matrix with `m` rows and columns of the same kind. It has at most `c m` ones, and for
each of them there are `15` possible blocks. So the number of these matrices grows at most by the
factor `15 ^ (c m)` from `m` to `2 m`, and there are at most `15 ^ (c m)` such matrices if `m` is a
power of two. The permutations correspond to some of the matrices. The linear bound is the theorem
of A. Marcus and G. Tardos, `TopComb.card_le_of_not_containsPermutationMatrix`.

## Main definitions

* `TopComb.ContainsPattern σ π`: the permutation `π` contains the pattern `σ`.
* `TopComb.avoidingPermutations σ n`: the permutations of `n` elements that do not contain `σ`.
* `TopComb.avoidingMatrices σ n`: the matrices with `n` rows and `n` columns that do not contain the
  permutation matrix of `σ`.

## Main results

* `TopComb.card_avoidingMatrices_le`, `TopComb.card_avoidingPermutations_le_of_linear`: **Klazar's
  reduction**.
* `TopComb.card_avoidingPermutations_le`: **the theorem of Marcus and Tardos on permutations**, the
  conjecture of Stanley and Wilf: there are at most `15 ^ (4 k ^ 4 C(k ^ 2, k) n)` permutations of
  `n` elements that do not contain a given permutation of `k` elements.

## References

* M. Klazar, *The Füredi–Hajnal conjecture implies the Stanley–Wilf conjecture*, Formal Power Series
  and Algebraic Combinatorics (Moscow, 2000), Springer, 2000, 250–255.
* A. Marcus, G. Tardos, *Excluded permutation matrices and the Stanley–Wilf conjecture*,
  J. Combin. Theory Ser. A 107 (2004), 153–160.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.3.
-/

@[expose] public section

open Finset

namespace TopComb

variable {k n : ℕ} {σ : Equiv.Perm (Fin k)}

/-- **The permutation `π` contains the pattern `σ`**: there are indices `i 0 < … < i (k - 1)` such
that the values of `π` at these indices are in the same order as the values of `σ`. -/
def ContainsPattern (σ : Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ i : Fin k → Fin n, StrictMono i ∧ ∀ u v, u < v → (σ u < σ v ↔ π (i u) < π (i v))

open Classical in
/-- The permutations of `n` elements that do not contain the pattern `σ`. -/
noncomputable def avoidingPermutations (σ : Equiv.Perm (Fin k)) (n : ℕ) :
    Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun π => ¬ContainsPattern σ π

open Classical in
/-- The matrices of zeros and ones with `n` rows and `n` columns that do not contain the permutation
matrix of `σ`, given by the positions of the ones. -/
noncomputable def avoidingMatrices (σ : Equiv.Perm (Fin k)) (n : ℕ) :
    Finset (Finset (ℕ × ℕ)) :=
  (range n ×ˢ range n).powerset.filter fun M => ¬ContainsPermutationMatrix σ M

theorem mem_avoidingPermutations {π : Equiv.Perm (Fin n)} :
    π ∈ avoidingPermutations σ n ↔ ¬ContainsPattern σ π := by
  simp [avoidingPermutations]

theorem mem_avoidingMatrices {M : Finset (ℕ × ℕ)} :
    M ∈ avoidingMatrices σ n ↔ M ⊆ range n ×ˢ range n ∧ ¬ContainsPermutationMatrix σ M := by
  simp [avoidingMatrices]

theorem avoidingMatrices_mono {m : ℕ} (h : m ≤ n) :
    avoidingMatrices σ m ⊆ avoidingMatrices σ n := fun _ hM => by
  rw [mem_avoidingMatrices] at hM ⊢
  exact ⟨hM.1.trans (product_subset_product (range_mono h) (range_mono h)), hM.2⟩

/-- The positions of a block of side `2`. -/
private def block (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  Ico (2 * p.1) (2 * p.1 + 2) ×ˢ Ico (2 * p.2) (2 * p.2 + 2)

private theorem mem_block {p x : ℕ × ℕ} : x ∈ block p ↔ (x.1 / 2, x.2 / 2) = p := by
  rw [block, mem_product, mem_Ico, mem_Ico, Prod.ext_iff]
  dsimp only
  omega

/-- There are at most `15 ^ #N` matrices whose nonzero blocks of side `2` are those of `N`. -/
private theorem card_blockContraction_eq_le (S : Finset (Finset (ℕ × ℕ))) (N : Finset (ℕ × ℕ)) :
    #(S.filter fun M => blockContraction 2 M = N) ≤ 15 ^ #N := by
  classical
  have h1 : #(N.pi fun p => (block p).powerset.erase ∅) = 15 ^ #N := by
    rw [card_pi, prod_congr rfl fun p _ => ?_, prod_const]
    rw [card_erase_of_mem (empty_mem_powerset _), card_powerset, block, card_product, Nat.card_Ico,
      Nat.card_Ico, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    norm_num
  rw [← h1]
  refine card_le_card_of_injOn (fun M p _ => M.filter fun x => x ∈ block p) ?_ ?_
  · intro M hM
    obtain ⟨-, rfl⟩ := mem_filter.1 hM
    refine mem_coe.2 (mem_pi.2 fun p hp => mem_erase.2 ⟨?_, mem_powerset.2 fun x hx =>
      (mem_filter.1 hx).2⟩)
    obtain ⟨x, hx, h2⟩ := mem_image.1 hp
    exact ne_empty_of_mem (mem_filter.2 ⟨hx, mem_block.2 h2⟩)
  · intro M hM M' hM' h
    have h2 := (mem_filter.1 hM).2
    have h3 := (mem_filter.1 hM').2
    have key : ∀ A B : Finset (ℕ × ℕ), blockContraction 2 A = N →
        (∀ p ∈ N, (A.filter fun x => x ∈ block p) = B.filter fun x => x ∈ block p) → A ⊆ B := by
      intro A B hA hAB x hx
      have h4 : (x.1 / 2, x.2 / 2) ∈ N := hA ▸ mem_image_of_mem _ hx
      have h5 : x ∈ A.filter fun y => y ∈ block (x.1 / 2, x.2 / 2) :=
        mem_filter.2 ⟨hx, mem_block.2 rfl⟩
      rw [hAB _ h4] at h5
      exact (mem_filter.1 h5).1
    have h6 : ∀ p ∈ N, (M.filter fun x => x ∈ block p) = M'.filter fun x => x ∈ block p :=
      fun p hp => congrFun (congrFun h p) hp
    exact (key M M' h2 h6).antisymm (key M' M h3 fun p hp => (h6 p hp).symm)

/-- **Klazar's reduction, one step.** If the matrices with `m` rows and `m` columns without the
permutation matrix of `σ` have at most `e` ones, the number of such matrices grows from `m` to `2 m`
at most by the factor `15 ^ e`. -/
theorem card_avoidingMatrices_two_mul_le {m e : ℕ} (h : ∀ M ∈ avoidingMatrices σ m, #M ≤ e) :
    #(avoidingMatrices σ (2 * m)) ≤ 15 ^ e * #(avoidingMatrices σ m) := by
  classical
  refine card_le_mul_card_image_of_maps_to (f := blockContraction 2) (fun M hM => ?_) _
    fun N hN => (card_blockContraction_eq_le _ N).trans
      (Nat.pow_le_pow_right (by norm_num) (h N hN))
  obtain ⟨h1, h2⟩ := mem_avoidingMatrices.1 hM
  refine mem_coe.2 (mem_avoidingMatrices.2 ⟨fun p hp => ?_, fun h3 => h2 h3.of_blockContraction⟩)
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
  have h3 := mem_product.1 (h1 hx)
  simp only [mem_range] at h3
  simp only [mem_product, mem_range]
  omega

/-- **Klazar's reduction for matrices.** If every matrix with `m` rows and `m` columns without the
permutation matrix of `σ` has at most `c m` ones, for all `m`, there are at most `15 ^ (2 c n)` such
matrices with `n` rows and `n` columns. -/
theorem card_avoidingMatrices_le {c : ℕ} (h : ∀ m, ∀ M ∈ avoidingMatrices σ m, #M ≤ c * m) (n : ℕ) :
    #(avoidingMatrices σ n) ≤ 15 ^ (2 * c * n) := by
  classical
  have h1 : ∀ j, #(avoidingMatrices σ (2 ^ j)) ≤ 15 ^ (c * 2 ^ j) := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero, mul_one]
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · rw [pow_zero, card_le_one]
        intro M hM M' hM'
        have h2 := h 1 M hM
        have h3 := h 1 M' hM'
        rw [zero_mul, Nat.le_zero, card_eq_zero] at h2 h3
        rw [h2, h3]
      · rw [avoidingMatrices]
        refine (card_filter_le _ _).trans ?_
        rw [card_powerset, card_product, card_range]
        exact (by norm_num : 2 ^ (1 * 1) ≤ 15 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) hc)
    | succ j ih =>
      rw [pow_succ, mul_comm (2 ^ j)]
      refine (card_avoidingMatrices_two_mul_le (h _)).trans ((Nat.mul_le_mul_left _ ih).trans_eq ?_)
      rw [← pow_add]
      ring_nf
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [avoidingMatrices]
    refine (card_filter_le _ _).trans ?_
    simp
  · have h2 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
    have h3 : 2 ^ Nat.clog 2 n ≤ 2 * n := by
      rcases Nat.lt_or_ge 1 n with h4 | h4
      · have h5 := Nat.pow_pred_clog_lt_self 2 h4
        have h6 : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) h4
        obtain ⟨j, hj⟩ : ∃ j, Nat.clog 2 n = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h6).symm⟩
        rw [hj, Nat.pred_succ] at h5
        rw [hj, pow_succ]
        omega
      · obtain rfl : n = 1 := by omega
        simp
    calc _ ≤ _ := card_le_card (avoidingMatrices_mono h2)
      _ ≤ _ := h1 _
      _ ≤ 15 ^ (2 * c * n) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- The positions `(i, π i)`. -/
private def graph (π : Equiv.Perm (Fin n)) : Finset (ℕ × ℕ) :=
  univ.image fun i : Fin n => ((i : ℕ), (π i : ℕ))

private theorem mem_graph {π : Equiv.Perm (Fin n)} {i : Fin n} {y : ℕ} :
    ((i : ℕ), y) ∈ graph π ↔ y = π i := by
  simp only [graph, mem_image, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨j, h1, rfl⟩
    rw [Fin.ext h1]
  · rintro rfl
    exact ⟨i, rfl, rfl⟩

/-- There are at most as many permutations without the pattern `σ` as matrices without the
permutation matrix of `σ`. -/
theorem card_avoidingPermutations_le_card_avoidingMatrices (σ : Equiv.Perm (Fin k)) (n : ℕ) :
    #(avoidingPermutations σ n) ≤ #(avoidingMatrices σ n) := by
  refine card_le_card_of_injOn graph (fun π hπ => ?_) fun π _ π' _ h => ?_
  · refine mem_coe.2 (mem_avoidingMatrices.2 ⟨fun p hp => ?_, ?_⟩)
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hp
      exact mem_product.2 ⟨mem_range.2 i.2, mem_range.2 (π i).2⟩
    · rintro ⟨r, s, hr, hs, h⟩
      refine mem_avoidingPermutations.1 (mem_coe.1 hπ) ?_
      choose i _ hi using fun u => mem_image.1 (h u)
      have h1 : ∀ u, (i u : ℕ) = r u := fun u => congrArg Prod.fst (hi u)
      have h2 : ∀ u, (π (i u) : ℕ) = s (σ u) := fun u => congrArg Prod.snd (hi u)
      refine ⟨i, fun u v huv => ?_, fun u v _ => ?_⟩
      · rw [Fin.lt_def, h1, h1]
        exact hr huv
      · rw [Fin.lt_def (a := π (i u)), h2, h2, hs.lt_iff_lt]
  · refine Equiv.ext fun i => Fin.ext ?_
    exact mem_graph.1 (h ▸ mem_graph.2 rfl)

/-- **Klazar's reduction**: the conjecture of Füredi and Hajnal implies that of Stanley and Wilf. If
every matrix with `m` rows and `m` columns without the permutation matrix of `σ` has at most `c m`
ones, for all `m`, there are at most `15 ^ (2 c n)` permutations of `n` elements that do not contain
the pattern `σ`. -/
theorem card_avoidingPermutations_le_of_linear {c : ℕ}
    (h : ∀ m, ∀ M ∈ avoidingMatrices σ m, #M ≤ c * m) (n : ℕ) :
    #(avoidingPermutations σ n) ≤ 15 ^ (2 * c * n) :=
  (card_avoidingPermutations_le_card_avoidingMatrices σ n).trans (card_avoidingMatrices_le h n)

/-- **The theorem of Marcus and Tardos on permutations** (the conjecture of Stanley and Wilf). The
number of permutations of `n` elements that do not contain a given permutation of `k` elements is at
most `C ^ n` with `C = 15 ^ (4 k ^ 4 C(k ^ 2, k))`. -/
theorem card_avoidingPermutations_le (σ : Equiv.Perm (Fin k)) (n : ℕ) :
    #(avoidingPermutations σ n) ≤ (15 ^ (4 * k ^ 4 * (k ^ 2).choose k)) ^ n := by
  refine (card_avoidingPermutations_le_of_linear (c := 2 * k ^ 4 * (k ^ 2).choose k)
    (fun m M hM => ?_) n).trans_eq ?_
  · obtain ⟨h1, h2⟩ := mem_avoidingMatrices.1 hM
    exact card_le_of_not_containsPermutationMatrix h2 h1
  · rw [← pow_mul]
    ring_nf

end TopComb
