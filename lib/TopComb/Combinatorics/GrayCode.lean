module

public import TopComb.MassPartition.Scheme
public import Mathlib.InformationTheory.Hamming
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Gray codes and `ℓ`-equiparting matrices

Definition 1.1 of P. V. M. Blagojević, F. Frick, A. Haase, G. M. Ziegler, *Hyperplane mass
partitions via relative equivariant obstruction theory* (arXiv:1509.02959). A binary matrix with
`k` rows and `n` columns is a map `s : Fin n → Fin k → ZMod 2` (column, row).

* `IsGrayCode g`: a `k`-bit Gray code, a `k × 2^k` binary matrix whose columns are all bit
  vectors of length `k` (`g` is bijective), consecutive columns differing in exactly one bit.
* `transitions s r`: the transition count of row `r`, the number of bit changes along the row,
  not counting a change from the last to the first entry.
* `concatBlocks A`: the matrix `(A_1, …, A_j)` of size `k × j 2^k` of `j` blocks, and
  `transitionCount A r`, the transition count of its row `r`.
* `IsEquipartingMatrix d ℓ A`: `A` is an `ℓ`-equiparting matrix: its blocks are Gray codes, the
  last column of each block is the first column of the next, and one row has transition count
  `d − ℓ`, all other rows `d` (`IsEquipartingCount d ℓ (transitionCount A)`).
* The hyperoctahedral group `W_k = (ℤ/2)^k ⋊ 𝔖_k` (`TopComb.MassPartition.Wk k`) acts on bit
  vectors by `((β ⋊ σ) • c)_r = β_r + c_{σ⁻¹ r}` and hence on matrices column by column: it
  permutes the rows and inverts the bits of some rows. Two matrices are equivalent in the sense of
  the paper if they lie in one orbit. `transitionCount_smul`: the action permutes the transition
  counts of the rows.
* `equipartingMatrices j k d ℓ`: the `W_k`-invariant set of `ℓ`-equiparting matrices of size
  `k × j 2^k`, and `numEquiparting j k d ℓ`, the number of non-equivalent ones (the number of
  orbits).
-/

@[expose] public section

open Finset Function

namespace TopComb.GrayCode

open TopComb.MassPartition

variable {j k n : ℕ}

/-- The number of bit changes in row `r` of the binary matrix with columns `s 0, …, s (n − 1)`,
not counting a change from the last to the first entry. -/
def transitions (s : Fin n → Fin k → ZMod 2) (r : Fin k) : ℕ :=
  #{i : Fin n | ∃ h : i.1 + 1 < n, s i r ≠ s ⟨i.1 + 1, h⟩ r}

/-- A `k`-bit Gray code: a binary `k × 2^k` matrix whose columns are all bit vectors of length `k`,
two consecutive columns differing in exactly one bit. -/
def IsGrayCode (g : Fin (2 ^ k) → Fin k → ZMod 2) : Prop :=
  Bijective g ∧ ∀ i : Fin (2 ^ k), ∀ h : i.1 + 1 < 2 ^ k, hammingDist (g i) (g ⟨i.1 + 1, h⟩) = 1

instance (g : Fin (2 ^ k) → Fin k → ZMod 2) : Decidable (IsGrayCode g) := by
  unfold IsGrayCode; infer_instance

/-- The matrix `(A_1, …, A_j)` obtained by concatenating `j` blocks with `n` columns each; column
`c` of block `i` is column `c + n i`. -/
def concatBlocks (A : Fin j → Fin n → Fin k → ZMod 2) : Fin (j * n) → Fin k → ZMod 2 :=
  fun p => A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- The transition count of row `r` of the matrix `(A_1, …, A_j)`. -/
def transitionCount (A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2) (r : Fin k) : ℕ :=
  transitions (concatBlocks A) r

/-- One entry of `v` is `d − ℓ` and all other entries are `d`. -/
def IsEquipartingCount (d ℓ : ℕ) (v : Fin k → ℕ) : Prop :=
  ∃ r, v r = d - ℓ ∧ ∀ r', r' ≠ r → v r' = d

instance (d ℓ : ℕ) (v : Fin k → ℕ) : Decidable (IsEquipartingCount d ℓ v) := by
  unfold IsEquipartingCount; infer_instance

/-- An `ℓ`-equiparting matrix (Definition 1.1 of arXiv:1509.02959): `A = (A_1, …, A_j)` for Gray
codes `A_1, …, A_j`, the last column of `A_i` equal to the first column of `A_{i+1}`, one row of
transition count `d − ℓ` and all other rows of transition count `d`
(`IsEquipartingCount d ℓ (transitionCount A)`). -/
def IsEquipartingMatrix (d ℓ : ℕ) (A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2) : Prop :=
  (∀ i, IsGrayCode (A i)) ∧
    (∀ i : Fin j, ∀ h : i.1 + 1 < j,
      A i ⟨2 ^ k - 1, by have := Nat.two_pow_pos k; omega⟩ =
        A ⟨i.1 + 1, h⟩ ⟨0, Nat.two_pow_pos k⟩) ∧
    IsEquipartingCount d ℓ (transitionCount A)

instance (d ℓ : ℕ) (A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2) :
    Decidable (IsEquipartingMatrix d ℓ A) := by
  unfold IsEquipartingMatrix; infer_instance

/-! ### The action of `W_k` on rows -/

/-- `W_k` acting on bit vectors: `((β ⋊ σ) • c)_r = β_r + c_{σ⁻¹ r}`. On a matrix (acting on each
column) this permutes the rows by `σ` and then inverts the bits of the rows in `β`. -/
instance instMulActionWkBits : MulAction (Wk k) (Fin k → ZMod 2) where
  smul g c r := Multiplicative.toAdd g.left r + c (g.right.symm r)
  one_smul c := by
    funext r
    change Multiplicative.toAdd (1 : Wk k).left r + c ((1 : Wk k).right.symm r) = c r
    simp [perm_one_symm_apply]
  mul_smul g h c := by
    funext r
    change Multiplicative.toAdd (g * h).left r + c ((g * h).right.symm r) =
      Multiplicative.toAdd g.left r +
        (Multiplicative.toAdd h.left (g.right.symm r) + c (h.right.symm (g.right.symm r)))
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, toAdd_mul,
      toAdd_permAut, Pi.add_apply, comp_apply]
    rw [add_assoc]
    rfl

theorem wk_smul_apply (g : Wk k) (c : Fin k → ZMod 2) (r : Fin k) :
    (g • c) r = Multiplicative.toAdd g.left r + c (g.right.symm r) := rfl

theorem transitions_smul (g : Wk k) (s : Fin n → Fin k → ZMod 2) (r : Fin k) :
    transitions (fun i => g • s i) r = transitions s (g.right.symm r) := by
  unfold transitions
  congr 1
  ext i
  simp [wk_smul_apply]

theorem concatBlocks_smul (g : Wk k) (A : Fin j → Fin n → Fin k → ZMod 2) :
    concatBlocks (g • A) = fun p => g • concatBlocks A p := rfl

/-- The action permutes the transition counts of the rows. -/
theorem transitionCount_smul (g : Wk k) (A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2) (r : Fin k) :
    transitionCount (g • A) r = transitionCount A (g.right.symm r) := by
  rw [transitionCount, concatBlocks_smul, transitions_smul]; rfl

theorem hammingDist_wk_smul (g : Wk k) (a b : Fin k → ZMod 2) :
    hammingDist (g • a) (g • b) = hammingDist a b := by
  unfold hammingDist
  refine Finset.card_nbij' (fun r => g.right.symm r) (fun r => g.right r) ?_ ?_ ?_ ?_
  · intro r hr; simpa [wk_smul_apply] using hr
  · intro r hr; simpa [wk_smul_apply] using hr
  · intro r _; simp
  · intro r _; simp

theorem IsGrayCode.smul {g : Fin (2 ^ k) → Fin k → ZMod 2} (hg : IsGrayCode g) (w : Wk k) :
    IsGrayCode (w • g) := by
  refine ⟨?_, fun i h => ?_⟩
  · exact (MulAction.bijective w).comp hg.1
  · change hammingDist (w • g i) (w • g ⟨i.1 + 1, h⟩) = 1
    rw [hammingDist_wk_smul]; exact hg.2 i h

theorem IsEquipartingMatrix.smul {d ℓ : ℕ} {A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2}
    (hA : IsEquipartingMatrix d ℓ A) (g : Wk k) : IsEquipartingMatrix d ℓ (g • A) := by
  obtain ⟨hgray, hchain, r, hr, hr'⟩ := hA
  refine ⟨fun i => (hgray i).smul g, fun i h => ?_, g.right r, ?_, fun r' hne => ?_⟩
  · change g • A i _ = g • A _ _
    rw [hchain i h]
  · rw [transitionCount_smul]; simpa using hr
  · rw [transitionCount_smul]
    exact hr' _ fun h => hne (by rw [← h]; simp)

/-- The `W_k`-invariant set of `ℓ`-equiparting matrices of size `k × j 2^k`. -/
def equipartingMatrices (j k d ℓ : ℕ) :
    SubMulAction (Wk k) (Fin j → Fin (2 ^ k) → Fin k → ZMod 2) where
  carrier := {A | IsEquipartingMatrix d ℓ A}
  smul_mem' g _ hA := IsEquipartingMatrix.smul hA g

theorem mem_equipartingMatrices {d ℓ : ℕ} {A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2} :
    A ∈ equipartingMatrices j k d ℓ ↔ IsEquipartingMatrix d ℓ A := Iff.rfl

/-- The number of non-equivalent `ℓ`-equiparting matrices of size `k × j 2^k`: the number of
`W_k`-orbits of `ℓ`-equiparting matrices (`N(j, k, d)` in Remark 4.10 of arXiv:1509.02959). -/
noncomputable def numEquiparting (j k d ℓ : ℕ) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (Wk k) (equipartingMatrices j k d ℓ))

end TopComb.GrayCode
