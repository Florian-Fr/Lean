module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# The Cramer cancellation lemma

An affine map on an `(n+1)`-simplex `[a₀, …, a_{n+1}]` with values `aⱼ ∈ ℝ^n` has its zero set on
a segment. In general position the segment meets the boundary in two facets with opposite signs:

`∑ⱼ (-1)^j · facetSign a j = 0`,

where `facetSign a j` is the sign of the facet determinant `det [â_k]_{k ≠ j}` (`âₖ = (aₖ, 1)`) if
the facet opposite `aⱼ` contains a zero, and `0` otherwise.

Proof. `κⱼ = (-1)^j det [â_k]_{k ≠ j}` spans the kernel of `[â₀ ⋯ â_{n+1}]` (Laplace expansion of a
determinant with a repeated row, `sum_kap_smul`), and `∑ κⱼ = 0`. The solutions `λ ≥ 0` of
`∑ λⱼ âⱼ = (0, 1)` form a segment `λ + sκ`. A facet `j` contains a zero iff the segment ends on it,
and the two ends have `κ` of opposite signs.

The proof of `obstructionInput` does not use this lemma; it uses the radial collar of
`Collar.lean` instead.
-/

noncomputable section

open Finset Matrix

namespace AdmissiblePrescribable

namespace Obstruction

variable {n : ℕ}

/-- The lift `(v, 1) ∈ ℝ^{n+1}`. -/
def lift (v : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.snoc v 1

@[simp]
theorem lift_last (v : Fin n → ℝ) : lift v (Fin.last n) = 1 := by simp [lift]

/-- The facet matrix `[â_k]_{k ≠ j}` (columns in increasing order). -/
def facetMat (a : Fin (n + 2) → Fin n → ℝ) (j : Fin (n + 2)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i k => lift (a (j.succAbove k)) i

/-- The kernel vector `κⱼ = (-1)^j det [â_k]_{k ≠ j}`. -/
def kap (a : Fin (n + 2) → Fin n → ℝ) (j : Fin (n + 2)) : ℝ :=
  (-1) ^ (j : ℕ) * (facetMat a j).det

/-- `κ` is in the kernel: `∑ⱼ κⱼ âⱼ = 0`. -/
theorem sum_kap_smul (a : Fin (n + 2) → Fin n → ℝ) : ∑ j, kap a j • lift (a j) = 0 := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  let A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    Matrix.of fun p j => Fin.cases (lift (a j) i) (fun q => lift (a j) q) p
  have hA : A.det = 0 := by
    refine Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm ?_
    funext j
    simp [A]
  rw [Matrix.det_succ_row_zero] at hA
  rw [← hA]
  refine sum_congr rfl fun j _ => ?_
  have : A.submatrix Fin.succ j.succAbove = facetMat a j := by
    ext p k
    simp [A, facetMat]
  rw [this, kap]
  simp [A]
  ring

theorem sum_kap (a : Fin (n + 2) → Fin n → ℝ) : ∑ j, kap a j = 0 := by
  have := congrFun (sum_kap_smul a) (Fin.last n)
  simpa using this

theorem kap_ne_zero {a : Fin (n + 2) → Fin n → ℝ} (hdet : ∀ j, (facetMat a j).det ≠ 0)
    (j : Fin (n + 2)) : kap a j ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (hdet j)

/-- The kernel of `[â₀ ⋯ â_{n+1}]` is spanned by `κ`. -/
theorem eq_smul_kap {a : Fin (n + 2) → Fin n → ℝ} (hdet : ∀ j, (facetMat a j).det ≠ 0)
    (μ : Fin (n + 2) → ℝ) (hμ : ∑ j, μ j • lift (a j) = 0) :
    μ = (μ 0 / kap a 0) • kap a := by
  set ν := μ - (μ 0 / kap a 0) • kap a with hν
  have hν0 : ν 0 = 0 := by
    simp [hν, div_mul_cancel₀ _ (kap_ne_zero hdet 0)]
  have hνsum : ∑ j, ν j • lift (a j) = 0 := by
    simp only [hν, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, sum_sub_distrib, hμ,
      mul_smul, ← smul_sum, sum_kap_smul, smul_zero, sub_zero]
  have hmul : facetMat a 0 *ᵥ (fun k => ν k.succ) = 0 := by
    funext i
    have := congrFun hνsum i
    rw [Fin.sum_univ_succ, hν0, zero_smul, zero_add] at this
    simpa [Matrix.mulVec, dotProduct, facetMat, mul_comm] using this
  have h0 : (fun k : Fin (n + 1) => ν k.succ) = 0 := by
    by_contra hne
    exact hdet 0 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hne, hmul⟩)
  have hνz : ν = 0 := by
    funext j
    refine Fin.cases hν0 (fun k => ?_) j
    exact congrFun h0 k
  rw [hν, sub_eq_zero] at hνz
  exact hνz

/-- The nonnegative solutions of `∑ λⱼ âⱼ = (0, 1)`: barycentric coordinates of zeros. -/
def solSet (a : Fin (n + 2) → Fin n → ℝ) : Set (Fin (n + 2) → ℝ) :=
  {l | (∀ k, 0 ≤ l k) ∧ ∑ k, l k • lift (a k) = lift 0}

open scoped Classical in
/-- The sign of the facet opposite `aⱼ` if it contains a zero, else `0`. -/
def facetSign (a : Fin (n + 2) → Fin n → ℝ) (j : Fin (n + 2)) : ℤ :=
  if ∃ l ∈ solSet a, l j = 0 then ((SignType.sign (facetMat a j).det : SignType) : ℤ) else 0

/-- Moving along a kernel direction `κ` with a positive entry reaches a facet where `κ < 0`. -/
theorem exists_opp {a : Fin (n + 2) → Fin n → ℝ} {l : Fin (n + 2) → ℝ} (hl : l ∈ solSet a)
    (κ : Fin (n + 2) → ℝ) (hκ : ∑ k, κ k • lift (a k) = 0) (hsum : ∑ k, κ k = 0)
    {j : Fin (n + 2)} (hj : 0 < κ j) : ∃ j', κ j' < 0 ∧ ∃ l' ∈ solSet a, l' j' = 0 := by
  have hT : (univ.filter fun k => κ k < 0).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    have : 0 < ∑ k, κ k :=
      lt_of_lt_of_le hj (single_le_sum (fun k _ => not_lt.1 (h (mem_univ k))) (mem_univ j))
    linarith
  obtain ⟨j', hj'T, hmin⟩ := exists_min_image _ (fun k => l k / (-κ k)) hT
  have hj'neg : κ j' < 0 := (mem_filter.1 hj'T).2
  set s := l j' / (-κ j')
  have hs : 0 ≤ s := div_nonneg (hl.1 j') (by linarith)
  refine ⟨j', hj'neg, l + s • κ, ⟨fun k => ?_, ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hk : κ k < 0
    · have h1 := hmin k (mem_filter.2 ⟨mem_univ k, hk⟩)
      have h2 : s * (-κ k) ≤ l k := by
        have := (le_div_iff₀ (by linarith : 0 < -κ k)).1 h1
        linarith
      nlinarith
    · nlinarith [hl.1 k, not_lt.1 hk]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, sum_add_distrib, hl.2,
      mul_smul, ← smul_sum, hκ, smul_zero, add_zero]
  · have hne : κ j' ≠ 0 := hj'neg.ne
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, s]
    field_simp
    ring

/-- At most one facet with a zero has `κ > 0`. -/
theorem eq_of_pos {a : Fin (n + 2) → Fin n → ℝ} {κ : Fin (n + 2) → ℝ}
    (hdiff : ∀ l ∈ solSet a, ∀ l' ∈ solSet a, ∃ s : ℝ, l' = l + s • κ)
    (hgen : ∀ l ∈ solSet a, ∀ j j', l j = 0 → l j' = 0 → j = j')
    {j₁ j₂ : Fin (n + 2)} (h₁ : 0 < κ j₁) (h₂ : 0 < κ j₂) {l₁ l₂ : Fin (n + 2) → ℝ}
    (hl₁ : l₁ ∈ solSet a) (hl₂ : l₂ ∈ solSet a) (hz₁ : l₁ j₁ = 0) (hz₂ : l₂ j₂ = 0) :
    j₁ = j₂ := by
  obtain ⟨s, rfl⟩ := hdiff l₁ hl₁ l₂ hl₂
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have := hl₂.1 j₁
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz₁, zero_add] at this
    nlinarith
  · simp only [zero_smul, add_zero] at hz₂
    exact hgen l₁ hl₁ j₁ j₂ hz₁ hz₂
  · have := hl₁.1 j₂
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz₂
    nlinarith

/-- **Cramer cancellation.** In general position, the signed facet zeros of an affine map on an
`(n+1)`-simplex cancel. -/
theorem sum_facetSign {a : Fin (n + 2) → Fin n → ℝ} (hdet : ∀ j, (facetMat a j).det ≠ 0)
    (hgen : ∀ l ∈ solSet a, ∀ j j', l j = 0 → l j' = 0 → j = j') :
    ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) * facetSign a j = 0 := by
  classical
  have hk := kap_ne_zero hdet
  have hdiff : ∀ l ∈ solSet a, ∀ l' ∈ solSet a, ∃ s : ℝ, l' = l + s • kap a := by
    intro l hl l' hl'
    refine ⟨(l' - l) 0 / kap a 0, ?_⟩
    have := eq_smul_kap hdet (l' - l) (by
      simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, hl.2, hl'.2, sub_self])
    rw [← this]
    abel
  have hdiff' : ∀ l ∈ solSet a, ∀ l' ∈ solSet a, ∃ s : ℝ, l' = l + s • (-kap a) := by
    intro l hl l' hl'
    obtain ⟨s, hs⟩ := hdiff l hl l' hl'
    exact ⟨-s, by rw [hs, smul_neg, neg_smul, neg_neg]⟩
  set Z := univ.filter fun j => ∃ l ∈ solSet a, l j = 0
  -- each term is the sign of `κⱼ` on `Z`
  have hterm : ∀ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) * facetSign a j =
      if j ∈ Z then ((SignType.sign (kap a j) : SignType) : ℤ) else 0 := by
    intro j
    simp only [facetSign, Z, mem_filter, mem_univ, true_and]
    split_ifs
    · rw [kap]
      rcases Nat.even_or_odd (j : ℕ) with h | h
      · rw [h.neg_one_pow, h.neg_one_pow, one_mul, one_mul]
      · rw [h.neg_one_pow, h.neg_one_pow, neg_one_mul, neg_one_mul, Left.sign_neg, SignType.coe_neg]
    · simp
  simp only [hterm, sum_ite_mem, univ_inter]
  set P := Z.filter fun j => 0 < kap a j
  set M := Z.filter fun j => kap a j < 0
  have hZ : ∑ j ∈ Z, ((SignType.sign (kap a j) : SignType) : ℤ) = #P - #M := by
    rw [← sum_filter_add_sum_filter_not Z (fun j => 0 < kap a j)]
    have h1 : ∑ j ∈ P, ((SignType.sign (kap a j) : SignType) : ℤ) = #P := by
      rw [card_eq_sum_ones, Nat.cast_sum]
      exact sum_congr rfl fun j hj => by simp [sign_pos (mem_filter.1 hj).2]
    have hPM : Z.filter (fun j => ¬ 0 < kap a j) = M := by
      refine filter_congr fun j _ => ?_
      exact ⟨fun h => lt_of_le_of_ne (not_lt.1 h) (hk j), fun h => not_lt.2 h.le⟩
    have h2 : ∑ j ∈ M, ((SignType.sign (kap a j) : SignType) : ℤ) = -#M := by
      rw [card_eq_sum_ones, Nat.cast_sum, ← sum_neg_distrib]
      exact sum_congr rfl fun j hj => by simp [sign_neg (mem_filter.1 hj).2]
    rw [h1, hPM, h2]
    ring
  rw [hZ]
  have hP1 : #P ≤ 1 := card_le_one.2 fun j₁ h₁ j₂ h₂ => by
    obtain ⟨hZ₁, hp₁⟩ := mem_filter.1 h₁
    obtain ⟨hZ₂, hp₂⟩ := mem_filter.1 h₂
    obtain ⟨l₁, hl₁, hz₁⟩ := (mem_filter.1 hZ₁).2
    obtain ⟨l₂, hl₂, hz₂⟩ := (mem_filter.1 hZ₂).2
    exact eq_of_pos hdiff hgen hp₁ hp₂ hl₁ hl₂ hz₁ hz₂
  have hM1 : #M ≤ 1 := card_le_one.2 fun j₁ h₁ j₂ h₂ => by
    obtain ⟨hZ₁, hp₁⟩ := mem_filter.1 h₁
    obtain ⟨hZ₂, hp₂⟩ := mem_filter.1 h₂
    obtain ⟨l₁, hl₁, hz₁⟩ := (mem_filter.1 hZ₁).2
    obtain ⟨l₂, hl₂, hz₂⟩ := (mem_filter.1 hZ₂).2
    exact eq_of_pos (κ := -kap a) hdiff' hgen (by simpa using hp₁) (by simpa using hp₂)
      hl₁ hl₂ hz₁ hz₂
  have hneg : ∑ k, (-kap a) k • lift (a k) = 0 := by
    simp [neg_smul, sum_neg_distrib, sum_kap_smul]
  have hnegs : ∑ k, (-kap a) k = 0 := by simp [sum_neg_distrib, sum_kap]
  have hPM : P.Nonempty ↔ M.Nonempty := by
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨hjZ, hjp⟩ := mem_filter.1 hj
      obtain ⟨l, hl, -⟩ := (mem_filter.1 hjZ).2
      obtain ⟨j', hj', l', hl', hz'⟩ := exists_opp hl (kap a) (sum_kap_smul a) (sum_kap a) hjp
      exact ⟨j', mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, l', hl', hz'⟩, hj'⟩⟩
    · rintro ⟨j, hj⟩
      obtain ⟨hjZ, hjp⟩ := mem_filter.1 hj
      obtain ⟨l, hl, -⟩ := (mem_filter.1 hjZ).2
      obtain ⟨j', hj', l', hl', hz'⟩ :=
        exists_opp hl (-kap a) hneg hnegs (j := j) (by simpa using hjp)
      exact ⟨j', mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, l', hl', hz'⟩, by simpa using hj'⟩⟩
  have : #P = #M := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hP1 with h | h <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hM1 with h' | h'
    · rw [h, h']
    · exact absurd (hPM.2 (card_pos.1 (by omega))) (by rw [← card_pos]; omega)
    · exact absurd (hPM.1 (card_pos.1 (by omega))) (by rw [← card_pos]; omega)
    · rw [h, h']
  rw [this, sub_self]

end Obstruction

end AdmissiblePrescribable

end
