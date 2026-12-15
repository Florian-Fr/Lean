module

public import TopComb.OddMaps.LatticeCodes
public import TopComb.Rips.Critical.RegularSimplex

@[expose] public section

/-!
# Block-simplex projective codes

Split `ℝ^D` into `k` orthogonal coordinate blocks, each of dimension at least `b`, and place a
centered regular simplex in each block: a block of dimension `s` carries `s + 1` unit vectors
with pairwise inner product `−1/s`, and vectors of different blocks are orthogonal. This gives
`D + k` unit vectors whose pairwise inner products have absolute value at most `1/b`
(`TopComb.OddMaps.exists_blockSimplex_code`), hence `p_{d+1+k}(ℝP^d) ≥ arccos (1/b)` whenever
`k b ≤ d + 1` (`TopComb.OddMaps.arccos_inv_le_projCode`). For fixed `k` the bound tends to `π/2`
as `d` grows, which is the input of Corollary 3.2 of arXiv:2106.14677. The step from one block to
the next, two codes in orthogonal coordinate blocks combined into one code with the same coherence
bound, is the public `TopComb.OddMaps.exists_code_orthogonal_append`.
-/

noncomputable section
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace TopComb.OddMaps

open Rips

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The first coordinate block of `ℝ^{p+q}`. -/
private def inl (p q : ℕ) (v : Euc p) : Euc (p + q) :=
  WithLp.toLp 2 (Fin.append (WithLp.ofLp v) 0)

/-- The second coordinate block of `ℝ^{p+q}`. -/
private def inr (p q : ℕ) (w : Euc q) : Euc (p + q) :=
  WithLp.toLp 2 (Fin.append 0 (WithLp.ofLp w))

private theorem inner_inl_inl {p q : ℕ} (v v' : Euc p) :
    ⟪inl p q v, inl p q v'⟫ = ⟪v, v'⟫ := by
  simp [inl, PiLp.inner_apply, Fin.sum_univ_add]

private theorem inner_inr_inr {p q : ℕ} (w w' : Euc q) :
    ⟪inr p q w, inr p q w'⟫ = ⟪w, w'⟫ := by
  simp [inr, PiLp.inner_apply, Fin.sum_univ_add]

private theorem inner_inl_inr {p q : ℕ} (v : Euc p) (w : Euc q) :
    ⟪inl p q v, inr p q w⟫ = 0 := by
  simp [inl, inr, PiLp.inner_apply, Fin.sum_univ_add]

private theorem inner_inr_inl {p q : ℕ} (w : Euc q) (v : Euc p) :
    ⟪inr p q w, inl p q v⟫ = 0 := by
  rw [real_inner_comm, inner_inl_inr]

/-- Two codes in orthogonal coordinate blocks combine into one code with the same coherence
bound. -/
theorem exists_code_orthogonal_append {p q m m' : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {x : Fin m → EuclideanSpace ℝ (Fin p)} (hx1 : ∀ i, ⟪x i, x i⟫ = 1)
    (hx : ∀ i j, i ≠ j → |⟪x i, x j⟫| ≤ c)
    {y : Fin m' → EuclideanSpace ℝ (Fin q)} (hy1 : ∀ i, ⟪y i, y i⟫ = 1)
    (hy : ∀ i j, i ≠ j → |⟪y i, y j⟫| ≤ c) :
    ∃ z : Fin (m + m') → EuclideanSpace ℝ (Fin (p + q)),
      (∀ i, ⟪z i, z i⟫ = 1) ∧ ∀ i j, i ≠ j → |⟪z i, z j⟫| ≤ c := by
  refine ⟨Fin.append (fun i => inl p q (x i)) (fun i => inr p q (y i)), ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left, inner_inl_inl, hx1]
    · simp only [Fin.append_right, inner_inr_inr, hy1]
  · intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, inner_inl_inl]
        exact hx i j fun h => hij (h ▸ rfl)
      | right j => simp only [Fin.append_left, Fin.append_right, inner_inl_inr, abs_zero, hc]
    | right i =>
      induction j using Fin.addCases with
      | left j => simp only [Fin.append_left, Fin.append_right, inner_inr_inl, abs_zero, hc]
      | right j =>
        simp only [Fin.append_right, inner_inr_inr]
        exact hy i j fun h => hij (h ▸ rfl)

/-- The centered regular simplex: `D + 1` unit vectors of `ℝ^D` with pairwise inner product
`−1/D`. -/
private theorem simplex_code {D b : ℕ} (hb : 1 ≤ b) (hD : b ≤ D) :
    ∃ x : Fin (D + 1) → Euc D, (∀ i, ⟪x i, x i⟫ = 1) ∧
      ∀ i j, i ≠ j → |⟪x i, x j⟫| ≤ 1 / b := by
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  refine ⟨fun i => (RegularSimplex.vertex n i).val, fun i => ?_, fun i j hij => ?_⟩
  · rw [real_inner_self_eq_norm_sq, unit, one_pow]
  · rw [RegularSimplex.inner_vertex_ne hij, abs_div, abs_neg, abs_one,
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hbn : (b : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hD
    exact one_div_le_one_div_of_le hb' hbn

/-- `k` orthogonal blocks of dimension at least `b` in `ℝ^D` carry `D + k` unit vectors whose
pairwise inner products have absolute value at most `1/b` (block-simplex code). -/
theorem exists_blockSimplex_code {k b D : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) (hD : k * b ≤ D) :
    ∃ x : Fin (D + k) → EuclideanSpace ℝ (Fin D), (∀ i, ‖x i‖ = 1) ∧
      ∀ i j, i ≠ j → |⟪x i, x j⟫| ≤ 1 / b := by
  suffices h : ∃ x : Fin (D + k) → Euc D, (∀ i, ⟪x i, x i⟫ = 1) ∧
      ∀ i j, i ≠ j → |⟪x i, x j⟫| ≤ 1 / b by
    obtain ⟨x, hx1, hx⟩ := h
    refine ⟨x, fun i => ?_, hx⟩
    have h1 := hx1 i
    rw [real_inner_self_eq_norm_sq] at h1
    have hn := norm_nonneg (x i)
    nlinarith
  induction k, hk using Nat.le_induction generalizing D with
  | base => exact simplex_code hb (by simpa using hD)
  | succ k hk ih =>
    obtain ⟨D', rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ D by nlinarith)
    obtain ⟨x, hx1, hx⟩ := simplex_code (D := b) hb le_rfl
    obtain ⟨y, hy1, hy⟩ := ih (D := D') (by nlinarith)
    obtain ⟨z, hz1, hz⟩ := exists_code_orthogonal_append (by positivity) hx1 hx hy1 hy
    have he : b + D' + (k + 1) = b + 1 + (D' + k) := by omega
    refine ⟨fun i => z (Fin.cast he i), fun i => hz1 _, fun i j hij => hz _ _ ?_⟩
    exact fun h => hij (Fin.cast_injective he h)

/-- The block-simplex code: `p_{d+1+k}(ℝP^d) ≥ arccos (1/b)` whenever `k b ≤ d + 1`, for
`k, b ≥ 1` (projective codes as in Section 1 of arXiv:2106.14677). -/
theorem arccos_inv_le_projCode {d k b : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) (hd : k * b ≤ d + 1) :
    Real.arccos (1 / b) ≤ projCode d (d + 1 + k) := by
  obtain ⟨x, hx1, hx⟩ := exists_blockSimplex_code hk hb hd
  let u : Fin (d + 1 + k) → S d := fun i => ⟨x i, mem_sphere_zero_iff_norm.mpr (hx1 i)⟩
  exact le_projCode_of_lifted_code (by omega) u fun i j hij =>
    arccos_le_sep_of_abs_inner_le (hx i j hij)

end TopComb.OddMaps
