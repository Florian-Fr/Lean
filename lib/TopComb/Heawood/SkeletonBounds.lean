module

public import TopComb.Heawood.SkeletonComplexes
public import TopComb.Heawood.SkeletonNumbers

/-!
# Complete complexes and joins in manifolds

Let `β` be the dimension of `H_k(M; ℤ/2)`, which is assumed to be finite.  If it is infinite, there
is nothing to prove. The predicate `TopComb.Heawood.JoinBounds k M` consists of the two bounds for
joins `[n]^{*(k+1)}` that have a homological `ℤ/2`-embedding in `M`,

* `β ≥ 2^{1-(k+1)^2} n^{k+1} - (2k+3) n^k` for `n ≥ 4`, and
* `β ≥ 1` for `n = 3`.

It is a hypothesis here, and it is proved elsewhere for manifolds of dimension `2k`; so the theorems
of this file are intermediate results.  They derive the consequences, with constants that depend
only on `k`:

* `TopComb.Heawood.JoinBounds.of_large`: `β ≥ 2^{-(k+1)^2} n^{k+1}` for `n ≥ (2k+3) 2^{(k+1)^2}`;
* `TopComb.Heawood.JoinBounds.of_three_le`: `β ≥ c_k n^{k+1}` for all `n ≥ 3`;
* `TopComb.Heawood.skeleton_bounds`: the three bounds for the complete complexes `Δ_n^k`.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.InvolutionDegree TopComb.EquivariantDiagonal

namespace TopComb.Heawood

/-- The Betti number `β_k(M)` modulo two; it is zero if the homology group is not finite. -/
def betti (k : ℕ) (M : Type) [TopologicalSpace M] : ℕ := Module.finrank (ZMod 2) (H M k)

/-- The bounds for the joins `[n]^{*(k+1)}` that have a homological `ℤ/2`-embedding in `M`. -/
structure JoinBounds (k : ℕ) (M : Type) [TopologicalSpace M] : Prop where
  four_le : ∀ n : ℕ, 4 ≤ n → Embeds (joinComplex k n) k M →
    2 / 2 ^ ((k + 1) ^ 2) * (n : ℝ) ^ (k + 1) - (2 * k + 3) * (n : ℝ) ^ k ≤ betti k M
  three : Embeds (joinComplex k 3) k M → 1 ≤ betti k M

/-- The number `(2k + 3) 2^{(k+1)^2}`. -/
def largeSize (k : ℕ) : ℕ := (2 * k + 3) * 2 ^ ((k + 1) ^ 2)

/-- The constant in the bound for joins: the minimum of `2^{-(k+1)^2}` and
`((2k + 3) 2^{(k+1)^2})^{-(k+1)}`. -/
def joinConst (k : ℕ) : ℝ := min (1 / 2 ^ ((k + 1) ^ 2)) (1 / (largeSize k : ℝ) ^ (k + 1))

/-- The constant in the lower bound for complete complexes. -/
def skeletonConst (k : ℕ) : ℝ := joinConst k / (2 * k + 2) ^ (k + 1)

/-- The constant in the upper bound for the number of vertices of complete complexes. -/
def vertexConst (k : ℕ) : ℝ :=
  max (3 * k + 2 : ℝ) ((skeletonConst k ^ ((1 : ℝ) / (k + 1)))⁻¹)

theorem four_le_largeSize (k : ℕ) : 4 ≤ largeSize k := by
  have h : 2 ^ 1 ≤ 2 ^ ((k + 1) ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ (Nat.succ_pos k))
  calc 4 ≤ (2 * k + 3) * 2 ^ 1 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem joinConst_pos (k : ℕ) : 0 < joinConst k := by
  have h' : 0 < largeSize k := lt_of_lt_of_le (by norm_num) (four_le_largeSize k)
  have h : (0 : ℝ) < largeSize k := by exact_mod_cast h'
  exact lt_min (by positivity) (by positivity)

theorem skeletonConst_pos (k : ℕ) : 0 < skeletonConst k :=
  div_pos (joinConst_pos k) (by positivity)

theorem vertexConst_ge (k : ℕ) : (3 * k + 2 : ℝ) ≤ vertexConst k := le_max_left _ _

theorem vertexConst_pos (k : ℕ) : 0 < vertexConst k :=
  lt_of_lt_of_le (by positivity) (vertexConst_ge k)

variable {k n : ℕ} {M : Type} [TopologicalSpace M]

/-- The bound `β_k(M) ≥ 2^{-(k+1)^2} n^{k+1}` for `n ≥ (2k+3) 2^{(k+1)^2}`. -/
theorem JoinBounds.of_large (h : JoinBounds k M) (hn : largeSize k ≤ n)
    (hK : Embeds (joinComplex k n) k M) :
    1 / 2 ^ ((k + 1) ^ 2) * (n : ℝ) ^ (k + 1) ≤ betti k M := by
  have h1 := h.four_le n ((four_le_largeSize k).trans hn) hK
  have h2 : ((2 * k + 3) * 2 ^ ((k + 1) ^ 2) : ℝ) ≤ n := by
    have : ((largeSize k : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    simpa [largeSize] using this
  have h3 : (2 * k + 3 : ℝ) * (n : ℝ) ^ k ≤ 1 / 2 ^ ((k + 1) ^ 2) * (n : ℝ) ^ (k + 1) := by
    have h4 : (2 * k + 3 : ℝ) ≤ 1 / 2 ^ ((k + 1) ^ 2) * n := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact h2
    calc (2 * k + 3 : ℝ) * (n : ℝ) ^ k ≤ 1 / 2 ^ ((k + 1) ^ 2) * n * (n : ℝ) ^ k := by gcongr
      _ = _ := by ring
  have h5 : 2 / 2 ^ ((k + 1) ^ 2) * (n : ℝ) ^ (k + 1) =
      1 / 2 ^ ((k + 1) ^ 2) * (n : ℝ) ^ (k + 1) + 1 / 2 ^ ((k + 1) ^ 2) * (n : ℝ) ^ (k + 1) := by
    ring
  linarith

/-- The bound `β_k(M) ≥ c_k n^{k+1}` for all `n ≥ 3`. -/
theorem JoinBounds.of_three_le (h : JoinBounds k M) (hn : 3 ≤ n)
    (hK : Embeds (joinComplex k n) k M) :
    joinConst k * (n : ℝ) ^ (k + 1) ≤ betti k M := by
  rcases Nat.lt_or_ge n (largeSize k) with hl | hl
  · have h1 : (1 : ℝ) ≤ betti k M := by exact_mod_cast h.three (embeds_join_mono hn hK)
    refine le_trans ?_ h1
    have h2 : (0 : ℝ) < largeSize k := by exact_mod_cast (by omega : 0 < largeSize k)
    calc joinConst k * (n : ℝ) ^ (k + 1)
        ≤ 1 / (largeSize k : ℝ) ^ (k + 1) * (largeSize k : ℝ) ^ (k + 1) := by
          gcongr
          exact min_le_right _ _
      _ = 1 := by rw [one_div, inv_mul_cancel₀ (by positivity)]
  · refine le_trans ?_ (h.of_large hl hK)
    gcongr
    exact min_le_left _ _

/-- **Complete complexes in manifolds.** There are constants `c' > 0` and `C > 0`, which depend only
on `k`, such that the following holds for every `M` with the bounds for joins and for every `n` for
which `Δ_n^k` has a homological `ℤ/2`-embedding in `M`.

1. If `n ≥ 3k + 2`, then `β_k(M) ≥ c' n^{k+1}`.
2. If `s = ⌊(n+1)/(k+1)⌋ ≥ (2k+3) 2^{(k+1)^2}`, then `β_k(M) ≥ 2^{-(k+1)^2} s^{k+1}`.
3. `n ≤ C (1 + β_k(M)^{1/(k+1)})`. -/
theorem skeleton_bounds (k : ℕ) : ∃ c' C : ℝ, 0 < c' ∧ 0 < C ∧
    ∀ (M : Type) [TopologicalSpace M], JoinBounds k M → ∀ n : ℕ,
      Embeds (completeComplex k n) k M →
      (3 * k + 2 ≤ n → c' * (n : ℝ) ^ (k + 1) ≤ betti k M) ∧
      ((2 * k + 3) * 2 ^ ((k + 1) ^ 2) ≤ (n + 1) / (k + 1) →
        1 / 2 ^ ((k + 1) ^ 2) * (((n + 1) / (k + 1) : ℕ) : ℝ) ^ (k + 1) ≤ betti k M) ∧
      (n : ℝ) ≤ C * (1 + (betti k M : ℝ) ^ ((1 : ℝ) / (k + 1))) := by
  refine ⟨skeletonConst k, vertexConst k, skeletonConst_pos k, vertexConst_pos k,
    fun M _ hM n hK => ?_⟩
  have hJ : Embeds (joinComplex k ((n + 1) / (k + 1))) k M :=
    embeds_join_of_embeds_complete (Nat.mul_div_le _ _) hK
  have h1 : 3 * k + 2 ≤ n → skeletonConst k * (n : ℝ) ^ (k + 1) ≤ betti k M := fun hn =>
    skeleton_lower_bound (joinConst_pos k).le hn (hM.of_three_le (three_le_div hn) hJ)
  exact ⟨h1, fun hs => hM.of_large hs hJ,
    skeleton_upper_bound (skeletonConst_pos k) (Nat.cast_nonneg _) h1⟩

end TopComb.Heawood
