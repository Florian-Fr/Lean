module

public import TopComb.MetricEmbeddings.Distortion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TopComb.MetricEmbeddings.RandomDistanceSets

/-!
# Embeddings of finite metric spaces into `ℓ_∞`

A finite metric space with `n` points embeds isometrically into `ℓ_∞^n` by the distances to all
points, and one of these coordinates can be left out. With the distortion `2 q - 1` allowed, about
`q n^(1/q) ln n` coordinates suffice; they are distances to suitable subsets. The space `ℓ_∞^d` is
the function space `Fin d → ℝ` with the supremum metric. All results hold for pseudometric spaces.

## Main results

* `isometry_dist_of_forall_ne`, `exists_isometry_pi_card_sub_one`: the isometric embeddings.
* `exists_isDEmbedding_pi_of_card`: a `(2 q - 1)`-embedding into `ℓ_∞^d`,
  `d = q ⌈24 n^(1/q) ln n⌉`.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Proposition 15.6.1 and Theorem 15.6.2.
* J. Matoušek, *On the distortion required for embedding finite metric spaces into normed spaces*,
  Israel J. Math. 93 (1996), 333–344.
-/

public section

open Finset Metric TopComb.FiniteSample

namespace TopComb.MetricEmbeddings

variable {V : Type*} [PseudoMetricSpace V] [Fintype V]

omit [Fintype V] in
/-- **Distances to points as coordinates.** Let `a_i` be finitely many points of a metric space `V`
that are all points of `V` with at most one exception `v₀`. Then the map that sends `u` to its
distances from the points `a_i` is an isometric embedding into the space `ℓ_∞`.
(J. Matoušek, *Lectures on Discrete Geometry*, Proposition 15.6.1 and the remark after it.) -/
theorem isometry_dist_of_forall_ne {ι : Type*} [Fintype ι] {a : ι → V} (v₀ : V)
    (ha : ∀ v, v ≠ v₀ → ∃ i, a i = v) : Isometry fun (u : V) (i : ι) => dist u (a i) := by
  refine Isometry.of_dist_eq fun u v => le_antisymm ?_ ?_
  · refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    rw [Real.dist_eq]
    exact abs_dist_sub_le u v (a i)
  · by_cases hu : u = v₀
    · by_cases hv : v = v₀
      · simp [hu, hv]
      · obtain ⟨i, rfl⟩ := ha v hv
        exact le_trans (by simp) (dist_le_pi_dist _ _ i)
    · obtain ⟨i, rfl⟩ := ha u hu
      exact le_trans (by simp [dist_comm]) (dist_le_pi_dist _ _ i)

/-- **Fréchet's embedding.** A metric space with `n` points embeds isometrically into
`ℓ_∞^(n - 1)`. (J. Matoušek, *Lectures on Discrete Geometry*, Section 15.6, p. 385.) -/
theorem exists_isometry_pi_card_sub_one : ∃ f : V → Fin (Fintype.card V - 1) → ℝ, Isometry f := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact ⟨isEmptyElim, fun u => isEmptyElim u⟩
  have hcard : Fintype.card {v // v ≠ v₀} = Fintype.card V - 1 := by simp
  let e := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨_, isometry_dist_of_forall_ne (a := fun i => (e i).1) v₀ fun v hv =>
    ⟨e.symm ⟨v, hv⟩, by simp⟩⟩

/-- **Embeddings into `ℓ_∞` with bounded distortion.** Every metric space with `n` points has, for
every `q ≥ 1`, a `(2 q - 1)`-embedding into `ℓ_∞^d`, where `d = q ⌈24 n^(1/q) ln n⌉`.
(J. Matoušek, *Lectures on Discrete Geometry*, Theorem 15.6.2.) -/
theorem exists_isDEmbedding_pi_of_card {q : ℕ} (hq : 1 ≤ q) :
    ∃ f : V → Fin (q * ⌈24 * (Fintype.card V : ℝ) ^ (1 / q : ℝ) * Real.log (Fintype.card V)⌉₊) → ℝ,
      IsDEmbedding (2 * q - 1) f := by
  classical
  have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨fun _ _ => 0, by linarith, 1, one_pos, fun u => isEmptyElim u⟩
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set m := ⌈24 * n ^ (1 / q : ℝ) * Real.log n⌉₊ with hm
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact_mod_cast Fintype.card_pos (α := V)
  set p : ℝ := n ^ (-(1 / q : ℝ)) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos (by linarith) _
  have hp1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by
    rw [neg_nonpos]
    positivity)
  have hpm : 24 * Real.log n ≤ p * m := by
    have h1 : p * n ^ (1 / q : ℝ) = 1 := by
      rw [hp, ← Real.rpow_add (by linarith), neg_add_cancel, Real.rpow_zero]
    calc 24 * Real.log n = p * (24 * n ^ (1 / q : ℝ) * Real.log n) := by
          linear_combination (-24 * Real.log n) * h1
      _ ≤ p * m := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hp0.le
  -- the pairs with index `j`
  let good : V × V → Finset V → Prop := fun e A =>
    dist e.1 e.2 / (2 * q - 1) ≤ |infDist e.1 A - infDist e.2 A|
  let P : ℕ → ℝ := fun j => min (1 / 2) (p ^ j)
  let I : ℕ → Finset (V × V) := fun j => univ.offDiag.filter fun e =>
    p / 12 ≤ bernoulliProb (P j) univ (good e)
  have hcov : ∀ j, ∃ A : Fin m → Finset V, ∀ e ∈ I j, ∃ k, good e (A k) := by
    intro j
    obtain ⟨A, hA⟩ := exists_sum_pow_card_le (V := (univ : Finset V)) (p := P j)
      (le_min (by norm_num) (by positivity)) ((min_le_left _ _).trans (by norm_num)) le_rfl
      zero_le_one (I j) good (fun e he => (mem_filter.1 he).2) m
    refine ⟨A, fun e he => ?_⟩
    have h1 : (#(I j) : ℝ) < n ^ 2 := by
      have h2 : #(I j) < Fintype.card V ^ 2 := by
        refine (card_filter_le _ _).trans_lt ?_
        rw [offDiag_card, card_univ, sq]
        exact Nat.sub_lt (Nat.mul_pos Fintype.card_pos Fintype.card_pos) Fintype.card_pos
      rw [hn]
      exact_mod_cast h2
    have h3 : (1 - (1 - 0) * (p / 12)) ^ m ≤ (n ^ 2)⁻¹ := by
      calc _ ≤ Real.exp (-(p / 12)) ^ m :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(p / 12))]) _
        _ = Real.exp (-(p * m / 12)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-(2 * Real.log n)) := Real.exp_le_exp.2 (by linarith)
        _ = (n ^ 2)⁻¹ := by
          rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (by linarith), sq]
    have h4 : ∑ e ∈ I j, (0 : ℝ) ^ #{k | good e (A k)} < 1 := by
      refine hA.trans_lt ?_
      calc _ ≤ (#(I j) : ℝ) * (n ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
        _ < n ^ 2 * (n ^ 2)⁻¹ := mul_lt_mul_of_pos_right h1 (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have h5 := (single_le_sum (f := fun e => (0 : ℝ) ^ #{k | good e (A k)})
      (fun e _ => pow_nonneg le_rfl _) he).trans_lt h4
    by_contra! hcon
    simp [hcon] at h5
  choose A hA using hcov
  refine ⟨fun v i => infDist v (A ((finProdFinEquiv.symm i).1 + 1) (finProdFinEquiv.symm i).2),
    IsDEmbeddingOf.of_contracting (by linarith) fun u v => ⟨?_, ?_⟩⟩
  · by_cases huv : u = v
    · simp [huv]
    obtain ⟨j, hj, hprob⟩ := exists_le_bernoulliProb_div_le hq rfl u v
    obtain ⟨hj1, hjq⟩ := mem_Icc.1 hj
    obtain ⟨k, hk⟩ := hA j (u, v)
      (mem_filter.2 ⟨mem_offDiag.2 ⟨mem_univ _, mem_univ _, huv⟩, hprob⟩)
    refine hk.trans ?_
    have h := dist_le_pi_dist
      (fun i => infDist u (A ((finProdFinEquiv.symm i).1 + 1) (finProdFinEquiv.symm i).2))
      (fun i => infDist v (A ((finProdFinEquiv.symm i).1 + 1) (finProdFinEquiv.symm i).2))
      (finProdFinEquiv ((⟨j - 1, by omega⟩ : Fin q), k))
    simpa [Real.dist_eq, Nat.sub_add_cancel hj1] using h
  · refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    simpa using (lipschitz_infDist_pt _).dist_le_mul u v

end TopComb.MetricEmbeddings
