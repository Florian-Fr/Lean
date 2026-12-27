module

public import TopComb.Expanders.EdgeExpansion
public import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The second eigenvalue of the Laplace matrix

For a graph `G` on `n ≥ 2` vertices let `μ₂(G)` be the second eigenvalue of the Laplace matrix `L`,
in increasing order and with multiplicities. It is the minimum of `xᵀ L x / ‖x‖²` over the nonzero
vectors `x` with sum zero.

## Main definitions

* `secondEigenvalue G`: the number `μ₂(G)`; it is `0` for graphs with at most one vertex.

## Main results

* `exists_secondEigenvalue_eigenvector`: there is a nonzero eigenvector for `μ₂(G)` with sum zero.
* `lapGap_iff_le_secondEigenvalue`: `μ ‖x‖² ≤ xᵀ L x` for all `x` with sum zero if and only if
  `μ ≤ μ₂(G)`.
* `secondEigenvalue_le_two_mul_edgeExpansion`: `μ₂(G) ≤ 2 Φ(G)`.
* `lapGap_of_connected`, `secondEigenvalue_pos_iff`: `μ₂(G) > 0` if and only if `G` is connected.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 15.5.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace TopComb.Expanders

open Laplacian Expansion

variable {V : Type*} [Fintype V]

/-- For a function on `n` points the sum of `(f u - f v)²` over all ordered pairs is
`2 (n ∑ f² - (∑ f)²)`. -/
theorem sum_sum_sq_sub (f : V → ℝ) : ∑ u, ∑ v, (f u - f v) ^ 2 =
    2 * (Fintype.card V * ∑ v, f v ^ 2 - (∑ v, f v) ^ 2) := by
  have h1 : ∀ u v, (f u - f v) ^ 2 = f u ^ 2 + f v ^ 2 - 2 * (f u * f v) := fun u v => by ring
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The sum of `(f u - f v)²` over the ordered pairs of adjacent vertices is twice the energy. -/
theorem sum_sum_adj_eq (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    ∑ u, ∑ v, (if G.Adj u v then (f u - f v) ^ 2 else 0) = 2 * Spectral.energy G f := by
  rw [Spectral.energy, mul_div_cancel₀ _ two_ne_zero]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by congr

/-- **Connected graphs have a spectral gap**: for a connected graph on `n` vertices the Laplace
matrix is bounded below by `2 / n³` on the functions with sum zero. -/
theorem lapGap_of_connected {G : SimpleGraph V} (hG : G.Connected) :
    LapGap G (2 / (Fintype.card V : ℝ) ^ 3) := by
  classical
  have := hG.nonempty
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  intro f hf
  set E := Spectral.energy G f with hE
  have hE0 : 0 ≤ E := energy_nonneg G f
  -- a walk with `k` edges changes the value by at most `k √E`
  have hwalk : ∀ {u v : V} (p : G.Walk u v), |f u - f v| ≤ p.length * √E := by
    intro u v p
    induction p with
    | nil => simp
    | @cons a b c h p ih =>
      have h1 : |f a - f b| ≤ √E := Real.abs_le_sqrt (sq_sub_le_energy h f)
      have h2 := abs_sub_le (f a) (f b) (f c)
      rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  have hpair : ∀ u v, (f u - f v) ^ 2 ≤ n ^ 2 * E := fun u v => by
    obtain ⟨p, hp⟩ := (hG.preconnected u v).exists_isPath
    have h1 : (p.length : ℝ) ≤ n := by
      rw [hn]
      exact_mod_cast hp.length_lt.le
    have h2 : |f u - f v| ≤ n * √E :=
      (hwalk p).trans (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _))
    calc (f u - f v) ^ 2 = |f u - f v| ^ 2 := (sq_abs _).symm
      _ ≤ (n * √E) ^ 2 := by gcongr
      _ = n ^ 2 * E := by rw [mul_pow, Real.sq_sqrt hE0]
  have h1 : ∑ u, ∑ v, (f u - f v) ^ 2 ≤ ∑ _u : V, ∑ _v : V, n ^ 2 * E :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpair u v
  rw [sum_sum_sq_sub, hf] at h1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ hn0
  nlinarith

/-! ### The second eigenvalue -/

section

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem isHermitian_lapMatrix : (G.lapMatrix ℝ).IsHermitian :=
  (G.posSemidef_lapMatrix (R := ℝ)).isHermitian

/-- An orthonormal basis of eigenvectors in the order of the decreasing eigenvalues. -/
private def lapBasis : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
  (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_lapMatrix G)).eigenvectorBasis
    finrank_euclideanSpace

private theorem toEuclideanLin_lapBasis (i : Fin (Fintype.card V)) :
    toEuclideanLin (G.lapMatrix ℝ) (lapBasis G i) =
      (isHermitian_lapMatrix G).eigenvalues₀ i • lapBasis G i :=
  LinearMap.IsSymmetric.apply_eigenvectorBasis _ _ i

private theorem lap_mulVec_lapBasis (i : Fin (Fintype.card V)) :
    G.lapMatrix ℝ *ᵥ (lapBasis G i).ofLp =
      (isHermitian_lapMatrix G).eigenvalues₀ i • (lapBasis G i).ofLp :=
  congr_arg WithLp.ofLp (toEuclideanLin_lapBasis G i)

private theorem eigenvalue_mul_sum (i : Fin (Fintype.card V)) :
    (isHermitian_lapMatrix G).eigenvalues₀ i * ∑ v, lapBasis G i v = 0 := by
  have h1 : (1 : V → ℝ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (lapBasis G i).ofLp) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (G.isSymm_lapMatrix (R := ℝ)).eq]
    have h2 : G.lapMatrix ℝ *ᵥ (1 : V → ℝ) = 0 := G.lapMatrix_mulVec_one_eq_zero ℝ
    rw [h2, zero_dotProduct]
  rw [lap_mulVec_lapBasis, dotProduct_smul, smul_eq_mul, dotProduct] at h1
  simpa using h1

private theorem eigenvalues₀_nonneg (i : Fin (Fintype.card V)) :
    0 ≤ (isHermitian_lapMatrix G).eigenvalues₀ i :=
  (G.posSemidef_lapMatrix (R := ℝ)).eigenvalues₀_nonneg i

private theorem energy_eq_sum (f : V → ℝ) : Spectral.energy G f =
    ∑ i, (isHermitian_lapMatrix G).eigenvalues₀ i * (∑ v, lapBasis G i v * f v) ^ 2 := by
  have h1 := (isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_lapMatrix G)).re_inner_apply_self_eq_sum_eigenvalues_mul_sq
      finrank_euclideanSpace (WithLp.toLp 2 f)
  have h2 : inner ℝ (toEuclideanLin (G.lapMatrix ℝ) (WithLp.toLp 2 f)) (WithLp.toLp 2 f) =
      Spectral.energy G f := by
    rw [← dotProduct_lapMatrix_eq_energy]
    rfl
  rw [h2] at h1
  refine h1.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  congr 2
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun v _ => mul_comm _ _

private theorem sum_sq_eq_sum (f : V → ℝ) : ∑ v, f v ^ 2 =
    ∑ i, (∑ v, lapBasis G i v * f v) ^ 2 := by
  have h1 := (lapBasis G).sum_sq_norm_inner_right (WithLp.toLp 2 f)
  rw [EuclideanSpace.norm_sq_eq] at h1
  simp only [Real.norm_eq_abs, sq_abs] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun v _ => (mul_comm _ _)

end

open scoped Classical in
/-- **The second eigenvalue** `μ₂(G)` of the Laplace matrix of a graph on `n ≥ 2` vertices, where
the eigenvalues are listed in increasing order with their multiplicities; it is `0` for graphs with
at most one vertex (J. Matoušek, *Lectures on Discrete Geometry*, Section 15.5). -/
def secondEigenvalue (G : SimpleGraph V) : ℝ :=
  if h : 2 ≤ Fintype.card V then
    (isHermitian_lapMatrix G).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ else 0

theorem secondEigenvalue_eq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 2 ≤ Fintype.card V) : secondEigenvalue G =
      (isHermitian_lapMatrix G).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ := by
  rw [secondEigenvalue, dite_eq_left_of_eq_true (by simpa using h)]
  congr!

theorem secondEigenvalue_nonneg (G : SimpleGraph V) : 0 ≤ secondEigenvalue G := by
  classical
  rcases lt_or_ge (Fintype.card V) 2 with h | h
  · rw [secondEigenvalue, dite_eq_right_of_eq_false (by simpa using h)]
  · rw [secondEigenvalue_eq G h]
    exact eigenvalues₀_nonneg G _

/-- There is an eigenvector for the second eigenvalue whose coordinates have the sum zero
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.5). -/
theorem exists_secondEigenvalue_eigenvector [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    ∃ x : V → ℝ, x ≠ 0 ∧ ∑ v, x v = 0 ∧ G.lapMatrix ℝ *ᵥ x = secondEigenvalue G • x := by
  rw [secondEigenvalue_eq G hV]
  set k : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩ with hk
  set l : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩ with hl
  have hkl : k ≠ l := fun h => by
    have := congr_arg Fin.val h
    simp only [hk, hl] at this
    omega
  by_cases h0 : ∑ v, lapBasis G k v = 0
  · refine ⟨(lapBasis G k).ofLp, fun h => ?_, h0, lap_mulVec_lapBasis G k⟩
    refine (lapBasis G).orthonormal.ne_zero k ?_
    ext v
    exact congr_fun h v
  · have hk0 : (isHermitian_lapMatrix G).eigenvalues₀ k = 0 :=
      (mul_eq_zero.1 (eigenvalue_mul_sum G k)).resolve_right h0
    have hl0 : (isHermitian_lapMatrix G).eigenvalues₀ l = 0 := by
      refine le_antisymm (hk0 ▸ (isHermitian_lapMatrix G).eigenvalues₀_antitone ?_)
        (eigenvalues₀_nonneg G l)
      exact Fin.mk_le_mk.2 (by omega)
    set a := ∑ v, lapBasis G k v
    set b := ∑ v, lapBasis G l v
    refine ⟨fun v => b * lapBasis G k v - a * lapBasis G l v, fun h => h0 ?_, ?_, ?_⟩
    · have h1 : b • lapBasis G k - a • lapBasis G l = 0 := by
        ext v
        exact congr_fun h v
      have h2 := congr_arg (inner ℝ (lapBasis G l)) h1
      rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_zero_right,
        (lapBasis G).orthonormal.2 hkl.symm, real_inner_self_eq_norm_sq,
        (lapBasis G).orthonormal.1 l] at h2
      linarith
    · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    · have h1 : (fun v => b * lapBasis G k v - a * lapBasis G l v) =
          b • (lapBasis G k).ofLp - a • (lapBasis G l).ofLp := rfl
      rw [h1, mulVec_sub, mulVec_smul, mulVec_smul, lap_mulVec_lapBasis, lap_mulVec_lapBasis, hk0,
        hl0]
      simp

/-- **The second eigenvalue is a lower bound for the Laplace matrix** on the functions with sum zero
(J. Matoušek, *Lectures on Discrete Geometry*, (15.3)). -/
theorem lapGap_secondEigenvalue (G : SimpleGraph V) : LapGap G (secondEigenvalue G) := by
  classical
  intro f hf
  rcases (secondEigenvalue_nonneg G).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    exact energy_nonneg G f
  have hV : 2 ≤ Fintype.card V := by
    by_contra h
    rw [secondEigenvalue, dite_eq_right_of_eq_false (by simpa using h)] at h0
    exact h0.false
  rw [secondEigenvalue_eq G hV] at h0 ⊢
  set k : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩ with hk
  set l : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩ with hl
  have hle : ∀ i, i ≠ l → (isHermitian_lapMatrix G).eigenvalues₀ k ≤
      (isHermitian_lapMatrix G).eigenvalues₀ i := fun i hi => by
    refine (isHermitian_lapMatrix G).eigenvalues₀_antitone (Fin.mk_le_mk.2 ?_)
    have h1 : (i : ℕ) ≠ Fintype.card V - 1 := fun h => hi (Fin.ext h)
    have := i.2
    omega
  -- the all-ones vector is a multiple of the last vector of the basis
  have hsum : ∀ i, i ≠ l → ∑ v, lapBasis G i v = 0 := fun i hi =>
    (mul_eq_zero.1 (eigenvalue_mul_sum G i)).resolve_left (h0.trans_le (hle i hi)).ne'
  have hone : ∀ v, 1 = (∑ v, lapBasis G l v) * lapBasis G l v := fun v => by
    have h1 := (lapBasis G).sum_repr (WithLp.toLp 2 fun _ : V => (1 : ℝ))
    rw [Finset.sum_eq_single l] at h1
    · have h2 := congr_arg (fun x : EuclideanSpace ℝ V => x v) h1
      simp only [OrthonormalBasis.repr_apply_apply, PiLp.inner_apply, PiLp.smul_apply] at h2
      simpa using h2.symm
    · intro i _ hi
      rw [OrthonormalBasis.repr_apply_apply, PiLp.inner_apply]
      simp [hsum i hi]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hl0 : ∑ v, lapBasis G l v * f v = 0 := by
    have h1 : (∑ v, lapBasis G l v) * ∑ v, lapBasis G l v * f v = 0 := by
      rw [← hf, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [← mul_assoc, ← hone v, one_mul]
    refine (mul_eq_zero.1 h1).resolve_left fun h => ?_
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    have := hone v
    rw [h, zero_mul] at this
    exact one_ne_zero this
  rw [energy_eq_sum G f, sum_sq_eq_sum G f, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i = l
  · rw [hi, hl0]
    simp
  · exact mul_le_mul_of_nonneg_right (hle i hi) (sq_nonneg _)

/-- **The variational form of the second eigenvalue** (J. Matoušek, *Lectures on Discrete Geometry*,
Section 15.5): `μ₂(G)` is the largest `μ` with `μ ‖x‖² ≤ xᵀ L x` for all `x` with sum zero. -/
theorem lapGap_iff_le_secondEigenvalue (hV : 2 ≤ Fintype.card V) {G : SimpleGraph V} {μ : ℝ} :
    LapGap G μ ↔ μ ≤ secondEigenvalue G := by
  classical
  refine ⟨fun h => ?_, fun h => (lapGap_secondEigenvalue G).mono h⟩
  obtain ⟨x, hx, hsum, hL⟩ := exists_secondEigenvalue_eigenvector G hV
  have h1 := h x hsum
  have h2 : ∑ v, x v ^ 2 = x ⬝ᵥ x := Finset.sum_congr rfl fun v _ => sq _
  rw [← dotProduct_lapMatrix_eq_energy, hL, dotProduct_smul, smul_eq_mul, h2] at h1
  refine le_of_mul_le_mul_right h1 ?_
  rw [← h2]
  obtain ⟨v, hv⟩ := Function.ne_iff.1 hx
  exact Finset.sum_pos' (fun v _ => sq_nonneg _) ⟨v, Finset.mem_univ v, by
    have : x v ≠ 0 := hv
    positivity⟩

/-- `μ₂(G) ≤ 2 Φ(G)` (J. Matoušek, *Lectures on Discrete Geometry*, Section 15.5). -/
theorem secondEigenvalue_le_two_mul_edgeExpansion [DecidableEq V] (hV : 2 ≤ Fintype.card V)
    (G : SimpleGraph V) : secondEigenvalue G ≤ 2 * edgeExpansion G :=
  (lapGap_secondEigenvalue G).le_two_mul_edgeExpansion hV

theorem secondEigenvalue_pos {G : SimpleGraph V} (hV : 2 ≤ Fintype.card V) (hG : G.Connected) :
    0 < secondEigenvalue G := by
  have h1 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  exact lt_of_lt_of_le (by positivity)
    ((lapGap_iff_le_secondEigenvalue hV).1 (lapGap_of_connected hG))

/-- A graph with a positive lower bound for the Laplace matrix on the functions with sum zero is
connected. -/
theorem _root_.TopComb.Laplacian.LapGap.connected [Nonempty V] {G : SimpleGraph V} {μ : ℝ}
    (h : LapGap G μ) (hμ : 0 < μ) : G.Connected := by
  classical
  refine ⟨fun u v => ?_⟩
  by_contra huv
  set A : Finset V := univ.filter fun w => G.Reachable u w with hA
  have h1 : #(G.interedges A Aᶜ) = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨h1, h2, h3⟩ := (SimpleGraph.mem_interedges_iff _).1 he
    simp only [hA, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2 (h1.trans h3.reachable)
  have h2 := h.card_mul_card_compl_le A
  have h3 : (0 : ℝ) < #A := by
    exact_mod_cast Finset.card_pos.2 ⟨u, by simp [hA]⟩
  have h4 : (0 : ℝ) < #Aᶜ := by
    exact_mod_cast Finset.card_pos.2 ⟨v, by simpa [hA] using huv⟩
  have h5 : (0 : ℝ) < μ * (#A * #Aᶜ) := by positivity
  have h6 : μ * (#A * #Aᶜ : ℝ) ≤ 0 := by
    convert h2
    rw [eq_comm, mul_eq_zero]
    right
    convert Nat.cast_zero (R := ℝ)
  exact absurd h6 (not_le.2 h5)

/-- The second eigenvalue is positive if and only if the graph is connected. -/
theorem secondEigenvalue_pos_iff {G : SimpleGraph V} (hV : 2 ≤ Fintype.card V) :
    0 < secondEigenvalue G ↔ G.Connected := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  exact ⟨fun h => (lapGap_secondEigenvalue G).connected h, secondEigenvalue_pos hV⟩

end TopComb.Expanders
