module

public import TopComb.Barycenter.Constraint
public import TopComb.Barycenter.Config
public import TopComb.Polytope.Connectivity
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

@[expose] public section

/-!
# Barycenters of points in polytope skeleta (Dobbins' theorem)

M. G. Dobbins, *A point in a $nd$-Polytope is the barycenter of $n$ points in its $d$-faces*,
Invent. Math. 199 (2015), 287–292 (arXiv:1312.4411): every point `p` of a polytope `P` with
`dim P ≤ n k` is the barycenter of `n` points of the `k`-skeleton of `P`. This is the form of
P. V. M. Blagojević, F. Frick, G. M. Ziegler, *Barycenters of points that are constrained to a
polytope skeleton* (arXiv:1411.4417, Theorem 2) and *Barycenters of Polytope Skeleta and
Counterexamples to the Topological Tverberg Conjecture, via Constraints* (arXiv:1510.07984,
Theorem 2.1), and the proof is theirs, by the constraint method:

* for `n` a prime power, the `(n−1)`-skeleton `Q` of `config P n p` is `(n−2)`-connected
  (`isNConnected_skeleton`) and `𝔖_n`-invariant, and each of its points has a coordinate in
  `P^{(k)}` (`exists_mem_skeleton_of_mem_skeleton_config`); the constraint lemma
  (`exists_mem_forall_mem_of_constraint`) gives a point of `Q` with all coordinates in `P^{(k)}`;
* for general `n`, induction over the factorization: for `n = a b`, write `p` as the barycenter
  of `a` points of `P^{(b k)}` and each of these as the barycenter of `b` points of the
  `k`-skeleton of a face of dimension at most `b k`.

* `exists_sum_mem_skeleton_eq`: `n` points of `P^{(k)}` with sum `n • p`;
* `exists_barycenter_mem_skeleton`: the barycenter form, for `n ≥ 1`;
* `smul_eq_nsmul_skeleton`: the Minkowski form `n P = P^{(k)} + ⋯ + P^{(k)}` of arXiv:1312.4411,
  Theorem 1.

The statements allow any polytope with `dim P ≤ n k` and all `n` and `k`; for `n = 0` the
statement on sums is trivial, and `k = 0` forces `P` to be a point.
-/

noncomputable section

open Set Pointwise

namespace TopComb.Polytope

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Dobbins' theorem for prime powers `n`: the case of the constraint lemma. -/
theorem exists_sum_mem_skeleton_eq_of_isPrimePow {n k : ℕ} (hn : IsPrimePow n)
    {P : Set E} (hP : Convex.IsPolytope P) (hd : Convex.affineDim P ≤ n * k) {p : E}
    (hp : p ∈ P) : ∃ x : Fin n → E, (∀ i, x i ∈ skeleton P k) ∧ ∑ i, x i = n • p := by
  have hn2 : 2 ≤ n := hn.two_le
  have hC := isPolytope_config hP n p
  have hCne : (config P n p).Nonempty := ⟨fun _ => p, fun _ => hp, by simp⟩
  have hconn : TopologicalSpace.IsNConnected (n - 2) (skeleton (config P n p) (n - 1)) := by
    have := isNConnected_skeleton hC hCne (n - 2)
    rwa [show n - 2 + 1 = n - 1 by omega] at this
  obtain ⟨x, hxQ, hxF⟩ := exists_mem_forall_mem_of_constraint hn (isClosed_skeleton hP k)
    (fun π _ hx => tupAct_mem_skeleton_config π hx) hconn
    (fun _ hx => exists_mem_skeleton_of_mem_skeleton_config hP (by omega) hd hx)
  exact ⟨x, hxF, (skeleton_subset _ _ hxQ).2⟩

/-- **Dobbins' theorem** (arXiv:1312.4411, Theorem 1), in the form of arXiv:1411.4417,
Theorem 2, and arXiv:1510.07984, Theorem 2.1 (P. V. M. Blagojević, F. Frick, G. M. Ziegler): if
`dim P ≤ n k`, every point `p` of the polytope `P` is the barycenter of `n` points of its
`k`-skeleton, here in the form `∑ xᵢ = n • p`. Dobbins' theorem is the case `dim P = n k`. -/
theorem exists_sum_mem_skeleton_eq {n k : ℕ} {P : Set E} (hP : Convex.IsPolytope P)
    (hd : Convex.affineDim P ≤ n * k) {p : E} (hp : p ∈ P) :
    ∃ x : Fin n → E, (∀ i, x i ∈ skeleton P k) ∧ ∑ i, x i = n • p := by
  induction n using Nat.recOnMul generalizing P k p with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | one =>
    refine ⟨fun _ => p, fun _ => ?_, by simp⟩
    rw [skeleton_eq_self ⟨p, hp⟩ (by simpa using hd)]
    exact hp
  | prime q hq => exact exists_sum_mem_skeleton_eq_of_isPrimePow hq.isPrimePow hP hd hp
  | mul a b iha ihb =>
    obtain ⟨y, hy, hysum⟩ := iha (k := b * k) hP (by rwa [← mul_assoc]) hp
    have hz : ∀ j, ∃ z : Fin b → E, (∀ l, z l ∈ skeleton P k) ∧ ∑ l, z l = b • y j := by
      intro j
      obtain ⟨G, hG, -, hdim, hyG⟩ := mem_skeleton.1 (hy j)
      obtain ⟨z, hz, hzsum⟩ := ihb (hP.of_isFace hG) hdim hyG
      exact ⟨z, fun l => skeleton_subset_of_isFace hP hG (hz l), hzsum⟩
    choose z hz hzsum using hz
    refine ⟨fun i => z (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2, fun i => hz _ _, ?_⟩
    rw [Equiv.sum_comp finProdFinEquiv.symm (fun q => z q.1 q.2), Fintype.sum_prod_type]
    simp only [hzsum]
    rw [← Finset.smul_sum, hysum, smul_smul, mul_comm]

/-- **Dobbins' theorem**, barycenter form (arXiv:1411.4417, Theorem 2; arXiv:1510.07984,
Theorem 2.1; arXiv:1312.4411, Theorem 1): if `dim P ≤ n k` and `n ≥ 1`, every point of the
polytope `P` is the barycenter of `n` points of its `k`-skeleton. -/
theorem exists_barycenter_mem_skeleton {n k : ℕ} (hn : 1 ≤ n) {P : Set E}
    (hP : Convex.IsPolytope P) (hd : Convex.affineDim P ≤ n * k) {p : E} (hp : p ∈ P) :
    ∃ x : Fin n → E, (∀ i, x i ∈ skeleton P k) ∧ (n : ℝ)⁻¹ • ∑ i, x i = p := by
  obtain ⟨x, hx, hsum⟩ := exists_sum_mem_skeleton_eq hP hd hp
  refine ⟨x, hx, ?_⟩
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [hsum, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn', one_smul]

/-- **Dobbins' theorem**, Minkowski form (arXiv:1312.4411, Theorem 1): if `dim P ≤ n k` and
`n ≥ 1`, the dilation `(n : ℝ) • P` of the polytope `P` is the `n`-fold Minkowski sum
`n • P^{(k)} = P^{(k)} + ⋯ + P^{(k)}` of its `k`-skeleton. -/
theorem smul_eq_nsmul_skeleton {n k : ℕ} (hn : 1 ≤ n) {P : Set E} (hP : Convex.IsPolytope P)
    (hd : Convex.affineDim P ≤ n * k) : (n : ℝ) • P = n • skeleton P k := by
  ext z
  rw [mem_smul_set, Set.mem_nsmul_iff_sum]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨x, hx, hsum⟩ := exists_sum_mem_skeleton_eq hP hd hp
    exact ⟨x, hx, by rw [hsum, Nat.cast_smul_eq_nsmul]⟩
  · rintro ⟨x, hx, rfl⟩
    have hn' : (n : ℝ) ≠ 0 := by positivity
    refine ⟨(n : ℝ)⁻¹ • ∑ i, x i, ?_, by rw [smul_smul, mul_inv_cancel₀ hn', one_smul]⟩
    rw [Finset.smul_sum]
    refine hP.convex.sum_mem (fun _ _ => by positivity) ?_
      fun i _ => skeleton_subset P k (hx i)
    simp [Finset.card_univ, hn']

end TopComb.Polytope
