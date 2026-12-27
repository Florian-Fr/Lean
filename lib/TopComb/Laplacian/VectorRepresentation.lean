module

public import TopComb.Laplacian.IndependenceSpectrumHomology
import Mathlib.Analysis.Matrix.PosDef

/-!
# Vector representations of graphs and Betti numbers of independence complexes

A vector representation of a graph `G` assigns to every vertex `v` a vector `P v` of a Euclidean
space such that all inner products are nonnegative and `⟪P u, P v⟫ ≥ 1` for adjacent `u`, `v`
(`IsVectorRepresentation`).

`finrank_redHom_indep_le_of_isVectorRepresentation`: for every function `f ≥ 0` on the vertices
**the `k`-th reduced Betti number of the independence complex** of `G` is at most the number of sets
`I` of `k + 1` vertices with `∑_{u ∈ I} ⟪P u, ∑_v f v P v⟫ ≥ ∑_v f v`.

This is Theorem 1.7 of A. Lew, *Laplacian eigenvalues of independence complexes via additive
compound matrices* (arXiv:2307.14496). It extends the bound for the homological connectivity of
R. Aharoni, E. Berger, R. Meshulam (arXiv:math/0312482). The diagonal matrix with the entries
`⟪P u, ∑_v f v P v⟫` is the sum of the weighted Laplacian matrix of `G` and a positive semidefinite
matrix.
-/

public section

noncomputable section

open Module Finset

namespace TopComb.Laplacian

open SetChain AdditiveCompound

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

/-- The bound for the Betti numbers of an independence complex by numbers `d v` that dominate the
eigenvalues of the weighted Laplacian matrix in decreasing order. -/
theorem finrank_redHom_indep_le_of_nthLargest_le (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) {d : V → ℝ}
    (h : ∀ i : Fin (Fintype.card V), nthLargest (weightedLapMatrix G w).charpoly.roots i ≤
      nthLargest (univ.val.map d) i) (k : ℕ) :
    finrank ℝ (RedHom ℝ (cliqueFaces Gᶜ univ) k) ≤
      #((univ.powersetCard (k + 1)).filter fun I : Finset V => ∑ v, w v ≤ ∑ u ∈ I, d u) := by
  refine (finrank_redHom_indep_le G hw k).trans ?_
  have h1 : (univ.val.map d).card = Fintype.card V := by simp
  have h2 := countP_map_sum_powersetCard d (k + 1) (∑ v, w v ≤ ·)
  rw [← map_nthLargest h1, countP_map_sum_powersetCard] at h2
  rw [← h2]
  refine Finset.card_le_card fun I hI => ?_
  rw [Finset.mem_filter] at hI ⊢
  exact ⟨hI.1, hI.2.trans (Finset.sum_le_sum fun i _ => h i)⟩

/-- If a diagonal matrix is the sum of a symmetric matrix `A` and a positive semidefinite matrix,
then its entries dominate the eigenvalues of `A`, both in decreasing order. -/
theorem nthLargest_roots_le_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {d : ι → ℝ}
    (hd : (Matrix.diagonal d - A).PosSemidef) (i : Fin (Fintype.card ι)) :
    nthLargest A.charpoly.roots i ≤ nthLargest (univ.val.map d) i := by
  have hD : (Matrix.diagonal d).IsHermitian := Matrix.isHermitian_diagonal d
  have h1 : univ.val.map d = univ.val.map hD.eigenvalues₀ := by
    rw [← roots_prod_X_sub_C, ← Matrix.charpoly_diagonal, hD.roots_charpoly_eq_eigenvalues₀]
    rfl
  have h2 : A.charpoly.roots = univ.val.map hA.eigenvalues₀ := hA.roots_charpoly_eq_eigenvalues₀
  rw [h1, h2, nthLargest_map_of_antitone hD.eigenvalues₀_antitone,
    nthLargest_map_of_antitone hA.eigenvalues₀_antitone]
  have h3 := eigenvalues₀_rev_add_le hA hd.1 i.rev
  have h4 : ∀ j, 0 ≤ hd.1.eigenvalues₀ j := fun j => by
    have h := hd.eigenvalues_nonneg ((Fintype.equivOfCardEq (Fintype.card_fin _)) j)
    rwa [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] at h
  have h5 : (hA.add hd.1).eigenvalues₀ = hD.eigenvalues₀ := by
    congr 1
    abel
  rw [h5, Fin.rev_rev] at h3
  linarith [h4 (Fin.rev ⟨0, i.rev.pos⟩)]

section VectorRepresentation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : V → E} {f : V → ℝ}

omit [LinearOrder V] in
/-- For a vector representation `P` and a function `f ≥ 0` the diagonal matrix with the entries
`⟪P u, ∑_v f v P v⟫` minus the weighted Laplacian matrix is positive semidefinite. -/
theorem posSemidef_diagonal_sub_symWeightedLapMatrix [DecidableEq V]
    (hP : IsVectorRepresentation G univ P) (hf : ∀ v, 0 ≤ f v) :
    (Matrix.diagonal (fun u => inner ℝ (P u) (∑ v, f v • P v)) -
      symWeightedLapMatrix G f).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((Matrix.isHermitian_diagonal _).sub (isHermitian_symWeightedLapMatrix G f)) fun x => ?_
  let s : V → ℝ := fun v => √(f v)
  have hs : ∀ v, s v * s v = f v := fun v => Real.mul_self_sqrt (hf v)
  let a : V → V → ℝ := fun u v => if G.Adj u v then 1 else 0
  let c : V → V → ℝ := fun u v => inner ℝ (P u) (P v) - a u v
  have hc : ∀ u v, 0 ≤ c u v := fun u v => by
    by_cases h : G.Adj u v
    · simpa [c, a, h] using hP.one_le u (Finset.mem_univ u) v (Finset.mem_univ v) h
    · simpa [c, a, h] using hP.nonneg u (Finset.mem_univ u) v (Finset.mem_univ v)
  have hcs : ∀ u v, c u v = c v u := fun u v => by
    simp only [c, a, G.adj_comm u v, real_inner_comm]
  -- the entries of the weighted Laplacian matrix
  have hL : ∀ u, (symWeightedLapMatrix G f).mulVec x u =
      (∑ v, a u v * f v) * x u - ∑ v, a u v * (s u * s v) * x v := by
    intro u
    have h1 : ∀ v, symWeightedLapMatrix G f u v * x v =
        (if u = v then (∑ v, a u v * f v) * x u else 0) - a u v * (s u * s v) * x v := by
      intro v
      rw [symWeightedLapMatrix, Matrix.of_apply]
      by_cases h : u = v
      · subst h
        simp [a, Finset.sum_filter]
      · by_cases h' : G.Adj u v
        · simp [a, h, h', s, Real.sqrt_mul (hf u)]
        · simp [a, h, h']
    rw [Matrix.mulVec, dotProduct, Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_sub_distrib]
    simp
  have hN : ‖∑ u, (s u * x u) • P u‖ ^ 2 =
      ∑ u, ∑ v, inner ℝ (P u) (P v) * (s u * s v * x u * x v) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hswap : ∑ u, ∑ v, c u v * (s v * x u) ^ 2 = ∑ u, ∑ v, c u v * (s u * x v) ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hcs]
  have hQ : ∑ u, ∑ v, c u v * (s v * x u - s u * x v) ^ 2 =
      2 * ∑ u, ∑ v, c u v * ((s v * x u) ^ 2 - s u * s v * x u * x v) := by
    have h1 : ∑ u, ∑ v, c u v * (s v * x u - s u * x v) ^ 2 =
        ∑ u, ∑ v, c u v * (s v * x u) ^ 2 + ∑ u, ∑ v, c u v * (s u * x v) ^ 2 -
          2 * ∑ u, ∑ v, c u v * (s u * s v * x u * x v) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [h1, ← hswap]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have key : star x ⬝ᵥ (Matrix.diagonal (fun u => inner ℝ (P u) (∑ v, f v • P v)) -
      symWeightedLapMatrix G f).mulVec x =
      ∑ u, ∑ v, c u v * ((s v * x u) ^ 2 - s u * s v * x u * x v) +
        ‖∑ u, (s u * x u) • P u‖ ^ 2 := by
    rw [hN, ← Finset.sum_add_distrib, Matrix.sub_mulVec, dotProduct]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Pi.sub_apply, hL, Matrix.mulVec_diagonal, inner_sum, ← Finset.sum_add_distrib, star_trivial,
      Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [real_inner_smul_right, ← hs v]
    ring
  rw [key]
  have h1 : 0 ≤ ∑ u, ∑ v, c u v * (s v * x u - s u * x v) ^ 2 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (hc u v) (sq_nonneg _)
  rw [hQ] at h1
  have h2 := sq_nonneg ‖∑ u, (s u * x u) • P u‖
  linarith

/-- **Vector representations and Betti numbers of independence complexes**: let `P` be a vector
representation of a graph `G` and let `f ≥ 0` be a function on the vertices. The dimension of the
`k`-th reduced homology of the independence complex of `G` is at most the number of sets `I` of
`k + 1` vertices with `∑_{u ∈ I} ⟪P u, ∑_v f v P v⟫ ≥ ∑_v f v`.
Theorem 1.7 of arXiv:2307.14496. -/
theorem finrank_redHom_indep_le_of_isVectorRepresentation (hP : IsVectorRepresentation G univ P)
    (hf : ∀ v, 0 ≤ f v) (k : ℕ) :
    finrank ℝ (RedHom ℝ (cliqueFaces Gᶜ univ) k) ≤
      #((univ.powersetCard (k + 1)).filter fun I : Finset V =>
        ∑ v, f v ≤ ∑ u ∈ I, inner ℝ (P u) (∑ v, f v • P v)) := by
  refine finrank_redHom_indep_le_of_nthLargest_le G hf (fun i => ?_) k
  rw [charpoly_weightedLapMatrix G hf]
  exact nthLargest_roots_le_of_posSemidef (isHermitian_symWeightedLapMatrix G f)
    (posSemidef_diagonal_sub_symWeightedLapMatrix hP hf) i

end VectorRepresentation

end TopComb.Laplacian
