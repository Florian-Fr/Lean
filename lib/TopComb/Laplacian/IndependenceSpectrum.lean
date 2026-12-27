module

public import TopComb.Laplacian.IndependenceSpectrumMatrix
public import TopComb.Laplacian.GarlandInterlacing
public import TopComb.Laplacian.FlagComplex
public import TopComb.LinearAlgebra.AdditiveCompoundEigenvalues
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Laplacian eigenvalues of clique complexes and independence complexes

Let `G` be a finite graph with vertex weights `w ≥ 0`. The weighted Laplacian matrix
`weightedLapMatrix G w` has the diagonal entries `∑_{x ~ u} w x` and the entries `- w v` for
adjacent `u`, `v`. The following lower bounds hold for all eigenvalues of the vertex weighted
Laplacian of the clique complex `cliqueFaces G univ` and of the independence complex
`cliqueFaces Gᶜ univ` in degree `k`, that is, on the faces with `k + 1` vertices:

* `nthSmallest_vertexLaplacian_cliqueFaces`: the `i`-th smallest eigenvalue of the Laplacian of the
  clique complex in degree `k` is at least the `i`-th smallest sum of `k + 1` eigenvalues of the
  Laplacian in degree `0`, minus `k ∑_v w v`;
* `nthSmallest_vertexLaplacian_indep`: **the `i`-th smallest eigenvalue of the Laplacian of the
  independence complex** in degree `k` is at least `∑_v w v` minus the `i`-th largest sum of `k + 1`
  eigenvalues of the weighted Laplacian matrix of `G`;
* `increasingEigenvalues_laplacian_indep`: the same for the Laplace operator on the cochains, for
  positive weights;
* `card_sub_le_nthSmallest_indep`: for the weight `1` the smallest eigenvalue in degree `k` is at
  least `|V| - (k + 1) λ`, where `λ` is the largest eigenvalue of the Laplacian matrix of `G`.

These are Theorems 3.2, 1.3 and 1.1 of A. Lew, *Laplacian eigenvalues of independence complexes via
additive compound matrices* (arXiv:2307.14496). The last one is due to R. Aharoni, E. Berger,
R. Meshulam, *Eigenvalues and homology of flag complexes and vector representations of graphs*
(arXiv:math/0312482). For a clique complex the symmetric form of the Laplacian in degree `k` is the
sum of a principal submatrix of the `(k + 1)`-th additive compound of the Laplacian in degree `0`
and of a diagonal matrix with entries at least `- k ∑_v w v` (`faceMatrix_cliqueFaces`). The bounds
follow from Cauchy's interlacing theorem and Weyl's inequality.
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TopComb.Laplacian

open SetChain AdditiveCompound

variable {V : Type*} [LinearOrder V] [Fintype V]

/-! ### Weighted Laplacian matrices of graphs -/

section Graph

omit [LinearOrder V]
variable [DecidableEq V]

open Classical in
/-- **The vertex weighted Laplacian matrix** of a graph: the entry at `(u, u)` is the sum of the
weights of the neighbors of `u`, the entry at `(u, v)` is `- w v` for adjacent `u` and `v`, and the
other entries are zero. -/
def weightedLapMatrix (G : SimpleGraph V) (w : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v => if u = v then ∑ x with G.Adj u x, w x else if G.Adj u v then -w v else 0

open Classical in
/-- The symmetric form of the vertex weighted Laplacian matrix, with the entries `-√(w u w v)` for
adjacent `u` and `v`. -/
def symWeightedLapMatrix (G : SimpleGraph V) (w : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v =>
    if u = v then ∑ x with G.Adj u x, w x else if G.Adj u v then -√(w u * w v) else 0

theorem isHermitian_symWeightedLapMatrix (G : SimpleGraph V) (w : V → ℝ) :
    (symWeightedLapMatrix G w).IsHermitian := by
  ext u v
  rw [Matrix.conjTranspose_apply, star_trivial, symWeightedLapMatrix, Matrix.of_apply,
    Matrix.of_apply]
  by_cases h : u = v
  · rw [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_comm, G.adj_comm]

/-- For `w ≥ 0` the weighted Laplacian matrix and its symmetric form have the same characteristic
polynomial, hence the same eigenvalues. -/
theorem charpoly_weightedLapMatrix (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    (weightedLapMatrix G w).charpoly = (symWeightedLapMatrix G w).charpoly := by
  classical
  refine charpoly_eq_of_pos (A := weightedLapMatrix G) (B := symWeightedLapMatrix G)
    (continuous_matrix fun u v => ?_) (continuous_matrix fun u v => ?_) (fun w hw => ?_) hw
  · simp only [weightedLapMatrix, Matrix.of_apply]
    split_ifs <;> fun_prop
  · simp only [symWeightedLapMatrix, Matrix.of_apply]
    split_ifs <;> fun_prop
  · refine charpoly_eq_of_diagonal_conj (fun v => √(w v)) (fun v => (Real.sqrt_pos.2 (hw v)).ne')
      fun u v => ?_
    simp only [weightedLapMatrix, symWeightedLapMatrix, Matrix.of_apply]
    split_ifs with h1 h2
    · subst h1; rw [mul_comm]
    · rw [Real.sqrt_mul (hw u).le]
      conv_lhs => rw [← Real.mul_self_sqrt (hw v).le]
      ring
    · rw [mul_zero, zero_mul]

/-- For the weight `1` the weighted Laplacian matrix is the Laplacian matrix of the graph. -/
theorem weightedLapMatrix_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedLapMatrix G (fun _ => 1) = G.lapMatrix ℝ := by
  ext u v
  rw [weightedLapMatrix, Matrix.of_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases h : u = v
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (G.loopless.irrefl u), sub_zero,
      ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    congr!
  · rw [ite_eq_right h, ite_eq_right h, zero_sub]
    by_cases h' : G.Adj u v
    · rw [ite_eq_left h', ite_eq_left h']
    · rw [ite_eq_right h', ite_eq_right h', neg_zero]

theorem splits_charpoly_weightedLapMatrix (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    (weightedLapMatrix G w).charpoly.Splits := by
  rw [charpoly_weightedLapMatrix G hw]
  exact splits_charpoly_of_isHermitian (isHermitian_symWeightedLapMatrix G w)

open Classical in
/-- The Laplacian of the clique complex of `G` in degree `0`, on the vertices: the diagonal entries
are `w u + ∑_{x ~ u} w x`, and the entry at `(u, v)` is `c u v` if `u ≠ v` are not adjacent. -/
def cliqueVertexMatrix (G : SimpleGraph V) (w : V → ℝ) (c : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v =>
    if u = v then w u + ∑ x with G.Adj u x, w x else if G.Adj u v then 0 else c u v

theorem isHermitian_cliqueVertexMatrix (G : SimpleGraph V) (w : V → ℝ) {c : V → V → ℝ}
    (hc : ∀ u v, c u v = c v u) : (cliqueVertexMatrix G w c).IsHermitian := by
  ext u v
  rw [Matrix.conjTranspose_apply, star_trivial, cliqueVertexMatrix, Matrix.of_apply,
    Matrix.of_apply]
  by_cases h : u = v
  · rw [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), hc, G.adj_comm]

/-- The Laplacian of the independence complex in degree `0` is `∑_v w v` minus the weighted
Laplacian matrix of the graph. -/
theorem cliqueVertexMatrix_compl (G : SimpleGraph V) (w : V → ℝ) :
    cliqueVertexMatrix Gᶜ w (fun u v => √(w u * w v)) =
      Matrix.scalar V (∑ v, w v) - symWeightedLapMatrix G w := by
  classical
  ext u v
  rw [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, cliqueVertexMatrix,
    symWeightedLapMatrix, Matrix.of_apply, Matrix.of_apply]
  by_cases h : u = v
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, eq_sub_iff_add_eq,
      ← Finset.sum_filter_add_sum_filter_not univ (fun x => G.Adj u x) w, add_comm]
    congr 1
    rw [← Finset.sum_insert (by simp)]
    refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.compl_adj]
    constructor
    · rintro (rfl | h)
      · exact G.loopless.irrefl x
      · exact h.2
    · intro h
      by_cases h1 : x = u
      · exact Or.inl h1
      · exact Or.inr ⟨fun h2 => h1 h2.symm, h⟩
  · simp only [ite_eq_right h, SimpleGraph.compl_adj, zero_sub]
    by_cases h' : G.Adj u v
    · rw [ite_eq_right (by tauto), ite_eq_left h', neg_neg]
    · rw [ite_eq_left ⟨h, h'⟩, ite_eq_right h', neg_zero]

end Graph

/-! ### Clique complexes and additive compounds -/

variable (G : SimpleGraph V) {w : V → ℝ} {k : ℕ}

omit [LinearOrder V] [Fintype V] in
theorem isClique_insert_iff [DecidableEq V] {ρ : Finset V} {u : V} (hu : u ∉ ρ) :
    G.IsClique (insert u ρ : Finset V) ↔ G.IsClique (ρ : Set V) ∧ ∀ v ∈ ρ, G.Adj u v := by
  rw [Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem (by exact_mod_cast hu)]
  exact Iff.rfl

omit [LinearOrder V] in
theorem insert_mem_cliqueFaces_iff [DecidableEq V] {ρ : Finset V} {u : V} (hu : u ∉ ρ)
    (hρ : ρ ∈ cliqueFaces G univ) :
    insert u ρ ∈ cliqueFaces G univ ↔ ∀ v ∈ ρ, G.Adj u v := by
  refine ⟨fun h => ((isClique_insert_iff G hu).1 h.2).2, fun h =>
    ⟨Finset.subset_univ _, (isClique_insert_iff G hu).2 ⟨hρ.2, h⟩⟩⟩

open Classical in
/-- The sums of weighted degrees in a clique complex: if `σ` is a clique with `k + 1` vertices, then
`∑_{v ∈ σ} ∑_{x ~ v} w x - ∑_x w x ≤ k ∑_v w v`, where the second sum is over the common neighbors
of the vertices of `σ`. Lemma 3.1 of arXiv:2307.14496. -/
theorem sum_sum_adj_sub_le (hw : ∀ v, 0 ≤ w v) {σ : Finset V} (hσ : σ ∈ cliqueFaces G univ)
    (hk : #σ = k + 1) :
    ∑ v ∈ σ, ∑ x with G.Adj v x, w x - ∑ u ∈ σᶜ with insert u σ ∈ cliqueFaces G univ, w u ≤
      k * ∑ v, w v := by
  have h1 : ∑ v ∈ σ, ∑ x with G.Adj v x, w x = ∑ x, #{v ∈ σ | G.Adj v x} * w x := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ u ∈ σᶜ with insert u σ ∈ cliqueFaces G univ, w u =
      ∑ u, if u ∉ σ ∧ insert u σ ∈ cliqueFaces G univ then w u else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  rw [h1, h2, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with h
  · have h3 : (#{v ∈ σ | G.Adj v x} : ℝ) ≤ k + 1 := by
      exact_mod_cast (Finset.card_filter_le _ _).trans hk.le
    nlinarith [mul_le_mul_of_nonneg_right h3 (hw x)]
  · rw [sub_zero]
    refine mul_le_mul_of_nonneg_right ?_ (hw x)
    have h3 : #{v ∈ σ | G.Adj v x} < #σ := by
      refine Finset.card_lt_card (Finset.filter_ssubset.2 ?_)
      by_cases hx : x ∈ σ
      · exact ⟨x, hx, G.loopless.irrefl x⟩
      · have h4 := (insert_mem_cliqueFaces_iff G hx hσ).not.1 fun h' => h ⟨hx, h'⟩
        push Not at h4
        obtain ⟨v, hv, h5⟩ := h4
        exact ⟨v, hv, fun h6 => h5 h6.symm⟩
    exact_mod_cast (by omega : #{v ∈ σ | G.Adj v x} ≤ k)

open Classical in
/-- The Laplacian of a clique complex on the faces with `n` vertices is the sum of a principal
submatrix of the `n`-th additive compound of the Laplacian in degree `0` and a diagonal matrix. -/
theorem faceMatrix_cliqueFaces (w : V → ℝ) (c : V → V → ℝ) (n : ℕ) :
    faceMatrix (cliqueFaces G univ) w c n =
      (additiveCompound n (cliqueVertexMatrix G w c)).submatrix
          (faceToPowersetCard (cliqueFaces G univ) n) (faceToPowersetCard (cliqueFaces G univ) n) +
        Matrix.diagonal fun σ => ∑ u ∈ σ.1ᶜ with insert u σ.1 ∈ cliqueFaces G univ, w u -
          ∑ v ∈ σ.1, ∑ x with G.Adj v x, w x := by
  ext σ τ
  rw [Matrix.add_apply, Matrix.submatrix_apply]
  rcases face_trichotomy σ τ with rfl | ⟨ρ, u, v, hu, hv, huv, hσ, hτ⟩ | ⟨h, h1⟩
  · rw [faceMatrix_apply_self, additiveCompound_apply_self, Matrix.diagonal_apply_eq,
      faceToPowersetCard_val]
    simp only [cliqueVertexMatrix, Matrix.of_apply, ite_eq_left, Finset.sum_add_distrib]
    ring
  · have hne : σ ≠ τ := fun h => by
      have h1 : σ.1 \ τ.1 = {u} := by rw [hσ, hτ, sdiff_insert_insert hu huv]
      simp [h] at h1
    have hun : σ.1 ∪ τ.1 ∈ cliqueFaces G univ ↔ G.Adj u v := by
      have h1 : σ.1 ∪ τ.1 = insert v (insert u ρ) := by
        rw [hσ, hτ]; ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      have h2 := (mem_facesFin.1 σ.2).1
      have h3 := (mem_facesFin.1 τ.2).1
      rw [hσ] at h2
      rw [hτ] at h3
      rw [h1, insert_mem_cliqueFaces_iff G (by simp [hv, huv.symm]) h2]
      constructor
      · exact fun h => (h u (Finset.mem_insert_self _ _)).symm
      · intro h x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact h.symm
        · exact ((isClique_insert_iff G hv).1 h3.2).2 x hx
    rw [faceMatrix_apply_of_sdiff hu hv huv hσ hτ, Matrix.diagonal_apply_ne _ hne, add_zero,
      additiveCompound_apply_of_sdiff (i := u) (j := v)]
    · rw [faceToPowersetCard_val, faceToPowersetCard_val, hσ, hτ, inter_insert_insert huv,
        ← sgn_insert_mul_sgn_insert ℝ hu hv, ← hσ, ← hτ, cliqueVertexMatrix, Matrix.of_apply,
        ite_eq_right huv]
      by_cases h : G.Adj u v
      · rw [ite_eq_left (hun.2 h), ite_eq_left h, mul_zero]
      · rw [ite_eq_right (hun.not.2 h), ite_eq_right h]
    · rw [faceToPowersetCard_val, faceToPowersetCard_val, hσ, hτ, sdiff_insert_insert hu huv]
    · rw [faceToPowersetCard_val, faceToPowersetCard_val, hσ, hτ, sdiff_insert_insert hv huv.symm]
  · rw [faceMatrix_apply_of_card_sdiff_ne h h1, Matrix.diagonal_apply_ne _ h, add_zero,
      additiveCompound_apply_of_card_sdiff_ne _ _ h1]
    exact fun h' => h ((faceToPowersetCard _ n).injective h')

/-- The vertices of a graph as the faces with one vertex of its clique complex. -/
def vertexEquivFace : V ≃ facesFin (cliqueFaces G univ) 1 :=
  Equiv.ofBijective (fun v => ⟨{v}, mem_facesFin.2 ⟨singleton_mem_cliqueFaces.2 (Finset.mem_univ v),
    Finset.card_singleton v⟩⟩) ⟨fun _ _ h => Finset.singleton_injective (congrArg Subtype.val h),
      fun σ => by
        obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (mem_facesFin.1 σ.2).2
        exact ⟨v, Subtype.ext hv.symm⟩⟩

omit [LinearOrder V] in
@[simp] theorem vertexEquivFace_val (v : V) : (vertexEquivFace G v).1 = {v} := rfl

/-- The Laplacian of a clique complex in degree `0` in terms of the vertices. -/
theorem charpoly_faceMatrix_one (w : V → ℝ) (c : V → V → ℝ) :
    (faceMatrix (cliqueFaces G univ) w c 1).charpoly = (cliqueVertexMatrix G w c).charpoly := by
  classical
  rw [← Matrix.charpoly_reindex (vertexEquivFace G)]
  congr 1
  ext σ τ
  obtain ⟨u, rfl⟩ := (vertexEquivFace G).surjective σ
  obtain ⟨v, rfl⟩ := (vertexEquivFace G).surjective τ
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  by_cases h : u = v
  · subst h
    rw [faceMatrix_apply_self, cliqueVertexMatrix, Matrix.of_apply, ite_eq_left rfl,
      vertexEquivFace_val, Finset.sum_singleton]
    congr 1
    refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := (insert_mem_cliqueFaces_iff G (by simpa using h1)
        (singleton_mem_cliqueFaces.2 (Finset.mem_univ u))).1 h2
      exact (h3 u (Finset.mem_singleton_self u)).symm
    · intro h1
      refine ⟨h1.ne', (insert_mem_cliqueFaces_iff G (by simpa using h1.ne')
        (singleton_mem_cliqueFaces.2 (Finset.mem_univ u))).2 fun y hy => ?_⟩
      rw [Finset.mem_singleton.1 hy]
      exact h1.symm
  · rw [faceMatrix_apply_of_sdiff (ρ := ∅) (Finset.notMem_empty u) (Finset.notMem_empty v) h rfl
      rfl, cliqueVertexMatrix, Matrix.of_apply, ite_eq_right h]
    have h1 : (vertexEquivFace G u).1 ∪ (vertexEquivFace G v).1 ∈ cliqueFaces G univ ↔
        G.Adj u v := by
      change insert u {v} ∈ _ ↔ _
      rw [insert_mem_cliqueFaces_iff G (by simpa using h)
        (singleton_mem_cliqueFaces.2 (Finset.mem_univ v))]
      simp
    rw [if_congr h1 rfl rfl, vertexEquivFace_val, vertexEquivFace_val, sgn_singleton, sgn_singleton,
      one_mul, one_mul]

/-! ### The bounds for the eigenvalues -/

theorem nthSmallest_roots_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (i : Fin (Fintype.card ι)) :
    nthSmallest M.charpoly.roots i = hM.eigenvalues₀ i.rev := by
  rw [hM.roots_charpoly_eq_eigenvalues₀]
  exact nthSmallest_map_of_antitone hM.eigenvalues₀_antitone i

/-- If all diagonal entries of a diagonal matrix are at least `c`, then so are its eigenvalues. -/
theorem le_eigenvalues₀_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ} {c : ℝ}
    (hd : (Matrix.diagonal d).IsHermitian) (h : ∀ i, c ≤ d i) (i : Fin (Fintype.card ι)) :
    c ≤ hd.eigenvalues₀ i := by
  have h1 : hd.eigenvalues₀ i ∈ (Matrix.diagonal d).charpoly.roots := by
    rw [hd.roots_charpoly_eq_eigenvalues₀]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  rw [Matrix.charpoly_diagonal, roots_prod_X_sub_C] at h1
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 h1
  exact hj ▸ h j

/-- **Laplacian eigenvalues of clique complexes**: let `w ≥ 0` be vertex weights. The `i`-th
smallest eigenvalue of the Laplacian of the clique complex of `G` in degree `k` is at least the
`i`-th smallest sum of `k + 1` eigenvalues of the Laplacian in degree `0`, minus `k ∑_v w v`.
Theorem 3.2 of arXiv:2307.14496. The index `i` starts at `0`. -/
theorem nthSmallest_vertexLaplacian_cliqueFaces (hw : ∀ v, 0 ≤ w v) (k : ℕ) {i : ℕ}
    (hi : i < #(facesFin (cliqueFaces G univ) (k + 1))) :
    nthSmallest (eigenvalueSums (k + 1) (vertexLaplacian (cliqueFaces G univ) w 1)) i -
        k * ∑ v, w v ≤
      nthSmallest (vertexLaplacian (cliqueFaces G univ) w (k + 1)).charpoly.roots i := by
  classical
  set S := cliqueFaces G univ
  let c : V → V → ℝ := fun u v => √(w u * w v)
  have hc : ∀ u v, c u v = c v u := fun u v => congrArg _ (mul_comm _ _)
  have hA := isHermitian_cliqueVertexMatrix G w hc
  have hB := isHermitian_additiveCompound hA (k + 1)
  have hsub := hB.submatrix (faceToPowersetCard S (k + 1))
  let d : facesFin S (k + 1) → ℝ := fun σ =>
    ∑ u ∈ σ.1ᶜ with insert u σ.1 ∈ S, w u - ∑ v ∈ σ.1, ∑ x with G.Adj v x, w x
  have hd : (Matrix.diagonal d).IsHermitian := Matrix.isHermitian_diagonal d
  have hM := isHermitian_symVertexLaplacian S w (k + 1)
  have heq : symVertexLaplacian S w (k + 1) = _ + Matrix.diagonal d :=
    faceMatrix_cliqueFaces G w c (k + 1)
  let j : Fin (Fintype.card (facesFin S (k + 1))) := ⟨i, by simpa using hi⟩
  have hle : Fintype.card (facesFin S (k + 1)) ≤ Fintype.card (Set.powersetCard V (k + 1)) :=
    Fintype.card_le_of_embedding (faceToPowersetCard S (k + 1))
  -- the two sides in terms of the sorted eigenvalues of symmetric matrices
  have h1 : nthSmallest (vertexLaplacian S w (k + 1)).charpoly.roots i = hM.eigenvalues₀ j.rev := by
    rw [charpoly_vertexLaplacian hw]
    exact nthSmallest_roots_charpoly hM j
  have h2 : nthSmallest (eigenvalueSums (k + 1) (vertexLaplacian S w 1)) i =
      hB.eigenvalues₀ (Fin.castLE hle j).rev := by
    rw [eigenvalueSums_congr ((charpoly_vertexLaplacian hw).trans (charpoly_faceMatrix_one G w c)),
      eigenvalueSums_eq_map_eigenvalues₀ hA]
    exact nthSmallest_map_of_antitone hB.eigenvalues₀_antitone (Fin.castLE hle j)
  have h3 : hB.eigenvalues₀ (Fin.castLE hle j).rev ≤ hsub.eigenvalues₀ j.rev := by
    refine le_trans (le_of_eq (congrArg _ (Fin.ext ?_)))
      (hB.eigenvalues₀_le_eigenvalues₀_submatrix (faceToPowersetCard S (k + 1)) j.rev)
    have := j.2
    simp only [Fin.val_rev, Fin.val_castLE, Fin.val_cast, Fin.val_addNat]
    omega
  have h4 := eigenvalues₀_rev_add_le hsub hd j
  have h5 : -(k * ∑ v, w v) ≤ hd.eigenvalues₀ (Fin.rev ⟨0, j.pos⟩) := by
    refine le_eigenvalues₀_diagonal hd (fun σ => ?_) _
    have h6 := mem_facesFin.1 σ.2
    have h7 := sum_sum_adj_sub_le G hw h6.1 h6.2
    change _ ≤ ∑ u ∈ σ.1ᶜ with insert u σ.1 ∈ S, w u - ∑ v ∈ σ.1, ∑ x with G.Adj v x, w x
    linarith
  have h6 : (hsub.add hd).eigenvalues₀ = hM.eigenvalues₀ := by
    congr 1
    exact heq.symm
  rw [h1, h2, ← h6]
  linarith

/-- **Laplacian eigenvalues of independence complexes**: let `w ≥ 0` be vertex weights of a graph
`G`. The `i`-th smallest eigenvalue of the Laplacian of the independence complex of `G` in degree
`k` is at least `∑_v w v` minus the `i`-th largest sum of `k + 1` eigenvalues of the weighted
Laplacian matrix of `G`. Theorem 1.3 of arXiv:2307.14496. The index `i` starts at `0`. -/
theorem nthSmallest_vertexLaplacian_indep (hw : ∀ v, 0 ≤ w v) (k : ℕ) {i : ℕ}
    (hi : i < #(facesFin (cliqueFaces Gᶜ univ) (k + 1))) :
    ∑ v, w v - nthLargest (eigenvalueSums (k + 1) (weightedLapMatrix G w)) i ≤
      nthSmallest (vertexLaplacian (cliqueFaces Gᶜ univ) w (k + 1)).charpoly.roots i := by
  have h1 := nthSmallest_vertexLaplacian_cliqueFaces Gᶜ hw k hi
  have hM := isHermitian_symWeightedLapMatrix G w
  have h2 : i < (eigenvalueSums (k + 1) (symWeightedLapMatrix G w)).card := by
    rw [card_eigenvalueSums (splits_charpoly_of_isHermitian hM)]
    refine hi.trans_le ?_
    have h3 := Fintype.card_le_of_embedding (faceToPowersetCard (cliqueFaces Gᶜ univ) (k + 1))
    rwa [Fintype.card_coe, ← Nat.card_eq_fintype_card, Set.powersetCard.card,
      Nat.card_eq_fintype_card] at h3
  rw [eigenvalueSums_congr ((charpoly_vertexLaplacian hw).trans (charpoly_faceMatrix_one Gᶜ w _)),
    cliqueVertexMatrix_compl, eigenvalueSums_scalar_sub hM, nthSmallest_map_sub _ _ h2,
    ← eigenvalueSums_congr (charpoly_weightedLapMatrix G hw)] at h1
  push_cast at h1
  linarith

/-- The eigenvalues of the Laplace operator on the cochains in increasing order are those of the
matrix `vertexLaplacian`, for products of positive vertex weights. -/
theorem increasingEigenvalues_laplacian {S : Set (Finset V)} {W : FaceWeight S} (hW : W.IsProduct w)
    (n : ℕ) (i : Fin (finrank ℝ (Cochain W n))) :
    increasingEigenvalues (isSymmetric_laplacian W n) i =
      nthSmallest (vertexLaplacian S w n).charpoly.roots i := by
  rw [← toMatrix_laplacian hW, LinearMap.charpoly_toMatrix,
    (isSymmetric_laplacian W n).roots_charpoly_eq_eigenvalues rfl]
  exact (nthSmallest_map_of_antitone
    ((isSymmetric_laplacian W n).eigenvalues_antitone rfl) i).symm

/-- **Laplacian eigenvalues of independence complexes**, for the Laplace operator on the cochains of
degree `k` with the products of positive vertex weights `w`: the `i`-th smallest eigenvalue is at
least `∑_v w v` minus the `i`-th largest sum of `k + 1` eigenvalues of the weighted Laplacian matrix
of the graph. Theorem 1.3 of arXiv:2307.14496. -/
theorem increasingEigenvalues_laplacian_indep {W : FaceWeight (cliqueFaces Gᶜ univ)}
    (hW : W.IsProduct w) (k : ℕ) (i : Fin (finrank ℝ (Cochain W (k + 1)))) :
    ∑ v, w v - nthLargest (eigenvalueSums (k + 1) (weightedLapMatrix G w)) i ≤
      increasingEigenvalues (isSymmetric_laplacian W (k + 1)) i := by
  rw [increasingEigenvalues_laplacian hW]
  exact nthSmallest_vertexLaplacian_indep G hW.nonneg k (i.2.trans_le (finrank_cochain W _).le)

/-- A sum of `k` eigenvalues is at most `k` times the largest eigenvalue. -/
theorem nthLargest_eigenvalueSums_le {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    {k i : ℕ} (hi : i < (eigenvalueSums k M).card) :
    nthLargest (eigenvalueSums k M) i ≤ k * nthLargest M.charpoly.roots 0 := by
  obtain ⟨t, ht, h1⟩ := Multiset.mem_map.1 (nthLargest_mem hi)
  rw [Multiset.mem_powersetCard] at ht
  refine h1.ge.trans ?_
  rw [← nsmul_eq_mul, ← ht.2]
  exact Multiset.sum_le_card_nsmul _ _ fun x hx =>
    le_nthLargest_zero (Multiset.mem_of_le ht.1 hx)

/-- **Theorem of Aharoni, Berger and Meshulam**: the smallest eigenvalue of the Laplacian of the
independence complex of `G` in degree `k` is at least `|V| - (k + 1) λ`, where `λ` is the largest
eigenvalue of the Laplacian matrix of `G`. Theorem 1.1 of arXiv:2307.14496; see
arXiv:math/0312482. -/
theorem card_sub_le_nthSmallest_indep [DecidableRel G.Adj] (k : ℕ)
    (hk : (facesFin (cliqueFaces Gᶜ univ) (k + 1)).Nonempty) :
    Fintype.card V - (k + 1) * nthLargest (G.lapMatrix ℝ).charpoly.roots 0 ≤
      nthSmallest (vertexLaplacian (cliqueFaces Gᶜ univ) (fun _ => 1)
        (k + 1)).charpoly.roots 0 := by
  have h1 := nthSmallest_vertexLaplacian_indep G (w := fun _ => 1) (fun _ => zero_le_one) k
    (Finset.card_pos.2 hk)
  have h2 : 0 < (eigenvalueSums (k + 1) (weightedLapMatrix G fun _ => 1)).card := by
    rw [card_eigenvalueSums (splits_charpoly_weightedLapMatrix G fun _ => zero_le_one)]
    obtain ⟨σ, hσ⟩ := hk
    exact Nat.choose_pos ((mem_facesFin.1 hσ).2 ▸ Finset.card_le_univ σ)
  have h3 := nthLargest_eigenvalueSums_le h2
  rw [weightedLapMatrix_one] at h1 h3
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
  push_cast at h3
  linarith

end TopComb.Laplacian
