module

public import TopComb.LinearAlgebra.AdditiveCompoundSpectrum
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Sums of eigenvalues of symmetric matrices

For a real matrix `M` whose eigenvalues are real, `eigenvalueSums k M` is the multiset of all sums
of `k` eigenvalues of `M`. The `i`-th largest and the `i`-th smallest element of a finite multiset
of real numbers are `nthLargest s i` and `nthSmallest s i`; the index `i` starts at `0`.

* `nthLargest_map_of_antitone`, `nthSmallest_map_of_antitone`: the elements of a multiset given by a
  decreasing enumeration;
* `eigenvalues₀_additiveCompound`: the `i`-th largest eigenvalue of the `k`-th additive compound of
  a real symmetric matrix `M` is the `i`-th largest sum of `k` eigenvalues of `M`;
* `nthLargest_powersetCard_zero`: the largest sum of `k` elements is the sum of the `k` largest
  elements;
* `sum_eigenvalues₀_le`: **Merris' inequality** for the sum of the `k` largest eigenvalues of a
  Hermitian matrix.

The notation is that of A. Lew, *Laplacian eigenvalues of independence complexes via additive
compound matrices* (arXiv:2307.14496): `eigenvalueSums k M` is `𝒮_k(M)`. The last inequality is due
to R. Merris, *An inequality for eigenvalues of symmetric matrices with applications to max-cuts and
graph energy*, Linear and Multilinear Algebra 36 (1994).
-/

@[expose] public section

noncomputable section

open Finset Module Polynomial

namespace TopComb.AdditiveCompound

/-! ### The order of the elements of a multiset -/

/-- The `i`-th largest element of a finite multiset of real numbers. The index starts at `0`. -/
def nthLargest (s : Multiset ℝ) (i : ℕ) : ℝ := (s.sort (· ≥ ·)).getD i 0

/-- The `i`-th smallest element of a finite multiset of real numbers. The index starts at `0`. -/
def nthSmallest (s : Multiset ℝ) (i : ℕ) : ℝ := (s.sort (· ≤ ·)).getD i 0

theorem nthLargest_map_of_antitone {n : ℕ} {f : Fin n → ℝ} (hf : Antitone f) (i : Fin n) :
    nthLargest (univ.val.map f) i = f i := by
  have h1 : (univ.val.map f).sort (· ≥ ·) = List.ofFn f := by
    rw [Fin.univ_val_map, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hf.sortedGE_ofFn
  rw [nthLargest, h1]
  simp

theorem nthSmallest_map_of_monotone {n : ℕ} {f : Fin n → ℝ} (hf : Monotone f) (i : Fin n) :
    nthSmallest (univ.val.map f) i = f i := by
  have h1 : (univ.val.map f).sort (· ≤ ·) = List.ofFn f := by
    rw [Fin.univ_val_map, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedLE_iff_pairwise]
    exact hf.sortedLE_ofFn
  rw [nthSmallest, h1]
  simp

theorem nthSmallest_map_of_antitone {n : ℕ} {f : Fin n → ℝ} (hf : Antitone f) (i : Fin n) :
    nthSmallest (univ.val.map f) i = f i.rev := by
  have h1 : (univ : Finset (Fin n)).val.map f = univ.val.map fun i : Fin n => f i.rev := by
    have h2 : (univ : Finset (Fin n)) = univ.map Fin.revPerm.toEmbedding := by simp
    conv_lhs => rw [h2, Finset.map_val, Multiset.map_map]
    rfl
  rw [h1]
  exact nthSmallest_map_of_monotone (f := fun i => f i.rev)
    (fun i j h => hf (Fin.rev_le_rev.2 h)) i

/-- Every finite multiset of real numbers has a decreasing enumeration. -/
theorem exists_antitone (s : Multiset ℝ) :
    ∃ (n : ℕ) (f : Fin n → ℝ), Antitone f ∧ s = univ.val.map f := by
  refine ⟨_, (s.sort (· ≥ ·)).get, ?_, ?_⟩
  · have h2 : (s.sort (· ≥ ·)).SortedGE :=
      List.sortedGE_iff_pairwise.2 (Multiset.pairwise_sort s (· ≥ ·))
    exact h2.antitone_get
  · rw [Fin.univ_val_map, List.ofFn_get, Multiset.sort_eq]

theorem nthLargest_anti {s : Multiset ℝ} {i j : ℕ} (hij : i ≤ j) (hj : j < s.card) :
    nthLargest s j ≤ nthLargest s i := by
  obtain ⟨n, f, hf, rfl⟩ := exists_antitone s
  replace hj : j < n := by simpa using hj
  have h1 := nthLargest_map_of_antitone hf ⟨i, hij.trans_lt hj⟩
  have h2 := nthLargest_map_of_antitone hf ⟨j, hj⟩
  simp only at h1 h2
  rw [h1, h2]
  exact hf (Fin.le_def.2 hij)

theorem nthLargest_mem {s : Multiset ℝ} {i : ℕ} (hi : i < s.card) : nthLargest s i ∈ s := by
  obtain ⟨n, f, hf, rfl⟩ := exists_antitone s
  replace hi : i < n := by simpa using hi
  exact Multiset.mem_map.2 ⟨⟨i, hi⟩, Finset.mem_univ (α := Fin n) _,
    (nthLargest_map_of_antitone hf ⟨i, hi⟩).symm⟩

/-- Every element is at most the largest one. -/
theorem le_nthLargest_zero {s : Multiset ℝ} {x : ℝ} (hx : x ∈ s) : x ≤ nthLargest s 0 := by
  obtain ⟨n, f, hf, rfl⟩ := exists_antitone s
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
  exact (hf (Fin.le_def.2 (Nat.zero_le _))).trans
    (nthLargest_map_of_antitone hf ⟨0, j.pos⟩).ge

/-- The `i`-th smallest element of `c - s` is `c` minus the `i`-th largest element of `s`. -/
theorem nthSmallest_map_sub (s : Multiset ℝ) (c : ℝ) {i : ℕ} (hi : i < s.card) :
    nthSmallest (s.map fun x => c - x) i = c - nthLargest s i := by
  obtain ⟨n, f, hf, rfl⟩ := exists_antitone s
  replace hi : i < n := by simpa using hi
  rw [Multiset.map_map, (nthLargest_map_of_antitone hf ⟨i, hi⟩ :)]
  exact nthSmallest_map_of_monotone (f := fun i => c - f i)
    (fun i j h => sub_le_sub_left (hf h) c) ⟨i, hi⟩

/-- If at most `i` elements of `s` are at least `c`, then the element of index `i` in decreasing
order is smaller than `c`. -/
theorem nthLargest_lt_of_countP_le {s : Multiset ℝ} {c : ℝ} {i : ℕ} (hi : i < s.card)
    (h : s.countP (c ≤ ·) ≤ i) : nthLargest s i < c := by
  obtain ⟨n, f, hf, rfl⟩ := exists_antitone s
  replace hi : i < n := by simpa using hi
  rw [(nthLargest_map_of_antitone hf ⟨i, hi⟩ :)]
  by_contra! h2
  have h3 : #(Finset.Iic (⟨i, hi⟩ : Fin n)) ≤ (univ.val.map f).countP (c ≤ ·) := by
    rw [Multiset.countP_map, ← Finset.filter_val, Finset.card_val]
    exact Finset.card_le_card fun j hj =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h2.trans (hf (Finset.mem_Iic.1 hj))⟩
  rw [Fin.card_Iic] at h3
  simp only at h3
  omega

/-! ### Sums of elements of a multiset -/

/-- The sum of `k` values of a decreasing sequence is at most the sum of the first `k` values. -/
theorem sum_le_sum_castLE {n k : ℕ} {f : Fin n → ℝ} (hf : Antitone f) {s : Finset (Fin n)}
    (hs : #s = k) (hk : k ≤ n) : ∑ i ∈ s, f i ≤ ∑ i : Fin k, f (Fin.castLE hk i) := by
  have h1 : ∑ i ∈ s, f i = ∑ i, f (s.orderEmbOfFin hs i) := by
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s hs, Finset.sum_map]
    rfl
  rw [h1]
  refine Finset.sum_le_sum fun i _ => hf ?_
  have h2 : ∀ (m : ℕ) (hm : m < k), m ≤ (s.orderEmbOfFin hs ⟨m, hm⟩ : ℕ) := by
    intro m
    induction m with
    | zero => exact fun _ => Nat.zero_le _
    | succ m ih =>
      intro hm
      have h3 := ih (by omega)
      have h4 : s.orderEmbOfFin hs ⟨m, by omega⟩ < s.orderEmbOfFin hs ⟨m + 1, hm⟩ :=
        (s.orderEmbOfFin hs).lt_iff_lt.2 (Fin.lt_def.2 (Nat.lt_succ_self m))
      have h5 := Fin.lt_def.1 h4
      omega
  exact Fin.le_def.2 (h2 i i.2)

/-- The largest sum of `k` elements of a multiset is the sum of its `k` largest elements. -/
theorem nthLargest_powersetCard_zero {s : Multiset ℝ} {k : ℕ} (hk : k ≤ s.card) :
    nthLargest ((s.powersetCard k).map Multiset.sum) 0 = ∑ i ∈ range k, nthLargest s i := by
  obtain ⟨n, f, hf, rfl⟩ := exists_antitone s
  replace hk : k ≤ n := by simpa using hk
  have h1 : ∑ i ∈ range k, nthLargest (univ.val.map f) i = ∑ i : Fin k, f (Fin.castLE hk i) := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => nthLargest_map_of_antitone hf (Fin.castLE hk i)
  rw [h1, ← map_sum_powersetCard]
  let t₀ : Set.powersetCard (Fin n) k :=
    ⟨univ.map (Fin.castLEEmb hk), by change #_ = k; simp⟩
  have h2 : ∑ i ∈ t₀.1, f i = ∑ i : Fin k, f (Fin.castLE hk i) := by simp [t₀, Finset.sum_map]
  have h3 : ∑ i ∈ t₀.1, f i ∈ (univ : Finset (Set.powersetCard (Fin n) k)).val.map
      fun t => ∑ i ∈ t.1, f i := Multiset.mem_map.2 ⟨t₀, Finset.mem_univ _, rfl⟩
  refine le_antisymm ?_ (h2 ▸ le_nthLargest_zero h3)
  obtain ⟨t, -, h4⟩ := Multiset.mem_map.1
    (nthLargest_mem (Multiset.card_pos_iff_exists_mem.2 ⟨_, h3⟩))
  rw [← h4]
  exact sum_le_sum_castLE hf t.2 hk

/-! ### Sums of eigenvalues -/

section Real

variable {I : Type*} [LinearOrder I] [Fintype I]

/-- The multiset `𝒮_k(M)` of all sums of `k` eigenvalues of a real matrix `M` with real eigenvalues,
where the eigenvalues are the roots of the characteristic polynomial with their multiplicities. -/
def eigenvalueSums {I : Type*} [DecidableEq I] [Fintype I] (k : ℕ) (M : Matrix I I ℝ) :
    Multiset ℝ :=
  (M.charpoly.roots.powersetCard k).map Multiset.sum

theorem eigenvalueSums_eq_of_isHermitian {I : Type*} [DecidableEq I] [Fintype I]
    {M : Matrix I I ℝ} (hM : M.IsHermitian) (k : ℕ) :
    eigenvalueSums k M = (univ : Finset (Set.powersetCard (Fin (Fintype.card I)) k)).val.map
      fun s => ∑ i ∈ s.1, hM.eigenvalues₀ i := by
  rw [eigenvalueSums, hM.roots_charpoly_eq_eigenvalues₀, map_sum_powersetCard]
  rfl

theorem card_eigenvalueSums {I : Type*} [DecidableEq I] [Fintype I]
    {M : Matrix I I ℝ} (hM : M.charpoly.Splits) (k : ℕ) :
    (eigenvalueSums k M).card = (Fintype.card I).choose k := by
  rw [eigenvalueSums, Multiset.card_map, Multiset.card_powersetCard, ← hM.natDegree_eq_card_roots,
    M.charpoly_natDegree_eq_dim]

/-- The characteristic polynomial of a real symmetric matrix splits. -/
theorem splits_charpoly_of_isHermitian {I : Type*} [DecidableEq I] [Fintype I]
    {M : Matrix I I ℝ} (hM : M.IsHermitian) : M.charpoly.Splits := by
  rw [hM.charpoly_eq]
  exact Splits.prod fun i _ => Splits.X_sub_C _

/-- The multiset of the sums of `k` eigenvalues depends only on the characteristic polynomial. -/
theorem eigenvalueSums_congr {I J : Type*} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {M : Matrix I I ℝ} {N : Matrix J J ℝ} (h : M.charpoly = N.charpoly) (k : ℕ) :
    eigenvalueSums k M = eigenvalueSums k N := by
  rw [eigenvalueSums, eigenvalueSums, h]

/-- The eigenvalues of the `k`-th additive compound of a real symmetric matrix are the sums of `k`
eigenvalues of the matrix. -/
theorem eigenvalueSums_eq_map_eigenvalues₀ {M : Matrix I I ℝ} (hM : M.IsHermitian) (k : ℕ) :
    eigenvalueSums k M = univ.val.map (isHermitian_additiveCompound hM k).eigenvalues₀ := by
  rw [eigenvalueSums, ← roots_charpoly_additiveCompound k (splits_charpoly_of_isHermitian hM),
    (isHermitian_additiveCompound hM k).roots_charpoly_eq_eigenvalues₀]
  rfl

/-- The `i`-th largest eigenvalue of the `k`-th additive compound of a real symmetric matrix is the
`i`-th largest sum of `k` eigenvalues of the matrix. -/
theorem eigenvalues₀_additiveCompound {M : Matrix I I ℝ} (hM : M.IsHermitian) (k : ℕ)
    (i : Fin (Fintype.card (Set.powersetCard I k))) :
    (isHermitian_additiveCompound hM k).eigenvalues₀ i = nthLargest (eigenvalueSums k M) i := by
  rw [eigenvalueSums_eq_map_eigenvalues₀ hM]
  exact (nthLargest_map_of_antitone
    (isHermitian_additiveCompound hM k).eigenvalues₀_antitone i).symm

/-- The characteristic polynomial of `c - M` for a matrix `M` with the eigenvalues `a i`. -/
theorem charpoly_scalar_sub {I ι : Type*} [DecidableEq I] [Fintype I] [Fintype ι]
    {M : Matrix I I ℝ} {a : ι → ℝ} (hM : M.charpoly = ∏ i, (X - C (a i))) (c : ℝ) :
    (Matrix.scalar I c - M).charpoly = ∏ i, (X - C (c - a i)) := by
  have hcard : Fintype.card ι = Fintype.card I := by
    have h1 := congrArg natDegree hM
    rw [M.charpoly_natDegree_eq_dim, natDegree_finsetProd_X_sub_C_eq_card] at h1
    exact h1.symm
  refine Polynomial.funext fun x => ?_
  have h1 : Matrix.scalar I x - (Matrix.scalar I c - M) = -(Matrix.scalar I (c - x) - M) := by
    rw [map_sub]; abel
  rw [Matrix.eval_charpoly, h1, Matrix.det_neg, ← Matrix.eval_charpoly, hM, eval_prod, eval_prod,
    ← hcard, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [eval_sub, eval_X, eval_C]
  ring

/-- The sums of `k` eigenvalues of `c - M` are the differences of `k c` and the sums of `k`
eigenvalues of `M`. -/
theorem eigenvalueSums_scalar_sub {I : Type*} [DecidableEq I] [Fintype I] {M : Matrix I I ℝ}
    (hM : M.IsHermitian) (c : ℝ) (k : ℕ) : eigenvalueSums k (Matrix.scalar I c - M) =
      (eigenvalueSums k M).map fun x => k * c - x := by
  rw [eigenvalueSums, charpoly_scalar_sub hM.charpoly_eq, roots_prod_X_sub_C, eigenvalueSums,
    hM.charpoly_eq, roots_prod_X_sub_C, ← map_sum_powersetCard, ← map_sum_powersetCard,
    Multiset.map_map]
  refine Multiset.map_congr rfl fun s _ => ?_
  have h1 : #s.1 = k := s.2
  simp [Finset.sum_sub_distrib, h1]

/-- The largest sum of `k` eigenvalues of a real symmetric matrix is the sum of its `k` largest
eigenvalues. -/
theorem nthLargest_eigenvalueSums_zero {I : Type*} [DecidableEq I] [Fintype I]
    {M : Matrix I I ℝ} (hM : M.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card I) :
    nthLargest (eigenvalueSums k M) 0 = ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i) := by
  have h1 : M.charpoly.roots = univ.val.map hM.eigenvalues₀ := hM.roots_charpoly_eq_eigenvalues₀
  rw [eigenvalueSums, nthLargest_powersetCard_zero (by rw [h1]; simpa using hk), Finset.sum_range,
    h1]
  exact Finset.sum_congr rfl fun i _ =>
    nthLargest_map_of_antitone hM.eigenvalues₀_antitone (Fin.castLE hk i)

end Real

/-! ### The inequality of Merris -/

section Merris

variable {I 𝕜 : Type*} [LinearOrder I] [Fintype I] [RCLike 𝕜]

/-- The sum of the absolute values of the entries outside the diagonal in a row of an additive
compound. -/
theorem sum_norm_additiveCompound (k : ℕ) (M : Matrix I I 𝕜) (σ : Set.powersetCard I k) :
    ∑ τ ∈ univ.erase σ, ‖additiveCompound k M σ τ‖ = ∑ i ∈ σ.1, ∑ j ∈ σ.1ᶜ, ‖M i j‖ := by
  rw [Finset.sum_sigma']
  have hcard : ∀ {i j : I}, i ∈ σ.1 → j ∉ σ.1 → #(insert j (σ.1.erase i)) = k := by
    intro i j hi hj
    rw [Finset.card_insert_of_notMem fun h => hj (Finset.mem_of_mem_erase h),
      Finset.card_erase_add_one hi, σ.2]
  symm
  refine Finset.sum_bij_ne_zero (fun x hx _ => ⟨insert x.2 (σ.1.erase x.1), hcard
      (Finset.mem_sigma.1 hx).1 (Finset.mem_compl.1 (Finset.mem_sigma.1 hx).2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hx _
    obtain ⟨hi, hj⟩ := Finset.mem_sigma.1 hx
    refine Finset.mem_erase.2 ⟨fun h => Finset.mem_compl.1 hj ?_, Finset.mem_univ _⟩
    rw [← h]
    exact Finset.mem_insert_self _ _
  · rintro ⟨i, j⟩ hx _ ⟨i', j'⟩ hx' _ h
    obtain ⟨hi, hj⟩ := Finset.mem_sigma.1 hx
    obtain ⟨hi', hj'⟩ := Finset.mem_sigma.1 hx'
    simp only [Finset.mem_compl] at hi hj hi' hj'
    have h1 := Finset.ext_iff.1 (congrArg Subtype.val h)
    simp only [Finset.mem_insert, Finset.mem_erase] at h1
    have h2 : j = j' := by
      have h3 := (h1 j).1 (Or.inl rfl)
      tauto
    subst h2
    have h3 : i = i' := by
      by_contra h4
      have h5 := (h1 i').1 (Or.inr ⟨fun h => h4 h.symm, hi'⟩)
      rcases h5 with h5 | h5
      · exact hj (h5 ▸ hi')
      · exact h5.1 rfl
    subst h3
    rfl
  · intro τ hτ hne
    rcases trichotomy σ τ with h | ⟨ρ, i, j, hi, hj, hij, hσ, hτ'⟩ | ⟨h, h1⟩
    · exact absurd h.symm (Finset.ne_of_mem_erase hτ)
    · have hval : additiveCompound k M σ τ = _ * M i j := additiveCompound_apply_of_sdiff M
        (by rw [hσ, hτ', sdiff_insert_insert hi hij])
        (by rw [hσ, hτ', sdiff_insert_insert hj hij.symm])
      refine ⟨⟨i, j⟩, Finset.mem_sigma.2 ⟨by simp [hσ], by simp [hσ, hj, hij.symm]⟩, ?_, ?_⟩
      · intro h0
        rw [norm_eq_zero] at h0
        change M i j = 0 at h0
        exact hne (by rw [hval, h0, mul_zero, norm_zero])
      · refine Subtype.ext ?_
        change insert j (σ.1.erase i) = τ.1
        rw [hσ, hτ', Finset.erase_insert hi]
    · exact absurd (by rw [additiveCompound_apply_of_card_sdiff_ne M h h1, norm_zero]) hne
  · rintro ⟨i, j⟩ hx _
    obtain ⟨hi, hj⟩ := Finset.mem_sigma.1 hx
    simp only [Finset.mem_compl] at hi hj
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    rw [additiveCompound_apply_of_sdiff M (i := i) (j := j), norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul]
    · have h1 := sdiff_insert_insert (Finset.notMem_erase i σ.1) hij
      rwa [Finset.insert_erase hi] at h1
    · have h1 := sdiff_insert_insert (ρ := σ.1.erase i)
        (fun h => hj (Finset.mem_of_mem_erase h)) hij.symm
      rwa [Finset.insert_erase hi] at h1

/-- Each sum of `k` eigenvalues of a Hermitian matrix is an eigenvalue of its additive compound. -/
theorem hasEigenvalue_additiveCompound {M : Matrix I I 𝕜} (hM : M.IsHermitian) {k : ℕ}
    (s : Set.powersetCard (Fin (Fintype.card I)) k) :
    End.HasEigenvalue (Matrix.toLin' (additiveCompound k M))
      ((∑ i ∈ s.1, hM.eigenvalues₀ i : ℝ) : 𝕜) := by
  have h1 : M.charpoly = ∏ i, (X - C (hM.eigenvalues₀ i : 𝕜)) := by
    have h2 : M.charpoly.Splits := by
      rw [hM.charpoly_eq]
      exact Splits.prod fun i _ => Splits.X_sub_C _
    rw [h2.eq_prod_roots_of_monic M.charpoly_monic, hM.roots_charpoly_eq_eigenvalues₀,
      Multiset.map_map]
    rfl
  rw [End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    charpoly_additiveCompound k h1, IsRoot.def, eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
  rw [eval_sub, eval_X, eval_C, RCLike.ofReal_sum, sub_self]

/-- **Merris' inequality**: the sum of the `k` largest eigenvalues of a Hermitian matrix `M` is at
most the maximum of `∑_{i ∈ σ} M i i + ∑_{i ∈ σ, j ∉ σ} |M i j|` over the sets `σ` of `k` indices.
It follows from Gershgorin's theorem for the `k`-th additive compound. Theorem 5.1 of
arXiv:2307.14496; R. Merris, *An inequality for eigenvalues of symmetric matrices with applications
to max-cuts and graph energy* (1994). -/
theorem sum_eigenvalues₀_le {M : Matrix I I 𝕜} (hM : M.IsHermitian) {k : ℕ}
    (hk : k ≤ Fintype.card I) :
    ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i) ≤ ⨆ σ : Set.powersetCard I k,
      (∑ i ∈ σ.1, RCLike.re (M i i) + ∑ i ∈ σ.1, ∑ j ∈ σ.1ᶜ, ‖M i j‖) := by
  let s : Set.powersetCard (Fin (Fintype.card I)) k :=
    ⟨univ.map (Fin.castLEEmb hk), by change #_ = k; simp⟩
  have h1 : ∑ i ∈ s.1, hM.eigenvalues₀ i = ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i) := by
    simp [s, Finset.sum_map]
  obtain ⟨σ, hσ⟩ := eigenvalue_mem_ball (hasEigenvalue_additiveCompound hM s)
  rw [h1, sum_norm_additiveCompound, additiveCompound_apply_self, mem_closedBall_iff_norm] at hσ
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove σ)
  have h2 := (RCLike.re_le_norm _).trans hσ
  rw [map_sub, RCLike.ofReal_re, map_sum] at h2
  linarith

end Merris

/-- **Merris' bound** for the largest sum of `k` eigenvalues of a real symmetric matrix: it is at
most every common upper bound of the sums `∑_{i ∈ σ} M i i + ∑_{i ∈ σ, j ∉ σ} |M i j|`, where `σ`
has `k` elements. -/
theorem nthLargest_eigenvalueSums_le_of_forall {I : Type*} [LinearOrder I] [Fintype I]
    {M : Matrix I I ℝ} (hM : M.IsHermitian) {k : ℕ}
    (hk : k ≤ Fintype.card I) {c : ℝ}
    (h : ∀ σ : Finset I, #σ = k → ∑ i ∈ σ, M i i + ∑ i ∈ σ, ∑ j ∈ σᶜ, |M i j| ≤ c) :
    nthLargest (eigenvalueSums k M) 0 ≤ c := by
  rw [nthLargest_eigenvalueSums_zero hM hk]
  have : Nonempty (Set.powersetCard I k) := by
    obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (univ : Finset I)) hk
    exact ⟨⟨s, hs⟩⟩
  exact (sum_eigenvalues₀_le hM hk).trans (ciSup_le fun σ => h σ.1 σ.2)

end TopComb.AdditiveCompound
