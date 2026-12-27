module

public import TopComb.Laplacian.IndependenceSpectrum
public import TopComb.Laplacian.DirectSumSpectrum
public import TopComb.Simplicial.Homology.RedHomVanishing
public import TopComb.Simplicial.Homology.FlagVanishing
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Basic.Real.ENatENNReal
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Homology of independence complexes and Laplacian eigenvalues of graphs

Let `G` be a finite graph with vertex weights `w ≥ 0` and let `λ_0 ≥ λ_1 ≥ …` be the eigenvalues of
its weighted Laplacian matrix `weightedLapMatrix G w`.

* `finrank_redHom_indep_le`: **the `k`-th reduced Betti number of the independence complex** of `G`
  is at most the number of sets `I` of `k + 1` indices with `∑_{i ∈ I} λ_i ≥ ∑_v w v`.
* `iInf_le_homologicalConnectivity_indep`: the homological connectivity of the independence complex
  is at least the smallest `m` such that the sum of the `m` largest eigenvalues is at least
  `∑_v w v`.
* `card_div_le_homologicalConnectivity_indep`: in particular it is at least `|V| / λ`, where `λ` is
  the largest eigenvalue of the Laplacian matrix of `G`.

The homological connectivity `homologicalConnectivity S` is the largest `k` such that the reduced
real homology of `S` vanishes in all degrees `≤ k - 2`, with the value `⊤` for an acyclic complex.

These are Theorem 1.4, Corollary 1.5 and Theorem 1.2 of A. Lew, *Laplacian eigenvalues of
independence complexes via additive compound matrices* (arXiv:2307.14496). The last one is due to
R. Aharoni, E. Berger, R. Meshulam (arXiv:math/0312482).
-/

@[expose] public section

noncomputable section

open Module Finset

open scoped ENNReal

namespace TopComb.Laplacian

open SetChain AdditiveCompound

/-! ### Homological connectivity -/

section Connectivity

variable {ι : Type*} [LinearOrder ι]

/-- **The homological connectivity** of a complex: the largest `k` such that the reduced homology
with real coefficients vanishes in all degrees `≤ k - 2`, and `⊤` if it vanishes in all degrees.
Here `Acyc ℝ S j` is the vanishing of the reduced homology in degree `j - 1`. -/
def homologicalConnectivity (S : Set (Finset ι)) : ℕ∞ :=
  ⨆ k ∈ {k : ℕ | ∀ j < k, Acyc ℝ S j}, (k : ℕ∞)

theorem le_homologicalConnectivity_iff {S : Set (Finset ι)} {k : ℕ} :
    (k : ℕ∞) ≤ homologicalConnectivity S ↔ ∀ j < k, Acyc ℝ S j := by
  refine ⟨fun h j hj => ?_, fun h => le_iSup₂_of_le k h le_rfl⟩
  by_contra h1
  have h2 : homologicalConnectivity S ≤ j := iSup₂_le fun m hm => by
    by_contra h3
    exact h1 (hm j (by exact_mod_cast not_le.1 h3))
  exact absurd (h.trans h2) (not_le.2 (by exact_mod_cast hj))

/-- A lower bound for the homological connectivity by an extended nonnegative number. -/
theorem le_homologicalConnectivity_of_forall {S : Set (Finset ι)} {r : ℝ≥0∞}
    (h : ∀ j : ℕ, (j : ℝ≥0∞) < r → Acyc ℝ S j) : r ≤ (homologicalConnectivity S : ℝ≥0∞) := by
  by_cases htop : homologicalConnectivity S = ⊤
  · simp [htop]
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 htop
    rw [← hm, ENat.toENNReal_coe]
    by_contra h1
    rw [not_le] at h1
    have h2 : ((m + 1 : ℕ) : ℕ∞) ≤ homologicalConnectivity S :=
      le_homologicalConnectivity_iff.2 fun j hj =>
        h j (lt_of_le_of_lt (by exact_mod_cast Nat.le_of_lt_succ hj) h1)
    rw [← hm] at h2
    exact absurd h2 (not_le.2 (by exact_mod_cast Nat.lt_succ_self m))

end Connectivity

/-! ### Betti numbers -/

variable {V : Type*} [LinearOrder V] [Fintype V]

section Kernel

variable {S : Set (Finset V)}

theorem finrank_redHom_le_card (W : FaceWeight S) (k : ℕ) :
    finrank ℝ (RedHom ℝ S k) ≤ #(facesFin S (k + 1)) := by
  rw [← finrank_ker_laplacian W k, ← finrank_cochain W]
  exact Submodule.finrank_le _

/-- The first eigenvalues of the Laplacian in increasing order are zero, as many as the reduced
Betti number. -/
theorem increasingEigenvalues_laplacian_eq_zero (W : FaceWeight S) (k : ℕ)
    (i : Fin (finrank ℝ (Cochain W (k + 1)))) (hi : i < finrank ℝ (RedHom ℝ S k)) :
    increasingEigenvalues (isSymmetric_laplacian W (k + 1)) i = 0 := by
  have hT := isSymmetric_laplacian W (k + 1)
  have hpos : ∀ j, 0 ≤ increasingEigenvalues hT j := fun j =>
    nonneg_of_hasEigenvalue_laplacian (hT.hasEigenvalue_eigenvalues rfl _)
  by_contra h
  rw [← finrank_ker_laplacian W k, finrank_ker_eq_card hT] at hi
  refine absurd hi (not_lt.2 ?_)
  refine (Finset.card_le_card fun j hj => ?_).trans (Fin.card_Iio i).le
  rw [Finset.mem_Iio]
  by_contra hij
  have h1 := increasingEigenvalues_monotone hT (not_lt.1 hij)
  rw [(Finset.mem_filter.1 hj).2] at h1
  exact h (le_antisymm h1 (hpos i))

end Kernel

variable (G : SimpleGraph V) {w : V → ℝ} {k : ℕ}

theorem continuous_additiveCompound {I : Type*} [LinearOrder I] (k : ℕ) :
    Continuous fun M : Matrix I I ℝ => additiveCompound k M := by
  refine continuous_matrix fun σ τ => ?_
  simp only [additiveCompound, Matrix.of_apply]
  split_ifs
  · exact continuous_finsetSum _ fun i _ => continuous_id.matrix_elem i i
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => continuous_id.matrix_elem i j)
  · exact continuous_const

theorem continuous_symWeightedLapMatrix : Continuous (symWeightedLapMatrix G) := by
  refine continuous_matrix fun u v => ?_
  simp only [symWeightedLapMatrix, Matrix.of_apply]
  split_ifs <;> fun_prop

/-- If the `k`-th reduced Betti number of the independence complex is greater than `i`, then the
`i`-th largest sum of `k + 1` eigenvalues of the weighted Laplacian matrix is at least
`∑_v w v`. -/
theorem sum_le_nthLargest_of_lt_finrank (hw : ∀ v, 0 ≤ w v) {i : ℕ}
    (hi : i < finrank ℝ (RedHom ℝ (cliqueFaces Gᶜ univ) k)) :
    ∑ v, w v ≤ nthLargest (eigenvalueSums (k + 1) (weightedLapMatrix G w)) i := by
  have hS := isLowerSet_cliqueFaces Gᶜ (univ : Finset V)
  -- the statement for positive weights
  have hpos : ∀ w' : V → ℝ, (∀ v, 0 < w' v) →
      ∑ v, w' v ≤ nthLargest (eigenvalueSums (k + 1) (weightedLapMatrix G w')) i := by
    intro w' hw'
    let W := FaceWeight.vertexProduct hS w' hw'
    have h1 : i < finrank ℝ (Cochain W (k + 1)) :=
      hi.trans_le ((finrank_redHom_le_card W k).trans (finrank_cochain W _).ge)
    have h2 := increasingEigenvalues_laplacian_indep G
      (FaceWeight.isProduct_vertexProduct hS w' hw') k ⟨i, h1⟩
    rw [increasingEigenvalues_laplacian_eq_zero W k ⟨i, h1⟩ hi] at h2
    exact sub_nonpos.1 h2
  -- the sums of eigenvalues as eigenvalues of a symmetric matrix that depends continuously on `w`
  have hcard : i < Fintype.card (Set.powersetCard V (k + 1)) := by
    let W := FaceWeight.vertexProduct hS (fun _ => 1) fun _ => one_pos
    refine hi.trans_le ((finrank_redHom_le_card W k).trans ?_)
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_embedding (faceToPowersetCard (cliqueFaces Gᶜ univ) (k + 1))
  let A : (V → ℝ) → {A : Matrix (Set.powersetCard V (k + 1)) (Set.powersetCard V (k + 1)) ℝ //
      A.IsHermitian} := fun w' =>
    ⟨_, isHermitian_additiveCompound (isHermitian_symWeightedLapMatrix G w') (k + 1)⟩
  have hA : Continuous A := Continuous.subtype_mk
    ((continuous_additiveCompound (k + 1)).comp (continuous_symWeightedLapMatrix G)) _
  let g : (V → ℝ) → ℝ := fun w' => (A w').2.eigenvalues₀ ⟨i, hcard⟩
  have hg : Continuous g := (continuous_apply _).comp
    (Matrix.continuous_eigenvalues₀.comp hA)
  have hgeq : ∀ w' : V → ℝ, (∀ v, 0 ≤ w' v) →
      g w' = nthLargest (eigenvalueSums (k + 1) (weightedLapMatrix G w')) i := fun w' hw' => by
    rw [eigenvalueSums_congr (charpoly_weightedLapMatrix G hw')]
    exact eigenvalues₀_additiveCompound (isHermitian_symWeightedLapMatrix G w') (k + 1) ⟨i, hcard⟩
  rw [← hgeq w hw]
  have h1 : Continuous fun ε : ℝ => g fun v => w v + ε := hg.comp (by fun_prop)
  have h2 : Continuous fun ε : ℝ => ∑ v, (w v + ε) := by fun_prop
  have h3 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h4 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero] at h3 h4
  refine le_of_tendsto_of_tendsto h4 h3 ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h5 : ∀ v, 0 < w v + ε := fun v => add_pos_of_nonneg_of_pos (hw v) hε
  rw [hgeq _ fun v => (h5 v).le]
  exact hpos _ h5

theorem finrank_redHom_indep_le_card (hw : ∀ v, 0 ≤ w v) :
    finrank ℝ (RedHom ℝ (cliqueFaces Gᶜ univ) k) ≤
      (eigenvalueSums (k + 1) (weightedLapMatrix G w)).card := by
  let W := FaceWeight.vertexProduct (isLowerSet_cliqueFaces Gᶜ (univ : Finset V)) (fun _ => 1)
    fun _ => one_pos
  refine (finrank_redHom_le_card W k).trans ?_
  rw [card_eigenvalueSums (splits_charpoly_weightedLapMatrix G hw), ← Fintype.card_coe]
  refine (Fintype.card_le_of_embedding
    (faceToPowersetCard (cliqueFaces Gᶜ univ) (k + 1))).trans (le_of_eq ?_)
  rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card]

/-- **Betti numbers of independence complexes**, in terms of the multiset of the sums of `k + 1`
eigenvalues of the weighted Laplacian matrix. -/
theorem finrank_redHom_indep_le_countP (hw : ∀ v, 0 ≤ w v) (k : ℕ) :
    finrank ℝ (RedHom ℝ (cliqueFaces Gᶜ univ) k) ≤
      (eigenvalueSums (k + 1) (weightedLapMatrix G w)).countP (∑ v, w v ≤ ·) := by
  by_contra h
  rw [not_le] at h
  have h1 := sum_le_nthLargest_of_lt_finrank G hw h
  have h2 := nthLargest_lt_of_countP_le (h.trans_le (finrank_redHom_indep_le_card G hw)) le_rfl
  exact absurd h1 (not_le.2 h2)

theorem map_nthLargest {s : Multiset ℝ} {n : ℕ} (hs : s.card = n) :
    (univ : Finset (Fin n)).val.map (fun i : Fin n => nthLargest s i) = s := by
  obtain ⟨m, f, hf, rfl⟩ := exists_antitone s
  obtain rfl : m = n := by simpa using hs
  exact Multiset.map_congr rfl fun i _ => nthLargest_map_of_antitone hf i

/-- The number of sums of `k` elements of a family with a given property is the number of sets of
`k` indices. -/
theorem countP_map_sum_powersetCard {ι : Type*} [Fintype ι] (a : ι → ℝ) (k : ℕ) (p : ℝ → Prop)
    [DecidablePred p] : (((univ.val.map a).powersetCard k).map Multiset.sum).countP p =
      #{I ∈ (univ : Finset ι).powersetCard k | p (∑ i ∈ I, a i)} := by
  classical
  rw [Multiset.powersetCard_map, Multiset.map_map, ← Finset.map_val_val_powersetCard,
    Multiset.map_map, Multiset.countP_map]
  rfl

/-- **Betti numbers of independence complexes**: let `w ≥ 0` be vertex weights of a graph `G` with
`n` vertices, and let `λ_0 ≥ … ≥ λ_{n - 1}` be the eigenvalues of the weighted Laplacian matrix of
`G`. The dimension of the `k`-th reduced homology of the independence complex of `G` is at most the
number of sets `I` of `k + 1` indices with `∑_{i ∈ I} λ_i ≥ ∑_v w v`.
Theorem 1.4 of arXiv:2307.14496. -/
theorem finrank_redHom_indep_le (hw : ∀ v, 0 ≤ w v) (k : ℕ) :
    finrank ℝ (RedHom ℝ (cliqueFaces Gᶜ univ) k) ≤
      #((univ.powersetCard (k + 1)).filter fun I : Finset (Fin (Fintype.card V)) =>
        ∑ v, w v ≤ ∑ i ∈ I, nthLargest (weightedLapMatrix G w).charpoly.roots i) := by
  have h1 : (weightedLapMatrix G w).charpoly.roots.card = Fintype.card V := by
    rw [← (splits_charpoly_weightedLapMatrix G hw).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim]
  refine (finrank_redHom_indep_le_countP G hw k).trans (le_of_eq ?_)
  rw [eigenvalueSums]
  conv_lhs => rw [← map_nthLargest h1]
  exact countP_map_sum_powersetCard _ _ _

/-! ### Connectivity of independence complexes -/

omit [LinearOrder V] in
theorem singleton_mem_indep (v : V) : ({v} : Finset V) ∈ cliqueFaces Gᶜ univ :=
  singleton_mem_cliqueFaces.2 (Finset.mem_univ v)

/-- If the sum of the `m` largest eigenvalues of the weighted Laplacian matrix is smaller than
`∑_v w v`, then the reduced homology of the independence complex vanishes in degree `m - 1`. -/
theorem acyc_indep_of_nthLargest_lt (hw : ∀ v, 0 ≤ w v) {m : ℕ} (hm : 1 ≤ m)
    (h : m ≤ Fintype.card V →
      nthLargest (eigenvalueSums m (weightedLapMatrix G w)) 0 < ∑ v, w v) :
    Acyc ℝ (cliqueFaces Gᶜ univ) m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  by_cases hk : k + 1 ≤ Fintype.card V
  · rw [← subsingleton_redHom_iff, ← finrank_zero_iff (R := ℝ)]
    by_contra h1
    exact absurd (sum_le_nthLargest_of_lt_finrank G hw (Nat.pos_of_ne_zero h1)) (not_le.2 (h hk))
  · exact acyc_of_card_lt ℝ fun s _ => (Finset.card_le_univ s).trans_lt (not_le.1 hk)

/-- **Homological connectivity of independence complexes**: for a graph with at least one vertex and
vertex weights `w ≥ 0`, the homological connectivity of the independence complex is at least the
smallest `m ≥ 1` such that the sum of the `m` largest eigenvalues of the weighted Laplacian matrix
is at least `∑_v w v`; if there is no such `m`, it is `⊤`. Corollary 1.5 of arXiv:2307.14496. -/
theorem iInf_le_homologicalConnectivity_indep [Nonempty V] (hw : ∀ v, 0 ≤ w v) :
    ⨅ m ∈ {m : ℕ | 1 ≤ m ∧ m ≤ Fintype.card V ∧
        ∑ v, w v ≤ nthLargest (eigenvalueSums m (weightedLapMatrix G w)) 0}, (m : ℕ∞) ≤
      homologicalConnectivity (cliqueFaces Gᶜ univ) := by
  refine ENat.forall_natCast_le_iff_le.1 fun n hn => le_homologicalConnectivity_iff.2 fun j hj => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact acyc_zero ℝ (singleton_mem_indep G (Classical.arbitrary V))
  · refine acyc_indep_of_nthLargest_lt G hw hj0 fun hj1 => ?_
    by_contra h
    have h1 : (n : ℕ∞) ≤ j := hn.trans (iInf₂_le j ⟨hj0, hj1, not_lt.1 h⟩)
    exact absurd h1 (not_le.2 (by exact_mod_cast hj))

/-- **Theorem of Aharoni, Berger and Meshulam**: the homological connectivity of the independence
complex of `G` is at least `|V| / λ`, where `λ` is the largest eigenvalue of the Laplacian matrix of
`G`. For a graph without edges both sides are `⊤` if there is a vertex. Theorem 1.2 of
arXiv:2307.14496; see arXiv:math/0312482. -/
theorem card_div_le_homologicalConnectivity_indep [DecidableRel G.Adj] :
    (Fintype.card V : ℝ≥0∞) / ENNReal.ofReal (nthLargest (G.lapMatrix ℝ).charpoly.roots 0) ≤
      (homologicalConnectivity (cliqueFaces Gᶜ univ) : ℝ≥0∞) := by
  refine le_homologicalConnectivity_of_forall fun j hj => ?_
  have hV : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff, ← Fintype.card_eq_zero_iff] at h
    simp [h] at hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact acyc_zero ℝ (singleton_mem_indep G (Classical.arbitrary V))
  · refine acyc_indep_of_nthLargest_lt G (w := fun _ => 1) (fun _ => zero_le_one) hj0 fun hj1 => ?_
    have h2 : 0 < (eigenvalueSums j (weightedLapMatrix G fun _ => 1)).card := by
      rw [card_eigenvalueSums (splits_charpoly_weightedLapMatrix G fun _ => zero_le_one)]
      exact Nat.choose_pos hj1
    have h3 := nthLargest_eigenvalueSums_le h2
    rw [weightedLapMatrix_one] at h3 ⊢
    refine h3.trans_lt ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    set l := nthLargest (G.lapMatrix ℝ).charpoly.roots 0
    by_contra h4
    refine absurd hj (not_lt.2 (ENNReal.div_le_of_le_mul ?_))
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (not_lt.1 h4)

end TopComb.Laplacian
