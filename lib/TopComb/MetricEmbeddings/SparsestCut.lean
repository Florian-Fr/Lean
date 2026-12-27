module

public import TopComb.Expansion.Graph
public import TopComb.MetricEmbeddings.CutPseudometrics
public import TopComb.MetricEmbeddings.Distortion
import TopComb.MetricEmbeddings.BourgainEmbedding

/-!
# Sparsest cuts and pseudometrics

For nonnegative weights `c`, `d` on the pairs of points of a finite set `V` consider the ratio
`∑ c ρ / ∑ d ρ` for pseudometrics `ρ` on `V`. The cut pseudometrics give the densities of the cuts.
The minimum over all pseudometrics is a linear program, and it is a lower bound for the minimum over
the cuts. By Bourgain's embedding into `ℓ_1` and the decomposition of `ℓ_1`-metrics into cuts, the
two minima differ at most by the factor `48 (⌊log₂ n⌋ + 1)`.

Sums over pairs are taken over ordered pairs; the ratios are the same as for unordered pairs.

## Main results

* `pairSum c ρ`: the sum `∑ c(u, v) ρ(u, v)`.
* `exists_cutDist_ratio_le_of_isDEmbeddingOf`: a cut from an embedding into `ℓ_1`.
* `IsPseudometric.exists_cutDist_ratio_le`: the comparison of the two minima.
* `exists_isPseudometric_ratio_le`: the minimum over the pseudometrics is attained.
* `pairSum_adj_div_pairSum_one_cutDist`: the ratio for the cut `(A, Aᶜ)` of a graph is its density
  `e(A, Aᶜ) / (|A| |Aᶜ|)`.
* `div_min_le_mul_edgeExpansion`: cuts of small density approximate the edge expansion.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 15.7, pp. 391–392.
* N. Linial, E. London, Y. Rabinovich, *The geometry of graphs and some of its algorithmic
  applications*, Combinatorica 15 (1995), 215–245.
* Y. Aumann, Y. Rabani, *An O(log k) approximate min-cut max-flow theorem and approximation
  algorithm*, SIAM J. Comput. 27 (1998), 291–301.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace TopComb.MetricEmbeddings

variable {V : Type*} [Fintype V]

/-- The sum of `c(u, v) ρ(u, v)` over all ordered pairs of points. -/
def pairSum (c ρ : V → V → ℝ) : ℝ := ∑ u, ∑ v, c u v * ρ u v

theorem pairSum_mono {c ρ σ : V → V → ℝ} (hc : ∀ u v, 0 ≤ c u v) (h : ∀ u v, ρ u v ≤ σ u v) :
    pairSum c ρ ≤ pairSum c σ :=
  sum_le_sum fun u _ => sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h u v) (hc u v)

theorem pairSum_nonneg {c ρ : V → V → ℝ} (hc : ∀ u v, 0 ≤ c u v) (h : ∀ u v, 0 ≤ ρ u v) :
    0 ≤ pairSum c ρ :=
  sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (hc u v) (h u v)

theorem pairSum_mul_right (c ρ : V → V → ℝ) (t : ℝ) :
    pairSum c (fun u v => t * ρ u v) = t * pairSum c ρ := by
  simp only [pairSum, mul_sum]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

/-- `IsCut A`: the set `A` and its complement are not empty. -/
def IsCut (A : Finset V) : Prop := A.Nonempty ∧ A ≠ univ

omit [Fintype V] in
theorem isPseudometric_cutDist (A : Finset V) : IsPseudometric (cutDist A) :=
  ⟨cutDist_self A, cutDist_comm A, cutDist_triangle A⟩

/-- A linear inequality for all cuts holds for the metrics of maps into `ℓ_1`. -/
theorem mul_pairSum_le_of_forall_isCut {ι : Type*} [Fintype ι] {c d : V → V → ℝ} {t : ℝ}
    (h : ∀ A : Finset V, IsCut A → t * pairSum d (cutDist A) ≤ pairSum c (cutDist A))
    (f : V → PiLp 1 fun _ : ι => ℝ) :
    t * pairSum d (fun u v => dist (f u) (f v)) ≤ pairSum c fun u v => dist (f u) (f v) := by
  have hdiff : ∀ τ : V → V → ℝ, pairSum c τ - t * pairSum d τ =
      ∑ u, ∑ v, (c u v - t * d u v) * τ u v := fun τ => by
    simp only [pairSum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  have hline : ∀ i, 0 ≤ ∑ u, ∑ v, (c u v - t * d u v) * |f u i - f v i| := fun i =>
    sum_mul_abs_sub_nonneg (fun A h1 h2 => by
      rw [← hdiff]
      exact sub_nonneg.2 (h A ⟨h1, h2⟩)) fun u => f u i
  have hdist : ∀ u v, dist (f u) (f v) = ∑ i, |f u i - f v i| := fun u v => by
    rw [PiLp.dist_eq_of_L1]
    simp [Real.dist_eq]
  rw [← sub_nonneg, hdiff]
  calc 0 ≤ ∑ i, ∑ u, ∑ v, (c u v - t * d u v) * |f u i - f v i| := sum_nonneg fun i _ => hline i
    _ = ∑ u, ∑ i, ∑ v, (c u v - t * d u v) * |f u i - f v i| := sum_comm
    _ = _ := sum_congr rfl fun u _ => by
      rw [sum_comm]
      exact sum_congr rfl fun v _ => by rw [hdist, mul_sum]

/-- **A cut from an embedding into `ℓ_1`.** Let `c, d ≥ 0` be weights and let `f` be a
`D`-embedding of `(V, ρ)` into `ℓ_1`, where `∑ d ρ > 0`. Then for some cut the ratio of the sums
with the weights `c` and `d` is at most `D` times the ratio for `ρ`.
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.7, p. 392, and Exercise 15.7.3.) -/
theorem exists_cutDist_ratio_le_of_isDEmbeddingOf {ι : Type*} [Fintype ι] {c d ρ : V → V → ℝ}
    (hc : ∀ u v, 0 ≤ c u v) (hd : ∀ u v, 0 ≤ d u v) (hdρ : 0 < pairSum d ρ) {D : ℝ}
    {f : V → PiLp 1 fun _ : ι => ℝ} (hf : IsDEmbeddingOf D ρ f) :
    ∃ A : Finset V, IsCut A ∧ 0 < pairSum d (cutDist A) ∧
      pairSum c (cutDist A) / pairSum d (cutDist A) ≤ D * (pairSum c ρ / pairSum d ρ) := by
  classical
  obtain ⟨t, -, ht⟩ := hf.exists_smul_contracting
  set g : V → PiLp 1 fun _ : ι => ℝ := fun v => t • f v
  set σ : V → V → ℝ := fun u v => dist (g u) (g v) with hσ
  have hD := hf.pos
  have hcσ : pairSum c σ ≤ pairSum c ρ := pairSum_mono hc fun u v => (ht u v).2
  have hdσ : pairSum d ρ ≤ D * pairSum d σ := by
    rw [← pairSum_mul_right]
    exact pairSum_mono hd fun u v => (div_le_iff₀' hD).1 (ht u v).1
  have hdσ0 : 0 < pairSum d σ := pos_of_mul_pos_right (hdρ.trans_le hdσ) hD.le
  -- the cuts with a positive denominator
  let F : Finset (Finset V) := univ.filter fun A => IsCut A ∧ 0 < pairSum d (cutDist A)
  have hF : F.Nonempty := by
    by_contra hF
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hF
    have h1 := mul_pairSum_le_of_forall_isCut (c := fun _ _ => 0) (d := d) (t := 1)
      (fun A hA => by
        have h2 : ¬0 < pairSum d (cutDist A) := fun h => hF (mem_univ A) ⟨hA, h⟩
        simpa [pairSum] using not_lt.1 h2) g
    have h3 : pairSum (fun _ _ => 0) σ = 0 := by simp [pairSum]
    rw [h3, one_mul] at h1
    exact absurd h1 (not_le.2 hdσ0)
  obtain ⟨A, hA, hmin⟩ := F.exists_min_image
    (fun A => pairSum c (cutDist A) / pairSum d (cutDist A)) hF
  obtain ⟨hA1, hA2⟩ := (mem_filter.1 hA).2
  refine ⟨A, hA1, hA2, ?_⟩
  set t := pairSum c (cutDist A) / pairSum d (cutDist A) with ht
  have ht0 : 0 ≤ t := div_nonneg (pairSum_nonneg hc (cutDist_nonneg A)) hA2.le
  have h1 : t * pairSum d σ ≤ pairSum c σ := mul_pairSum_le_of_forall_isCut (fun B hB => by
    rcases (pairSum_nonneg hd (cutDist_nonneg B)).eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact pairSum_nonneg hc (cutDist_nonneg B)
    · exact (le_div_iff₀ h).1 (hmin B (mem_filter.2 ⟨mem_univ _, hB, h⟩))) g
  rw [← mul_div_assoc, le_div_iff₀ hdρ]
  calc t * pairSum d ρ ≤ t * (D * pairSum d σ) := mul_le_mul_of_nonneg_left hdσ ht0
    _ = D * (t * pairSum d σ) := by ring
    _ ≤ D * pairSum c ρ := mul_le_mul_of_nonneg_left (h1.trans hcσ) hD.le

/-- **Sparsest cuts and pseudometrics.** Let `c, d ≥ 0` be weights on the pairs of points of a set
`V` with `n` points. For every pseudometric `ρ` with `∑ d ρ > 0` there is a cut for which the ratio
of the sums with the weights `c` and `d` is at most `48 (⌊log₂ n⌋ + 1)` times the ratio for `ρ`.
(Linial, London, Rabinovich 1995; Aumann, Rabani 1998; J. Matoušek, *Lectures on Discrete
Geometry*, Section 15.7, pp. 391–392.) -/
theorem IsPseudometric.exists_cutDist_ratio_le {c d ρ : V → V → ℝ} (hρ : IsPseudometric ρ)
    (hc : ∀ u v, 0 ≤ c u v) (hd : ∀ u v, 0 ≤ d u v) (hdρ : 0 < pairSum d ρ) :
    ∃ A : Finset V, IsCut A ∧ 0 < pairSum d (cutDist A) ∧
      pairSum c (cutDist A) / pairSum d (cutDist A) ≤
        48 * (Nat.log 2 (Fintype.card V) + 1) * (pairSum c ρ / pairSum d ρ) := by
  let := hρ.toPseudoMetricSpace
  obtain ⟨f, hf⟩ := exists_isDEmbedding_piLp (V := V) 1 ENNReal.one_ne_top
  exact exists_cutDist_ratio_le_of_isDEmbeddingOf hc hd hdρ hf

/-- **The minimum over the pseudometrics.** On a set with at least two points some pseudometric `ρ`
with the sum `1` of all distances has the least ratio `∑ c ρ / ∑ ρ` of all pseudometrics that are
not `0`. (J. Matoušek, *Lectures on Discrete Geometry*, Section 15.7, p. 392.) -/
theorem exists_isPseudometric_ratio_le [Nontrivial V] (c : V → V → ℝ) :
    ∃ ρ : V → V → ℝ, IsPseudometric ρ ∧ pairSum (fun _ _ => 1) ρ = 1 ∧
      ∀ σ : V → V → ℝ, IsPseudometric σ → 0 < pairSum (fun _ _ => 1) σ →
        pairSum c ρ ≤ pairSum c σ / pairSum (fun _ _ => 1) σ := by
  have hcont : ∀ c : V → V → ℝ, Continuous (pairSum c) := fun c => by
    unfold pairSum
    fun_prop
  let K : Set (V → V → ℝ) := {ρ | IsPseudometric ρ ∧ pairSum (fun _ _ => 1) ρ = 1}
  have hKclosed : IsClosed K := by
    have h : K = (⋂ u, {ρ | ρ u u = 0}) ∩ (⋂ u, ⋂ v, {ρ | ρ u v = ρ v u}) ∩
        (⋂ u, ⋂ v, ⋂ w, {ρ | ρ u w ≤ ρ u v + ρ v w}) ∩ {ρ | pairSum (fun _ _ => 1) ρ = 1} := by
      ext ρ
      simp only [K, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨⟨⟨h.1.self, h.1.comm⟩, h.1.triangle⟩, h.2⟩,
        fun h => ⟨⟨h.1.1.1, h.1.1.2, h.1.2⟩, h.2⟩⟩
    rw [h]
    refine (((isClosed_iInter fun u => ?_).inter
      (isClosed_iInter fun u => isClosed_iInter fun v => ?_)).inter
      (isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun w => ?_)).inter
      (isClosed_eq (hcont _) continuous_const)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
  have hKsub : K ⊆ Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc 0 1 := by
    rintro ρ ⟨h1, h2⟩ u - v -
    refine ⟨h1.nonneg u v, ?_⟩
    rw [← h2]
    simp only [pairSum, one_mul]
    exact (single_le_sum (f := fun v => ρ u v) (fun v _ => h1.nonneg u v) (mem_univ v)).trans
      (single_le_sum (f := fun u => ∑ v, ρ u v)
        (fun u _ => sum_nonneg fun v _ => h1.nonneg u v) (mem_univ u))
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_Icc).of_isClosed_subset hKclosed hKsub
  have hscale : ∀ σ : V → V → ℝ, IsPseudometric σ → 0 < pairSum (fun _ _ => 1) σ →
      (fun u v => (pairSum (fun _ _ => 1) σ)⁻¹ * σ u v) ∈ K := fun σ h1 h2 => by
    refine ⟨⟨fun u => by simp [h1.self], fun u v => by rw [h1.comm], fun u v w => ?_⟩, ?_⟩
    · rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (h1.triangle u v w) (inv_nonneg.2 h2.le)
    · rw [pairSum_mul_right, inv_mul_cancel₀ h2.ne']
  have hne : K.Nonempty := by
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    refine ⟨_, hscale (cutDist {u}) (isPseudometric_cutDist _) ?_⟩
    simp only [pairSum, one_mul]
    refine sum_pos' (fun _ _ => sum_nonneg fun _ _ => cutDist_nonneg _ _ _) ⟨u, mem_univ u, ?_⟩
    refine sum_pos' (fun _ _ => cutDist_nonneg _ _ _) ⟨v, mem_univ v, ?_⟩
    rw [cutDist_of_mem_of_notMem (mem_singleton_self u) (by simpa using huv.symm)]
    exact one_pos
  obtain ⟨ρ, hρ, hmin⟩ := hK.exists_isMinOn hne (hcont c).continuousOn
  refine ⟨ρ, hρ.1, hρ.2, fun σ h1 h2 => ?_⟩
  have h3 := hmin (hscale σ h1 h2)
  rw [Set.mem_ofPred_eq, pairSum_mul_right] at h3
  rwa [div_eq_inv_mul]

/-! ### Cuts of graphs -/

section Graph

variable (G : SimpleGraph V)

open scoped Classical in
/-- The weights of a graph: `1` for adjacent vertices and `0` for the other pairs. -/
noncomputable def adjWeight (u v : V) : ℝ := if G.Adj u v then 1 else 0

omit [Fintype V] in
theorem adjWeight_nonneg (u v : V) : 0 ≤ adjWeight G u v := by
  unfold adjWeight
  split_ifs <;> norm_num

omit [Fintype V] in
theorem adjWeight_comm (u v : V) : adjWeight G u v = adjWeight G v u := by
  by_cases h : G.Adj u v
  · simp [adjWeight, h, h.symm]
  · have h' : ¬G.Adj v u := fun h' => h h'.symm
    simp [adjWeight, h, h']

variable [DecidableEq V] [DecidableRel G.Adj]

private theorem pairSum_cutDist {c : V → V → ℝ} (hc : ∀ u v, c u v = c v u) (A : Finset V) :
    pairSum c (cutDist A) = 2 * ∑ u ∈ A, ∑ v ∈ Aᶜ, c u v := by
  have h1 : ∀ u v, c u v * cutDist A u v =
      (if u ∈ A then if v ∈ Aᶜ then c u v else 0 else 0) +
        if v ∈ A then if u ∈ Aᶜ then c v u else 0 else 0 := fun u v => by
    unfold cutDist
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [hu, hv, hc u v]
  have h2 : ∑ u, ∑ v, (if u ∈ A then if v ∈ Aᶜ then c u v else 0 else 0) =
      ∑ u ∈ A, ∑ v ∈ Aᶜ, c u v := by
    have h3 : ∀ u, ∑ v, (if u ∈ A then if v ∈ Aᶜ then c u v else 0 else 0) =
        if u ∈ A then ∑ v ∈ Aᶜ, c u v else 0 := fun u => by
      split_ifs
      · rw [sum_ite_mem, univ_inter]
      · exact sum_const_zero
    simp only [h3]
    rw [sum_ite_mem, univ_inter]
  simp only [pairSum, h1, sum_add_distrib]
  rw [two_mul, h2]
  congr 1
  rw [sum_comm]
  exact h2

/-- **The density of a cut.** For the cut pseudometric of a set `A` of vertices the sum of the
distances over the edges, divided by the sum over all pairs, is `e(A, Aᶜ) / (|A| |Aᶜ|)`.
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.7, p. 392.) -/
theorem pairSum_adj_div_pairSum_one_cutDist (A : Finset V) :
    pairSum (adjWeight G) (cutDist A) / pairSum (fun _ _ => 1) (cutDist A) =
      #(G.interedges A Aᶜ) / (#A * #Aᶜ : ℝ) := by
  rw [pairSum_cutDist (adjWeight_comm G),
    pairSum_cutDist (fun _ _ => rfl), mul_div_mul_left _ _ two_ne_zero]
  congr 1
  · rw [SimpleGraph.interedges_def, card_filter, sum_product]
    push_cast
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
      by_cases h : G.Adj u v <;> simp [adjWeight, h]
  · simp

open TopComb.Expansion in
/-- **Sparse cuts and the edge expansion.** Let `(A, Aᶜ)` be a cut whose density
`e(A, Aᶜ) / (|A| |Aᶜ|)` is at most `C` times the density of every other cut. Then
`e(A, Aᶜ) / min(|A|, |Aᶜ|)` is at most `2 C` times the edge expansion of the graph.
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.7, p. 391.) -/
theorem div_min_le_mul_edgeExpansion {A : Finset V} (hA : IsCut A) {C : ℝ}
    (hC : 0 < C) (h : ∀ B : Finset V, IsCut B →
      #(G.interedges A Aᶜ) / (#A * #Aᶜ : ℝ) ≤ C * (#(G.interedges B Bᶜ) / (#B * #Bᶜ : ℝ))) :
    #(G.interedges A Aᶜ) / min (#A : ℝ) #Aᶜ ≤ 2 * C * edgeExpansion G := by
  have hpos : ∀ B : Finset V, IsCut B → (0 : ℝ) < #B ∧ (0 : ℝ) < #Bᶜ := fun B hB =>
    ⟨by exact_mod_cast card_pos.2 hB.1,
      by exact_mod_cast card_pos.2 (nonempty_iff_ne_empty.2 fun h =>
        hB.2 ((compl_eq_empty_iff B).1 h))⟩
  have hsum : ∀ B : Finset V, (#B : ℝ) + #Bᶜ = Fintype.card V := fun B => by
    exact_mod_cast card_add_card_compl B
  have hmul : ∀ B : Finset V, min (#B : ℝ) #Bᶜ * max (#B : ℝ) #Bᶜ = #B * #Bᶜ := fun B =>
    min_mul_max _ _
  have key : ∀ B : Finset V, IsCut B → #(G.interedges A Aᶜ) / min (#A : ℝ) #Aᶜ / (2 * C) ≤
      #(G.interedges B Bᶜ) / min (#B : ℝ) #Bᶜ := fun B hB => by
    obtain ⟨ha, ha'⟩ := hpos A hA
    obtain ⟨hb, hb'⟩ := hpos B hB
    have h1 : ∀ D : Finset V, IsCut D → (#(G.interedges D Dᶜ) : ℝ) / min (#D : ℝ) #Dᶜ =
        #(G.interedges D Dᶜ) / (#D * #Dᶜ : ℝ) * max (#D : ℝ) #Dᶜ := fun D hD => by
      obtain ⟨hd, hd'⟩ := hpos D hD
      rw [← hmul D]
      have : min (#D : ℝ) #Dᶜ ≠ 0 := (lt_min hd hd').ne'
      have : max (#D : ℝ) #Dᶜ ≠ 0 := (lt_max_of_lt_left hd).ne'
      field_simp
    have h2 : max (#A : ℝ) #Aᶜ ≤ 2 * max (#B : ℝ) #Bᶜ := by
      have h3 := hsum A
      have h4 := hsum B
      have h5 := le_max_left (#B : ℝ) #Bᶜ
      have h6 := le_max_right (#B : ℝ) #Bᶜ
      exact max_le (by linarith) (by linarith)
    rw [div_le_iff₀ (by positivity), h1 A hA, h1 B hB]
    calc _ ≤ C * (#(G.interedges B Bᶜ) / (#B * #Bᶜ : ℝ)) * (2 * max (#B : ℝ) #Bᶜ) :=
          mul_le_mul (h B hB) h2 (by positivity) (by positivity)
      _ = _ := by ring
  rw [← div_le_iff₀' (by positivity)]
  refine le_csInf ⟨_, A, hA.1, card_pos.1 (by exact_mod_cast (hpos A hA).2), rfl⟩ ?_
  rintro r ⟨B, hB, hB', rfl⟩
  have := key B ⟨hB, fun h => by simp [h] at hB'⟩
  convert this

end Graph

end TopComb.MetricEmbeddings
