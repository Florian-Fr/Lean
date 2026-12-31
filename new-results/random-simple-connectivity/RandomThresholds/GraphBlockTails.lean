import RandomThresholds.SquareConcentration

/-!
# Uniform graph degree and codegree tails

The finite tail bound uses only disjoint original edge-test blocks, a subset union
bound and the binomial theorem; it works without post-selection independence.
-/

set_option autoImplicit false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators
namespace RandomThresholds

/-- At least k successful blocks implies existence of a k-subset all of whose
actual tests are present. Each block has d disjoint required graph edges. -/
theorem graph_block_tail {n : ℕ} {κ : Type*} (p : unitInterval)
    (A : Finset κ) (T : κ → Finset (Sym2 (Fin n))) (d k : ℕ)
    (hT : ∀ i ∈ A, ∀ e ∈ T i, ¬ e.IsDiag)
    (hcard : ∀ i ∈ A, (T i).card = d)
    (hd : (↑A : Set κ).PairwiseDisjoint T) :
    (flagGraphLaw n p).real {G | ∃ S ∈ powersetCard k A, ∀ i ∈ S, ∀ e ∈ T i, e ∈ G.edgeSet} ≤
      (A.card.choose k : ℝ)*(p : ℝ)^(d*k) := by
  classical
  have hE : {G : SimpleGraph (Fin n) | ∃ S ∈ powersetCard k A,
        ∀ i ∈ S, ∀ e ∈ T i, e ∈ G.edgeSet} =
      ⋃ S ∈ powersetCard k A, {G | ∀ e ∈ S.biUnion T, e ∈ G.edgeSet} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_biUnion]
    constructor
    · rintro ⟨S,hS,h⟩
      exact ⟨S,hS,fun e he => by obtain ⟨i,hi,hei⟩ := he; exact h i hi e hei⟩
    · rintro ⟨S,hS,h⟩
      exact ⟨S,hS,fun i hi e hei => h e ⟨i,hi,hei⟩⟩
  rw [hE]
  refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  calc
    _ = ∑ _S ∈ powersetCard k A, (p : ℝ)^(d*k) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have hsub := (mem_powersetCard.mp hS).1
      have hSsize := (mem_powersetCard.mp hS).2
      have hdisj : (↑S : Set κ).PairwiseDisjoint T := by
        intro i hi j hj hij
        exact hd (hsub hi) (hsub hj) hij
      rw [flagGraphLaw_real_tests n p _ (fun e he => by
        obtain ⟨i,hi,hei⟩ := Finset.mem_biUnion.mp he
        exact hT i (hsub hi) e hei), card_biUnion hdisj]
      have hsc : ∑ i ∈ S, (T i).card = d*k := by
        rw [Finset.sum_congr rfl (fun i hi => hcard i (hsub hi)), sum_const, nsmul_eq_mul, hSsize]
        exact Nat.mul_comm _ _
      rw [hsc]
    _ = _ := by simp [Finset.card_powersetCard, nsmul_eq_mul]

/-- Elementary weighted binomial tail, avoiding factorial asymptotics. -/
theorem binomial_term_exp_bound (N k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (N.choose k : ℝ)*x^k ≤ Real.exp (2*(N : ℝ)*x) / 2^k := by
  by_cases hk : k ≤ N
  · have hterm : (N.choose k : ℝ)*(2*x)^k ≤ (2*x+1)^N := by
      rw [add_pow]
      have h := Finset.single_le_sum
        (f := fun j : ℕ => (2*x)^j*1^(N-j)*(N.choose j : ℝ))
        (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))
      simpa only [one_pow, mul_one, mul_comm (N.choose k : ℝ)] using h
    have hexp : (2*x+1)^N ≤ Real.exp (2*(N : ℝ)*x) := by
      have h := pow_le_pow_left₀ (by linarith : 0 ≤ 2*x+1)
        (by simpa [add_comm] using Real.add_one_le_exp (2*x)) N
      rw [← Real.exp_nat_mul] at h
      convert h using 1; ring
    apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^k)).2
    rw [show (N.choose k : ℝ)*x^k*2^k = (N.choose k : ℝ)*(2*x)^k by rw [mul_pow]; ring]
    exact hterm.trans hexp
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    positivity

/-- Taking k≥8N x yields an exponential tail exp(-2N x).
The only logarithmic estimate used is log 2≥1/2. -/
theorem binomial_term_tail (N k : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hk : 8*(N : ℝ)*x ≤ k) :
    (N.choose k : ℝ)*x^k ≤ Real.exp (-2*(N : ℝ)*x) := by
  refine (binomial_term_exp_bound N k hx).trans ?_
  have hlog : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
    rw [one_div, Real.log_inv] at h
    linarith
  rw [← Real.rpow_natCast (2:ℝ), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (show 0 ≤ Real.log 2-1/2 by linarith)]

/-- Uniform exponential upper tail for independent actual graph-test blocks. -/
theorem graph_block_upper_tail {n : ℕ} {κ : Type*} (p : unitInterval)
    (A : Finset κ) (T : κ → Finset (Sym2 (Fin n))) (d k : ℕ)
    (hT : ∀ i ∈ A, ∀ e ∈ T i, ¬ e.IsDiag)
    (hcard : ∀ i ∈ A, (T i).card = d)
    (hd : (↑A : Set κ).PairwiseDisjoint T)
    (hk : 8*(A.card : ℝ)*(p : ℝ)^d ≤ k) :
    (flagGraphLaw n p).real {G | ∃ S ∈ powersetCard k A, ∀ i ∈ S, ∀ e ∈ T i, e ∈ G.edgeSet} ≤
      Real.exp (-2*(A.card : ℝ)*(p : ℝ)^d) := by
  refine (graph_block_tail p A T d k hT hcard hd).trans ?_
  rw [pow_mul]
  exact binomial_term_tail A.card k (pow_nonneg p.2.1 d) hk


open scoped Classical in
/-- Actual neighbor labels in a random graph. -/
def neighborLabels {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  univ.filter (fun w => G.Adj v w)

open scoped Classical in
/-- Actual distinct common neighbor labels of v and w. -/
def commonNeighborLabels {n : ℕ} (G : SimpleGraph (Fin n)) (v w : Fin n) : Finset (Fin n) :=
  univ.filter (fun x => G.Adj v x ∧ G.Adj w x)

@[simp] theorem mem_neighborLabels {n : ℕ} (G : SimpleGraph (Fin n)) (v w : Fin n) :
    w ∈ neighborLabels G v ↔ G.Adj v w := by classical simp [neighborLabels]

@[simp] theorem mem_commonNeighborLabels {n : ℕ} (G : SimpleGraph (Fin n)) (v w x : Fin n) :
    x ∈ commonNeighborLabels G v w ↔ G.Adj v x ∧ G.Adj w x := by
  classical simp [commonNeighborLabels]

/-- A fixed vertex degree exceeds 8np only with probability at most exp(-np). -/
theorem graph_degree_tail {n : ℕ} (p : unitInterval) (v : Fin n) (k : ℕ)
    (hn : 2 ≤ n) (hk : 8*(n : ℝ)*(p : ℝ) ≤ k) :
    (flagGraphLaw n p).real {G | k ≤ (neighborLabels G v).card} ≤
      Real.exp (-(n : ℝ)*(p : ℝ)) := by
  classical
  let A := (univ : Finset (Fin n)).erase v
  let T (w : Fin n) : Finset (Sym2 (Fin n)) := {s(v,w)}
  have hsub : {G : SimpleGraph (Fin n) | k ≤ (neighborLabels G v).card} ⊆
      {G | ∃ S ∈ powersetCard k A, ∀ i ∈ S, ∀ e ∈ T i, e ∈ G.edgeSet} := by
    intro G hG
    obtain ⟨S,hS,hsize⟩ := Finset.exists_subset_card_eq hG
    have hSA : S ⊆ A := by
      intro w hw
      exact mem_erase.mpr ⟨(mem_neighborLabels G v w).mp (hS hw) |>.ne.symm,mem_univ _⟩
    refine ⟨S,mem_powersetCard.mpr ⟨hSA,hsize⟩,?_⟩
    intro w hw e he
    have : e = s(v,w) := mem_singleton.mp he
    subst e
    exact (mem_edgeSet G).mpr ((mem_neighborLabels G v w).mp (hS hw))
  have htest : ∀ i ∈ A, ∀ e ∈ T i, ¬ e.IsDiag := by
    intro i hi e he
    have : e = s(v,i) := mem_singleton.mp he
    subst e
    exact fun h => (mem_erase.mp hi).1 (Sym2.mk_isDiag_iff.mp h).symm
  have hcard : ∀ i ∈ A, (T i).card = 1 := by simp [T]
  have hdisj : (↑A : Set (Fin n)).PairwiseDisjoint T := by
    intro i hi j hj hij
    change Disjoint (T i) (T j)
    rw [Finset.disjoint_left]
    intro e he hei
    have h1 : e = s(v,i) := mem_singleton.mp he
    have h2 : e = s(v,j) := mem_singleton.mp hei
    rcases Sym2.eq_iff.mp (h1.symm.trans h2) with h | h
    · exact hij h.2
    · exact (mem_erase.mp hi).1 h.2
  have hA : A.card = n-1 := by simp [A]
  have hk' : 8*(A.card : ℝ)*(p : ℝ)^1 ≤ k := by
    simpa only [pow_one] using (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (show A.card ≤ n by simpa using Finset.card_le_univ A) : (A.card : ℝ) ≤ n)
        (by norm_num : (0:ℝ) ≤ 8)) p.2.1).trans hk
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((graph_block_upper_tail p A T 1 k htest hcard hdisj hk').trans ?_)
  rw [hA, pow_one, Nat.cast_sub (by omega : 1 ≤ n)]
  apply Real.exp_le_exp.mpr
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  apply mul_le_mul_of_nonneg_right _ p.2.1
  norm_num; linarith

/-- Two fixed distinct vertices have at least k common neighbors only with
probability exp(-np²) when k≥8np². The pairs of tested edges are disjoint. -/
theorem graph_codegree_tail {n : ℕ} (p : unitInterval) (v w : Fin n) (hvw : v ≠ w)
    (k : ℕ) (hn : 4 ≤ n) (hk : 8*(n : ℝ)*(p : ℝ)^2 ≤ k) :
    (flagGraphLaw n p).real {G | k ≤ (commonNeighborLabels G v w).card} ≤
      Real.exp (-(n : ℝ)*(p : ℝ)^2) := by
  classical
  let A := ((univ : Finset (Fin n)).erase v).erase w
  let T (x : Fin n) : Finset (Sym2 (Fin n)) := {s(v,x),s(w,x)}
  have hsub : {G : SimpleGraph (Fin n) | k ≤ (commonNeighborLabels G v w).card} ⊆
      {G | ∃ S ∈ powersetCard k A, ∀ i ∈ S, ∀ e ∈ T i, e ∈ G.edgeSet} := by
    intro G hG
    obtain ⟨S,hS,hsize⟩ := Finset.exists_subset_card_eq hG
    have hSA : S ⊆ A := by
      intro x hx
      have hh := (mem_commonNeighborLabels G v w x).mp (hS hx)
      exact mem_erase.mpr ⟨hh.2.ne.symm,mem_erase.mpr ⟨hh.1.ne.symm,mem_univ _⟩⟩
    refine ⟨S,mem_powersetCard.mpr ⟨hSA,hsize⟩,?_⟩
    intro x hx e he
    have hh := (mem_commonNeighborLabels G v w x).mp (hS hx)
    rcases mem_insert.mp he with he | he
    · subst e
      exact (mem_edgeSet G).mpr hh.1
    · have he' : e = s(w,x) := mem_singleton.mp he
      subst e
      exact (mem_edgeSet G).mpr hh.2
  have htest : ∀ i ∈ A, ∀ e ∈ T i, ¬ e.IsDiag := by
    intro i hi e he
    have hini := mem_erase.mp hi
    rcases mem_insert.mp he with he | he
    · subst e
      exact fun h => (mem_erase.mp hini.2).1 (Sym2.mk_isDiag_iff.mp h).symm
    · have he' : e = s(w,i) := mem_singleton.mp he
      subst e
      exact fun h => hini.1 (Sym2.mk_isDiag_iff.mp h).symm
  have hcard : ∀ i ∈ A, (T i).card = 2 := by
    intro i hi
    apply card_pair
    intro he
    rcases Sym2.eq_iff.mp he with h | h
    · exact hvw h.1
    · exact (mem_erase.mp (mem_erase.mp hi).2).1 h.1.symm
  have hdisj : (↑A : Set (Fin n)).PairwiseDisjoint T := by
    intro i hi j hj hij
    change Disjoint (T i) (T j)
    rw [Finset.disjoint_left]
    intro e hei hej
    have hiv : i ≠ v := (mem_erase.mp (mem_erase.mp hi).2).1
    have hiw : i ≠ w := (mem_erase.mp hi).1
    have hjv : j ≠ v := (mem_erase.mp (mem_erase.mp hj).2).1
    have hjw : j ≠ w := (mem_erase.mp hj).1
    have h1 : e = s(v,i) ∨ e = s(w,i) := by simpa [T] using hei
    have h2 : e = s(v,j) ∨ e = s(w,j) := by simpa [T] using hej
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      rcases Sym2.eq_iff.mp (h1.symm.trans h2) with h | h <;> aesop
  have hA : A.card = n-2 := by
    rw [show A = ((univ : Finset (Fin n)).erase v).erase w from rfl,
      card_erase_of_mem (mem_erase.mpr ⟨hvw.symm,mem_univ _⟩), card_erase_of_mem (mem_univ v),
      card_univ, Fintype.card_fin]
    omega
  have hk' : 8*(A.card : ℝ)*(p : ℝ)^2 ≤ k :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (show A.card ≤ n by simpa using Finset.card_le_univ A) : (A.card : ℝ) ≤ n)
        (by norm_num : (0:ℝ) ≤ 8)) (pow_nonneg p.2.1 _)).trans hk
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((graph_block_upper_tail p A T 2 k htest hcard hdisj hk').trans ?_)
  rw [hA, Nat.cast_sub (by omega : 2 ≤ n)]
  apply Real.exp_le_exp.mpr
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg p.2.1 2)
  norm_num; linarith


/-- The random graph is uniformly degree/codegree bounded, in terms of the
actual original vertex labels. -/
def degreeCodegreeGood {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n)) : Prop :=
  (∀ v, (neighborLabels G v).card < ⌈8*(n : ℝ)*(p : ℝ)⌉₊) ∧
    ∀ v w, v ≠ w → (commonNeighborLabels G v w).card < ⌈8*(n : ℝ)*(p : ℝ)^2⌉₊

/-- Finite union bound over all vertices and all pairs; no conditioning on
a later adaptive merger partition. -/
theorem degreeCodegreeGood_failure_bound (n : ℕ) (p : unitInterval) (hn : 4 ≤ n) :
    (flagGraphLaw n p).real {G | ¬ degreeCodegreeGood p G} ≤
      ((n : ℝ)+(n : ℝ)^2)*Real.exp (-(n : ℝ)*(p : ℝ)^2) := by
  classical
  let E (v : Fin n) : Set (SimpleGraph (Fin n)) :=
    {G | ⌈8*(n : ℝ)*(p : ℝ)⌉₊ ≤ (neighborLabels G v).card}
  let F (v w : Fin n) : Set (SimpleGraph (Fin n)) :=
    {G | v ≠ w ∧ ⌈8*(n : ℝ)*(p : ℝ)^2⌉₊ ≤ (commonNeighborLabels G v w).card}
  have hsub : {G : SimpleGraph (Fin n) | ¬ degreeCodegreeGood p G} ⊆
      (⋃ v, E v) ∪ (⋃ v, ⋃ w, F v w) := by
    intro G hG
    simp only [degreeCodegreeGood, not_and_or, not_forall, not_lt,
      Set.mem_ofPred_eq] at hG
    simp only [Set.mem_union, Set.mem_iUnion, E,F, Set.mem_ofPred_eq]
    rcases hG with hG | ⟨v,w,hvw,hbad⟩
    · exact Or.inl hG
    · exact Or.inr ⟨v,w,hvw,hbad⟩
  have hE : ∀ v, (flagGraphLaw n p).real (E v) ≤ Real.exp (-(n : ℝ)*(p : ℝ)^2) := by
    intro v
    refine (graph_degree_tail p v _ (by omega) (Nat.le_ceil _)).trans ?_
    apply Real.exp_le_exp.mpr
    have hp2 : (p : ℝ)^2 ≤ p := by nlinarith [mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)]
    exact mul_le_mul_of_nonpos_left hp2 (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) n))
  have hF : ∀ v w, (flagGraphLaw n p).real (F v w) ≤ Real.exp (-(n : ℝ)*(p : ℝ)^2) := by
    intro v w
    by_cases h : v = w
    · have hEmpty : F v w = ∅ := by ext G; simp [F,h]
      rw [hEmpty, measureReal_empty]
      positivity
    · have hset : F v w =
          {G | ⌈8*(n : ℝ)*(p : ℝ)^2⌉₊ ≤ (commonNeighborLabels G v w).card} := by
        ext G; simp [F,h]
      rw [hset]
      exact graph_codegree_tail p v w h _ hn (Nat.le_ceil _)
  calc
    _ ≤ (flagGraphLaw n p).real ((⋃ v, E v) ∪ (⋃ v, ⋃ w, F v w)) :=
      measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (flagGraphLaw n p).real (⋃ v, E v) + (flagGraphLaw n p).real (⋃ v, ⋃ w, F v w) :=
      measureReal_union_le _ _
    _ ≤ (∑ v : Fin n, (flagGraphLaw n p).real (E v)) +
        ∑ v : Fin n, ∑ w : Fin n, (flagGraphLaw n p).real (F v w) := by
      refine add_le_add (measureReal_iUnion_fintype_le _) ((measureReal_iUnion_fintype_le _).trans ?_)
      exact Finset.sum_le_sum fun v _ => measureReal_iUnion_fintype_le _
    _ ≤ (∑ _v : Fin n, Real.exp (-(n : ℝ)*(p : ℝ)^2)) +
        ∑ _v : Fin n, ∑ _w : Fin n, Real.exp (-(n : ℝ)*(p : ℝ)^2) :=
      add_le_add (Finset.sum_le_sum fun v _ => hE v)
        (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => hF v w)
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- Exact real density growth of a common-neighbor count at the flag scale. -/
theorem scaled_flag_np_sq {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)*(scaledParam 3 c n : ℝ)^2 = c^2*(n : ℝ)^(1/3 : ℝ) := by
  have hn' : (0 : ℝ) < n := by positivity
  rw [scaledParam_coe hn hc hc1, mul_pow]
  simp only [Nat.cast_ofNat]
  rw [← Real.rpow_natCast ((n : ℝ)^(-(1/(3:ℝ)))) 2, ← Real.rpow_mul hn'.le]
  calc
    _ = c^2*((n : ℝ)^(1:ℝ)*(n : ℝ)^(-(1/(3:ℝ))*2)) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add hn']; norm_num

/-- The union-bound tail vanishes at the actual flag density, uniformly over
all vertices and pairs. -/
theorem degreeCodegreeGood_whp {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    TopComb.RandomGraph.WHP (scaledParam 3 c) (fun n G => degreeCodegreeGood (scaledParam 3 c n) G) := by
  apply TopComb.RandomGraph.whp_iff_tendsto_zero.mpr
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (6:ℝ) (c^2) (by positivity)).comp
    ((tendsto_rpow_atTop (show (0 : ℝ)<1/3 by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have htail : Tendsto (fun n : ℕ => 2*(n : ℝ)^2*Real.exp (-(n : ℝ)*(scaledParam 3 c n : ℝ)^2)) atTop (𝓝 0) := by
    have hh := h.const_mul 2
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by positivity
    change 2*(((n : ℝ)^(1/3:ℝ))^(6:ℝ)*Real.exp (-(c^2)*((n : ℝ)^(1/3:ℝ)))) = _
    rw [← Real.rpow_mul hn'.le]
    norm_num
    have heq := scaled_flag_np_sq hc.le hc1 hn
    rw [heq]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  refine (degreeCodegreeGood_failure_bound n _ hn).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith) (Nat.cast_nonneg (α:=ℝ) n)]

end RandomThresholds
