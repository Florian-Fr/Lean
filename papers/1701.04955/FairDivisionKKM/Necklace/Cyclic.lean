module

public import FairDivisionKKM.Necklace.CyclicPieces
public import FairDivisionKKM.Necklace.Rounding
public import FairDivisionKKM.Necklace.Examples
public import TopComb.MassPartition.TwoHyperplanes
public import TopComb.MassPartition.MomentCurve.AvisRamos

/-!
# Cyclic splittings for four thieves (Theorem 2.4)

**Theorem 2.4** of arXiv:1701.04955 (`theorem_2_4`): a necklace with `q` kinds of beads, whose
number of beads of each kind is divisible by four, has a cyclic `4`-splitting of size `3q`.

For `q = 2^t` kinds the paper places the beads on the moment curve in `ℝ^d`, `d = 3 · 2^{t-1}`,
and cuts the masses of the kinds into four equal parts by two hyperplanes
(`TopComb.MassPartition.equipartProp_two_pow`). Here bead `m` is the arc `γ([m, m + 1])` of the
moment curve `γ`. The equipartition theorem is stated for absolutely continuous measures, so the
arcs are thickened by balls of radius `1/(n + 1)` (`TopComb.MassPartition.arcMeasure`) and a limit
of the equipartitions is taken, as in the library's lower bound of Avis and Ramos
(`exists_orthant_masses`). The limit hyperplanes meet the curve at the roots of two polynomials of
degree at most `d`; the pieces between the roots go to the four thieves of the four orthants
(`CyclicPieces.lean`), opposite orthants to opposite thieves. Lemma 2.3 then moves the cuts off
the beads.

For other `q` the paper appends four beads of each of `2^t - q` new kinds (`extendNecklace`), with
`t = max 1 ⌈log₂ q⌉`. Each new kind is cut three times inside its block (`extend_natCut_ge`), so
the first `3q` cuts lie in the original necklace (`theorem_2_4`).

A cyclic distribution to four thieves is binary, with the strings `00, 01, 11, 10`
(`IsCyclic.isBinary`). This gives the case `k = 4` of the summary after Example 2.10: binary
`4`-splittings of size `3q` exist for every `q` (`binary_splitting_four`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Polynomial Filter Topology TopComb.MassPartition
open scoped ENNReal

namespace FairDivisionKKM

open Pieces

/-! ### Bead increments as Lebesgue measures -/

theorem unitRamp_sub (a : ℝ) {lo hi : ℝ} (h : lo ≤ hi) :
    unitRamp (hi - a) - unitRamp (lo - a) =
      (volume (Set.Icc a (a + 1) ∩ Set.Icc lo hi)).toReal := by
  have hI : Set.Icc a (a + 1) ∩ Set.Icc lo hi = Set.Icc (max a lo) (min (a + 1) hi) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_Icc, max_le_iff, le_min_iff]
    tauto
  rw [hI, Real.volume_Icc, ENNReal.toReal_ofReal']
  unfold unitRamp
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem msh_ne_top {A : Set ℝ} (hA : volume A ≠ ⊤) (L : List (Piece (Fin 4))) (j : Fin 4) :
    msh A L j ≠ ⊤ := by
  induction L with
  | nil => simp [msh]
  | cons p L ih =>
    rw [msh_cons]
    refine ENNReal.add_ne_top.mpr ⟨?_, ih⟩
    split_ifs
    · exact ne_top_of_le_ne_top hA (measure_mono Set.inter_subset_left)
    · exact ENNReal.zero_ne_top

theorem volume_Icc_ne_top (a : ℝ) : volume (Set.Icc a (a + 1)) ≠ ⊤ := by
  simp [Real.volume_Icc]

/-- The share of thief `j` of the beads of type `i`, for pieces of `[0, N]`, is the Lebesgue
measure of the parts of the bead intervals `[m, m + 1]` in the pieces of `j`. -/
theorem share_beadCDF {N q : ℕ} (b : Fin N → Fin q) (hN : 0 < N) (i : Fin q)
    (L : List (Piece (Fin 4))) (hL : ∀ p ∈ L, p.lo ≤ p.hi) (j : Fin 4) :
    share (fun y ↦ beadCDF b i (y / N)) L j =
      (∑ m with b m = i, (msh (Set.Icc ((m : ℕ) : ℝ) ((m : ℕ) + 1)) L j).toReal) / N := by
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : ∀ y : ℝ, (N : ℝ) * (y / N) = y := fun y ↦ by field_simp
  induction L with
  | nil => simp [share, msh]
  | cons p L ih =>
    have hp := hL p (by simp)
    rw [share_cons, ih (fun p' hp' ↦ hL p' (by simp [hp']))]
    simp only [msh_cons]
    by_cases hj : p.owner = j
    · simp only [hj, ite_true, beadCDF, e]
      have e1 : ∀ m : Fin N, (volume (Set.Icc ((m : ℕ) : ℝ) ((m : ℕ) + 1) ∩ Set.Icc p.lo p.hi) +
          msh (Set.Icc ((m : ℕ) : ℝ) ((m : ℕ) + 1)) L j).toReal =
          (volume (Set.Icc ((m : ℕ) : ℝ) ((m : ℕ) + 1) ∩ Set.Icc p.lo p.hi)).toReal +
            (msh (Set.Icc ((m : ℕ) : ℝ) ((m : ℕ) + 1)) L j).toReal := fun m ↦
        ENNReal.toReal_add (ne_top_of_le_ne_top (volume_Icc_ne_top _)
          (measure_mono Set.inter_subset_left)) (msh_ne_top (volume_Icc_ne_top _) L j)
      simp only [e1, sum_add_distrib]
      have key : ∑ m with b m = i,
          (volume (Set.Icc ((m : ℕ) : ℝ) ((m : ℕ) + 1) ∩ Set.Icc p.lo p.hi)).toReal =
          ∑ m with b m = i, unitRamp (p.hi - ((m : ℕ) : ℝ)) -
            ∑ m with b m = i, unitRamp (p.lo - ((m : ℕ) : ℝ)) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun m _ ↦ (unitRamp_sub _ hp).symm
      rw [key]
      ring
    · simp [hj]

/-! ### The limit of equipartitions of thickened arcs -/

theorem tendsto_arcMeasure_orthant {d k : ℕ} {x : ℕ → Fin k → TopComb.Examples.Sphere d}
    {x₀ : Fin k → TopComb.Examples.Sphere d} (hlim : Tendsto x atTop (𝓝 x₀)) {r : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) (a : ℕ) (β : Fin k → ZMod 2) :
    Tendsto (fun n ↦ arcMeasure d a (r n)
        (orthant (fun i ↦ (x n i : EuclideanSpace ℝ (Fin (d + 1)))) β)) atTop
      (𝓝 (∫⁻ t in Set.Icc (a : ℝ) (a + 1),
        (orthant (fun i ↦ (x₀ i : EuclideanSpace ℝ (Fin (d + 1)))) β).indicator 1
          (momentCurve d t))) := by
  have hx₀ : ∀ i, (x₀ i : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := fun i h0 ↦ by
    simpa [h0] using (x₀ i).2
  simp_rw [arcMeasure_apply _ _ (measurableSet_orthant _ β)]
  refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ ?_)
    (fun n ↦ ae_of_all _ fun t ↦ prob_le_one) (by simp) ?_
  · exact measurable_measure_prodMk_left ((measurable_arcMap d) (measurableSet_orthant _ β))
  · have hfin : (volume.restrict (Set.Icc (a : ℝ) (a + 1)))
        (curveRoots fun i ↦ (x₀ i : EuclideanSpace ℝ (Fin (d + 1))) : Set ℝ) = 0 :=
      (curveRoots _).finite_toSet.measure_zero _
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hfin] with t ht
    exact tendsto_cond_ball_orthant hlim hr (fun i h0 ↦ ht (mem_curveRoots hx₀ i h0)) β

/-- If any `m` absolutely continuous probability measures on `ℝ^d` have a common equipartition
by two hyperplanes, then for any `m` nonempty finite sets of arcs `γ([a, a + 1])` of the moment
curve there are two hyperplanes (possibly at infinity) such that every orthant contains a quarter
of the total length of the arcs of each set. -/
theorem exists_orthant_masses {m d : ℕ} (h : EquipartProp m d) (A : Fin m → Finset ℕ)
    (hA : ∀ l, (A l).Nonempty) :
    ∃ x : Fin 2 → TopComb.Examples.Sphere d, ∀ l β,
      ∑ a ∈ A l, ∫⁻ t in Set.Icc (a : ℝ) (a + 1),
        (orthant (fun i ↦ (x i : EuclideanSpace ℝ (Fin (d + 1)))) β).indicator 1
          (momentCurve d t) = (A l).card * (2 ^ 2)⁻¹ := by
  classical
  have hK := equipartPropK_two_of_equipartProp h
  let μ : ℕ → Fin m → Measure (E d) := fun n l ↦
    ((A l).card : ℝ≥0∞)⁻¹ • ∑ a ∈ A l, arcMeasure d a n
  have hcard : ∀ l, ((A l).card : ℝ≥0∞) ≠ 0 := fun l ↦ by
    simpa using (hA l).ne_empty
  have hprob : ∀ n l, IsProbabilityMeasure (μ n l) := by
    intro n l
    constructor
    simp only [μ, smul_apply, sum_apply, measure_univ, sum_const, nsmul_eq_mul, mul_one,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel (hcard l) (ENNReal.natCast_ne_top _)
  have hac : ∀ n l, μ n l ≪ volume := by
    intro n l
    refine Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ ?_
    simp only [μ, smul_apply, sum_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero (fun a _ ↦ arcMeasure_absolutelyContinuous a n h0), mul_zero]
  choose x hx using fun n ↦ hK (μ n) fun l ↦ ⟨hprob n l, hac n l⟩
  obtain ⟨x₀, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := x) fun _ ↦ trivial
  refine ⟨x₀, fun l β ↦ ?_⟩
  have hconv := tendsto_finsetSum (A l) fun a _ ↦
    tendsto_arcMeasure_orthant hlim hφ.tendsto_atTop a β
  have hval : ∀ n, ∑ a ∈ A l, arcMeasure d a (φ n)
      (orthant (fun i ↦ ((x ∘ φ) n i : EuclideanSpace ℝ (Fin (d + 1)))) β) =
        (A l).card * (2 ^ 2)⁻¹ := by
    intro n
    have h1 := hx (φ n) l β
    simp only [μ, smul_apply, sum_apply, smul_eq_mul] at h1
    rw [← h1, ← mul_assoc, ENNReal.mul_inv_cancel (hcard l) (ENNReal.natCast_ne_top _), one_mul]
    rfl
  exact tendsto_nhds_unique hconv (by simp_rw [hval]; exact tendsto_const_nhds)

/-! ### Orthants along the moment curve -/

/-- The orthant of thief `j`: the signs `(+,+), (-,+), (-,-), (+,-)` of the two hyperplanes. -/
def orthantOf : Fin 4 → Fin 2 → ZMod 2 := ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]

theorem momentCurve_mem_orthant_iff {d : ℕ} (x : Fin 2 → EuclideanSpace ℝ (Fin (d + 1)))
    (j : Fin 4) (t : ℝ) :
    momentCurve d t ∈ orthant x (orthantOf j) ↔ t ∈ signSet (fun i ↦ hypPoly (x i)) j := by
  rw [signSet_eq]
  simp only [orthant, Set.mem_ofPred_eq, Fin.forall_fin_two, hypValue_momentCurve]
  rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with rfl | rfl | rfl | rfl <;>
    simp [orthantOf, sgn0, sgn1, TopComb.Products.walshSign_zero,
      TopComb.Products.walshSign_one]

theorem lintegral_orthant_eq {d : ℕ} (x : Fin 2 → EuclideanSpace ℝ (Fin (d + 1))) (j : Fin 4)
    (S : Set ℝ) :
    ∫⁻ t in S, (orthant x (orthantOf j)).indicator 1 (momentCurve d t) =
      volume (S ∩ signSet (fun i ↦ hypPoly (x i)) j) := by
  have hpre : momentCurve d ⁻¹' orthant x (orthantOf j) = signSet (fun i ↦ hypPoly (x i)) j := by
    ext t
    exact momentCurve_mem_orthant_iff x j t
  simp_rw [← Set.indicator_comp_right (g := (1 : E d → ENNReal)) (momentCurve d)]
  rw [show ((1 : E d → ENNReal) ∘ momentCurve d) = 1 from rfl, hpre,
    lintegral_indicator_one (measurableSet_signSet _ j), Measure.restrict_apply
      (measurableSet_signSet _ j), Set.inter_comm]

/-! ### Number of cuts -/

theorem card_roots_filter_le {P : ℝ[X]} {d : ℕ} (hd : P.natDegree ≤ d) (p : ℝ → Prop)
    [DecidablePred p] : (P.roots.toFinset.filter p).card ≤ d :=
  (card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans hd))

theorem countP_sort_eq (R : Finset ℝ) (p : ℝ → Prop) [DecidablePred p] :
    (R.sort (· ≤ ·)).countP (fun r ↦ decide (p r)) = (R.filter p).card := by
  rw [← Multiset.coe_countP, Finset.sort_eq, Multiset.countP_eq_card_filter]
  rfl

theorem tiles_replicate {ω : ℝ} (n : ℕ) (o : Fin 4) :
    Tiles ω ω (List.replicate n (⟨ω, ω, o⟩ : Piece (Fin 4))) := by
  induction n with
  | zero => simp [Tiles]
  | succ n ih => simpa [List.replicate_succ, Tiles] using ih

theorem isChain_replicate {ω : ℝ} (n : ℕ) (o : Fin 4) :
    (List.replicate n (⟨ω, ω, o⟩ : Piece (Fin 4))).IsChain CycOK := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [List.replicate_succ] at ih ⊢
      rw [List.replicate_succ]
      exact List.isChain_cons_cons.mpr ⟨fun _ h ↦ absurd h (lt_irrefl _), ih⟩

theorem msh_replicate (A : Set ℝ) (ω : ℝ) (n : ℕ) (o j : Fin 4) :
    msh A (List.replicate n (⟨ω, ω, o⟩ : Piece (Fin 4))) j = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, msh_cons, ih, add_zero]
    split_ifs
    · simp only [Set.Icc_self]
      exact measure_mono_null Set.inter_subset_right Real.volume_singleton
    · rfl

/-! ### Theorem 2.4 for `2^t` kinds of beads -/

/-- Theorem 2.4 for `q = 2^t` kinds of beads, `t ≥ 1`. -/
theorem cyclic_two_pow {N t : ℕ} (ht : 1 ≤ t) (b : Fin N → Fin (2 ^ t))
    (hb : ∀ i, 4 ∣ beadCount b i) :
    ∃ c : Fin (3 * 2 ^ t + 2) → ℕ, ∃ T : Fin (3 * 2 ^ t + 1) → Fin 4,
      IsSplitting b c T ∧ IsCyclic c T := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨fun _ ↦ 0, fun _ ↦ 0, ⟨⟨fun _ _ _ ↦ le_rfl, rfl, rfl⟩, fun i j j' ↦ ?_⟩,
      fun i h ↦ absurd h (lt_irrefl _)⟩
    simp [beadShare]
  set d := 3 * 2 ^ (t - 1) with hd
  have hd2 : 2 * d = 3 * 2 ^ t := by
    rw [hd, show t = t - 1 + 1 by omega, pow_succ]
    simp only [Nat.add_sub_cancel]
    ring
  -- the arcs of the beads of each kind
  let A : Fin (2 ^ t) → Finset ℕ := fun l ↦
    if beadCount b l = 0 then {N} else (univ.filter fun m ↦ b m = l).map Fin.valEmbedding
  have hA : ∀ l, (A l).Nonempty := by
    intro l
    by_cases h0 : beadCount b l = 0
    · simp [A, h0]
    · simp only [A, h0, ite_false, map_nonempty]
      exact Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
  obtain ⟨x, hx⟩ := exists_orthant_masses (equipartProp_two_pow ht) A hA
  set P : Fin 2 → ℝ[X] := fun i ↦ hypPoly (x i : EuclideanSpace ℝ (Fin (d + 1))) with hPdef
  have hx0 : ∀ i, (x i : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := fun i h0 ↦ by
    simpa [h0] using (x i).2
  have hP : ∀ i, P i ≠ 0 := fun i ↦ hypPoly_ne_zero (hx0 i)
  have hdeg : ∀ i, (P i).natDegree ≤ d := fun i ↦ natDegree_hypPoly_le _
  set ω : ℝ := ((N : ℕ) : ℝ) with hω
  have hω0 : (0 : ℝ) < ω := by rw [hω]; exact_mod_cast hN
  -- the cuts
  set R : Finset ℝ := ((P 0).roots.toFinset ∪ (P 1).roots.toFinset).filter
    (fun z ↦ 0 < z ∧ z < ω) with hR
  set rs := R.sort (· ≤ ·) with hrs
  have hgood : GoodCuts P ω 0 rs := by
    refine ⟨?_, hω0, fun r hr ↦ ?_, fun z hz hzω hz0 ↦ ?_⟩
    · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, ?_⟩
      · rw [hrs, Finset.mem_sort, hR, mem_filter] at hr
        exact hr.2.1
      · exact ((Finset.pairwise_sort R (· ≤ ·)).and (Finset.sort_nodup R (· ≤ ·))).imp
          fun h ↦ lt_of_le_of_ne h.1 h.2
    · rw [hrs, Finset.mem_sort, hR, mem_filter] at hr
      exact hr.2.2
    · rw [hrs, Finset.mem_sort, hR, mem_filter, mem_union, Multiset.mem_toFinset,
        Multiset.mem_toFinset, mem_roots (hP 0), mem_roots (hP 1)]
      exact ⟨hz0, hz, hzω⟩
  have hcard : rs.length + rs.countP (fun r ↦ decide (Both P r)) ≤ 2 * d := by
    rw [hrs, Finset.length_sort, countP_sort_eq]
    set R0 := (P 0).roots.toFinset.filter (fun z ↦ 0 < z ∧ z < ω)
    set R1 := (P 1).roots.toFinset.filter (fun z ↦ 0 < z ∧ z < ω)
    have hRu : R = R0 ∪ R1 := by rw [hR, filter_union]
    have hRb : R.filter (Both P) ⊆ R0 ∩ R1 := by
      intro z hz
      simp only [mem_filter, hR, mem_union, Multiset.mem_toFinset, mem_inter, R0, R1,
        mem_roots (hP 0), mem_roots (hP 1), IsRoot, Both] at hz ⊢
      exact ⟨⟨hz.2.1, hz.1.2⟩, ⟨hz.2.2, hz.1.2⟩⟩
    have h0 : R0.card ≤ d := card_roots_filter_le (hdeg 0) (fun z ↦ 0 < z ∧ z < ω)
    have h1 : R1.card ≤ d := card_roots_filter_le (hdeg 1) (fun z ↦ 0 < z ∧ z < ω)
    have hu := card_union_add_card_inter R0 R1
    have hi := card_le_card hRb
    rw [hRu] at hi ⊢
    omega
  -- the pieces, padded with empty pieces at the end
  set L1 := pieceList P ω 0 rs with hL1
  have hlen1 : L1.length = rs.length + 1 + rs.countP (fun r ↦ decide (Both P r)) :=
    length_pieceList P ω 0 rs
  set Lp := L1 ++ List.replicate (2 * d + 1 - L1.length) ⟨ω, ω, 0⟩ with hLp
  have hlenp : Lp.length = 3 * 2 ^ t + 1 := by
    rw [hLp, List.length_append, List.length_replicate]
    omega
  have htiles : Tiles 0 ω Lp := (tiles_pieceList hgood).append (tiles_replicate _ _)
  have hchain : Lp.IsChain CycOK := by
    rw [hLp, List.isChain_append]
    refine ⟨isChain_pieceList hgood, isChain_replicate _ _, fun p _ p' hp' ↦ ?_⟩
    have : p' = ⟨ω, ω, 0⟩ := by
      cases h : 2 * d + 1 - L1.length with
      | zero => simp [h] at hp'
      | succ n => simpa [h, List.replicate_succ] using hp'.symm
    subst this
    exact fun _ h ↦ absurd h (lt_irrefl _)
  obtain ⟨tc, htc, T, hcyc, hincr⟩ := list_cutSeq hω0 htiles hlenp (fun o o' ↦ o' ≠ o + 2) hchain
  -- the shares
  have hval : ∀ (i : Fin (2 ^ t)) (j : Fin 4), TopComb.Necklace.classIncr (beadCDF b i) tc T j =
      (∑ m with b m = i,
        volume (Set.Icc ((m : ℕ) : ℝ) ((m : ℕ) + 1) ∩ signSet P j)).toReal / (N : ℝ) := by
    intro i j
    rw [hincr, share_beadCDF b hN i Lp (fun p hp ↦ (htiles.bounds p hp).2.1) j,
      ENNReal.toReal_sum (fun m _ ↦ ne_top_of_le_ne_top (volume_Icc_ne_top _)
        (measure_mono Set.inter_subset_left))]
    congr 1
    refine sum_congr rfl fun m _ ↦ ?_
    rw [hLp, msh_append, msh_replicate, add_zero, hL1, msh_pieceList measurableSet_Icc j hgood]
    have hm : ((m : ℕ) : ℝ) + 1 ≤ ω := by rw [hω]; exact_mod_cast m.isLt
    rw [Set.inter_eq_left.mpr (Set.Icc_subset_Icc (by positivity) hm)]
  have hsum : ∀ (i : Fin (2 ^ t)) (j : Fin 4),
      ∑ m with b m = i, volume (Set.Icc ((m : ℕ) : ℝ) ((m : ℕ) + 1) ∩ signSet P j) =
        if beadCount b i = 0 then 0 else ((A i).card : ℝ≥0∞) * (2 ^ 2)⁻¹ := by
    intro i j
    by_cases h0 : beadCount b i = 0
    · simp only [h0, ↓reduceIte]
      rw [beadCount, Finset.card_eq_zero] at h0
      rw [h0, sum_empty]
    · simp only [h0, ↓reduceIte]
      rw [← hx i (orthantOf j)]
      simp only [A, h0, ite_false, sum_map, Fin.valEmbedding_apply]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [lintegral_orthant_eq _ j _]
  have hT : ∀ i j j', TopComb.Necklace.classIncr (beadCDF b i) tc T j =
      TopComb.Necklace.classIncr (beadCDF b i) tc T j' := by
    intro i j j'
    rw [hval, hval, hsum, hsum]
  obtain ⟨c, hc, hne⟩ := lemma_2_3 (by norm_num) b hb tc htc T hT
  exact ⟨c, T, hc, fun i h1 h2 ↦ hcyc i (hne _ h1) (hne _ h2)⟩


/-! ### Theorem 2.4 for any number of kinds of beads -/

variable {N q k s : ℕ}

/-- The necklace `b` followed by four beads of each kind `q, q + 1, …, Q - 1`. -/
def extendNecklace (b : Fin N → Fin q) {Q : ℕ} (hQ : q ≤ Q) : Fin (N + 4 * (Q - q)) → Fin Q :=
  fun m ↦ if h : (m : ℕ) < N then Fin.castLE hQ (b ⟨m, h⟩)
    else ⟨q + ((m : ℕ) - N) / 4, by have := m.isLt; omega⟩

theorem extendNecklace_eq_castLE_iff (b : Fin N → Fin q) {Q : ℕ} (hQ : q ≤ Q)
    (m : Fin (N + 4 * (Q - q))) (i : Fin q) :
    extendNecklace b hQ m = Fin.castLE hQ i ↔ ∃ h : (m : ℕ) < N, b ⟨m, h⟩ = i := by
  unfold extendNecklace
  split_ifs with h
  · constructor
    · exact fun e ↦ ⟨h, Fin.castLE_injective hQ e⟩
    · rintro ⟨_, e⟩
      exact congrArg _ e
  · simp only [Fin.ext_iff, Fin.val_castLE]
    constructor
    · intro e
      have := i.isLt
      omega
    · rintro ⟨h', _⟩
      exact absurd h' h

theorem extendNecklace_eq_new_iff (b : Fin N → Fin q) {Q v : ℕ} (hQ : q ≤ Q) (hv : q + v < Q)
    (m : Fin (N + 4 * (Q - q))) :
    extendNecklace b hQ m = ⟨q + v, hv⟩ ↔ N + 4 * v ≤ (m : ℕ) ∧ (m : ℕ) < N + 4 * v + 4 := by
  unfold extendNecklace
  split_ifs with h
  · simp only [Fin.ext_iff, Fin.val_castLE]
    have := (b ⟨m, h⟩).isLt
    constructor <;> intro <;> omega
  · simp only [Fin.ext_iff]
    constructor <;> intro <;> omega

theorem card_filter_castLE {N' : ℕ} (h : N ≤ N') (P : Fin N' → Prop) [DecidablePred P]
    (hP : ∀ m, P m → (m : ℕ) < N) :
    #{m : Fin N | P (Fin.castLE h m)} = #{m : Fin N' | P m} := by
  rw [← card_map (Fin.castLEEmb h)]
  congr 1
  ext m
  simp only [Finset.mem_map, mem_filter, mem_univ, true_and, Fin.castLEEmb_apply]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact hm
  · intro hm
    exact ⟨⟨m, hP m hm⟩, hm, rfl⟩

theorem beadCount_extendNecklace (b : Fin N → Fin q) {Q : ℕ} (hQ : q ≤ Q) (i : Fin q) :
    beadCount (extendNecklace b hQ) (Fin.castLE hQ i) = beadCount b i := by
  unfold beadCount
  rw [← card_filter_castLE (by omega) _
    (fun m hm ↦ ((extendNecklace_eq_castLE_iff b hQ m i).1 hm).1)]
  congr 1
  refine filter_congr fun m _ ↦ ?_
  rw [extendNecklace_eq_castLE_iff]
  exact ⟨fun ⟨_, e⟩ ↦ e, fun e ↦ ⟨m.isLt, e⟩⟩

/-- The shares of the beads of the original kinds in the splitting restricted to the first
`s + 1` pieces, when the cut `s + 1` lies after the original necklace. -/
theorem beadShare_restrict {N' Q s s' : ℕ} {hQ : q ≤ Q} (hN : N ≤ N') (b : Fin N → Fin q)
    (b' : Fin N' → Fin Q)
    (hb' : ∀ m : Fin N', ∀ i : Fin q, b' m = Fin.castLE hQ i ↔ ∃ h : (m : ℕ) < N, b ⟨m, h⟩ = i)
    (hs : s + 2 ≤ s' + 2) (hs1 : s + 1 ≤ s' + 1) {c' : Fin (s' + 2) → ℕ} (hc' : Monotone c')
    (hcut : N ≤ c' (Fin.castLE hs (Fin.last _))) (T' : Fin (s' + 1) → Fin k) (j : Fin k)
    (i : Fin q) :
    beadShare b (fun p ↦ min (c' (Fin.castLE hs p)) N) (fun p ↦ T' (Fin.castLE hs1 p)) j i =
      beadShare b' c' T' j (Fin.castLE hQ i) := by
  unfold beadShare
  rw [← card_filter_castLE hN _ (fun m hm ↦ ((hb' m i).1 hm.1).1)]
  congr 1
  refine filter_congr fun m _ ↦ ?_
  have hm := m.isLt
  have hpiece : ∀ p : Fin (s + 1), InPiece (fun p ↦ min (c' (Fin.castLE hs p)) N) p m ↔
      InPiece c' (Fin.castLE hs1 p) m := by
    intro p
    have e1 : Fin.castLE hs p.castSucc = (Fin.castLE hs1 p).castSucc := Fin.ext rfl
    have e2 : Fin.castLE hs p.succ = (Fin.castLE hs1 p).succ := Fin.ext rfl
    simp only [InPiece, e1, e2, min_le_iff, lt_min_iff]
    constructor
    · rintro ⟨h1 | h1, h2, -⟩
      · exact ⟨h1, h2⟩
      · omega
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inl h1, h2, hm⟩
  have hb : b' (Fin.castLE hN m) = Fin.castLE hQ i ↔ b m = i := by
    rw [hb']
    exact ⟨fun ⟨_, e⟩ ↦ e, fun e ↦ ⟨hm, e⟩⟩
  rw [hb]
  refine and_congr_right fun _ ↦ ⟨fun ⟨p, hT, hp⟩ ↦ ⟨_, hT, (hpiece p).1 hp⟩, ?_⟩
  rintro ⟨p', hT, hp⟩
  have hlt : (p' : ℕ) < s + 1 := by
    by_contra hge
    have := hc' (show Fin.castLE hs (Fin.last _) ≤ p'.castSucc from
      Fin.le_def.mpr (by simp only [Fin.val_castLE, Fin.val_last, Fin.val_castSucc]; omega))
    have := hp.1
    simp only [Fin.val_castLE] at this
    omega
  have e : Fin.castLE hs1 ⟨p', hlt⟩ = p' := Fin.ext rfl
  exact ⟨⟨p', hlt⟩, by simp only [e]; exact hT, (hpiece _).2 (by rw [e]; exact hp)⟩

/-- In a splitting of the extended necklace, the last `3u` cuts lie in the last `u` blocks. -/
theorem extend_natCut_ge {Q : ℕ} (hQ : q ≤ Q) (b : Fin N → Fin q) {c' : Fin (3 * Q + 2) → ℕ}
    {T' : Fin (3 * Q + 1) → Fin 4} (h : IsSplitting (extendNecklace b hQ) c' T') :
    ∀ u ≤ Q - q, N + 4 * (Q - q - u) ≤ natCut c' (3 * Q + 1 - 3 * u) := by
  intro u
  induction u with
  | zero =>
    intro _
    have := IsBeadCutSeq.natCut_last h.1
    simp only [Nat.mul_zero, Nat.sub_zero]
    omega
  | succ u ih =>
    intro hu
    have ih := ih (by omega)
    obtain ⟨v, hv⟩ : ∃ v, v = Q - q - u - 1 := ⟨_, rfl⟩
    have hvlt : q + v < Q := by omega
    have hB : ∀ x, beadsBelow (extendNecklace b hQ) ⟨q + v, hvlt⟩ x =
        min x (N + 4 * v + 4) - (N + 4 * v) :=
      beadsBelow_block _ _ (by omega) (extendNecklace_eq_new_iff b hQ hvlt)
    have hcount : beadCount (extendNecklace b hQ) ⟨q + v, hvlt⟩ = 4 * 1 := by
      rw [beadCount_eq_beadsBelow, hB]
      omega
    obtain ⟨n0, hn0⟩ : ∃ n0, n0 = 3 * Q + 1 - 3 * (u + 1) := ⟨_, rfl⟩
    have h1 := IsSplitting.piece_le h (by norm_num) hcount n0 (n0 + 1) rfl (by omega)
    have h2 := IsSplitting.piece_le h (by norm_num) hcount (n0 + 1) (n0 + 2) rfl (by omega)
    have h3 := IsSplitting.piece_le h (by norm_num) hcount (n0 + 2) (3 * Q + 1 - 3 * u) (by omega)
      (by omega)
    have m1 := natCut_mono h.1.1 (show n0 ≤ n0 + 1 by omega)
    have m2 := natCut_mono h.1.1 (show n0 + 1 ≤ n0 + 2 by omega)
    have m3 := natCut_mono h.1.1 (show n0 + 2 ≤ 3 * Q + 1 - 3 * u by omega)
    rw [hB, hB] at h1 h2 h3
    rw [← hn0]
    generalize natCut c' n0 = x0 at *
    generalize natCut c' (n0 + 1) = x1 at *
    generalize natCut c' (n0 + 2) = x2 at *
    generalize natCut c' (3 * Q + 1 - 3 * u) = x3 at *
    omega

/-- **Theorem 2.4.** A necklace with `q` kinds of beads, whose number of beads of each kind is
divisible by four, has a cyclic `4`-splitting of size `(4 - 1) q = 3q`. -/
theorem theorem_2_4 (b : Fin N → Fin q) (hb : ∀ i, 4 ∣ beadCount b i) :
    ∃ c : Fin ((4 - 1) * q + 2) → ℕ, ∃ T : Fin ((4 - 1) * q + 1) → Fin 4,
      IsSplitting b c T ∧ IsCyclic c T := by
  classical
  show ∃ c : Fin (3 * q + 2) → ℕ, ∃ T : Fin (3 * q + 1) → Fin 4, IsSplitting b c T ∧ IsCyclic c T
  set t := max 1 (Nat.clog 2 q)
  have ht : 1 ≤ t := le_max_left _ _
  have hQ : q ≤ 2 ^ t := (Nat.le_pow_clog (by norm_num) q).trans
    (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  have hb' : ∀ i, 4 ∣ beadCount (extendNecklace b hQ) i := by
    intro i
    by_cases hi : (i : ℕ) < q
    · have e : i = Fin.castLE hQ ⟨i, hi⟩ := Fin.ext rfl
      rw [e, beadCount_extendNecklace]
      exact hb _
    · obtain ⟨v, hv⟩ : ∃ v, (i : ℕ) = q + v := ⟨i - q, by omega⟩
      have hvlt : q + v < 2 ^ t := hv ▸ i.isLt
      have e : i = ⟨q + v, hvlt⟩ := Fin.ext hv
      rw [e, beadCount_eq_beadsBelow, beadsBelow_block _ _ (by omega)
        (extendNecklace_eq_new_iff b hQ hvlt)]
      exact ⟨1, by omega⟩
  obtain ⟨c', T', hc', hcyc'⟩ := cyclic_two_pow ht (extendNecklace b hQ) hb'
  have hs : 3 * q + 2 ≤ 3 * 2 ^ t + 2 := by omega
  have hs1 : 3 * q + 1 ≤ 3 * 2 ^ t + 1 := by omega
  have hcut : N ≤ c' (Fin.castLE hs (Fin.last _)) := by
    have := extend_natCut_ge hQ b hc' (2 ^ t - q) le_rfl
    have e : natCut c' (3 * 2 ^ t + 1 - 3 * (2 ^ t - q)) = c' (Fin.castLE hs (Fin.last _)) :=
      congrArg c' (Fin.ext (by simp only [Fin.val_castLE, Fin.val_last]; omega))
    omega
  refine ⟨fun p ↦ min (c' (Fin.castLE hs p)) N, fun p ↦ T' (Fin.castLE hs1 p),
    ⟨⟨fun p p' hpp ↦ min_le_min_right N (hc'.1.1 (Fin.le_def.mpr (Fin.le_def.mp hpp))), ?_, ?_⟩,
      fun i j j' ↦ ?_⟩, fun i h1 h2 ↦ ?_⟩
  · have e : Fin.castLE hs 0 = 0 := Fin.ext (by simp)
    simp only [e, hc'.1.2.1, Nat.zero_min]
  · exact min_eq_right hcut
  · have hb'' := extendNecklace_eq_castLE_iff b hQ
    rw [beadShare_restrict (by omega) b _ hb'' hs hs1 hc'.1.1 hcut,
      beadShare_restrict (by omega) b _ hb'' hs hs1 hc'.1.1 hcut]
    exact hc'.2 _ _ _
  · have lt_of_min : ∀ {a a' : ℕ}, min a N < min a' N → a < a' := fun {a a'} hlt ↦
      lt_of_not_ge fun hle ↦ (min_le_min_right N hle).not_gt hlt
    exact hcyc' ⟨i, by omega⟩ (lt_of_min h1) (lt_of_min h2)

/-! ### Binary splittings for four thieves -/

/-- A cyclic distribution to four thieves is binary, with the strings `00, 01, 11, 10`. -/
theorem IsCyclic.isBinary {α : Type*} [Preorder α] {c : Fin (s + 2) → α} {T : Fin (s + 1) → Fin 4}
    (h : IsCyclic c T) : IsBinary c T := by
  unfold IsBinary
  rw [show Nat.clog 2 4 = 2 by decide]
  refine ⟨![![false, false], ![false, true], ![true, true], ![true, false]], by decide,
    fun i h1 h2 hne ↦ ?_⟩
  have key : ∀ j j' : Fin 4, j ≠ j' → j' ≠ j + 2 →
      hammingDist (![![false, false], ![false, true], ![true, true], ![true, false]] j)
        (![![false, false], ![false, true], ![true, true], ![true, false]] j') = 1 := by
    decide
  exact key _ _ hne (h i h1 h2)

/-- **Summary after Example 2.10** of arXiv:1701.04955, for four thieves: a necklace with `q`
kinds of beads, whose number of beads of each kind is divisible by four, has a binary `4`-splitting
(Definition 2.6) of size `(4 - 1) q`. -/
theorem binary_splitting_four (b : Fin N → Fin q) (hb : ∀ i, 4 ∣ beadCount b i) :
    ∃ c : Fin ((4 - 1) * q + 2) → ℕ, ∃ T : Fin ((4 - 1) * q + 1) → Fin 4,
      IsSplitting b c T ∧ IsBinary c T := by
  obtain ⟨c, T, hc, hT⟩ := theorem_2_4 b hb
  exact ⟨c, T, hc, hT.isBinary⟩

end FairDivisionKKM
