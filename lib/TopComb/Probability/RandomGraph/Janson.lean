module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import TopComb.Probability.RandomGraph.Restrict
public import TopComb.Probability.RandomGraph.InducedCopies

/-!
# Janson's inequality for the binomial random graph

Let `X = ∑_{i ∈ s} 1[A_i ⊆ E(G)]` count the increasing events "all pairs of `A_i` are edges" in
`G ∼ G(V, p)`, with mean `μ = ∑_i p^{|A_i|}` and
`Δ̄ = ∑_{i, j : A_i ∩ A_j ≠ ∅} p^{|A_i ∪ A_j|}` (`jansonDelta`). **Janson's inequality**
(`real_evCount_le_sub_le`): for `t ∈ ℝ` and `λ ≥ 0`,
`P(X ≤ μ − t) ≤ exp(−λ t + λ² Δ̄ / 2)`; with `λ = μ / (2 Δ̄)`,
`P(X ≤ μ / 2) ≤ exp(−μ² / (8 Δ̄))` (`real_evCount_le_half_le`).

The proof is the Laplace-transform argument of Janson, Łuczak and Ruciński. The Harris inequality
(`harris_indicator`, from Mathlib's FKG inequality) and the independence of events reading
disjoint sets of pairs (`sum_indicator_mul_eq_of_sdiff`) give
`E[X e^{−λX}] ≥ (μ − λ Δ̄) E[e^{−λX}]`; integrating this differential inequality bounds the
Laplace transform, and Markov's inequality concludes.
-/

@[expose] public section

noncomputable section

namespace TopComb.RandomGraph

open MeasureTheory ProbabilityTheory Filter SimpleGraph unitInterval Finset
open scoped Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Weights of the binomial random graph -/

/-- The weight `p^{|E(G)|} (1 − p)^{N − |E(G)|}` of a graph under `G(V, p)`. -/
def bwt (p : I) (G : SimpleGraph V) : ℝ := inhomogeneousWeight (fun _ => p) G

omit [DecidableEq V] in
theorem bwt_nonneg (p : I) (G : SimpleGraph V) : 0 ≤ bwt p G :=
  inhomogeneousWeight_nonneg _ G

theorem sum_bwt (p : I) : ∑ G : SimpleGraph V, bwt p G = 1 :=
  sum_inhomogeneousWeight_eq_one _

/-- Expectations under `G(V, p)` are weighted sums. -/
theorem integral_eq_sum_bwt (p : I) (f : SimpleGraph V → ℝ) :
    ∫ G, f G ∂(G(V, p)) = ∑ G, bwt p G * f G := by
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom, integral_inhomogeneousRandomMeasure]
  rfl

/-- Probabilities under `G(V, p)` are sums of weights. -/
theorem real_eq_sum_bwt (p : I) (S : Set (SimpleGraph V)) :
    (G(V, p)).real S = ∑ G, S.indicator (bwt p) G := by
  rw [← integral_indicator_one (measurableSet_simpleGraph S), integral_eq_sum_bwt]
  refine sum_congr rfl fun G _ => ?_
  by_cases hG : G ∈ S <;> simp [hG]

/-- The weights are log-modular: `w(G) w(H) = w(G ⊓ H) w(G ⊔ H)`. -/
theorem bwt_mul_bwt (p : I) (G H : SimpleGraph V) :
    bwt p G * bwt p H = bwt p (G ⊓ H) * bwt p (G ⊔ H) := by
  classical
  simp only [bwt, inhomogeneousWeight_def, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  simp only [edgeSet_inf, edgeSet_sup, Set.mem_inter_iff, Set.mem_union]
  by_cases hG : e ∈ G.edgeSet <;> by_cases hH : e ∈ H.edgeSet <;> simp [hG, hH, mul_comm]

/-! ### The Harris inequality -/

/-- **Harris inequality** for `G(V, p)` restricted to a set `B` of graphs closed under `⊓` and
`⊔` (for instance an increasing event "all pairs of `A` are edges"): two nonnegative decreasing
functions are positively correlated. -/
theorem harris_indicator (p : I) {B : Set (SimpleGraph V)}
    (hB : ∀ G H, G ∈ B → H ∈ B → G ⊓ H ∈ B ∧ G ⊔ H ∈ B) {f g : SimpleGraph V → ℝ}
    (hf0 : ∀ G, 0 ≤ f G) (hg0 : ∀ G, 0 ≤ g G) (hf : Antitone f) (hg : Antitone g) :
    (∑ G, B.indicator (bwt p) G * f G) * (∑ G, B.indicator (bwt p) G * g G) ≤
      (∑ G, B.indicator (bwt p) G) * ∑ G, B.indicator (bwt p) G * (f G * g G) := by
  classical
  let μ : (SimpleGraph V)ᵒᵈ → ℝ := fun a => B.indicator (bwt p) (OrderDual.ofDual a)
  have hμ0 : 0 ≤ μ := fun a => Set.indicator_nonneg (fun G _ => bwt_nonneg p G) _
  have hμ : ∀ a b, μ a * μ b ≤ μ (a ⊓ b) * μ (a ⊔ b) := by
    intro a b
    change B.indicator (bwt p) (OrderDual.ofDual a) * B.indicator (bwt p) (OrderDual.ofDual b) ≤
      B.indicator (bwt p) (OrderDual.ofDual a ⊔ OrderDual.ofDual b) *
        B.indicator (bwt p) (OrderDual.ofDual a ⊓ OrderDual.ofDual b)
    set G := OrderDual.ofDual a
    set H := OrderDual.ofDual b
    by_cases hGB : G ∈ B
    · by_cases hHB : H ∈ B
      · obtain ⟨h1, h2⟩ := hB G H hGB hHB
        rw [Set.indicator_of_mem hGB, Set.indicator_of_mem hHB, Set.indicator_of_mem h1,
          Set.indicator_of_mem h2, bwt_mul_bwt, mul_comm]
      · rw [Set.indicator_of_notMem hHB, mul_zero]
        exact mul_nonneg (Set.indicator_nonneg (fun G _ => bwt_nonneg p G) _)
          (Set.indicator_nonneg (fun G _ => bwt_nonneg p G) _)
    · rw [Set.indicator_of_notMem hGB, zero_mul]
      exact mul_nonneg (Set.indicator_nonneg (fun G _ => bwt_nonneg p G) _)
        (Set.indicator_nonneg (fun G _ => bwt_nonneg p G) _)
  have h := fkg (μ := μ) (f := fun a => f (OrderDual.ofDual a))
    (g := fun a => g (OrderDual.ofDual a)) hμ0 (fun a => hf0 _) (fun a => hg0 _)
    (fun a b hab => hf hab) (fun a b hab => hg hab) hμ
  exact h

/-! ### Independence of events on disjoint sets of pairs -/

/-- If `h` depends only on the edges outside `A`, then `E[1[A ⊆ E(G)] h] = p^{|A|} E[h]`. -/
theorem sum_indicator_mul_eq_of_sdiff (p : I) {A : Finset (Sym2 V)} (hA : ∀ e ∈ A, ¬ e.IsDiag)
    {h : SimpleGraph V → ℝ}
    (hh : ∀ G G' : SimpleGraph V, G.edgeSet \ ↑A = G'.edgeSet \ ↑A → h G = h G') :
    ∑ G, {G : SimpleGraph V | ∀ e ∈ A, e ∈ G.edgeSet}.indicator (bwt p) G * h G =
      (p : ℝ) ^ #A * ∑ G, bwt p G * h G := by
  classical
  set B : Set (SimpleGraph V) := {G | ∀ e ∈ A, e ∈ G.edgeSet}
  set N : Finset (Sym2 V) := nonDiagSym2Finset V
  -- the two blocks of pairs
  let S : Bool → Finset (Sym2 V) := fun b => if b then A else N \ A
  have hdisj : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    cases i <;> cases j <;> simp_all [S, disjoint_sdiff, disjoint_sdiff_self_left]
  have hS : ∀ i, ∀ e ∈ S i, ¬ e.IsDiag := by
    intro i e he
    cases i
    · exact mem_nonDiagSym2Finset_iff.mp (mem_sdiff.mp he).1
    · exact hA e he
  have hsd : ∀ G : SimpleGraph V, G.edgeSet ∩ ↑(N \ A) = G.edgeSet \ ↑A := by
    intro G
    ext e
    simp only [Set.mem_inter_iff, Set.mem_sdiff, coe_sdiff, Finset.mem_coe, N]
    constructor
    · rintro ⟨he, -, hA'⟩
      exact ⟨he, hA'⟩
    · rintro ⟨he, hA'⟩
      exact ⟨he, mem_nonDiagSym2Finset_iff.mpr (G.not_isDiag_of_mem_edgeSet he), hA'⟩
  have hprod : ∀ c : ℝ, (G(V, p)).real (B ∩ {G | h G = c}) =
      (G(V, p)).real B * (G(V, p)).real {G | h G = c} := by
    intro c
    let E : Bool → Set (SimpleGraph V) := fun b => if b then B else {G | h G = c}
    have hE : ∀ i G G', G.edgeSet ∩ (S i : Set (Sym2 V)) = G'.edgeSet ∩ (S i : Set (Sym2 V)) →
        G ∈ E i → G' ∈ E i := by
      intro i G G' hGG' hG
      cases i
      · simp only [S, Bool.false_eq_true, ite_false] at hGG'
        rw [hsd, hsd] at hGG'
        simp only [E, Bool.false_eq_true, ite_false, Set.mem_ofPred_eq] at hG ⊢
        rw [← hh G G' hGG', hG]
      · simp only [S, ite_true] at hGG'
        simp only [E, ite_true, B, Set.mem_ofPred_eq] at hG ⊢
        intro e he
        have : e ∈ G.edgeSet ∩ (A : Set (Sym2 V)) := ⟨hG e he, he⟩
        rw [hGG'] at this
        exact this.1
    have hI0 := real_iInter_inhomogeneousRandomMeasure (fun _ => p) hdisj hS E hE
    rw [inhomogeneousRandomMeasure_const_eq_binomialRandom] at hI0
    have hI : (⋂ i, E i) = B ∩ {G | h G = c} := by
      ext G
      simp only [Set.mem_iInter, Set.mem_inter_iff, Bool.forall_bool, E, Bool.false_eq_true,
        ite_false, ite_true]
      exact and_comm
    rw [hI] at hI0
    rw [hI0, Fintype.prod_bool]
    simp only [E, ite_true, Bool.false_eq_true, ite_false]
  have hPB : (G(V, p)).real B = (p : ℝ) ^ #A := real_forall_mem_edgeSet p hA
  -- fiberwise over the values of `h`
  set vals := (univ : Finset (SimpleGraph V)).image h
  have hmaps : ∀ G ∈ (univ : Finset (SimpleGraph V)), h G ∈ vals :=
    fun G _ => mem_image_of_mem h (mem_univ G)
  have hfib : ∀ (F : SimpleGraph V → ℝ), ∑ G, F G * h G =
      ∑ c ∈ vals, c * ∑ G, {G : SimpleGraph V | h G = c}.indicator F G := by
    intro F
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun G _ => ?_
    by_cases hG : h G = c
    · rw [ite_eq_left hG, Set.indicator_of_mem (show G ∈ {G : SimpleGraph V | h G = c} from hG), hG,
        mul_comm]
    · rw [ite_eq_right hG, Set.indicator_of_notMem (show G ∉ {G : SimpleGraph V | h G = c} from hG),
        mul_zero]
  rw [hfib, hfib, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have h1 : ∑ G, {G : SimpleGraph V | h G = c}.indicator (B.indicator (bwt p)) G =
      (G(V, p)).real (B ∩ {G | h G = c}) := by
    rw [real_eq_sum_bwt]
    refine sum_congr rfl fun G _ => ?_
    rw [Set.indicator_indicator, Set.inter_comm]
  have h2 : ∑ G, {G : SimpleGraph V | h G = c}.indicator (bwt p) G =
      (G(V, p)).real {G | h G = c} := (real_eq_sum_bwt p _).symm
  rw [h1, h2, hprod, hPB]
  ring

/-! ### Counts of increasing events -/

variable {ι : Type*}

/-- The number of `i ∈ s` for which all pairs of `A i` are edges of `G`. -/
def evCount (A : ι → Finset (Sym2 V)) (s : Finset ι) (G : SimpleGraph V) : ℝ :=
  ∑ i ∈ s, {G : SimpleGraph V | ∀ e ∈ A i, e ∈ G.edgeSet}.indicator 1 G

omit [Fintype V] [DecidableEq V] in
theorem evCount_nonneg (A : ι → Finset (Sym2 V)) (s : Finset ι) (G : SimpleGraph V) :
    0 ≤ evCount A s G :=
  sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem evCount_mono (A : ι → Finset (Sym2 V)) (s : Finset ι) : Monotone (evCount A s) := by
  intro G H hGH
  refine sum_le_sum fun i _ => ?_
  by_cases hG : ∀ e ∈ A i, e ∈ G.edgeSet
  · have hH : ∀ e ∈ A i, e ∈ H.edgeSet := fun e he => edgeSet_mono hGH (hG e he)
    simp [Set.indicator_of_mem (show G ∈ {G : SimpleGraph V | ∀ e ∈ A i, e ∈ G.edgeSet} from hG),
      Set.indicator_of_mem (show H ∈ {G : SimpleGraph V | ∀ e ∈ A i, e ∈ G.edgeSet} from hH)]
  · rw [Set.indicator_of_notMem (show G ∉ {G : SimpleGraph V | ∀ e ∈ A i, e ∈ G.edgeSet} from hG)]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- The mean `μ = ∑_{i ∈ s} p^{|A i|}`. -/
def evMean (p : I) (A : ι → Finset (Sym2 V)) (s : Finset ι) : ℝ := ∑ i ∈ s, (p : ℝ) ^ #(A i)

/-- Janson's `Δ̄ = ∑_{i, j ∈ s, A_i ∩ A_j ≠ ∅} p^{|A_i ∪ A_j|}` (including `i = j`). -/
def jansonDelta (p : I) (A : ι → Finset (Sym2 V)) (s : Finset ι) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, if Disjoint (A i) (A j) then 0 else (p : ℝ) ^ #(A i ∪ A j)

theorem integral_evCount (p : I) (A : ι → Finset (Sym2 V)) (s : Finset ι)
    (hA : ∀ i ∈ s, ∀ e ∈ A i, ¬ e.IsDiag) :
    ∫ G, evCount A s G ∂(G(V, p)) = evMean p A s := by
  rw [integral_eq_sum_bwt]
  simp only [evCount, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← real_forall_mem_edgeSet p (hA i hi), real_eq_sum_bwt]
  refine sum_congr rfl fun G _ => ?_
  by_cases hG : G ∈ {G : SimpleGraph V | ∀ e ∈ A i, e ∈ G.edgeSet} <;> simp [hG]

/-! ### The Laplace transform -/

private theorem indicator_bwt_eq_zero (p : I) {B : Set (SimpleGraph V)}
    (h0 : ∑ G, B.indicator (bwt p) G = 0) (G : SimpleGraph V) : B.indicator (bwt p) G = 0 :=
  (sum_eq_zero_iff_of_nonneg fun _ _ => Set.indicator_nonneg (fun G _ => bwt_nonneg p G) _).mp
    h0 G (mem_univ G)

/-- The key estimate `E[X e^{−λX}] ≥ (μ − λ Δ̄) E[e^{−λX}]` for `λ ≥ 0`. -/
theorem janson_key (p : I) (A : ι → Finset (Sym2 V)) (s : Finset ι)
    (hA : ∀ i ∈ s, ∀ e ∈ A i, ¬ e.IsDiag) {l : ℝ} (hl : 0 ≤ l) :
    (evMean p A s - l * jansonDelta p A s) *
        ∑ G, bwt p G * Real.exp (-(l * evCount A s G)) ≤
      ∑ G, bwt p G * (evCount A s G * Real.exp (-(l * evCount A s G))) := by
  classical
  set X := evCount A s
  set Ψ := ∑ G, bwt p G * Real.exp (-(l * X G))
  have hΨ0 : 0 ≤ Ψ := sum_nonneg fun G _ => mul_nonneg (bwt_nonneg p G) (Real.exp_pos _).le
  let B : ι → Set (SimpleGraph V) := fun i => {G | ∀ e ∈ A i, e ∈ G.edgeSet}
  -- the left side, split over the events
  have hX : ∀ G, X G = ∑ i ∈ s, (B i).indicator 1 G := fun G => rfl
  have hlhs : ∑ G, bwt p G * (X G * Real.exp (-(l * X G))) =
      ∑ i ∈ s, ∑ G, (B i).indicator (bwt p) G * Real.exp (-(l * X G)) := by
    simp only [hX, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun G _ => ?_
    by_cases hG : G ∈ B i <;> simp [hG]
  -- the dependent part `Y i` and the independent part `Z i`
  let Y : ι → SimpleGraph V → ℝ := fun i G =>
    ∑ j ∈ s.filter (fun j => ¬ Disjoint (A i) (A j)), (B j).indicator 1 G
  let Z : ι → SimpleGraph V → ℝ := fun i G =>
    ∑ j ∈ s.filter (fun j => Disjoint (A i) (A j)), (B j).indicator 1 G
  have hYZ : ∀ i G, X G = Y i G + Z i G := by
    intro i G
    rw [hX, add_comm]
    exact (sum_filter_add_sum_filter_not s (fun j => Disjoint (A i) (A j)) _).symm
  have hind_mono : ∀ j, Monotone ((B j).indicator (1 : SimpleGraph V → ℝ)) := by
    intro j G H hGH
    by_cases hG : G ∈ B j
    · have hH : H ∈ B j := fun e he => edgeSet_mono hGH (hG e he)
      simp [Set.indicator_of_mem hG, Set.indicator_of_mem hH]
    · rw [Set.indicator_of_notMem hG]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hYmono : ∀ i, Monotone (Y i) := fun i G H hGH => sum_le_sum fun j _ => hind_mono j hGH
  have hZmono : ∀ i, Monotone (Z i) := fun i G H hGH => sum_le_sum fun j _ => hind_mono j hGH
  have hY0 : ∀ i G, 0 ≤ Y i G :=
    fun i G => sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hZX : ∀ i G, Z i G ≤ X G := fun i G => by rw [hYZ i G]; linarith [hY0 i G]
  have hBclosed : ∀ i, ∀ G H, G ∈ B i → H ∈ B i → G ⊓ H ∈ B i ∧ G ⊔ H ∈ B i := by
    intro i G H hG hH
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rw [edgeSet_inf]; exact ⟨hG e he, hH e he⟩
    · rw [edgeSet_sup]; exact Or.inl (hG e he)
  -- the estimate for one event
  have hone : ∀ i ∈ s, ((p : ℝ) ^ #(A i) -
        l * ∑ G, (B i).indicator (bwt p) G * Y i G) * Ψ ≤
      ∑ G, (B i).indicator (bwt p) G * Real.exp (-(l * X G)) := by
    intro i hi
    have hPB : ∑ G, (B i).indicator (bwt p) G = (p : ℝ) ^ #(A i) := by
      rw [← real_eq_sum_bwt]; exact real_forall_mem_edgeSet p (hA i hi)
    -- Harris for `e^{−λY}` and `e^{−λZ}` on `B i`
    have hharris := harris_indicator p (hBclosed i)
      (f := fun G => Real.exp (-(l * Y i G))) (g := fun G => Real.exp (-(l * Z i G)))
      (fun G => (Real.exp_pos _).le) (fun G => (Real.exp_pos _).le)
      (fun G H hGH => Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (hYmono i hGH) hl)))
      (fun G H hGH => Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (hZmono i hGH) hl)))
    have hfg : ∀ G, Real.exp (-(l * Y i G)) * Real.exp (-(l * Z i G)) =
        Real.exp (-(l * X G)) := by
      intro G; rw [← Real.exp_add, hYZ i G]; ring_nf
    simp only [hfg] at hharris
    -- independence of `Z i` from `B i`
    have hZind : ∑ G, (B i).indicator (bwt p) G * Real.exp (-(l * Z i G)) =
        (p : ℝ) ^ #(A i) * ∑ G, bwt p G * Real.exp (-(l * Z i G)) := by
      refine sum_indicator_mul_eq_of_sdiff p (hA i hi) fun G G' hGG' => ?_
      congr 3
      refine sum_congr rfl fun j hj => ?_
      have hdj : Disjoint (A i) (A j) := (mem_filter.mp hj).2
      have hiff : G ∈ B j ↔ G' ∈ B j := by
        have key : ∀ K : SimpleGraph V, K ∈ B j ↔ ∀ e ∈ A j, e ∈ K.edgeSet \ ↑(A i) := by
          intro K
          refine ⟨fun hK e he => ⟨hK e he, fun hei => ?_⟩, fun hK e he => (hK e he).1⟩
          exact Finset.disjoint_left.mp hdj hei he
        rw [key, key, hGG']
      by_cases hG : G ∈ B j
      · simp only [Set.indicator_of_mem hG, Set.indicator_of_mem (hiff.mp hG), Pi.one_apply]
      · rw [Set.indicator_of_notMem hG, Set.indicator_of_notMem (fun h => hG (hiff.mpr h))]
    have hZge : Ψ ≤ ∑ G, bwt p G * Real.exp (-(l * Z i G)) :=
      sum_le_sum fun G _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left (hZX i G) hl))) (bwt_nonneg p G)
    -- `e^{−λY} ≥ 1 − λY`
    have hlin : (p : ℝ) ^ #(A i) - l * ∑ G, (B i).indicator (bwt p) G * Y i G ≤
        ∑ G, (B i).indicator (bwt p) G * Real.exp (-(l * Y i G)) := by
      rw [← hPB, mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun G _ => ?_
      have h1 := Real.add_one_le_exp (-(l * Y i G))
      have h2 := Set.indicator_nonneg (fun G _ => bwt_nonneg p G) (s := B i) G
      nlinarith
    rcases (pow_nonneg p.2.1 (#(A i))).lt_or_eq with hpos | hzero
    · -- divide Harris by `P(B i) > 0`
      have hH' : (∑ G, (B i).indicator (bwt p) G * Real.exp (-(l * Y i G))) * Ψ ≤
          ∑ G, (B i).indicator (bwt p) G * Real.exp (-(l * X G)) := by
        rw [hZind, hPB] at hharris
        have hE0 : 0 ≤ ∑ G, (B i).indicator (bwt p) G * Real.exp (-(l * Y i G)) :=
          sum_nonneg fun G _ => mul_nonneg (Set.indicator_nonneg (fun G _ => bwt_nonneg p G) _)
            (Real.exp_pos _).le
        have := mul_le_mul_of_nonneg_left hZge hE0
        nlinarith
      exact (mul_le_mul_of_nonneg_right hlin hΨ0).trans hH'
    · -- `P(B i) = 0`: both sides vanish
      have h0 : ∑ G, (B i).indicator (bwt p) G = 0 := by rw [hPB, ← hzero]
      have hz := indicator_bwt_eq_zero p h0
      simp only [hz, zero_mul, sum_const_zero, mul_zero, sub_zero, ← hzero, le_refl]
  rw [hlhs]
  calc (evMean p A s - l * jansonDelta p A s) * Ψ
      = ∑ i ∈ s, ((p : ℝ) ^ #(A i) - l * ∑ G, (B i).indicator (bwt p) G * Y i G) * Ψ := by
        rw [← sum_mul]
        congr 1
        rw [sum_sub_distrib, ← mul_sum, evMean, jansonDelta]
        congr 2
        refine sum_congr rfl fun i hi => ?_
        simp only [Y, mul_sum]
        rw [sum_comm, sum_filter]
        refine sum_congr rfl fun j hj => ?_
        by_cases hij : Disjoint (A i) (A j)
        · rw [ite_eq_right (not_not.mpr hij), ite_eq_left hij]
        · rw [ite_eq_left hij, ite_eq_right hij]
          have hnd : ∀ e ∈ A i ∪ A j, ¬ e.IsDiag := by
            intro e he
            rcases mem_union.mp he with h | h
            · exact hA i hi e h
            · exact hA j hj e h
          rw [← real_forall_mem_edgeSet p hnd, real_eq_sum_bwt]
          refine sum_congr rfl fun G _ => ?_
          have hU : G ∈ {G : SimpleGraph V | ∀ e ∈ A i ∪ A j, e ∈ G.edgeSet} ↔
              G ∈ B i ∧ G ∈ B j := by
            constructor
            · intro h
              exact ⟨fun e he => h e (mem_union_left _ he), fun e he => h e (mem_union_right _ he)⟩
            · rintro ⟨h1, h2⟩ e he
              rcases mem_union.mp he with h | h
              · exact h1 e h
              · exact h2 e h
          by_cases hGi : G ∈ B i <;> by_cases hGj : G ∈ B j
          · rw [Set.indicator_of_mem hGi, Set.indicator_of_mem hGj,
              Set.indicator_of_mem (hU.mpr ⟨hGi, hGj⟩), Pi.one_apply, mul_one]
          · rw [Set.indicator_of_notMem hGj, Set.indicator_of_notMem (fun h => hGj (hU.mp h).2),
              mul_zero]
          · rw [Set.indicator_of_notMem hGi, Set.indicator_of_notMem (fun h => hGi (hU.mp h).1),
              zero_mul]
          · rw [Set.indicator_of_notMem hGi, Set.indicator_of_notMem (fun h => hGi (hU.mp h).1),
              zero_mul]
    _ ≤ _ := sum_le_sum hone

/-- **The Laplace transform bound** `E[e^{−λX}] ≤ exp(−λ μ + λ² Δ̄ / 2)` for `λ ≥ 0`. -/
theorem sum_bwt_exp_le (p : I) (A : ι → Finset (Sym2 V)) (s : Finset ι)
    (hA : ∀ i ∈ s, ∀ e ∈ A i, ¬ e.IsDiag) {l : ℝ} (hl : 0 ≤ l) :
    ∑ G, bwt p G * Real.exp (-(l * evCount A s G)) ≤
      Real.exp (-(l * evMean p A s) + l ^ 2 * jansonDelta p A s / 2) := by
  set X := evCount A s
  set μ := evMean p A s
  set Δ := jansonDelta p A s
  let Ψ : ℝ → ℝ := fun l => ∑ G, bwt p G * Real.exp (-(l * X G))
  let K : ℝ → ℝ := fun l => Ψ l * Real.exp (l * μ - l ^ 2 * Δ / 2)
  have hΨd : ∀ x, HasDerivAt Ψ (∑ G, bwt p G * (Real.exp (-(x * X G)) * -X G)) x := by
    intro x
    have := HasDerivAt.sum (u := univ) (A := fun G l => bwt p G * Real.exp (-(l * X G)))
      (A' := fun G => bwt p G * (Real.exp (-(x * X G)) * -X G)) (x := x)
      fun G _ => (((hasDerivAt_id x).mul_const (X G)).neg.exp.const_mul (bwt p G)).congr_deriv
        (by simp)
    convert this using 1
    ext l
    simp [Ψ]
  have hEd : ∀ x, HasDerivAt (fun l => Real.exp (l * μ - l ^ 2 * Δ / 2))
      (Real.exp (x * μ - x ^ 2 * Δ / 2) * (μ - x * Δ)) x := by
    intro x
    have h1 : HasDerivAt (fun l : ℝ => l * μ - l ^ 2 * Δ / 2) (μ - x * Δ) x := by
      have := ((hasDerivAt_id x).mul_const μ).sub (((hasDerivAt_pow 2 x).mul_const Δ).div_const 2)
      convert this using 1
      · ext y; simp
      · push_cast; ring
    exact h1.exp
  have hKd : ∀ x, HasDerivAt K ((∑ G, bwt p G * (Real.exp (-(x * X G)) * -X G)) *
      Real.exp (x * μ - x ^ 2 * Δ / 2) + Ψ x * (Real.exp (x * μ - x ^ 2 * Δ / 2) * (μ - x * Δ)))
      x := fun x => (hΨd x).mul (hEd x)
  have hanti : AntitoneOn K (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact fun x _ => (hKd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hKd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hKd x).deriv]
      have hkey := janson_key p A s hA (le_of_lt hx)
      have he := Real.exp_pos (x * μ - x ^ 2 * Δ / 2)
      have hsum : ∑ G, bwt p G * (Real.exp (-(x * X G)) * -X G) =
          -∑ G, bwt p G * (X G * Real.exp (-(x * X G))) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun G _ => ?_
        ring
      rw [hsum]
      change (μ - x * Δ) * Ψ x ≤ _ at hkey
      nlinarith
  have hK0 : K 0 = 1 := by
    simp [K, Ψ, sum_bwt]
  have hKl := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hl) hl
  rw [hK0] at hKl
  have he := Real.exp_pos (l * μ - l ^ 2 * Δ / 2)
  have : Ψ l ≤ Real.exp (-(l * μ - l ^ 2 * Δ / 2)) := by
    rw [Real.exp_neg, ← one_div, le_div_iff₀ he]
    exact hKl
  calc ∑ G, bwt p G * Real.exp (-(l * X G)) = Ψ l := rfl
    _ ≤ Real.exp (-(l * μ - l ^ 2 * Δ / 2)) := this
    _ = _ := by ring_nf

/-! ### Janson's inequality -/

/-- **Janson's inequality.** For `t ∈ ℝ` and `λ ≥ 0`,
`P(X ≤ μ − t) ≤ exp(−λ t + λ² Δ̄ / 2)`. -/
theorem real_evCount_le_sub_le (p : I) (A : ι → Finset (Sym2 V)) (s : Finset ι)
    (hA : ∀ i ∈ s, ∀ e ∈ A i, ¬ e.IsDiag) (t : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    (G(V, p)).real {G | evCount A s G ≤ evMean p A s - t} ≤
      Real.exp (-(l * t) + l ^ 2 * jansonDelta p A s / 2) := by
  set X := evCount A s
  set μ := evMean p A s
  rw [real_eq_sum_bwt]
  have hpt : ∀ G, {G | X G ≤ μ - t}.indicator (bwt p) G ≤
      Real.exp (l * (μ - t)) * (bwt p G * Real.exp (-(l * X G))) := by
    intro G
    by_cases hG : G ∈ {G | X G ≤ μ - t}
    · rw [Set.indicator_of_mem hG]
      have h1 : 1 ≤ Real.exp (l * (μ - t)) * Real.exp (-(l * X G)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith [show X G ≤ μ - t from hG])
      nlinarith [bwt_nonneg p G]
    · rw [Set.indicator_of_notMem hG]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (bwt_nonneg p G) (Real.exp_pos _).le)
  calc ∑ G, {G | X G ≤ μ - t}.indicator (bwt p) G
      ≤ ∑ G, Real.exp (l * (μ - t)) * (bwt p G * Real.exp (-(l * X G))) :=
        sum_le_sum fun G _ => hpt G
    _ = Real.exp (l * (μ - t)) * ∑ G, bwt p G * Real.exp (-(l * X G)) := by rw [mul_sum]
    _ ≤ Real.exp (l * (μ - t)) *
          Real.exp (-(l * μ) + l ^ 2 * jansonDelta p A s / 2) :=
        mul_le_mul_of_nonneg_left (sum_bwt_exp_le p A s hA hl) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- **Janson's inequality, lower half.** If `Δ̄ ≤ D` with `D > 0`, then
`P(X ≤ μ / 2) ≤ exp(−μ² / (8 D))`. -/
theorem real_evCount_le_half_le (p : I) (A : ι → Finset (Sym2 V)) (s : Finset ι)
    (hA : ∀ i ∈ s, ∀ e ∈ A i, ¬ e.IsDiag) {D : ℝ} (hD : 0 < D)
    (hΔ : jansonDelta p A s ≤ D) :
    (G(V, p)).real {G | evCount A s G ≤ evMean p A s / 2} ≤
      Real.exp (-(evMean p A s ^ 2 / (8 * D))) := by
  have hμ : 0 ≤ evMean p A s := sum_nonneg fun i _ => pow_nonneg p.2.1 _
  set l := evMean p A s / (2 * D) with hl
  have hl0 : 0 ≤ l := by positivity
  have h := real_evCount_le_sub_le p A s hA (evMean p A s / 2) hl0
  have hset : {G | evCount A s G ≤ evMean p A s / 2} =
      {G | evCount A s G ≤ evMean p A s - evMean p A s / 2} := by
    ext G; simp only [Set.mem_ofPred_eq]; ring_nf
  rw [hset]
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have h2 : l ^ 2 * jansonDelta p A s / 2 ≤ l ^ 2 * D / 2 := by
    have := mul_le_mul_of_nonneg_left hΔ (sq_nonneg l)
    linarith
  have h3 : -(l * (evMean p A s / 2)) + l ^ 2 * D / 2 = -(evMean p A s ^ 2 / (8 * D)) := by
    rw [hl]; field_simp; ring
  linarith

end TopComb.RandomGraph
