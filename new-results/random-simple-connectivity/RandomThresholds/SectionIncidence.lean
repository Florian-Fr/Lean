import RandomThresholds.SprinkleCoupling
import Mathlib.Algebra.Order.Chebyshev

/-! # From giant path classes to consistent section edges -/

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory SimpleGraph Filter Topology
open scoped BigOperators Classical
namespace RandomThresholds

variable {V Z : Type*} [DecidableEq V] [DecidableEq Z]

/-- Number of section columns containing an intermediate row. -/
def incidenceDegree (B : Finset V) (S : V → Finset Z) (z : Z) : ℕ :=
  (B.filter fun x => z ∈ S x).card

/-- Ordered pairs of distinct columns sharing at least one chosen row. -/
def eligibleColumnPairs (B : Finset V) (S : V → Finset Z) : Finset (V × V) :=
  (B.product B).filter fun xy => xy.1 ≠ xy.2 ∧ (S xy.1 ∩ S xy.2).Nonempty

omit [DecidableEq V] in
/-- Double counting gives the total incidences between selected rows and columns. -/
theorem incidenceDegree_sum (A : Finset Z) (B : Finset V) (S : V → Finset Z)
    (hS : ∀ x ∈ B, S x ⊆ A) :
    ∑ z ∈ A, incidenceDegree B S z = ∑ x ∈ B, (S x).card := by
  unfold incidenceDegree
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [← card_filter]
  congr 1
  ext z
  simp only [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hS x hx h,h⟩⟩

omit [DecidableEq V] in
/-- The column-pair overlap sum is the row degree second moment. -/
theorem incidence_inter_secondMoment (A : Finset Z) (B : Finset V) (S : V → Finset Z)
    (hS : ∀ x ∈ B, S x ⊆ A) :
    ∑ xy ∈ B.product B, (S xy.1 ∩ S xy.2).card =
      ∑ z ∈ A, incidenceDegree B S z ^ 2 := by
  rw [product_eq_sprod, sum_product]
  have hcard : ∀ x ∈ B, ∀ y ∈ B,
      (S x ∩ S y).card = ∑ z ∈ A, if z ∈ S x ∧ z ∈ S y then 1 else 0 := by
    intro x hx y hy
    rw [← card_filter]
    congr 1
    ext z
    simp only [mem_inter, mem_filter]
    exact ⟨fun h => ⟨hS x hx h.1,h⟩, fun h => h.2⟩
  calc
    ∑ x ∈ B, ∑ y ∈ B, (S x ∩ S y).card =
        ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ A, if z ∈ S x ∧ z ∈ S y then 1 else 0 := by
      exact sum_congr rfl (fun x hx => sum_congr rfl (hcard x hx))
    _ = ∑ z ∈ A, ∑ x ∈ B, ∑ y ∈ B, if z ∈ S x ∧ z ∈ S y then 1 else 0 := by
      simp only [sum_comm (s := B) (t := A)]
    _ = _ := by
      apply sum_congr rfl
      intro z hz
      unfold incidenceDegree
      simp only [card_filter, pow_two, sum_mul, mul_sum]
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro y hy
      by_cases h₁ : z ∈ S x <;> by_cases h₂ : z ∈ S y <;> simp [h₁,h₂]

/-- An actual Cauchy–Schwarz lower bound on distinct eligible pairs, with
uniform overlap cap D. -/
theorem eligibleColumnPairs_bound (A : Finset Z) (B : Finset V) (S : V → Finset Z)
    (hS : ∀ x ∈ B, S x ⊆ A) (D : ℕ)
    (hD : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (S x ∩ S y).card ≤ D) :
    (∑ x ∈ B, ((S x).card : ℝ))^2 ≤ (A.card : ℝ) *
      ((∑ x ∈ B, ((S x).card : ℝ)) + (D : ℝ)*(eligibleColumnPairs B S).card) := by
  have hCS := sq_sum_le_card_mul_sum_sq (s := A)
    (f := fun z => (incidenceDegree B S z : ℝ))
  have hsum : (∑ z ∈ A, (incidenceDegree B S z : ℝ)) =
      ∑ x ∈ B, ((S x).card : ℝ) := by exact_mod_cast incidenceDegree_sum A B S hS
  rw [hsum] at hCS
  have h2 : (∑ z ∈ A, (incidenceDegree B S z : ℝ)^2) =
      ∑ xy ∈ B.product B, ((S xy.1 ∩ S xy.2).card : ℝ) := by
    exact_mod_cast (incidence_inter_secondMoment A B S hS).symm
  rw [h2] at hCS
  have hle : ∑ xy ∈ B.product B, ((S xy.1 ∩ S xy.2).card : ℝ) ≤
      (∑ x ∈ B, ((S x).card : ℝ)) + (D : ℝ)*(eligibleColumnPairs B S).card := by
    calc
      _ ≤ ∑ xy ∈ B.product B, (if xy.1 = xy.2 then ((S xy.1).card : ℝ) else 0) +
          ∑ xy ∈ B.product B, (if xy.1 ≠ xy.2 ∧ (S xy.1 ∩ S xy.2).Nonempty then (D : ℝ) else 0) := by
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro xy hxy
        obtain ⟨hx,hy⟩ := mem_product.mp hxy
        by_cases h : xy.1 = xy.2
        · simp [h]
        · by_cases he : (S xy.1 ∩ S xy.2).Nonempty
          · simp [h,he]
            exact_mod_cast hD _ hx _ hy h
          · have h0 := not_nonempty_iff_eq_empty.mp he
            simp [h,h0]
      _ = _ := by
        congr 1
        · rw [product_eq_sprod, sum_product]
          exact sum_congr rfl (fun x hx => by
            simp [hx])
        · rw [eligibleColumnPairs, card_filter, Nat.cast_sum, mul_sum]
          apply sum_congr rfl
          intro xy hxy
          by_cases h : xy.1 ≠ xy.2 ∧ (S xy.1 ∩ S xy.2).Nonempty <;> simp [h]
  exact hCS.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))

/-- The unordered original edges eligible for section consistency. -/
def eligibleEdges (B : Finset V) (S : V → Finset Z) : Finset (Sym2 V) :=
  (eligibleColumnPairs B S).image (fun xy => s(xy.1,xy.2))

theorem eligibleEdges_notDiag (B : Finset V) (S : V → Finset Z) (e : Sym2 V)
    (he : e ∈ eligibleEdges B S) : ¬ e.IsDiag := by
  obtain ⟨xy,hxy,rfl⟩ := mem_image.mp he
  exact fun hd => (mem_filter.mp hxy).2.1 (Sym2.mk_isDiag_iff.mp hd)

theorem eligibleEdges_card_bound [LinearOrder V] (B : Finset V) (S : V → Finset Z) :
    (eligibleColumnPairs B S).card ≤ 2*(eligibleEdges B S).card := by
  let f : V×V → Sym2 V × Bool := fun xy => (s(xy.1,xy.2), decide (xy.1 < xy.2))
  have hin : Set.InjOn f ↑(eligibleColumnPairs B S) := by
    intro x hx y hy h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have hxne := (mem_filter.mp hx).2.1
    have hyne := (mem_filter.mp hy).2.1
    rcases Sym2.eq_iff.mp h1 with he | he
    · exact Prod.ext he.1 he.2
    · exfalso
      change decide (x.1 < x.2) = decide (y.1 < y.2) at h2
      rw [← he.1, ← he.2] at h2
      rcases lt_or_gt_of_ne hxne with hlt | hgt
      · simp [hlt,not_lt_of_gt hlt] at h2
      · simp [hgt,not_lt_of_gt hgt] at h2
  have hsub : (eligibleColumnPairs B S).image f ⊆ (eligibleEdges B S).product (univ : Finset Bool) := by
    intro p hp
    obtain ⟨xy,hxy,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image.mpr ⟨xy,hxy,rfl⟩,mem_univ _⟩
  have h := card_le_card hsub
  rw [card_image_of_injOn hin,product_eq_sprod,card_product,card_univ] at h
  simpa [mul_comm] using h

/-- An eligible actual graph edge is transported consistently by any section
chosen from two-edge root paths, provided triangular transport is flat. -/
theorem root_path_section_consistent {I : Type*} (G : SimpleGraph V) (r : V)
    (B : Finset V) (S : V → Finset V) (perm : V → V → Equiv.Perm I)
    (i : I) (sec : V → I)
    (hflat : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c →
      ∀ j, perm b c (perm a b j) = perm a c j)
    (hpaths : ∀ x ∈ B, ∀ z ∈ S x,
      G.Adj r z ∧ G.Adj z x ∧ sec x = perm z x (perm r z i)) :
    ∀ xy ∈ eligibleColumnPairs B S, G.Adj xy.1 xy.2 →
      perm xy.1 xy.2 (sec xy.1) = sec xy.2 := by
  intro xy hxy hadj
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hxy).1
  obtain ⟨z,hz⟩ := (mem_filter.mp hxy).2.2
  obtain ⟨hzx,hzy⟩ := mem_inter.mp hz
  obtain ⟨_,hxz,hsecx⟩ := hpaths xy.1 hx z hzx
  obtain ⟨_,hyz,hsecy⟩ := hpaths xy.2 hy z hzy
  rw [hsecx,hsecy]
  exact hflat z xy.1 xy.2 hxz hadj hyz (perm r z i)

/-- Quantitative consequence for a family's total incidence mass. -/
theorem eligibleEdges_linear_bound [LinearOrder V]
    (A : Finset Z) (B : Finset V) (S : V → Finset Z)
    (hS : ∀ x ∈ B, S x ⊆ A) (D : ℕ)
    (hD : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (S x ∩ S y).card ≤ D) :
    (∑ x ∈ B, ((S x).card : ℝ))^2 ≤ (A.card : ℝ) *
      ((∑ x ∈ B, ((S x).card : ℝ)) + 2*(D : ℝ)*(eligibleEdges B S).card) := by
  have h := eligibleColumnPairs_bound A B S hS D hD
  have hE : ((eligibleColumnPairs B S).card : ℝ) ≤ 2*(eligibleEdges B S).card := by
    exact_mod_cast eligibleEdges_card_bound B S
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (Nat.cast_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg D)]

/-- The subset mass weighted by two numbers sums exactly to a binomial power. -/
theorem subset_weight_sum {ι : Type*} [DecidableEq ι] (T : Finset ι) (a b : ℝ) :
    ∑ A ∈ T.powerset, a^A.card*b^(T \ A).card = (a+b)^T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [powerset_insert, sum_union]
    · rw [sum_image]
      · have h₁ : ∀ A ∈ T.powerset, (insert i T \ A).card = (T \ A).card + 1 := by
          intro A hA
          have hni : i ∉ A := fun h => hi (mem_powerset.mp hA h)
          have he : insert i T \ A = insert i (T \ A) := by
            ext z
            by_cases hz : z = i
            · subst z; simp [hni]
            · simp [hz]
          rw [he,card_insert_of_notMem (by simp [hi])]
        have h₂ : ∀ A ∈ T.powerset, (insert i T \ insert i A).card = (T \ A).card := by
          intro A hA
          have he : insert i T \ insert i A = T \ A := by
            ext z
            by_cases hz : z = i
            · subst z; simp [hi]
            · simp [hz]
          rw [he]
        have h₃ : ∀ A ∈ T.powerset, (insert i A).card = A.card+1 := fun A hA =>
          card_insert_of_notMem (fun h => hi (mem_powerset.mp hA h))
        have he1 : ∑ A ∈ T.powerset, a^A.card*b^(insert i T \ A).card =
            ∑ A ∈ T.powerset, (a^A.card*b^(T \ A).card)*b := by
          exact sum_congr rfl (fun A hA => by rw [h₁ A hA,pow_succ]; ring)
        have he2 : ∑ A ∈ T.powerset, a^(insert i A).card*b^(insert i T \ insert i A).card =
            ∑ A ∈ T.powerset, (a^A.card*b^(T \ A).card)*a := by
          exact sum_congr rfl (fun A hA => by rw [h₂ A hA,h₃ A hA,pow_succ]; ring)
        rw [he1,he2,← sum_mul,← sum_mul,ih,card_insert_of_notMem hi,pow_succ]
        ring
      · intro A hA C hC h
        have hA' : i ∉ A := fun h => hi (mem_powerset.mp hA h)
        have hC' : i ∉ C := fun h => hi (mem_powerset.mp hC h)
        simpa [hA',hC'] using congrArg (erase · i) h
    · refine disjoint_left.mpr ?_
      intro A hA hA'
      obtain ⟨C,hC,rfl⟩ := mem_image.mp hA'
      exact hi (mem_powerset.mp hA (mem_insert_self _ _))

/-- Number of originally tested edges present in a graph. -/
def presentTestCount {n : ℕ} (T : Finset (Sym2 (Fin n))) (G : SimpleGraph (Fin n)) : ℕ :=
  (T.filter (fun e => e ∈ G.edgeSet)).card

/-- Exponential lower tail for a prescribed set of original edge tests.
The constant is conservative; no approximation or independence of an
adaptively selected test set is assumed. -/
theorem graph_test_lower_tail {n : ℕ} (p : unitInterval)
    (T : Finset (Sym2 (Fin n))) (hT : ∀ e ∈ T, ¬ e.IsDiag) :
    (flagGraphLaw n p).real {G | (presentTestCount T G : ℝ) ≤ (p : ℝ)*T.card/4} ≤
      Real.exp (-(p : ℝ)*T.card/4) := by
  let F := T.powerset.filter fun A => (A.card : ℝ) ≤ (p : ℝ)*T.card/4
  have hE : {G : SimpleGraph (Fin n) | (presentTestCount T G : ℝ) ≤ (p : ℝ)*T.card/4} =
      ⋃ A ∈ F, graphSignedEvent A (T \ A) := by
    ext G
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,graphSignedEvent]
    constructor
    · intro h
      let A := T.filter fun e => e ∈ G.edgeSet
      exact ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),h⟩,
        fun e he => (mem_filter.mp he).2,
        fun e he hn => (mem_sdiff.mp he).2 (mem_filter.mpr ⟨(mem_sdiff.mp he).1,hn⟩)⟩
    · rintro ⟨A,hA,hpresent,habsent⟩
      have hEq : T.filter (fun e => e ∈ G.edgeSet) = A := by
        ext e
        simp only [mem_filter]
        constructor
        · intro h
          by_contra hn
          exact habsent e (mem_sdiff.mpr ⟨h.1,hn⟩) h.2
        · intro h
          exact ⟨mem_powerset.mp (mem_filter.mp hA).1 h,hpresent e h⟩
      simpa [presentTestCount,hEq] using (mem_filter.mp hA).2
  rw [hE]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ = ∑ A ∈ F, (p : ℝ)^A.card*(1-(p : ℝ))^(T \ A).card := by
      apply sum_congr rfl
      intro A hA
      exact graphSignedEvent_probability p A (T \ A)
        (fun e he => hT e (mem_powerset.mp (mem_filter.mp hA).1 he))
        (fun e he => hT e (mem_sdiff.mp he).1) (disjoint_left.mpr fun e he h => (mem_sdiff.mp h).2 he)
    _ ≤ ∑ A ∈ F, Real.exp ((p : ℝ)*T.card/4)*((p : ℝ)/2)^A.card*
          (1-(p : ℝ))^(T \ A).card := by
      apply sum_le_sum
      intro A hA
      have h2 : (2 : ℝ)^A.card ≤ Real.exp ((p : ℝ)*T.card/4) := by
        have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
          (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) A.card
        rw [← Real.exp_nat_mul] at h
        exact h.trans (Real.exp_le_exp.mpr (by simpa using (mem_filter.mp hA).2))
      have hp : (p : ℝ)^A.card = 2^A.card*((p : ℝ)/2)^A.card := by
        rw [← mul_pow]; congr 1; ring
      rw [hp]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2
        (pow_nonneg (div_nonneg p.2.1 (by norm_num)) _)) (pow_nonneg (sub_nonneg.mpr p.2.2) _)
    _ ≤ ∑ A ∈ T.powerset, Real.exp ((p : ℝ)*T.card/4)*((p : ℝ)/2)^A.card*
          (1-(p : ℝ))^(T \ A).card := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => mul_nonneg (mul_nonneg (Real.exp_nonneg _)
        (pow_nonneg (div_nonneg p.2.1 (by norm_num)) _)) (pow_nonneg (sub_nonneg.mpr p.2.2) _))
    _ = Real.exp ((p : ℝ)*T.card/4)*(1-(p : ℝ)/2)^T.card := by
      simp_rw [mul_assoc]
      rw [← mul_sum,subset_weight_sum]
      congr 2
      ring
    _ ≤ Real.exp (-(p : ℝ)*T.card/4) := by
      have hpow : (1-(p : ℝ)/2)^T.card ≤ Real.exp (-(p : ℝ)*T.card/2) := by
        have h := pow_le_pow_left₀ (by linarith [p.2.2] : 0 ≤ 1-(p : ℝ)/2)
          (by convert Real.add_one_le_exp (-(p : ℝ)/2) using 1; ring) T.card
        rw [← Real.exp_nat_mul] at h
        convert h using 1; ring
      calc
        _ ≤ Real.exp ((p : ℝ)*T.card/4)*Real.exp (-(p : ℝ)*T.card/2) :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Conditional lower tail for a test set selected by the earlier,
independent sample. -/
theorem independent_adaptive_edge_lower_tail {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : unitInterval)
    (T : Ω → Finset (Sym2 (Fin n))) (A : Set Ω) (M : ℕ)
    (hT : ∀ ω ∉ A, ∀ e ∈ T ω, ¬ e.IsDiag)
    (hM : ∀ ω ∉ A, M ≤ (T ω).card) :
    (μ.prod (flagGraphLaw n p)).real {ωG |
        (presentTestCount (T ωG.1) ωG.2 : ℝ) ≤ (p : ℝ)*M/4} ≤
      μ.real A + Real.exp (-(p : ℝ)*M/4) := by
  refine product_section_probability_le_except μ (flagGraphLaw n p) A
    (Set.toFinite _).measurableSet _ (Set.toFinite _).measurableSet (Real.exp_nonneg _) ?_
  intro ω hω
  have hc : (M : ℝ) ≤ (T ω).card := by exact_mod_cast hM ω hω
  have hineq : (p : ℝ)*M/4 ≤ (p : ℝ)*(T ω).card/4 := by
    linarith [mul_le_mul_of_nonneg_left hc p.2.1]
  have he : {G : SimpleGraph (Fin n) | (presentTestCount (T ω) G : ℝ) ≤ (p : ℝ)*M/4} ⊆
      {G | (presentTestCount (T ω) G : ℝ) ≤ (p : ℝ)*(T ω).card/4} :=
    fun _ h => h.trans hineq
  exact (measureReal_mono he).trans ((graph_test_lower_tail p (T ω) (hT ω hω)).trans
    (Real.exp_le_exp.mpr (by linarith)))

/-- All three graph rounds have the exact composed Bernoulli law. -/
theorem independent_three_graph_union_law (n : ℕ) (p q r : unitInterval) :
    (((flagGraphLaw n p).prod (flagGraphLaw n q)).prod (flagGraphLaw n r)).map
      (fun z => z.1.1 ⊔ z.1.2 ⊔ z.2) =
    flagGraphLaw n (unionParam (unionParam p q) r) := by
  let f : SimpleGraph (Fin n) × SimpleGraph (Fin n) → SimpleGraph (Fin n) := fun z => z.1 ⊔ z.2
  let μ := (flagGraphLaw n p).prod (flagGraphLaw n q)
  let ν := flagGraphLaw n r
  have hf : Measurable f := measurable_of_finite _
  have hg : Measurable (fun z : SimpleGraph (Fin n) × SimpleGraph (Fin n) => z.1 ⊔ z.2) :=
    measurable_of_finite _
  have hk : Measurable (fun z : (SimpleGraph (Fin n) × SimpleGraph (Fin n)) × SimpleGraph (Fin n) =>
      (f z.1,z.2)) := measurable_of_finite _
  have hm : (μ.prod ν).map (fun z => (f z.1,z.2)) = (μ.map f).prod ν := by
    have he := (Measure.map_prod_map μ ν hf measurable_id).symm
    rw [Measure.map_id] at he
    exact he
  change (μ.prod ν).map ((fun z : SimpleGraph (Fin n) × SimpleGraph (Fin n) => z.1 ⊔ z.2) ∘
    (fun z => (f z.1,z.2))) = _
  rw [← Measure.map_map hg hk,hm]
  change (((flagGraphLaw n p).prod (flagGraphLaw n q)).map _ |>.prod (flagGraphLaw n r)).map _ = _
  rw [independent_graph_union_law,independent_graph_union_law]

/-- Ordered consistent graph edges for a particular transport and section. -/
def consistentPairs {I : Type*} (G : SimpleGraph V) (B : Finset V)
    (perm : V → V → Equiv.Perm I) (sec : V → I) : Finset (V×V) :=
  (B.product B).filter fun xy => G.Adj xy.1 xy.2 ∧ perm xy.1 xy.2 (sec xy.1) = sec xy.2

/-- The present eligible unordered edges injected into directed consistent
edges of the final graph; all earlier paths and all later tested edges
must be present in the final graph. -/
theorem presentEligible_le_consistent {n : ℕ} {I : Type*}
    (G0 G1 G : SimpleGraph (Fin n)) (h0 : G0 ≤ G) (h1 : G1 ≤ G) (r : Fin n)
    (B : Finset (Fin n)) (S : Fin n → Finset (Fin n))
    (perm : Fin n → Fin n → Equiv.Perm I) (i : I) (sec : Fin n → I)
    (hflat : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c →
      ∀ j, perm b c (perm a b j) = perm a c j)
    (hpaths : ∀ x ∈ B, ∀ z ∈ S x,
      G0.Adj r z ∧ G0.Adj z x ∧ sec x = perm z x (perm r z i)) :
    presentTestCount (eligibleEdges B S) G1 ≤ (consistentPairs G B perm sec).card := by
  let F := (eligibleEdges B S).filter (fun e => e ∈ G1.edgeSet)
  let H := consistentPairs G B perm sec
  have hsub : F ⊆ H.image (fun xy => s(xy.1,xy.2)) := by
    intro e he
    obtain ⟨he,heG⟩ := mem_filter.mp he
    obtain ⟨xy, hxy, rfl⟩ := mem_image.mp he
    have hxyG : G.Adj xy.1 xy.2 := (le_iff_adj.mp h1) _ _ (mem_edgeSet G1 |>.mp heG)
    have hsec := root_path_section_consistent G r B S perm i sec hflat
      (fun x hx z hz => by
        obtain ⟨ha,hb,hc⟩ := hpaths x hx z hz
        exact ⟨(le_iff_adj.mp h0) _ _ ha,(le_iff_adj.mp h0) _ _ hb,hc⟩) xy hxy hxyG
    exact mem_image.mpr ⟨xy,mem_filter.mpr ⟨(mem_filter.mp hxy).1,hxyG,hsec⟩,rfl⟩
  exact (card_le_card hsub).trans card_image_le

/-- The final random-graph section consistency lower bound, without needing
to condition on the final-cover section.  Arbitrary chosen root path sets
from the earlier stage suffice. -/
theorem third_round_consistent_count_failure {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : unitInterval)
    (B : Ω → Finset (Fin n)) (S : Ω → Fin n → Finset (Fin n))
    (A : Set Ω) (M : ℕ) (hM : ∀ ω ∉ A, M ≤ (eligibleEdges (B ω) (S ω)).card) :
    (μ.prod (flagGraphLaw n p)).real {ωG |
      (presentTestCount (eligibleEdges (B ωG.1) (S ωG.1)) ωG.2 : ℝ) ≤
        (p : ℝ)*M/4} ≤ μ.real A + Real.exp (-(p : ℝ)*M/4) :=
  independent_adaptive_edge_lower_tail μ p (fun ω => eligibleEdges (B ω) (S ω))
    A M (fun ω _ => eligibleEdges_notDiag (B ω) (S ω)) hM

/-- Common neighbors of an arbitrary specified set of root vertices. -/
def commonRootNeighbors {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun x => x ∉ U ∧ ∀ u ∈ U, G.Adj u x

/-- A joint codegree tail for an arbitrary number of distinct roots: the
edge tests of different potential common neighbors are disjoint. -/
theorem commonRootNeighbors_tail {n : ℕ} (p : unitInterval) (U : Finset (Fin n))
    (k : ℕ) :
    (flagGraphLaw n p).real {G | k ≤ (commonRootNeighbors G U).card} ≤
      Real.exp (2*(n : ℝ)*(p : ℝ)^U.card)/2^k := by
  let A := (univ : Finset (Fin n)) \ U
  let T (x : Fin n) := U.image (fun u => s(u,x))
  have hsub : {G : SimpleGraph (Fin n) | k ≤ (commonRootNeighbors G U).card} ⊆
      {G | ∃ S ∈ powersetCard k A, ∀ i ∈ S, ∀ e ∈ T i, e ∈ G.edgeSet} := by
    intro G hG
    obtain ⟨S,hS,hsize⟩ := exists_subset_card_eq hG
    have hSA : S ⊆ A := fun x hx => mem_sdiff.mpr
      ⟨mem_univ _,(mem_filter.mp (hS hx)).2.1⟩
    refine ⟨S,mem_powersetCard.mpr ⟨hSA,hsize⟩,?_⟩
    intro x hx e he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    exact (mem_edgeSet G).mpr ((mem_filter.mp (hS hx)).2.2 u hu)
  have htest : ∀ i ∈ A, ∀ e ∈ T i, ¬ e.IsDiag := by
    intro i hi e he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    intro hd
    exact (mem_sdiff.mp hi).2 (Sym2.mk_isDiag_iff.mp hd ▸ hu)
  have hcard : ∀ i ∈ A, (T i).card = U.card := by
    intro i hi
    apply card_image_of_injOn
    intro x hx y hy h
    rcases Sym2.eq_iff.mp h with he | he
    · exact he.1
    · exact False.elim ((mem_sdiff.mp hi).2 (he.1 ▸ hx))
  have hdisj : (↑A : Set (Fin n)).PairwiseDisjoint T := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro e he hei
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨v,hv,he⟩ := mem_image.mp hei
    rcases Sym2.eq_iff.mp he with h | h
    · exact hij h.2.symm
    · exact (mem_sdiff.mp hi).2 (h.1 ▸ hv)
  refine (measureReal_mono hsub).trans ((graph_block_tail p A T U.card k htest hcard hdisj).trans ?_)
  rw [pow_mul]
  refine (binomial_term_exp_bound A.card k (pow_nonneg p.2.1 _)).trans ?_
  have hAn : (A.card : ℝ) ≤ n := by exact_mod_cast (show A.card ≤ n by simpa using card_le_univ A)
  gcongr
  exact pow_nonneg p.2.1 _

/-- Uniform common-neighbor bound over all d-root sets. -/
theorem uniform_commonRootNeighbors_tail {n : ℕ} (p : unitInterval) (d k : ℕ) :
    (flagGraphLaw n p).real {G | ∃ U ∈ powersetCard d (univ : Finset (Fin n)),
        k ≤ (commonRootNeighbors G U).card} ≤
      (n.choose d : ℝ)*Real.exp (2*(n : ℝ)*(p : ℝ)^d)/2^k := by
  let F := powersetCard d (univ : Finset (Fin n))
  let E (U : Finset (Fin n)) : Set (SimpleGraph (Fin n)) :=
    {G | k ≤ (commonRootNeighbors G U).card}
  have he : {G : SimpleGraph (Fin n) | ∃ U ∈ F, k ≤ (commonRootNeighbors G U).card} =
      ⋃ U ∈ F, E U := by ext G; simp [E]
  change (flagGraphLaw n p).real {G | ∃ U ∈ F, k ≤ (commonRootNeighbors G U).card} ≤ _
  rw [he]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ U ∈ F, Real.exp (2*(n : ℝ)*(p : ℝ)^d)/2^k := by
      apply sum_le_sum
      intro U hU
      have h := commonRootNeighbors_tail p U k
      rwa [(mem_powersetCard.mp hU).2] at h
    _ = _ := by simp [F,card_powersetCard,mul_div_assoc]

/-- All triple common neighbor populations are logarithmically bounded
with high probability at the flag critical scale. -/
theorem whp_triple_common_neighbors_log {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    Tendsto (fun n : ℕ => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | ∃ U ∈ powersetCard 3 (univ : Finset (Fin n)),
        ⌈12*Real.log (n : ℝ)⌉₊ ≤ (commonRootNeighbors G U).card})
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => Real.exp (2*c^3)/(n : ℝ)^3) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hh := h.const_mul (Real.exp (2*c^3))
    convert hh using 1
    · ext n
      change Real.exp (2*c^3)/(n:ℝ)^3 = Real.exp (2*c^3) * (n:ℝ)^(-(3:ℝ))
      rw [Real.rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv]
      congr 2
      norm_num [Real.rpow_natCast]
    · ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  let k := ⌈12*Real.log (n : ℝ)⌉₊
  have hk : 12*Real.log (n : ℝ) ≤ (k:ℝ) := Nat.le_ceil _
  have hlog : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
    rw [one_div, Real.log_inv] at h
    linarith
  have hlogn : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hpow : (n:ℝ)^6 ≤ (2:ℝ)^k := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn',
      ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (k:ℝ)*(1/2) := by norm_num; linarith
      _ ≤ _ := by rw [mul_comm (Real.log 2)]; exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
  have h := uniform_commonRootNeighbors_tail (n := n) (scaledParam 3 c n) 3 k
  rw [scaledParam_pow (by decide : 0<3) hn hc hc1] at h
  have hcancel : 2*(n:ℝ)*(c^3/(n:ℝ)) = 2*c^3 := by field_simp [ne_of_gt hn']
  rw [hcancel] at h
  change (flagGraphLaw n (scaledParam 3 c n)).real {G | ∃ U ∈ powersetCard 3 (univ : Finset (Fin n)), k ≤ (commonRootNeighbors G U).card} ≤ _
  refine h.trans ?_
  have hchoose : (n.choose 3 : ℝ) ≤ (n:ℝ)^3 := by exact_mod_cast Nat.choose_le_pow n 3
  calc
    _ ≤ (n:ℝ)^3*Real.exp (2*c^3)/(2:ℝ)^k := by gcongr
    _ ≤ (n:ℝ)^3*Real.exp (2*c^3)/(n:ℝ)^6 := by gcongr
    _ = _ := by field_simp [ne_of_gt hn']

/-- A simple quantitative form convenient for the cover argument. -/
theorem eligibleEdges_of_large_incidence [LinearOrder V]
    (A : Finset Z) (B : Finset V) (S : V → Finset Z)
    (D : ℕ) (hS : ∀ x ∈ B, S x ⊆ A)
    (hD : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (S x ∩ S y).card ≤ D)
    (hM : 2*(A.card:ℝ) ≤ ∑ x ∈ B, ((S x).card : ℝ)) :
    (∑ x ∈ B, ((S x).card : ℝ))^2 ≤
      4*(A.card:ℝ)*(D:ℝ)*(eligibleEdges B S).card := by
  have h := eligibleEdges_linear_bound A B S hS D hD
  have hT : 0 ≤ ∑ x ∈ B, ((S x).card : ℝ) := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right hM hT]

end RandomThresholds
