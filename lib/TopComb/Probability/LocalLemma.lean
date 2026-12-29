module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn

/-!
# The Lovász local lemma

Let `A_j`, `j ∈ F`, be finitely many events, `Γ j` a set of neighbors of `j`, and `x_j ∈ [0, 1)`
weights with `P(A_j) ≤ x_j ∏_{i ∈ Γ j} (1 - x_i)`. If every `A_j` is independent of the
intersections of complements of events that are not neighbors of `j`, then with positive probability
no `A_j` occurs.

* `LocalLemma.prod_one_sub_le_measureReal`: the asymmetric local lemma for a probability measure,
  with the lower bound `∏ (1 - x_j)`. Only one inequality of independence is used.
* `LocalLemma.exists_forall_notMem`: some point lies in no `A_j`.
* `LocalLemma.exists_forall_notMem_of_iIndepFun`: events determined by finitely many of a family of
  independent random variables; `j` and `i` are neighbors if they share a variable.
* `LocalLemma.exists_forall_not_of_card_le`: the same for finite products with counting.
* `LocalLemma.exists_forall_not_of_sum_le`, `LocalLemma.exists_forall_not_of_card_mul_le`: the
  special cases in which the probabilities of the neighbors add up to at most `1/4`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace TopComb.LocalLemma

section Measure

variable {Ω J : Type*} [MeasurableSpace Ω] [DecidableEq J] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {A : J → Set Ω} {Γ : J → Finset J} {x : J → ℝ} {F : Finset J}

/-- The intersection of complements for one more event. -/
theorem measureReal_iInter_insert (hA : ∀ j ∈ F, MeasurableSet (A j)) {S : Finset J} {j : J}
    (hj : j ∈ F) :
    μ.real (⋂ i ∈ insert j S, (A i)ᶜ) =
      μ.real (⋂ i ∈ S, (A i)ᶜ) - μ.real (A j ∩ ⋂ i ∈ S, (A i)ᶜ) := by
  have h := measureReal_inter_add_sdiff (μ := μ) (s := ⋂ i ∈ S, (A i)ᶜ) (hA j hj)
  have h1 : (⋂ i ∈ insert j S, (A i)ᶜ) = (⋂ i ∈ S, (A i)ᶜ) \ A j := by
    rw [Finset.set_biInter_insert, Set.inter_comm, Set.sdiff_eq]
  rw [h1, Set.inter_comm (A j)]
  linarith

/-- The conditional probability of `A_j`, given that other events do not occur, is at most
`x_j`. -/
theorem measureReal_inter_iInter_le (hA : ∀ j ∈ F, MeasurableSet (A j))
    (hx0 : ∀ j ∈ F, 0 ≤ x j) (hx1 : ∀ j ∈ F, x j < 1)
    (hind : ∀ j ∈ F, ∀ S ⊆ F, j ∉ S → Disjoint S (Γ j) →
      μ.real (A j ∩ ⋂ i ∈ S, (A i)ᶜ) ≤ μ.real (A j) * μ.real (⋂ i ∈ S, (A i)ᶜ))
    (hP : ∀ j ∈ F, μ.real (A j) ≤ x j * ∏ i ∈ F with i ∈ Γ j ∧ i ≠ j, (1 - x i))
    (S : Finset J) (hS : S ⊆ F) {j : J} (hj : j ∈ F) (hjS : j ∉ S) :
    μ.real (A j ∩ ⋂ i ∈ S, (A i)ᶜ) ≤ x j * μ.real (⋂ i ∈ S, (A i)ᶜ) := by
  induction S using Finset.strongInduction generalizing j with
  | H S ih =>
    set S₂ := S.filter fun i => i ∉ Γ j with hS₂
    have hS₂S : S₂ ⊆ S := filter_subset _ _
    -- adding the neighbors one after the other
    have h1 : ∀ R ⊆ S.filter fun i => i ∈ Γ j,
        (∏ i ∈ R, (1 - x i)) * μ.real (⋂ i ∈ S₂, (A i)ᶜ) ≤ μ.real (⋂ i ∈ R ∪ S₂, (A i)ᶜ) := by
      intro R
      induction R using Finset.induction_on with
      | empty => simp
      | insert i R hi ihR =>
        intro hR
        have hiS := mem_filter.1 (hR (mem_insert_self _ _))
        have hRS := (subset_insert _ _).trans hR
        have hiU : i ∉ R ∪ S₂ := by
          simp only [mem_union, not_or, hi, not_false_iff, true_and, hS₂, mem_filter, not_and,
            not_not]
          exact fun _ => hiS.2
        have hUS : R ∪ S₂ ⊂ S := by
          refine (ssubset_iff_of_subset (union_subset (hRS.trans (filter_subset _ _)) hS₂S)).2
            ⟨i, hiS.1, hiU⟩
        have h2 := ih _ hUS (hUS.1.trans hS) (hS hiS.1) hiU
        rw [prod_insert hi, insert_union, measureReal_iInter_insert hA (hS hiS.1)]
        have h3 := mul_le_mul_of_nonneg_left (ihR hRS) (sub_nonneg.2 (hx1 i (hS hiS.1)).le)
        rw [mul_assoc]
        linarith
    have h2 : (S.filter fun i => i ∈ Γ j) ∪ S₂ = S := filter_union_filter_not_eq _ _
    have h3 := h1 _ Subset.rfl
    rw [h2] at h3
    have hS₂j : Disjoint S₂ (Γ j) := disjoint_left.2 fun i hi => (mem_filter.1 hi).2
    have h4 : ∏ i ∈ F with i ∈ Γ j ∧ i ≠ j, (1 - x i) ≤ ∏ i ∈ S with i ∈ Γ j, (1 - x i) := by
      refine prod_le_prod_of_subset_of_le_one₀ (fun i hi => ?_) (fun i hi => ?_) fun i hi _ => ?_
      · have := mem_filter.1 hi
        exact mem_filter.2 ⟨hS this.1, this.2, fun h => hjS (h ▸ this.1)⟩
      · exact sub_nonneg.2 (hx1 i (mem_filter.1 hi).1).le
      · linarith [hx0 i (mem_filter.1 hi).1]
    calc μ.real (A j ∩ ⋂ i ∈ S, (A i)ᶜ) ≤ μ.real (A j ∩ ⋂ i ∈ S₂, (A i)ᶜ) :=
          measureReal_mono (Set.inter_subset_inter_right _
            (Set.biInter_subset_biInter_left hS₂S))
      _ ≤ μ.real (A j) * μ.real (⋂ i ∈ S₂, (A i)ᶜ) :=
          hind j hj S₂ (hS₂S.trans hS) (fun h => hjS (hS₂S h)) hS₂j
      _ ≤ x j * (∏ i ∈ S with i ∈ Γ j, (1 - x i)) * μ.real (⋂ i ∈ S₂, (A i)ᶜ) :=
          mul_le_mul_of_nonneg_right ((hP j hj).trans (mul_le_mul_of_nonneg_left h4 (hx0 j hj)))
            measureReal_nonneg
      _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h3 (hx0 j hj)

/-- **The asymmetric Lovász local lemma.** Let `A_j`, `j ∈ F`, be events with neighborhoods `Γ j`
such that `P(A_j ∩ ⋂_{i ∈ S} A_iᶜ) ≤ P(A_j) P(⋂_{i ∈ S} A_iᶜ)` for all sets `S` of events other than
`j` and its neighbors. If `P(A_j) ≤ x_j ∏_{i ∈ Γ j} (1 - x_i)` with `0 ≤ x_j < 1`, then no `A_j`
occurs with probability at least `∏ (1 - x_j)`. -/
theorem prod_one_sub_le_measureReal (hA : ∀ j ∈ F, MeasurableSet (A j))
    (hx0 : ∀ j ∈ F, 0 ≤ x j) (hx1 : ∀ j ∈ F, x j < 1)
    (hind : ∀ j ∈ F, ∀ S ⊆ F, j ∉ S → Disjoint S (Γ j) →
      μ.real (A j ∩ ⋂ i ∈ S, (A i)ᶜ) ≤ μ.real (A j) * μ.real (⋂ i ∈ S, (A i)ᶜ))
    (hP : ∀ j ∈ F, μ.real (A j) ≤ x j * ∏ i ∈ F with i ∈ Γ j ∧ i ≠ j, (1 - x i)) :
    ∏ j ∈ F, (1 - x j) ≤ μ.real (⋂ j ∈ F, (A j)ᶜ) := by
  suffices h : ∀ S ⊆ F, ∏ j ∈ S, (1 - x j) ≤ μ.real (⋂ j ∈ S, (A j)ᶜ) from h F Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    intro hS
    have hiF := hS (mem_insert_self _ _)
    have hSF := (subset_insert _ _).trans hS
    rw [prod_insert hi, measureReal_iInter_insert hA hiF]
    have h1 := measureReal_inter_iInter_le hA hx0 hx1 hind hP S hSF hiF hi
    have h2 := mul_le_mul_of_nonneg_left (ih hSF) (sub_nonneg.2 (hx1 i hiF).le)
    linarith

/-- The local lemma: some point lies in none of the events. -/
theorem exists_forall_notMem (hA : ∀ j ∈ F, MeasurableSet (A j))
    (hx0 : ∀ j ∈ F, 0 ≤ x j) (hx1 : ∀ j ∈ F, x j < 1)
    (hind : ∀ j ∈ F, ∀ S ⊆ F, j ∉ S → Disjoint S (Γ j) →
      μ.real (A j ∩ ⋂ i ∈ S, (A i)ᶜ) ≤ μ.real (A j) * μ.real (⋂ i ∈ S, (A i)ᶜ))
    (hP : ∀ j ∈ F, μ.real (A j) ≤ x j * ∏ i ∈ F with i ∈ Γ j ∧ i ≠ j, (1 - x i)) :
    ∃ ω, ∀ j ∈ F, ω ∉ A j := by
  have h1 : 0 < μ.real (⋂ j ∈ F, (A j)ᶜ) :=
    (prod_pos fun j hj => sub_pos.2 (hx1 j hj)).trans_le
      (prod_one_sub_le_measureReal hA hx0 hx1 hind hP)
  obtain ⟨ω, hω⟩ : (⋂ j ∈ F, (A j)ᶜ).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro h
    simp [h] at h1
  exact ⟨ω, fun j hj => Set.mem_iInter₂.1 hω j hj⟩

/-- **The local lemma for independent random variables.** The event `A_j` says that the variables
`X_i`, `i ∈ S j`, take values in `E_j`. Two events are neighbors if they have a variable in
common. -/
theorem exists_forall_notMem_of_iIndepFun {I : Type*} [DecidableEq I] {β : I → Type*}
    [∀ i, MeasurableSpace (β i)] {X : ∀ i, Ω → β i} (hX : iIndepFun X μ)
    (hXm : ∀ i, Measurable (X i)) (S : J → Finset I) (E : ∀ j, Set (∀ i : S j, β i))
    (hE : ∀ j ∈ F, MeasurableSet (E j)) (hx0 : ∀ j ∈ F, 0 ≤ x j) (hx1 : ∀ j ∈ F, x j < 1)
    (hP : ∀ j ∈ F, μ.real {ω | (fun i : S j => X i ω) ∈ E j} ≤
      x j * ∏ i ∈ F with ¬ Disjoint (S i) (S j) ∧ i ≠ j, (1 - x i)) :
    ∃ ω, ∀ j ∈ F, (fun i : S j => X i ω) ∉ E j := by
  classical
  have hm : ∀ j ∈ F, MeasurableSet {ω | (fun i : S j => X i ω) ∈ E j} := fun j hj =>
    (Measurable.of_eval (f := fun ω (i : S j) => X i ω) fun i => hXm i) (hE j hj)
  refine exists_forall_notMem (μ := μ) (Γ := fun j => F.filter fun i => ¬ Disjoint (S i) (S j))
    (x := x) hm hx0 hx1 (fun j hj R hR hjR hdis => le_of_eq ?_) fun j hj => ?_
  · have hd : Disjoint (S j) (R.biUnion S) := by
      rw [disjoint_biUnion_right]
      intro i hi
      by_contra h
      exact disjoint_left.1 hdis hi (mem_filter.2 ⟨hR hi, fun h' => h h'.symm⟩)
    have h1 := hX.indepFun_finset (S j) (R.biUnion S) hd hXm
    have hsub : ∀ i ∈ R, ∀ k : S i, (k : I) ∈ R.biUnion S := fun i hi k =>
      mem_biUnion.2 ⟨i, hi, k.2⟩
    let B : Set (∀ k : ↥(R.biUnion S), β k) :=
      ⋂ i : R, {y | (fun k : S i => y ⟨k, hsub i i.2 k⟩) ∉ E i}
    have hB : MeasurableSet B := MeasurableSet.iInter fun i =>
      ((Measurable.of_eval (f := fun (y : ∀ k : ↥(R.biUnion S), β k) (k : S i) =>
        y ⟨k, hsub i i.2 k⟩) fun k => measurable_pi_apply _) (hE i (hR i.2))).compl
    have h2 := h1.measure_inter_preimage_eq_mul _ _ (hE j hj) hB
    have h3 : (fun ω (k : ↥(R.biUnion S)) => X k ω) ⁻¹' B =
        ⋂ i ∈ R, {ω | (fun k : S i => X k ω) ∈ E i}ᶜ := by
      ext ω
      simp only [B, Set.mem_preimage, Set.mem_iInter, Subtype.forall, Set.mem_compl_iff]
      rfl
    rw [h3] at h2
    exact (congrArg ENNReal.toReal h2).trans ENNReal.toReal_mul
  · refine (hP j hj).trans_eq ?_
    congr 1
    refine prod_congr (filter_congr fun i hi => ?_) fun _ _ => rfl
    simp [hi]

end Measure

/-! ### Finite products -/

section Count

variable {I J : Type*} [Fintype I] {T : I → Type*} [∀ i, Fintype (T i)]
  [DecidableEq I]

/-- In a finite product, properties that depend on disjoint sets of coordinates are
independent. -/
theorem card_filter_and_mul_card (p q : (∀ i, T i) → Prop) [DecidablePred p] [DecidablePred q]
    (S : Finset I) (hp : ∀ z z' : ∀ i, T i, (∀ i ∈ S, z i = z' i) → (p z ↔ p z'))
    (hq : ∀ z z' : ∀ i, T i, (∀ i ∉ S, z i = z' i) → (q z ↔ q z')) :
    #{z | p z ∧ q z} * Fintype.card (∀ i, T i) = #{z | p z} * #{z | q z} := by
  rw [← card_univ (α := ∀ i, T i), ← card_product, ← card_product]
  refine card_nbij' (fun a => (S.piecewise a.1 a.2, S.piecewise a.2 a.1))
    (fun a => (S.piecewise a.1 a.2, S.piecewise a.2 a.1)) ?_ ?_ ?_ ?_
  · rintro ⟨z, z'⟩ h
    simp only [coe_product, coe_filter, mem_univ, true_and, coe_univ, Set.mem_prod,
      Set.mem_ofPred_eq, Set.mem_univ, and_true] at h ⊢
    exact ⟨(hp _ _ fun i hi => by simp [hi]).2 h.1, (hq _ _ fun i hi => by simp [hi]).2 h.2⟩
  · rintro ⟨z, z'⟩ h
    simp only [coe_product, coe_filter, mem_univ, true_and, coe_univ, Set.mem_prod,
      Set.mem_ofPred_eq, Set.mem_univ, and_true] at h ⊢
    exact ⟨(hp _ _ fun i hi => by simp [hi]).2 h.1, (hq _ _ fun i hi => by simp [hi]).2 h.2⟩
  · rintro ⟨z, z'⟩ _
    ext i <;> by_cases hi : i ∈ S <;> simp [hi]
  · rintro ⟨z, z'⟩ _
    ext i <;> by_cases hi : i ∈ S <;> simp [hi]

variable [DecidableEq J] {x : J → ℝ} {F : Finset J}

/-- **The local lemma for finite products.** The property `bad j` of the points of a finite product
depends only on the coordinates in `S j`. If the proportion of the points with property `bad j` is
at most `x_j ∏ (1 - x_i)`, the product over the `i ≠ j` with `S i ∩ S j ≠ ∅`, then some point has
none of the properties. -/
theorem exists_forall_not_of_card_le [∀ i, Nonempty (T i)] (bad : J → (∀ i, T i) → Prop)
    [∀ j, DecidablePred (bad j)] (S : J → Finset I) (hS : ∀ j ∈ F, DependsOn (bad j) (S j : Set I))
    (hx0 : ∀ j ∈ F, 0 ≤ x j) (hx1 : ∀ j ∈ F, x j < 1)
    (hP : ∀ j ∈ F, (#{z | bad j z} : ℝ) ≤
      x j * (∏ i ∈ F with ¬ Disjoint (S i) (S j) ∧ i ≠ j, (1 - x i)) *
        Fintype.card (∀ i, T i)) :
    ∃ z, ∀ j ∈ F, ¬ bad j z := by
  classical
  let _ : MeasurableSpace (∀ i, T i) := ⊤
  have : DiscreteMeasurableSpace (∀ i, T i) := ⟨fun _ => trivial⟩
  have hc : (0 : ℝ) < Fintype.card (∀ i, T i) := by exact_mod_cast Fintype.card_pos
  have hμ : ∀ p : (∀ i, T i) → Prop, ∀ _ : DecidablePred p,
      (uniformOn (Set.univ : Set (∀ i, T i))).real {z | p z} =
        #{z | p z} / Fintype.card (∀ i, T i) := by
    intro p _
    have h1 : ({z | p z} : Set (∀ i, T i)) = (({z | p z} : Finset (∀ i, T i)) : Set _) := by
      ext; simp
    rw [measureReal_def, uniformOn_univ, h1, Measure.count_apply_finset, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (∀ i, T i))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  refine exists_forall_notMem (μ := uniformOn (Set.univ : Set (∀ i, T i)))
    (A := fun j => {z | bad j z})
    (Γ := fun j => F.filter fun i => ¬ Disjoint (S i) (S j)) (x := x)
    (fun _ _ => MeasurableSet.of_discrete) hx0 hx1 (fun j hj R hR hjR hdis => le_of_eq ?_)
    fun j hj => ?_
  · have h0 : (⋂ i ∈ R, ({z | bad i z} : Set (∀ i, T i))ᶜ) = {z | ∀ i ∈ R, ¬ bad i z} := by
      ext z; simp
    have h1 : ({z | bad j z} ∩ {z | ∀ i ∈ R, ¬ bad i z} : Set (∀ i, T i)) =
      {z | bad j z ∧ ∀ i ∈ R, ¬ bad i z} := rfl
    rw [h0, h1, hμ, hμ, hμ, div_mul_div_comm, div_eq_div_iff hc.ne' (mul_pos hc hc).ne']
    have h2 := card_filter_and_mul_card (bad j) (fun z => ∀ i ∈ R, ¬ bad i z) (S j)
      (fun z z' h => iff_of_eq (hS j hj fun i hi => h i hi)) fun z z' h => by
        refine forall₂_congr fun i hi => not_congr (iff_of_eq (hS i (hR hi) fun k hk => h k ?_))
        intro hk'
        refine disjoint_left.1 hdis hi (mem_filter.2 ⟨hR hi, fun hd => ?_⟩)
        exact disjoint_left.1 hd hk hk'
    have h3 : (#{z | bad j z ∧ ∀ i ∈ R, ¬ bad i z} : ℝ) * Fintype.card (∀ i, T i) =
      #{z | bad j z} * #{z | ∀ i ∈ R, ¬ bad i z} := by exact_mod_cast h2
    rw [← mul_assoc, h3]
  · rw [hμ, div_le_iff₀ hc]
    refine (hP j hj).trans_eq ?_
    congr 2
    refine prod_congr (filter_congr fun i hi => ?_) fun _ _ => rfl
    simp [hi]

omit [DecidableEq J] in
/-- `1 - ∑ a_i ≤ ∏ (1 - a_i)` for numbers `a_i ∈ [0, 1]`. -/
theorem one_sub_sum_le_prod_one_sub (R : Finset J) (a : J → ℝ) (h0 : ∀ i ∈ R, 0 ≤ a i)
    (h1 : ∀ i ∈ R, a i ≤ 1) : 1 - ∑ i ∈ R, a i ≤ ∏ i ∈ R, (1 - a i) := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | insert i R hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have h2 := ih (fun k hk => h0 k (mem_insert_of_mem hk)) fun k hk => h1 k (mem_insert_of_mem hk)
    have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 (h1 i (mem_insert_self _ _)))
    have h4 := mul_nonneg (h0 i (mem_insert_self _ _))
      (sum_nonneg fun k hk => h0 k (mem_insert_of_mem hk))
    linarith

/-- The local lemma for finite products when the bounds `P_i < 1/2` of the probabilities of the
neighbors of every event add up to at most `1/4`. -/
theorem exists_forall_not_of_sum_le [∀ i, Nonempty (T i)] (bad : J → (∀ i, T i) → Prop)
    [∀ j, DecidablePred (bad j)] (S : J → Finset I) (hS : ∀ j ∈ F, DependsOn (bad j) (S j : Set I))
    (P : J → ℝ) (hP0 : ∀ j ∈ F, 0 ≤ P j) (hP1 : ∀ j ∈ F, P j < 1 / 2)
    (hP : ∀ j ∈ F, (#{z | bad j z} : ℝ) ≤ P j * Fintype.card (∀ i, T i))
    (hsum : ∀ j ∈ F, ∑ i ∈ F with ¬ Disjoint (S i) (S j) ∧ i ≠ j, P i ≤ 1 / 4) :
    ∃ z, ∀ j ∈ F, ¬ bad j z := by
  refine exists_forall_not_of_card_le (x := fun j => 2 * P j) bad S hS
    (fun j hj => by linarith [hP0 j hj]) (fun j hj => by linarith [hP1 j hj]) fun j hj => ?_
  refine (hP j hj).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have h1 : 1 - ∑ i ∈ F with ¬ Disjoint (S i) (S j) ∧ i ≠ j, 2 * P i ≤
      ∏ i ∈ F with ¬ Disjoint (S i) (S j) ∧ i ≠ j, (1 - 2 * P i) :=
    one_sub_sum_le_prod_one_sub _ _ (fun i hi => by linarith [hP0 i (mem_filter.1 hi).1])
      fun i hi => by linarith [hP1 i (mem_filter.1 hi).1]
  rw [← mul_sum] at h1
  nlinarith [hsum j hj, hP0 j hj]

/-- The local lemma for finite products when every event depends on at most `D` coordinates and the
bounds `P_i` of the probabilities of the events that depend on one coordinate add up to at most
`1 / (4 D)`. -/
theorem exists_forall_not_of_card_mul_le [∀ i, Nonempty (T i)] (bad : J → (∀ i, T i) → Prop)
    [∀ j, DecidablePred (bad j)] (S : J → Finset I) (hS : ∀ j ∈ F, DependsOn (bad j) (S j : Set I))
    (P : J → ℝ) (hP0 : ∀ j ∈ F, 0 ≤ P j) (hP1 : ∀ j ∈ F, P j < 1 / 2)
    (hP : ∀ j ∈ F, (#{z | bad j z} : ℝ) ≤ P j * Fintype.card (∀ i, T i))
    (D : ℝ) (hD : ∀ j ∈ F, (#(S j) : ℝ) ≤ D)
    (hsum : ∀ u, D * ∑ i ∈ F with u ∈ S i, P i ≤ 1 / 4) :
    ∃ z, ∀ j ∈ F, ¬ bad j z := by
  refine exists_forall_not_of_sum_le bad S hS P hP0 hP1 hP fun j hj => ?_
  rcases (S j).eq_empty_or_nonempty with h0 | ⟨u₀, hu₀⟩
  · simp [h0]
  have hDpos : 0 < D := by
    refine lt_of_lt_of_le ?_ (hD j hj)
    exact_mod_cast card_pos.2 ⟨u₀, hu₀⟩
  calc ∑ i ∈ F with ¬ Disjoint (S i) (S j) ∧ i ≠ j, P i
      ≤ ∑ i ∈ F with ¬ Disjoint (S i) (S j) ∧ i ≠ j, ∑ u ∈ S j with u ∈ S i, P i := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hiF, hd, -⟩ := mem_filter.1 hi
        obtain ⟨u, hu, hu'⟩ := not_disjoint_iff.1 hd
        exact single_le_sum (f := fun _ => P i) (fun _ _ => hP0 i hiF) (mem_filter.2 ⟨hu', hu⟩)
    _ ≤ ∑ i ∈ F, ∑ u ∈ S j with u ∈ S i, P i :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ =>
          sum_nonneg fun _ _ => hP0 i hi
    _ = ∑ u ∈ S j, ∑ i ∈ F with u ∈ S i, P i := by
        simp only [sum_filter]
        exact sum_comm
    _ ≤ ∑ _u ∈ S j, 1 / (4 * D) := sum_le_sum fun u _ => by
        rw [le_div_iff₀ (by positivity)]
        linarith [hsum u]
    _ = #(S j) * (1 / (4 * D)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ D * (1 / (4 * D)) := mul_le_mul_of_nonneg_right (hD j hj) (by positivity)
    _ = 1 / 4 := by field_simp

end Count

end TopComb.LocalLemma
