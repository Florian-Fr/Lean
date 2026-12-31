import RandomThresholds.Sprinkling

/-! # Exact distribution of two independent graph rounds -/

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory SimpleGraph Filter Topology
open scoped BigOperators Classical
namespace RandomThresholds

/-- A probability distribution on a finite partially ordered space is
determined by its principal lower set probabilities. -/
theorem probability_ext_of_Iic {α : Type*} [Finite α] [PartialOrder α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ a, μ.real (Set.Iic a) = ν.real (Set.Iic a)) : μ = ν := by
  apply ext_iff_measureReal_singleton.mpr
  intro a
  exact (wellFounded_lt (α := α)).induction (C := fun x => μ.real {x} = ν.real {x}) a (fun x ih => by
    have he : Set.Iic x = Set.Iio x ∪ {x} := by
      ext y
      simp only [Set.mem_Iic,Set.mem_union,Set.mem_Iio,Set.mem_singleton_iff]
      exact le_iff_lt_or_eq
    have hd : Disjoint (Set.Iio x) ({x} : Set α) := by
      rw [Set.disjoint_singleton_right]
      simp
    have hio : μ.real (Set.Iio x) = ν.real (Set.Iio x) := by
      let := Fintype.ofFinite α
      let F := Finset.univ.filter fun y : α => y < x
      have hF : Set.Iio x = ⋃ y ∈ F, ({y} : Set α) := by
        ext y
        simp [F]
      have hdis : (↑F : Set α).PairwiseDisjoint (fun y => ({y} : Set α)) := by
        intro y hy z hz hne
        exact Set.disjoint_singleton.mpr hne
      rw [hF, measureReal_biUnion_finset hdis (fun _ _ => MeasurableSet.singleton _) (fun _ _ => measure_ne_top _ _),
        measureReal_biUnion_finset hdis (fun _ _ => MeasurableSet.singleton _) (fun _ _ => measure_ne_top _ _)]
      exact sum_congr rfl (fun y hy => ih y (mem_filter.mp hy).2)
    have hh := h x
    rw [he, measureReal_union hd (MeasurableSet.singleton _) (measure_ne_top _ _) (measure_ne_top _ _),
      measureReal_union hd (MeasurableSet.singleton _) (measure_ne_top _ _) (measure_ne_top _ _), hio] at hh
    linarith)

/-- Probability of the event that a random graph is a subgraph of H. -/
theorem graphLaw_Iic {n : ℕ} (p : unitInterval) (H : SimpleGraph (Fin n)) :
    (flagGraphLaw n p).real (Set.Iic H) =
      (1-(p : ℝ)) ^ (Finset.univ.filter (fun e : Sym2 (Fin n) =>
        ¬ e.IsDiag ∧ e ∉ H.edgeSet)).card := by
  let B := Finset.univ.filter (fun e : Sym2 (Fin n) => ¬ e.IsDiag ∧ e ∉ H.edgeSet)
  have hB : ∀ e ∈ B, ¬ e.IsDiag := fun e he => (mem_filter.mp he).2.1
  have hE : Set.Iic H = graphSignedEvent ∅ B := by
    ext G
    simp only [Set.mem_Iic,graphSignedEvent,Set.mem_ofPred_eq,notMem_empty,
      IsEmpty.forall_iff,implies_true,true_and]
    constructor
    · intro h e he hGe
      exact (mem_filter.mp he).2.2 (edgeSet_mono h hGe)
    · intro h
      apply edgeSet_subset_edgeSet.mp
      intro e he
      by_contra hn
      exact h e (mem_filter.mpr ⟨mem_univ _,not_isDiag_of_mem_edgeSet G he,hn⟩) he
  rw [hE, graphSignedEvent_probability p ∅ B (by simp) hB (by simp)]
  simp [B]

/-- Parameter of the union of independent Bernoulli layers. -/
def unionParam (p q : unitInterval) : unitInterval :=
  ⟨1-(1-(p : ℝ))*(1-(q : ℝ)), by
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr p.2.2) (sub_nonneg.mpr q.2.2),
      mul_le_mul (sub_le_self 1 p.2.1) (sub_le_self 1 q.2.1) (sub_nonneg.mpr q.2.2) (by norm_num : (0:ℝ) ≤ 1)]⟩

/-- The union of two independent samples really has the binomial law with
the union parameter: this is a measure equality, not just a domination. -/
theorem independent_graph_union_law (n : ℕ) (p q : unitInterval) :
    ((flagGraphLaw n p).prod (flagGraphLaw n q)).map
      (fun z => z.1 ⊔ z.2) = flagGraphLaw n (unionParam p q) := by
  let μ := (flagGraphLaw n p).prod (flagGraphLaw n q)
  let f : SimpleGraph (Fin n) × SimpleGraph (Fin n) → SimpleGraph (Fin n) := fun z => z.1 ⊔ z.2
  have hf : Measurable f := measurable_of_finite _
  let : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  apply probability_ext_of_Iic
  intro H
  have he : f ⁻¹' Set.Iic H = Set.Iic H ×ˢ Set.Iic H := by
    ext z
    simp [f, Prod.le_def]
  change (μ.map f).real (Set.Iic H) = _
  rw [measureReal_def, Measure.map_apply hf (Set.toFinite _).measurableSet, he, ← measureReal_def]
  change ((flagGraphLaw n p).prod (flagGraphLaw n q)).real _ = _
  rw [measureReal_prod_prod _ _, graphLaw_Iic, graphLaw_Iic, graphLaw_Iic, ← mul_pow]
  congr 1
  simp [unionParam]

theorem unionParam_val (p q : unitInterval) :
    (unionParam p q : ℝ) = (p : ℝ)+(q : ℝ)-(p : ℝ)*(q : ℝ) := by
  change 1-(1-(p : ℝ))*(1-(q : ℝ)) = _
  ring

/-- Residual probability making the independent union have parameter r. -/
def residualParam (p r : unitInterval) (hpr : (p : ℝ) ≤ (r : ℝ)) (hp : (p : ℝ) < 1) :
    unitInterval := ⟨((r : ℝ)-(p : ℝ))/(1-(p : ℝ)), by
  constructor
  · exact div_nonneg (sub_nonneg.mpr hpr) (sub_nonneg.mpr hp.le)
  · exact (div_le_iff₀ (sub_pos.mpr hp)).mpr (by linarith [r.2.2])⟩

theorem union_residualParam (p r : unitInterval) (hpr : (p : ℝ) ≤ (r : ℝ))
    (hp : (p : ℝ) < 1) : unionParam p (residualParam p r hpr hp) = r := by
  apply Subtype.ext
  rw [unionParam_val]
  change (p : ℝ)+((r : ℝ)-(p : ℝ))/(1-(p : ℝ))-
    (p : ℝ)*(((r : ℝ)-(p : ℝ))/(1-(p : ℝ))) = (r : ℝ)
  field_simp [ne_of_gt (sub_pos.mpr hp)]
  ring

/-- A monotone graph event can only gain probability after an independent
sprinkle. -/
theorem graphLaw_increasing_event {n : ℕ} (p r : unitInterval)
    (hpr : (p : ℝ) ≤ (r : ℝ)) (E : Set (SimpleGraph (Fin n)))
    (hE : ∀ G H, G ∈ E → G ≤ H → H ∈ E) :
    (flagGraphLaw n p).real E ≤ (flagGraphLaw n r).real E := by
  by_cases hp : (p : ℝ) = 1
  · have hEq : p = r := Subtype.ext (by linarith [r.2.2])
    rw [hEq]
  · have hp' : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 hp
    let q := residualParam p r hpr hp'
    let μ := (flagGraphLaw n p).prod (flagGraphLaw n q)
    let f : SimpleGraph (Fin n) × SimpleGraph (Fin n) → SimpleGraph (Fin n) := fun z => z.1 ⊔ z.2
    have hf : Measurable f := measurable_of_finite _
    have heq : μ.map f = flagGraphLaw n r := by
      change ((flagGraphLaw n p).prod (flagGraphLaw n q)).map _ = _
      rw [independent_graph_union_law, union_residualParam]
    have hincl : E ×ˢ (Set.univ : Set (SimpleGraph (Fin n))) ⊆ f ⁻¹' E := by
      intro z hz
      exact hE z.1 (f z) hz.1 le_sup_left
    have hb := measureReal_mono (μ := μ) hincl
    change ((flagGraphLaw n p).prod (flagGraphLaw n q)).real _ ≤ μ.real _ at hb
    rw [measureReal_prod_prod _ _] at hb
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] at hb
    rw [← Measure.map_apply hf (Set.toFinite E).measurableSet, heq] at hb
    exact hb

end RandomThresholds
