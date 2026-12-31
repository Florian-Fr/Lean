import RandomThresholds.LMClosureStages
import RandomThresholds.SprinkleCoupling
open Finset MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
namespace RandomThresholds.LMClosureCoupling
open LMClosureTests

/-- Principal lower set probability for the actual independent-face model.
    Faces not of size three are absent almost surely. -/
theorem lmLaw_Iic {n : ℕ} (p : unitInterval) (H : Set (Finset (Fin n))) :
    (lmLaw n p).real (Set.Iic H) =
      (1-(p:ℝ))^((triangleRoots n).filter (fun t => t∉H)).card := by
  let B := (triangleRoots n).filter fun t => t∉H
  have he : {Y : Set (Finset (Fin n)) | Y∈Set.Iic H ∧
      Y⊆{t | t.card=3}} = {Y | (∀ t∈B,t∉Y) ∧ Y⊆{t | t.card=3}} := by
    ext Y
    simp only [Set.mem_ofPred_eq,Set.mem_Iic]
    constructor
    · intro h
      exact ⟨fun t ht hY => (mem_filter.mp ht).2 (h.1 hY),h.2⟩
    · intro h
      refine ⟨fun t ht => ?_,h.2⟩
      by_contra hn
      exact h.1 t (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,h.2 ht⟩,hn⟩) ht
  have hEq : (lmLaw n p).real (Set.Iic H) =
      (lmLaw n p).real {Y | ∀ t∈B,t∉Y} := by
    change (setBernoulli {t : Finset (Fin n) | t.card=3} p).real _=
      (setBernoulli {t : Finset (Fin n) | t.card=3} p).real _
    rw [measureReal_def,measureReal_def]
    rw [setBernoulli_apply_eq_apply_subsets _ _ (Set.Iic H),
      setBernoulli_apply_eq_apply_subsets _ _ {Y | ∀ t∈B,t∉Y}]
    exact congrArg (fun S => (setBernoulli {t : Finset (Fin n) | t.card=3} p S).toReal) he
  rw [hEq]
  change (lmLaw n p).real {Y | ∀ t∈B,t∉Y} = (1-(p:ℝ))^B.card
  exact lm_absence_exact p B (fun t ht => by
    have ht' : t ∈ triangleRoots n := (mem_filter.mp ht).1
    exact (mem_powersetCard.mp ht').2)

theorem independent_lm_union_law (n : ℕ) (p q : unitInterval) :
    ((lmLaw n p).prod (lmLaw n q)).map
      (fun z => z.1 ∪ z.2)=lmLaw n (unionParam p q) := by
  let μ := (lmLaw n p).prod (lmLaw n q)
  let f : Set (Finset (Fin n)) × Set (Finset (Fin n)) → Set (Finset (Fin n)) :=
    fun z => z.1∪z.2
  have hf : Measurable f := measurable_of_finite _
  let : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  apply probability_ext_of_Iic
  intro H
  have he : f ⁻¹' Set.Iic H=Set.Iic H ×ˢ Set.Iic H := by
    ext z
    simp [f,Set.union_subset_iff,Prod.le_def]
  change (μ.map f).real (Set.Iic H)=_
  rw [measureReal_def,Measure.map_apply hf (Set.toFinite _).measurableSet,he,← measureReal_def]
  change ((lmLaw n p).prod (lmLaw n q)).real _=_
  rw [measureReal_prod_prod _ _,lmLaw_Iic,lmLaw_Iic,lmLaw_Iic,←mul_pow]
  congr 1
  simp [unionParam]

/-- One-stage transfer for adaptive prior samples, paying only previous failure
    probability and a uniform conditional fresh-stage failure bound. -/
theorem lm_union_failure_bound (n : ℕ) (p q : unitInterval)
    (Bad NewBad : Set (Set (Finset (Fin n)))) {b : ℝ} (hb : 0≤b)
    (h : ∀ Y∉Bad,(lmLaw n q).real {Z | Y∪Z∈NewBad}≤b) :
    (lmLaw n (unionParam p q)).real NewBad ≤ (lmLaw n p).real Bad+b := by
  rw [←independent_lm_union_law n p q]
  rw [measureReal_def,Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
    ←measureReal_def]
  exact product_section_probability_le_except (lmLaw n p) (lmLaw n q) Bad
    (Set.toFinite _).measurableSet _ (Set.toFinite _).measurableSet hb h

end RandomThresholds.LMClosureCoupling
