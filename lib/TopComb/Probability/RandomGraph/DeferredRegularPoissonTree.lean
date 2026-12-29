module

public import TopComb.Probability.RandomGraph.DeferredPoissonCoupling
public import TopComb.Probability.RandomGraph.PoissonPeeling
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Probability.Independence.Basic

@[expose] public section

/-!
# Finite regular Poisson witness trees

Independent Poisson offspring counts are attached to the deterministic addresses
of a capped regular tree. We prove the actual finite-depth witness probability
bound by the scalar peeling recursion, using the product distribution of the
disjoint subtrees.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped Classical ENNReal NNReal

namespace TopComb.RandomGraph

/-- Currying a finite product address array groups the independent coordinates
into independent blocks. -/
theorem poisson_address_curry_map {A B : Type*} [Fintype A] [Fintype B] (a : ℝ≥0) :
    (poissonAddressMeasure (A := A × B) a).map (Function.curry : (A × B → ℕ) → A → B → ℕ) =
      Measure.pi (fun _ : A => poissonAddressMeasure (A := B) a) := by
  apply Measure.ext_of_singleton
  intro z
  have hc : Measurable (Function.curry : (A × B → ℕ) → A → B → ℕ) :=
    (MeasurableEquiv.curry A B ℕ).measurable
  rw [Measure.map_apply hc (measurableSet_singleton z)]
  have he : (Function.curry : (A × B → ℕ) → A → B → ℕ) ⁻¹' {z} =
      {Function.uncurry z} := by
    ext w
    simp only [Set.mem_preimage,mem_singleton_iff]
    constructor
    · intro hz
      exact congrArg Function.uncurry hz
    · rintro rfl
      rfl
  rw [he,poissonAddressMeasure,Measure.pi_singleton,Measure.pi_singleton]
  simp only [poissonAddressMeasure,Measure.pi_singleton]
  rw [Fintype.prod_prod_type]
  rfl

/-- The probability that each block belongs to its specified event is the
product of the probabilities of the block events. -/
theorem poisson_address_block_rectangle {A B : Type*} [Fintype A] [Fintype B]
    (a : ℝ≥0) (S : A → Set (B → ℕ)) :
    (poissonAddressMeasure (A := A × B) a).real
        {w | ∀ i, (fun j => w (i,j)) ∈ S i} =
      ∏ i, (poissonAddressMeasure (A := B) a).real (S i) := by
  have he : {w : A × B → ℕ | ∀ i, (fun j => w (i,j)) ∈ S i} =
      (Function.curry : (A × B → ℕ) → A → B → ℕ) ⁻¹' Set.univ.pi S := by
    ext w
    simp only [mem_ofPred_eq,Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies]
    rfl
  have hc : Measurable (Function.curry : (A × B → ℕ) → A → B → ℕ) :=
    (MeasurableEquiv.curry A B ℕ).measurable
  rw [he,measureReal_def,← Measure.map_apply hc
    (MeasurableSet.univ_pi fun i => (Set.to_countable (S i)).measurableSet),
    poisson_address_curry_map,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

/-- Splitting the root from the array of descendant counts gives two actual
independent factors. -/
theorem poisson_address_option_map {B : Type*} [Fintype B] (a : ℝ≥0) :
    (poissonAddressMeasure (A := Option B) a).map
      (fun w => ((fun b : B => w (some b)),w none)) =
        (poissonAddressMeasure (A := B) a).prod (poissonMeasure a) := by
  let e := MeasurableEquiv.piOptionEquivProd (fun _ : Option B => ℕ)
  have hm := Measure.pi_map_piOptionEquivProd (fun _ : Option B => poissonMeasure a)
  change (poissonAddressMeasure (A := Option B) a).map e = _
  unfold poissonAddressMeasure
  rw [← hm,Measure.map_map e.measurable e.symm.measurable]
  change ((poissonAddressMeasure (A := B) a).prod (poissonMeasure a)).map
    (e ∘ e.symm) = _
  rw [e.self_comp_symm,Measure.map_id]
  rfl

/-- A deterministic collection of all possible node addresses through the
specified depth, with at most N groups and d children per group. -/
def RegularPoissonAddress (N d : ℕ) : ℕ → Type
  | 0 => PEmpty
  | t+1 => Option (Fin N × (Fin d × RegularPoissonAddress N d t))

instance regularPoissonAddressFintype (N d t : ℕ) : Fintype (RegularPoissonAddress N d t) := by
  induction t with
  | zero =>
    change Fintype PEmpty
    infer_instance
  | succ t ih =>
    change Fintype (Option (Fin N × (Fin d × RegularPoissonAddress N d t)))
    infer_instance

/-- The actual witness event on a finite deterministic address tree. At
each node at least one present group has all its d children surviving. -/
def regularPoissonSurvives (N d : ℕ) : (t : ℕ) →
    (RegularPoissonAddress N d t → ℕ) → Prop
  | 0,_ => True
  | t+1,w => ∃ i : Fin N, i.val < w none ∧
      ∀ j : Fin d, regularPoissonSurvives N d t (fun b => w (some (i,(j,b))))

/-- The witness event is increasing in all the address counts. -/
theorem regularPoissonSurvives_mono (N d t : ℕ)
    {w z : RegularPoissonAddress N d t → ℕ} (h : w ≤ z)
    (hw : regularPoissonSurvives N d t w) : regularPoissonSurvives N d t z := by
  induction t with
  | zero => trivial
  | succ t ih =>
    obtain ⟨i,hi,hchild⟩ := hw
    refine ⟨i,hi.trans_le (h none),fun j => ?_⟩
    exact ih (fun b => h (some (i,(j,b)))) (hchild j)

/-- Actual finite-depth witness probability. -/
def regularPoissonProb (a : ℝ≥0) (N d t : ℕ) : ℝ :=
  (poissonAddressMeasure (A := RegularPoissonAddress N d t) a).real
    {w | regularPoissonSurvives N d t w}

theorem regularPoissonProb_nonneg (a : ℝ≥0) (N d t : ℕ) :
    0 ≤ regularPoissonProb a N d t := measureReal_nonneg

theorem regularPoissonProb_le_one (a : ℝ≥0) (N d t : ℕ) :
    regularPoissonProb a N d t ≤ 1 := by
  unfold regularPoissonProb
  have h := measureReal_mono (μ := poissonAddressMeasure (A := RegularPoissonAddress N d t) a)
    (subset_univ {w | regularPoissonSurvives N d t w}) (measure_ne_top _ _)
  simpa [measureReal_def] using h

@[simp]
theorem regularPoissonProb_zero (a : ℝ≥0) (N d : ℕ) : regularPoissonProb a N d 0 = 1 := by
  simp [regularPoissonProb,regularPoissonSurvives,measureReal_def]

/-- Probability that all d independently addressed children survive. -/
theorem real_regular_group_success (a : ℝ≥0) (N d t : ℕ) :
    (poissonAddressMeasure (A := Fin d × RegularPoissonAddress N d t) a).real
      {w | ∀ j : Fin d, regularPoissonSurvives N d t (fun b => w (j,b))} =
        regularPoissonProb a N d t ^ d := by
  change (poissonAddressMeasure (A := Fin d × RegularPoissonAddress N d t) a).real
    {w | ∀ j : Fin d, (fun b => w (j,b)) ∈ {v | regularPoissonSurvives N d t v}} = _
  rw [poisson_address_block_rectangle a (fun _ : Fin d => {w | regularPoissonSurvives N d t w})]
  simp [regularPoissonProb]

/-- Descendant arrays on which every eligible group fails, given the
root count k. -/
def regularFailureAtCount (N d t k : ℕ) :
    Set (Fin N × (Fin d × RegularPoissonAddress N d t) → ℕ) :=
  {w | ∀ i : Fin N, i.val < k →
    ¬ (∀ j : Fin d, regularPoissonSurvives N d t (fun b => w (i,(j,b))))}

/-- Exactly the eligible subset of groups has size min(k,N). -/
theorem card_eligible_groups (N k : ℕ) :
    ((Finset.univ : Finset (Fin N)).filter fun i => i.val < k).card = min N k := by
  let S := (Finset.univ : Finset (Fin N)).filter fun i => i.val < k
  let e : S ≃ Fin (min N k) :=
    { toFun := fun i => ⟨i.val.val,lt_min i.val.isLt (Finset.mem_filter.1 i.2).2⟩
      invFun := fun j => ⟨⟨j.val,j.isLt.trans_le (min_le_left _ _)⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _,j.isLt.trans_le (min_le_right _ _)⟩⟩
      left_inv := fun i => Subtype.ext (Fin.ext rfl)
      right_inv := fun j => Fin.ext rfl }
  change S.card = min N k
  rw [← Fintype.card_coe,Fintype.card_congr e,Fintype.card_fin]

/-- Given k root offspring, the failure probability is exactly the product
over the min(k,N) independent eligible groups. -/
theorem real_regular_failure_at_count (a : ℝ≥0) (N d t k : ℕ) :
    (poissonAddressMeasure
      (A := Fin N × (Fin d × RegularPoissonAddress N d t)) a).real
      (regularFailureAtCount N d t k) =
      (1 - regularPoissonProb a N d t ^ d) ^ min N k := by
  let G : Set (Fin d × RegularPoissonAddress N d t → ℕ) :=
    {w | ∀ j : Fin d, regularPoissonSurvives N d t (fun b => w (j,b))}
  let S : Fin N → Set (Fin d × RegularPoissonAddress N d t → ℕ) :=
    fun i => if i.val < k then Gᶜ else univ
  have he : regularFailureAtCount N d t k =
      {w | ∀ i : Fin N, (fun j => w (i,j)) ∈ S i} := by
    ext w
    change (∀ i : Fin N, i.val < k →
      ¬ (∀ j : Fin d, regularPoissonSurvives N d t (fun b => w (i,(j,b))))) ↔ _
    constructor
    · intro h i
      by_cases hi : i.val < k
      · simpa [S,G,hi] using h i hi
      · simp [S,hi]
    · intro h i hi
      simpa [S,G,hi] using h i
  rw [he,poisson_address_block_rectangle a S]
  have hg : (poissonAddressMeasure (A := Fin d × RegularPoissonAddress N d t) a).real Gᶜ =
      1 - regularPoissonProb a N d t ^ d := by
    rw [measureReal_compl (Set.to_countable G).measurableSet,real_regular_group_success]
    simp [measureReal_def]
  have hs (i : Fin N) : (poissonAddressMeasure (A := Fin d × RegularPoissonAddress N d t) a).real (S i) =
      if i.val < k then 1 - regularPoissonProb a N d t ^ d else 1 := by
    by_cases hi : i.val < k
    · simp [S,hi,hg]
    · simp [S,hi,measureReal_def]
  simp_rw [hs]
  rw [Finset.prod_ite]
  simp [card_eligible_groups]

/-- The actual failure probability after a root count k is at least the
uncapped failure weight, because a cap can only remove eligible groups. -/
theorem uncapped_failure_weight_le (a : ℝ≥0) (N d t k : ℕ) :
    (1 - regularPoissonProb a N d t ^ d) ^ k ≤
      (poissonAddressMeasure
        (A := Fin N × (Fin d × RegularPoissonAddress N d t)) a).real
        (regularFailureAtCount N d t k) := by
  rw [real_regular_failure_at_count]
  have hq0 := regularPoissonProb_nonneg a N d t
  have hq1 := regularPoissonProb_le_one a N d t
  have hqpow : regularPoissonProb a N d t ^ d ≤ 1 :=
    pow_le_one₀ hq0 hq1
  exact pow_le_pow_of_le_one (sub_nonneg.mpr hqpow)
    (sub_le_self _ (pow_nonneg hq0 _)) (min_le_right _ _)

/-- Splitting the actual root and descendant coordinates and integrating the
lower bound on failure proves the one-step peeling inequality. -/
theorem regularPoissonProb_succ_le (a : ℝ≥0) (N d t : ℕ) :
    regularPoissonProb a N d (t+1) ≤
      peelingStep d (a : ℝ) (regularPoissonProb a N d t) := by
  let B := Fin N × (Fin d × RegularPoissonAddress N d t)
  let ν := poissonAddressMeasure (A := B) a
  let μ := poissonMeasure a
  let D : Set ((B → ℕ) × ℕ) := {z | z.1 ∈ regularFailureAtCount N d t z.2}
  let C : Set (RegularPoissonAddress N d (t+1) → ℕ) :=
    {w | regularPoissonSurvives N d (t+1) w}
  have hsplit : Cᶜ = (fun (w : RegularPoissonAddress N d (t+1) → ℕ) =>
      ((fun b : B => w (some b)),w none)) ⁻¹' D := by
    ext w
    change (¬ ∃ i : Fin N, i.val < w none ∧ ∀ j : Fin d,
      regularPoissonSurvives N d t (fun b => w (some (i,(j,b))))) ↔
      (∀ i : Fin N, i.val < w none →
      ¬ ∀ j : Fin d, regularPoissonSurvives N d t (fun b => w (some (i,(j,b)))))
    push Not
    rfl
  have hmeas : MeasurableSet D := (Set.to_countable D).measurableSet
  have hmap : (poissonAddressMeasure (A := RegularPoissonAddress N d (t+1)) a) Cᶜ =
      (ν.prod μ) D := by
    rw [hsplit]
    have hc : Measurable (fun (w : RegularPoissonAddress N d (t+1) → ℕ) =>
      ((fun b : B => w (some b)),w none)) :=
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option B => ℕ)).measurable
    rw [← Measure.map_apply hc hmeas]
    have h := poisson_address_option_map (B := B) a
    exact congrArg (fun M : Measure ((B → ℕ) × ℕ) => M D) h
  have hprod : (ν.prod μ) D = ∫⁻ k : ℕ, ν (regularFailureAtCount N d t k) ∂μ := by
    rw [Measure.prod_apply_symm hmeas]
    congr
  let q := regularPoissonProb a N d t
  have hq0 : 0 ≤ q := regularPoissonProb_nonneg a N d t
  have hq1 : q ≤ 1 := regularPoissonProb_le_one a N d t
  have hpow0 : 0 ≤ q ^ d := pow_nonneg hq0 _
  have hpow1 : q ^ d ≤ 1 := pow_le_one₀ hq0 hq1
  have hfi : Integrable (fun k : ℕ => (1 - q ^ d) ^ k) μ := by
    apply Integrable.of_bound (Measurable.aestronglyMeasurable (measurable_of_countable _)) 1
    exact ae_of_all _ fun k => by
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hpow1) _)]
      exact pow_le_one₀ (sub_nonneg.mpr hpow1) (sub_le_self _ hpow0)
  have hmi : ENNReal.ofReal (Real.exp (-((a : ℝ) * q ^ d))) ≤ (ν.prod μ) D := by
    rw [hprod,← integral_poisson_no_success a (q ^ d),
      ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun k =>
        pow_nonneg (sub_nonneg.mpr hpow1) k)]
    apply lintegral_mono
    intro k
    have h := uncapped_failure_weight_le a N d t k
    exact (ENNReal.ofReal_le_ofReal h).trans (by
      rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)])
  have hfail := ENNReal.toReal_mono (measure_ne_top (ν.prod μ) D) hmi
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,← hmap,← measureReal_def,
    measureReal_compl (Set.to_countable C).measurableSet] at hfail
  have h1 : (poissonAddressMeasure (A := RegularPoissonAddress N d (t+1)) a).real univ = 1 := by
    simp [measureReal_def]
  rw [h1] at hfail
  change Real.exp (-((a : ℝ) * q ^ d)) ≤ 1 - regularPoissonProb a N d (t+1) at hfail
  unfold peelingStep
  linarith

/-- The actual finite-tree probability is bounded by the uncapped Poisson
peeling recursion at every depth. -/
theorem regularPoissonProb_le_peeling (a : ℝ≥0) (N d t : ℕ) :
    regularPoissonProb a N d t ≤ peelingProb d (a : ℝ) t := by
  induction t with
  | zero => simp [peelingProb]
  | succ t ih =>
    rw [peelingProb_succ]
    refine (regularPoissonProb_succ_le a N d t).trans ?_
    unfold peelingStep
    apply sub_le_sub_left
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (regularPoissonProb_nonneg a N d t) ih _) a.coe_nonneg)

/-- Any injectively indexed subarray of the independent Poisson address array
is again the actual independent Poisson product law. -/
theorem poisson_address_restrict_map {A B : Type*} [Fintype A] [Fintype B]
    (a : ℝ≥0) (e : B ↪ A) :
    (poissonAddressMeasure (A := A) a).map (fun w b => w (e b)) =
      poissonAddressMeasure (A := B) a := by
  have hi : iIndepFun (fun (i : A) (w : A → ℕ) => w i)
      (poissonAddressMeasure (A := A) a) := by
    exact iIndepFun_pi (X := fun _ : A => id) (fun _ => aemeasurable_id)
  have he : iIndepFun (fun (b : B) (w : A → ℕ) => w (e b))
      (poissonAddressMeasure (A := A) a) := iIndepFun.precomp e.injective hi
  rw [he.map_fun_eq_pi_map (fun b => (measurable_pi_apply (e b)).aemeasurable)]
  unfold poissonAddressMeasure
  congr 1
  funext b
  exact (measurePreserving_eval (fun _ : A => poissonMeasure a) (e b)).map_eq

/-- The probability of survival on any deterministic embedded regular
subtree is the same as on a fresh tree. -/
theorem real_regular_survival_subarray {A : Type*} [Fintype A]
    (a : ℝ≥0) (N d t : ℕ) (e : RegularPoissonAddress N d t ↪ A) :
    (poissonAddressMeasure (A := A) a).real
        {w | regularPoissonSurvives N d t (fun b => w (e b))} =
      regularPoissonProb a N d t := by
  let U : Set (RegularPoissonAddress N d t → ℕ) := {z | regularPoissonSurvives N d t z}
  let f : (A → ℕ) → RegularPoissonAddress N d t → ℕ := fun w b => w (e b)
  change (poissonAddressMeasure (A := A) a).real (f ⁻¹' U) = _
  simp only [measureReal_def]
  have hf : Measurable f := Measurable.of_eval fun b => measurable_pi_apply (e b)
  rw [← Measure.map_apply hf (Set.to_countable U).measurableSet,
    poisson_address_restrict_map a e]
  rfl

/-- A child group's ridge address is an injective copy of the subtree addresses. -/
def regularChildEmbedding (N d t : ℕ) (i : Fin N) (j : Fin d) :
    RegularPoissonAddress N d t ↪ RegularPoissonAddress N d (t+1) where
  toFun b := some (i,(j,b))
  inj' := by
    intro x y h
    exact congrArg (fun z : Fin N × (Fin d × RegularPoissonAddress N d t) =>
      z.2.2) (Option.some.inj h)

/-- Union bound over any deterministic finite collection of possible
embedded subtrees. The subtrees may overlap; no independence between
different roots is assumed. The factor is the number of candidate roots. -/
theorem real_any_regular_survival_le {A R : Type*} [Fintype A] [Fintype R]
    (a : ℝ≥0) (N d t : ℕ) (e : R → RegularPoissonAddress N d t ↪ A) :
    (poissonAddressMeasure (A := A) a).real
        {w | ∃ r : R, regularPoissonSurvives N d t (fun b => w (e r b))} ≤
      (Fintype.card R : ℝ) * peelingProb d (a : ℝ) t := by
  let S : R → Set (A → ℕ) := fun r =>
    {w | regularPoissonSurvives N d t (fun b => w (e r b))}
  have he : {w | ∃ r : R, regularPoissonSurvives N d t (fun b => w (e r b))} =
      ⋃ r, S r := by
    ext w
    simp [S]
  rw [he]
  calc
    _ ≤ ∑ r, (poissonAddressMeasure (A := A) a).real (S r) :=
      measureReal_iUnion_fintype_le S
    _ ≤ ∑ _r : R, peelingProb d (a : ℝ) t := by
      apply Finset.sum_le_sum
      intro r _
      rw [show (poissonAddressMeasure (A := A) a).real (S r) =
          regularPoissonProb a N d t from real_regular_survival_subarray a N d t (e r)]
      exact regularPoissonProb_le_peeling a N d t
    _ = _ := by simp

/-- Doubly exponential survival bound on all designated deterministic subtrees,
apart from the number of candidate roots. -/
theorem real_any_regular_survival_double_exponential {A R : Type*}
    [Fintype A] [Fintype R] (a : ℝ≥0) (N d : ℕ)
    (hd : 2 ≤ d) (ha : (a : ℝ) < peelingThreshold d) :
    ∃ L : ℕ, ∀ t : ℕ, ∀ e : R → RegularPoissonAddress N d (L + t) ↪ A,
      (poissonAddressMeasure (A := A) a).real
          {w | ∃ r : R, regularPoissonSurvives N d (L + t) (fun b => w (e r b))} ≤
        (Fintype.card R : ℝ) * (1/2 : ℝ) ^ (d ^ t) := by
  obtain ⟨L,hL⟩ := peelingProb_double_exponential_of_lt_threshold hd a.coe_nonneg ha
  refine ⟨L,fun t e => ?_⟩
  exact (real_any_regular_survival_le a N d (L+t) e).trans
    (mul_le_mul_of_nonneg_left (hL t) (Nat.cast_nonneg _))

/-- The number of deterministic addresses in the complete capped tree. -/
@[simp]
theorem card_regularPoissonAddress_zero (N d : ℕ) :
    Fintype.card (RegularPoissonAddress N d 0) = 0 := by rfl

@[simp]
theorem card_regularPoissonAddress_succ (N d t : ℕ) :
    Fintype.card (RegularPoissonAddress N d (t+1)) =
      1 + N*d*Fintype.card (RegularPoissonAddress N d t) := by
  change Fintype.card (Option (Fin N × (Fin d × RegularPoissonAddress N d t))) = _
  simp [mul_assoc,add_comm]

theorem card_regularPoissonAddress_le (N d t : ℕ) :
    Fintype.card (RegularPoissonAddress N d t) ≤ (N*d+1)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [card_regularPoissonAddress_succ,pow_succ]
    have hpos : 1 ≤ (N*d+1)^t := one_le_pow₀ (by omega)
    calc
      _ ≤ 1 + N*d*((N*d+1)^t) := Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _
      _ ≤ _ := by nlinarith

/-- Embedding the deterministic subtree below a prescribed sequence of
group-and-child choices. The first letter specifies the child of the root. -/
def regularDescendantEmbedding (N d t : ℕ) :
    (r : ℕ) → (Fin r → Fin N × Fin d) →
      RegularPoissonAddress N d t ↪ RegularPoissonAddress N d (t+r)
  | 0,_ => Function.Embedding.refl _
  | r+1,p => (regularDescendantEmbedding N d t r (fun j => p j.succ)).trans
      (regularChildEmbedding N d (t+r) (p 0).1 (p 0).2)

namespace AdaptiveCountTree

variable {Ω A α R : Type*} [MeasurableSpace Ω] [Countable Ω]
variable [MeasurableSingletonClass Ω] [Fintype A] [DecidableEq A] [Fintype R]

/-- The full adaptive-to-regular-tree witness bound. The only deterministic
interface hypothesis is that any selected exploration leaf whose offspring
counts are dominated by an address array forces a regular survival witness
in some specified injectively embedded subtree. All probabilistic comparison,
including the joint adaptive law and the independent tree calculation, is
proved by the preceding lemmas. -/
theorem real_event_le_regular_poisson_peeling (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : ℝ≥0) (N d t : ℕ) (E : Set Ω) (hE : μ.real E ≠ 0)
    (P : AdaptiveCountTree Ω A α) (S : Finset A) (hS : P.FreshAddresses S)
    (hP : PoissonBounded μ a N E P) (W : Set P.Path)
    (e : R → RegularPoissonAddress N d t ↪ A)
    (hw : ∀ leaf ∈ W, ∀ w : A → ℕ, PathDominated w P leaf →
      ∃ r : R, regularPoissonSurvives N d t (fun b => w (e r b))) :
    μ.real {x | x ∈ E ∧ P.actualPath x ∈ W} ≤
      μ.real E * ((Fintype.card R : ℝ) * peelingProb d (a : ℝ) t) := by
  let U : Set (A → ℕ) := {w | ∃ r : R, regularPoissonSurvives N d t (fun b => w (e r b))}
  have hu (x y : A → ℕ) (hxy : x ≤ y) (hx : x ∈ U) : y ∈ U := by
    obtain ⟨r,hr⟩ := hx
    exact ⟨r,regularPoissonSurvives_mono N d t (fun b => hxy (e r b)) hr⟩
  have h := real_event_le_poisson_address μ a N E hE P S hS hP W U hw hu
  exact h.trans (mul_le_mul_of_nonneg_left (real_any_regular_survival_le a N d t e)
    measureReal_nonneg)

end AdaptiveCountTree

end TopComb.RandomGraph
