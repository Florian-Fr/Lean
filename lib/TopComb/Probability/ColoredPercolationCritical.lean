module

public import TopComb.Probability.ColoredPercolationGraphs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The five-color deformation and its critical parameter

In Gladkov and Pak's five-color model, put `q = 4α`. First activate each edge
with probability `q`. Independently give the edges fair four-color labels,
replacing the label on each inactive edge with a diamond. Each of the three
open configurations is then a Bernoulli percolation of parameter `q / 2 = 2α`.

The shared activation mask introduces dependence. For example, membership of
one edge in both `ab` and `ac` has probability `α`, not `4α²`. Conditioning on
the mask recovers the four-color law. The bounds for that law give equivalence
of zero probabilities for the simultaneous event and the single event. This
yields the critical parameter identity without an independence assumption on
the three thinned configurations.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Classical

namespace TopComb.ColoredPercolation.Product

variable {ι : Type*}

private theorem zip_law {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : (ι → A) × (ι → B) => fun i => (p.1 i, p.2 i))
      ((Measure.infinitePi fun _ : ι => μ).prod (Measure.infinitePi fun _ : ι => ν))
      (Measure.infinitePi fun _ : ι => μ.prod ν) := by
  have hm : Measurable (fun p : (ι → A) × (ι → B) => fun i => (p.1 i, p.2 i)) := by fun_prop
  refine ⟨hm, ((Measure.isProjectiveLimit_infinitePi _).unique ?_).symm⟩
  intro s
  rw [Measure.map_map (by fun_prop) hm]
  have hu : MeasurePreserving s.restrict (Measure.infinitePi fun _ : ι => μ)
      (Measure.pi fun _ : s => μ) :=
    ⟨by fun_prop, Measure.infinitePi_map_restrict _⟩
  have hv : MeasurePreserving s.restrict (Measure.infinitePi fun _ : ι => ν)
      (Measure.pi fun _ : s => ν) :=
    ⟨by fun_prop, Measure.infinitePi_map_restrict _⟩
  have he := measurePreserving_arrowProdEquivProdArrow A B s (fun _ => μ) (fun _ => ν)
  exact ((he.symm _).comp (hu.prod hv)).map_eq

/-- Ordinary percolation at parameter `q`. -/
abbrev percolation (ι : Type*) (q : unitInterval) : Measure (ι → Bool) :=
  Measure.infinitePi fun _ => Ber(true, false, q)

/-- Activation probability `q` times the fair-bit probability. -/
def halfRate (q : unitInterval) : unitInterval :=
  ⟨(q : ℝ) / 2, by constructor <;> linarith [q.property.1, q.property.2]⟩

/-- The fair bit parameter. -/
def fair : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private theorem ber_true (q : unitInterval) : Ber(true, false, q).real {true} = q :=
  bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp)

private theorem and_law (q : unitInterval) :
    (Ber(true, false, q).prod Ber(true, false, fair)).map
      (fun p => p.1 && p.2) = Ber(true, false, halfRate q) := by
  let f (p : Bool × Bool) := p.1 && p.2
  have hf := measurable_of_finite f
  have hpre : f ⁻¹' {true} = ({true} : Set Bool) ×ˢ ({true} : Set Bool) := by
    ext p
    simp [f, Prod.ext_iff]
  have ht : ((Ber(true, false, q).prod Ber(true, false, fair)).map f).real {true} =
      Ber(true, false, halfRate q).real {true} := by
    rw [measureReal_def, Measure.map_apply hf (measurableSet_singleton _), hpre,
      ← measureReal_def, measureReal_prod_prod, ber_true, ber_true, ber_true]
    change (q : ℝ) * (1 / 2) = (q : ℝ) / 2
    ring
  change (Ber(true, false, q).prod Ber(true, false, fair)).map f = _
  apply Measure.ext_of_measureReal_singleton
  rintro (_ | _)
  · rw [show ({false} : Set Bool) = {true}ᶜ by ext b; cases b <;> simp,
      probReal_compl_eq_one_sub (measurableSet_singleton _),
      probReal_compl_eq_one_sub (measurableSet_singleton _), ht]
  · exact ht

/-- Open edges surviving the common activation mask. -/
def mask (m x : ι → Bool) (i : ι) := m i && x i

@[fun_prop] theorem measurable_mask :
    Measurable (fun p : (ι → Bool) × (ι → Bool) => mask p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  have he : Measurable (fun p : (ι → Bool) × (ι → Bool) => (p.1 i, p.2 i)) := by fun_prop
  exact (measurable_of_finite (fun b : Bool × Bool => b.1 && b.2)).comp he

/-- Each thinned color pair has the ordinary percolation law at rate `2α`. -/
theorem mask_law (q : unitInterval) :
    MeasurePreserving (fun p => mask p.1 p.2)
      ((percolation ι q).prod (half ι)) (percolation ι (halfRate q)) := by
  have h : MeasurePreserving (fun x : ι → Bool × Bool => fun i => (x i).1 && (x i).2)
      (Measure.infinitePi fun _ : ι => Ber(true, false, q).prod Ber(true, false, fair))
      (percolation ι (halfRate q)) := by
    have hm : Measurable (fun x : ι → Bool × Bool => fun i => (x i).1 && (x i).2) :=
      Measurable.of_eval fun i => (measurable_of_finite (fun b : Bool × Bool => b.1 && b.2)).comp
        (measurable_pi_apply i)
    refine ⟨hm, ?_⟩
    rw [Measure.infinitePi_map_pi _ (f := fun _ (p : Bool × Bool) => p.1 && p.2)
      (fun _ => measurable_of_finite _)]
    simp_rw [and_law]
  exact h.comp (zip_law _ _)

/-- The first bit activates the edge. If active, the second and third bits give
its ordinary four-color label. All inactive outcomes mean diamond. -/
abbrev maskedColors (ι : Type*) (q : unitInterval) := (percolation ι q).prod (colors ι)

/-- The law at one edge before merging all inactive outcomes. -/
def labelLaw (q : unitInterval) :=
  Ber(true, false, q).prod (Ber(true, false, fair).prod Ber(true, false, fair))

instance (q : unitInterval) : IsProbabilityMeasure (labelLaw q) := by
  unfold labelLaw
  infer_instance

/-- The activation and color triples are independent from edge to edge. -/
theorem label_law (q : unitInterval) :
    MeasurePreserving (fun p => fun i => (p.1 i, p.2.1 i, p.2.2 i))
      (maskedColors ι q) (Measure.infinitePi fun _ : ι => labelLaw q) :=
  (zip_law Ber(true, false, q) _).comp ((MeasurePreserving.id _).prod
    (zip_law Ber(true, false, fair) Ber(true, false, fair)))

/-- Each of the four active colors has probability `q / 4`. -/
theorem label_probability (q : unitInterval) (a b : Bool) :
    (labelLaw q).real {(true, a, b)} = (q : ℝ) / 4 := by
  have h (z : Bool) : Ber(true, false, fair).real {z} = 1 / 2 := by
    rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
    cases z <;> norm_num [fair]
  have he : ({(true, a, b)} : Set (Bool × Bool × Bool)) = {true} ×ˢ ({a} ×ˢ {b}) := by
    simp
  rw [he, labelLaw, measureReal_prod_prod, measureReal_prod_prod, ber_true, h, h]
  ring

/-- The merged diamond outcome has probability `1 - q`. -/
theorem diamond_probability (q : unitInterval) :
    (labelLaw q).real {p | p.1 = false} = 1 - (q : ℝ) := by
  have he : {p : Bool × Bool × Bool | p.1 = false} = Prod.fst ⁻¹' {true}ᶜ := by
    ext p
    simp
  rw [he, labelLaw, measurePreserving_fst.measureReal_preimage
    (measurableSet_singleton _).compl.nullMeasurableSet,
    probReal_compl_eq_one_sub (measurableSet_singleton _), ber_true]

/-- Simultaneous occurrence in the three thinned color pairs `ab, ac, ad`. -/
def maskedEvent (U : Set (ι → Bool)) :
    Set ((ι → Bool) × (ι → Bool) × (ι → Bool)) :=
  {p | (mask p.1 p.2.1 ∈ U ∧ mask p.1 p.2.2 ∈ U) ∧ mask p.1 (third true p.2) ∈ U}

theorem measurable_maskedEvent {U : Set (ι → Bool)} (h : MeasurableSet U) :
    MeasurableSet (maskedEvent U) := by
  have hm := h.preimage measurable_mask
  exact ((hm.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
    (hm.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).inter
    (hm.preimage (measurable_fst.prodMk ((measurable_third true).comp measurable_snd)))

private theorem joint_zero_iff [Countable ι] {U : Set (ι → Bool)} (h : MeasurableSet U)
    (hu : IsUpperSet U) :
    colors ι ((U ×ˢ U) ∩ third true ⁻¹' U) = 0 ↔ half ι U = 0 := by
  rw [← measureReal_eq_zero_iff, ← measureReal_eq_zero_iff]
  obtain ⟨h₁, h₂⟩ := cube_le_joint_le_square h hu
  change joint true U U U = 0 ↔ _
  constructor
  · intro he
    have hz := le_antisymm (h₁.trans_eq he) (pow_nonneg measureReal_nonneg _)
    exact eq_zero_of_pow_eq_zero hz
  · intro he
    rw [he, zero_pow (by decide : 2 ≠ 0)] at h₂
    exact le_antisymm h₂ measureReal_nonneg

/-- Conditioning on the active set proves equivalence of null events for every
measurable increasing property. No independence between thinned pairs is used. -/
theorem maskedEvent_zero_iff [Countable ι] {U : Set (ι → Bool)} (h : MeasurableSet U)
    (hu : IsUpperSet U) (q : unitInterval) :
    maskedColors ι q (maskedEvent U) = 0 ↔ percolation ι (halfRate q) U = 0 := by
  rw [maskedColors, Measure.measure_prod_null (measurable_maskedEvent h),
    ← (mask_law q).measure_preimage h.nullMeasurableSet,
    Measure.measure_prod_null (h.preimage measurable_mask)]
  have hs (m : ι → Bool) :
      colors ι (Prod.mk m ⁻¹' maskedEvent U) = 0 ↔ half ι (mask m ⁻¹' U) = 0 := by
    have hm : Measurable (mask m) :=
      measurable_mask.comp (measurable_const.prodMk measurable_id)
    have hm' : Monotone (mask m) := by
      intro x y hxy i
      cases hmi : m i <;> simp [mask, hmi, hxy i]
    exact joint_zero_iff (h.preimage hm) fun _ _ hxy => hu (hm' hxy)
  exact ⟨fun he => he.mono fun m h' => (hs m).mp h',
    fun he => he.mono fun m h' => (hs m).mpr h'⟩

/-- The ordinary critical probability, as the supremum of the zero-probability rates. -/
def critical (U : Set (ι → Bool)) : ℝ :=
  sSup {p : ℝ | ∃ q : unitInterval, p = q ∧ percolation ι q U = 0}

/-- The critical parameter in the paper's units `α = q / 4`. -/
def coloredCritical (U : Set (ι → Bool)) : ℝ :=
  sSup {a : ℝ | ∃ q : unitInterval, a = (q : ℝ) / 4 ∧ maskedColors ι q (maskedEvent U) = 0}

/-- Equality of the critical parameters whenever the ordinary threshold is at most one half. -/
theorem coloredCritical_eq [Countable ι] {U : Set (ι → Bool)} (hm : MeasurableSet U)
    (hu : IsUpperSet U) (hc : critical U ≤ 1 / 2) :
    coloredCritical U = critical U / 2 := by
  let S := {p : ℝ | ∃ q : unitInterval, p = q ∧ percolation ι q U = 0}
  let T := {a : ℝ | ∃ q : unitInterval, a = (q : ℝ) / 4 ∧ maskedColors ι q (maskedEvent U) = 0}
  have hb : BddAbove S := ⟨1, by rintro _ ⟨q, rfl, _⟩; exact q.property.2⟩
  have hd : BddAbove T := by
    refine ⟨1 / 4, ?_⟩
    rintro _ ⟨q, rfl, _⟩
    exact div_le_div_of_nonneg_right q.property.2 (by norm_num)
  have h₁ (a : ℝ) (ha : a ∈ T) : 2 * a ∈ S := by
    obtain ⟨q, rfl, hq⟩ := ha
    exact ⟨halfRate q, by change 2 * ((q : ℝ) / 4) = (q : ℝ) / 2; ring,
      (maskedEvent_zero_iff hm hu q).mp hq⟩
  have h₂ (p : ℝ) (hp : p ∈ S) : p / 2 ∈ T := by
    have hp' : p ≤ 1 / 2 := (le_csSup hb hp).trans hc
    obtain ⟨q, rfl, hq⟩ := hp
    let d : unitInterval := ⟨2 * (q : ℝ), by constructor <;> linarith [q.property.1]⟩
    have he : halfRate d = q := by
      ext
      change 2 * (q : ℝ) / 2 = (q : ℝ)
      ring
    refine ⟨d, ?_, (maskedEvent_zero_iff hm hu d).mpr (he.symm ▸ hq)⟩
    change (q : ℝ) / 2 = 2 * (q : ℝ) / 4
    ring
  change sSup T = sSup S / 2
  rcases S.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · have ht : T = ∅ := Set.eq_empty_of_forall_notMem fun a ha => by
      have := h₁ a ha
      simp [h] at this
    simp [ht, h, Real.sSup_empty]
  · refine le_antisymm (csSup_le ⟨_, h₂ p hp⟩ ?_) ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      (csSup_le ⟨p, hp⟩ ?_))
    · intro a ha
      linarith [le_csSup hb (h₁ a ha)]
    · intro a ha
      linarith [le_csSup hd (h₂ a ha)]

/-- The five-color critical parameter for simultaneous connection to infinity at a
vertex is half the ordinary critical probability, in the range of Gladkov and Pak. -/
theorem infiniteCluster_critical {V : Type*} [Countable V] (G : SimpleGraph V) (x : V)
    (hc : critical (infiniteCluster G x) ≤ 1 / 2) :
    coloredCritical (infiniteCluster G x) = critical (infiniteCluster G x) / 2 :=
  coloredCritical_eq (measurable_infiniteCluster G x) (infiniteCluster_upper G x) hc

end TopComb.ColoredPercolation.Product
