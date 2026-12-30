module

public import TopComb.Probability.ColoredPercolationProduct
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Tactic.NormNum

/-!
# Colored percolation on countably many coordinates

Theorem 1 of Gladkov and Pak for measurable monotone events on a countable
product. The events need not be decided by finite witnesses. We approximate
an event and its complement from within by compact sets, separate these compact
sets by a monotone cylinder, and pass to almost sure limits of indicators.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal Classical Topology

namespace TopComb.ColoredPercolation.Product

variable {ι : Type*}

/-- Probability of a triple intersection for the three color pairs.
Use `false` for the pairs `ab, ac, bc` and `true` for `ab, ac, ad`. -/
def joint (c : Bool) (U V W : Set (ι → Bool)) : ℝ :=
  (colors ι).real ((U ×ˢ V) ∩ third c ⁻¹' W)

section Approximation

private theorem compact_exhaustion [Countable ι] {U : Set (ι → Bool)} (hu : MeasurableSet U) :
    ∃ K : ℕ → Set (ι → Bool), (∀ n, K n ⊆ U) ∧ (∀ n, IsCompact (K n)) ∧
      ∀ᵐ x ∂half ι, x ∈ U → ∀ᶠ n in atTop, x ∈ K n := by
  have h (n : ℕ) := hu.exists_isCompact_sdiff_lt (measure_ne_top (half ι) U)
    (pow_ne_zero n (by norm_num : (1 : ℝ≥0∞) / 2 ≠ 0))
  choose F hF hFc hm using h
  have ha : ∀ᵐ x ∂half ι, x ∈ U → ∃ n, x ∈ F n := by
    rw [ae_iff]
    refine nonpos_iff_eq_zero.mp (ge_of_tendsto'
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1 : ℝ≥0∞) / 2 < 1)) ?_)
    intro n
    refine (measure_mono ?_).trans (hm n).le
    intro x hx
    exact ⟨of_not_not (fun hn => hx fun h => (hn h).elim), fun hn => hx fun _ => ⟨n, hn⟩⟩
  refine ⟨fun n => ⋃ i ∈ range n, F i, fun n => Set.iUnion₂_subset fun i _ => hF i,
    fun n => (range n).isCompact_biUnion fun i _ => hFc i, ?_⟩
  filter_upwards [ha] with x hx
  intro hu'
  obtain ⟨i, hi⟩ := hx hu'
  filter_upwards [eventually_gt_atTop i] with n hn
  exact Set.mem_iUnion₂.mpr ⟨i, mem_range.mpr hn, hi⟩

/-- A single direction of monotonicity on the Boolean coordinates. -/
private def Preserved (r : Bool → Bool → Prop) (U : Set (ι → Bool)) : Prop :=
  ∀ ⦃x y⦄, (∀ i, r (x i) (y i)) → x ∈ U → y ∈ U

variable [DecidableEq ι]

private def FinPreserved (r : Bool → Bool → Prop) (A : Set (Finset ι)) : Prop :=
  ∀ ⦃X Y⦄, (∀ i, r (decide (i ∈ X)) (decide (i ∈ Y))) → X ∈ A → Y ∈ A

private theorem separate {r : Bool → Bool → Prop} [IsPreorder Bool r]
    {U K L : Set (ι → Bool)} (hu : Preserved r U)
    (hk : K ⊆ U) (hl : L ⊆ Uᶜ) (hk' : IsCompact K) (hl' : IsCompact L) :
    ∃ s : Finset ι, ∃ A : Set (Finset ι), FinPreserved r A ∧
      ∀ t : Finset ι, s ⊆ t → K ⊆ cut t ⁻¹' A ∧ L ⊆ (cut t ⁻¹' A)ᶜ := by
  let D (i : ι) := {p : (ι → Bool) × (ι → Bool) | ¬ r (p.1 i) (p.2 i)}
  have hD (i : ι) : IsOpen (D i) :=
    (isOpen_discrete {b : Bool × Bool | ¬ r b.1 b.2}).preimage
      (show Continuous (fun p : (ι → Bool) × (ι → Bool) => (p.1 i, p.2 i)) by fun_prop)
  have hcover : K ×ˢ L ⊆ ⋃ i, D i := by
    intro p hp
    by_contra h
    exact (hl hp.2) (hu (fun i => of_not_not fun hn => h (Set.mem_iUnion.mpr ⟨i, hn⟩))
      (hk hp.1))
  obtain ⟨s, hs⟩ := (hk'.prod hl').elim_finite_subcover D hD hcover
  refine ⟨s, {X | ∃ x ∈ K, ∀ i ∈ s, r (x i) (decide (i ∈ X))}, ?_, ?_⟩
  · rintro X Y h ⟨x, hx, h'⟩
    exact ⟨x, hx, fun i hi => trans_of r (h' i hi) (h i)⟩
  · intro t ht
    have hcut (x : ι → Bool) (i : ι) (hi : i ∈ s) : decide (i ∈ cut t x) = x i := by
      simp [ht hi]
    constructor
    · exact fun x hx => ⟨x, hx, fun i hi => by rw [hcut x i hi]; exact refl_of r _⟩
    · rintro y hy ⟨x, hx, h⟩
      obtain ⟨i, hi, hn⟩ := Set.mem_iUnion₂.mp (hs (show (x, y) ∈ K ×ˢ L from ⟨hx, hy⟩))
      exact hn (by simpa only [hcut y i hi] using h i hi)

private theorem approximate [Countable ι] {r : Bool → Bool → Prop} [IsPreorder Bool r]
    {U : Set (ι → Bool)} (hm : MeasurableSet U) (hu : Preserved r U) :
    ∃ s : ℕ → Finset ι, ∃ A : ℕ → Set (Finset ι), (∀ n, FinPreserved r (A n)) ∧
      ∀ t : ℕ → Finset ι, (∀ n, s n ⊆ t n) →
        ∀ᵐ x ∂half ι, ∀ᶠ n in atTop, x ∈ cut (t n) ⁻¹' A n ↔ x ∈ U := by
  obtain ⟨K, hk, hkc, hka⟩ := compact_exhaustion hm
  obtain ⟨L, hl, hlc, hla⟩ := compact_exhaustion hm.compl
  choose s A hm' hs using fun n => separate hu (hk n) (hl n) (hkc n) (hlc n)
  refine ⟨s, A, hm', fun t ht => ?_⟩
  filter_upwards [hka, hla] with x h₁ h₂
  by_cases hx : x ∈ U
  · filter_upwards [h₁ hx] with n hn
    exact iff_of_true ((hs n _ (ht n)).1 hn) hx
  · filter_upwards [h₂ hx] with n hn
    exact iff_of_false ((hs n _ (ht n)).2 hn) hx

end Approximation

private theorem prob_limit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {U : Set α} {A : ℕ → Set α} (hu : MeasurableSet U)
    (ha : ∀ n, MeasurableSet (A n)) (h : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ A n ↔ x ∈ U) :
    Tendsto (fun n => μ.real (A n)) atTop (𝓝 (μ.real U)) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hu ha h)

private theorem joint_limit (c : Bool) {U V W : Set (ι → Bool)} {A B C : ℕ → Set (ι → Bool)}
    (hu : MeasurableSet U) (hv : MeasurableSet V) (hw : MeasurableSet W)
    (ha : ∀ n, MeasurableSet (A n)) (hb : ∀ n, MeasurableSet (B n))
    (hc : ∀ n, MeasurableSet (C n))
    (h₁ : ∀ᵐ x ∂half ι, ∀ᶠ n in atTop, x ∈ A n ↔ x ∈ U)
    (h₂ : ∀ᵐ x ∂half ι, ∀ᶠ n in atTop, x ∈ B n ↔ x ∈ V)
    (h₃ : ∀ᵐ x ∂half ι, ∀ᶠ n in atTop, x ∈ C n ↔ x ∈ W) :
    Tendsto (fun n => joint c (A n) (B n) (C n)) atTop (𝓝 (joint c U V W)) := by
  unfold joint
  refine prob_limit ((hu.prod hv).inter (hw.preimage (measurable_third c)))
    (fun n => ((ha n).prod (hb n)).inter ((hc n).preimage (measurable_third c))) ?_
  filter_upwards [(measurePreserving_fst (ν := half ι)).quasiMeasurePreserving.ae h₁,
    (measurePreserving_snd (μ := half ι)).quasiMeasurePreserving.ae h₂,
    (measurePreserving_third c).quasiMeasurePreserving.ae h₃] with p hp hq hr
  filter_upwards [hp, hq, hr] with n hn hn' hn''
  exact and_congr (and_congr hn hn') hn''

section Transfer

variable [DecidableEq ι]

private theorem joint_cut_false (s : Finset ι) (A B C : Set (Finset ι)) :
    joint false (cut s ⁻¹' A) (cut s ⁻¹' B) (cut s ⁻¹' C) =
      colorProb s (ab A ∩ ac B ∩ bc C) := by
  rw [joint, ← colors_cut]
  congr 1
  ext p
  change (_ ∧ cut s (third false p) ∈ C) ↔ (_ ∧ _)
  rw [cut_third_false]
  rfl

private theorem joint_cut_true (s : Finset ι) (A B C : Set (Finset ι)) :
    joint true (cut s ⁻¹' A) (cut s ⁻¹' B) (cut s ⁻¹' C) =
      colorProb s (ab A ∩ ac B ∩ ad s C) := by
  rw [joint, ← colors_cut]
  congr 1
  ext p
  change (_ ∧ cut s (third true p) ∈ C) ↔ (_ ∧ _)
  rw [cut_third_true]
  rfl

/-- Transfer both finite inequalities in a fixed direction to measurable monotone events. -/
private theorem transfer [Countable ι] {r : Bool → Bool → Prop} [IsPreorder Bool r]
    {U V W : Set (ι → Bool)} (hu : MeasurableSet U) (hv : MeasurableSet V) (hw : MeasurableSet W)
    (hu' : Preserved r U) (hv' : Preserved r V) (hw' : Preserved r W)
    (R : ℝ → ℝ → Prop) (hR : IsClosed {p : ℝ × ℝ | R p.1 p.2})
    (hf : ∀ (s : Finset ι) (A B C : Set (Finset ι)), FinPreserved r A → FinPreserved r B →
      FinPreserved r C →
      R (colorProb s (ab A ∩ ac B ∩ bc C)) (halfProb s A * halfProb s B * halfProb s C) ∧
      R (halfProb s A * halfProb s B * halfProb s C) (colorProb s (ab A ∩ ac B ∩ ad s C))) :
    R (joint false U V W) ((half ι).real U * (half ι).real V * (half ι).real W) ∧
    R ((half ι).real U * (half ι).real V * (half ι).real W) (joint true U V W) := by
  obtain ⟨a, A, ha, h₁⟩ := approximate hu hu'
  obtain ⟨b, B, hb, h₂⟩ := approximate hv hv'
  obtain ⟨c, C, hc, h₃⟩ := approximate hw hw'
  let s (n : ℕ) := a n ∪ b n ∪ c n
  have h₁' := h₁ s fun _ => subset_union_left.trans subset_union_left
  have h₂' := h₂ s fun _ => subset_union_right.trans subset_union_left
  have h₃' := h₃ s fun _ => subset_union_right
  have hm₁ (n : ℕ) := measurable_cut (s n) (A n)
  have hm₂ (n : ℕ) := measurable_cut (s n) (B n)
  have hm₃ (n : ℕ) := measurable_cut (s n) (C n)
  have hp := ((prob_limit hu hm₁ h₁').mul (prob_limit hv hm₂ h₂')).mul (prob_limit hw hm₃ h₃')
  have hj (d : Bool) := joint_limit d hu hv hw hm₁ hm₂ hm₃ h₁' h₂' h₃'
  simp_rw [half_cut] at hp
  have hneg := hj false
  have hpos := hj true
  simp_rw [joint_cut_false] at hneg
  simp_rw [joint_cut_true] at hpos
  have h (n : ℕ) := hf (s n) (A n) (B n) (C n) (ha n) (hb n) (hc n)
  exact ⟨hR.mem_of_tendsto (hneg.prodMk_nhds hp) (Eventually.of_forall fun n => (h n).1),
    hR.mem_of_tendsto (hp.prodMk_nhds hpos) (Eventually.of_forall fun n => (h n).2)⟩

private theorem decide_mono {X Y : Finset ι} (h : X ⊆ Y) (i : ι) :
    decide (i ∈ X) ≤ decide (i ∈ Y) :=
  Bool.le_iff_imp.mpr fun hi => decide_eq_true (h (of_decide_eq_true hi))

end Transfer

variable [Countable ι] {U V W : Set (ι → Bool)}

/-- Gladkov and Pak, Theorem 1, inequalities (3) and (4) on a countable edge set. -/
theorem upward (hu : MeasurableSet U) (hv : MeasurableSet V) (hw : MeasurableSet W)
    (hu' : IsUpperSet U) (hv' : IsUpperSet V) (hw' : IsUpperSet W) :
    joint false U V W ≤ (half ι).real U * (half ι).real V * (half ι).real W ∧
    (half ι).real U * (half ι).real V * (half ι).real W ≤ joint true U V W := by
  refine transfer (r := (· ≤ ·)) hu hv hw hu' hv' hw' (· ≤ ·)
    (isClosed_le continuous_fst continuous_snd) ?_
  intro s A B C ha hb hc
  have h {T : Set (Finset ι)} (ht : FinPreserved (· ≤ ·) T) : IsUpperSet T :=
    fun _ _ hxy => ht (decide_mono hxy)
  simpa only [prob_ab, prob_ac, prob_bc, prob_ad] using
    ColoredPercolation.upward s (h ha) (h hb) (h hc)

/-- The reversed inequalities in Theorem 1 for decreasing measurable events. -/
theorem downward (hu : MeasurableSet U) (hv : MeasurableSet V) (hw : MeasurableSet W)
    (hu' : IsLowerSet U) (hv' : IsLowerSet V) (hw' : IsLowerSet W) :
    (half ι).real U * (half ι).real V * (half ι).real W ≤ joint false U V W ∧
    joint true U V W ≤ (half ι).real U * (half ι).real V * (half ι).real W := by
  have : IsPreorder Bool (· ≥ ·) := {
    refl _ := le_rfl
    trans _ _ _ h h' := le_trans h' h }
  refine transfer (r := (· ≥ ·)) hu hv hw (fun _ _ h => hu' h)
    (fun _ _ h => hv' h) (fun _ _ h => hw' h) (· ≥ ·)
    (isClosed_le continuous_snd continuous_fst) ?_
  intro s A B C ha hb hc
  have h {T : Set (Finset ι)} (ht : FinPreserved (· ≥ ·) T) : IsLowerSet T :=
    fun _ _ hxy => ht (decide_mono hxy)
  simpa only [prob_ab, prob_ac, prob_bc, prob_ad] using
    ColoredPercolation.downward s (h ha) (h hb) (h hc)

/-- For a single increasing event the positive triple probability is between the
cube and the square of its half-percolation probability. -/
theorem cube_le_joint_le_square (hu : MeasurableSet U) (hu' : IsUpperSet U) :
    (half ι).real U ^ 3 ≤ joint true U U U ∧ joint true U U U ≤ (half ι).real U ^ 2 := by
  constructor
  · simpa only [pow_succ, pow_zero, one_mul] using (upward hu hu hu hu' hu' hu').2
  · rw [joint, sq, ← measureReal_prod_prod]
    exact measureReal_mono Set.inter_subset_left

end TopComb.ColoredPercolation.Product
