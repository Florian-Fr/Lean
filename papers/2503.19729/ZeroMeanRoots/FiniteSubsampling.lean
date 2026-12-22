module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Finite subsampling

Theorem 1 of F. Piazzon, A. Sommariva and M. Vianello, *Carathéodory–Tchakaloff
subsampling*, arXiv:1611.02065. The node bound is the dimension of the test space
restricted to the sample. A zero moment vector admits the empty formula.
-/

@[expose] public section

noncomputable section

namespace ZeroMeanRoots

open Finset Module

variable {X E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem dependence_with_pos (s : Finset X) (p : X → E)
    (h : ¬LinearIndependent ℝ (fun i : s ↦ p i)) :
    ∃ c : X → ℝ, ∑ i ∈ s, c i • p i = 0 ∧ ∃ i ∈ s, 0 < c i := by
  classical
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨b, hb, i, hi⟩ := h
  let c (x : X) := if hx : x ∈ s then b ⟨x, hx⟩ else 0
  have he (j : s) : c j = b j := dite_eq_left j.property
  have hc : ∑ x ∈ s, c x • p x = 0 := by
    rw [sum_subtype s (fun _ ↦ Iff.rfl)]
    simpa only [he] using hb
  rcases hi.lt_or_gt with hneg | hpos
  · refine ⟨-c, ?_, i, i.property, ?_⟩
    · simp only [Pi.neg_apply, neg_smul, sum_neg_distrib, hc, neg_zero]
    · rw [Pi.neg_apply, he]
      exact neg_pos.mpr hneg
  · exact ⟨c, hc, i, i.property, (he i).symm ▸ hpos⟩

/-- A nonnegative linear combination in a finite-dimensional real vector space can be
expressed with positive coefficients on at most as many indices as the dimension. -/
theorem thin_positive_dependence [FiniteDimensional ℝ E] (p : X → E)
    (s : Finset X) (w : X → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ (t : Finset X) (v : X → ℝ), t ⊆ s ∧ t.card ≤ finrank ℝ E ∧ (∀ i ∈ t, 0 < v i) ∧
      ∑ i ∈ s, w i • p i = ∑ i ∈ t, v i • p i := by
  classical
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_cases hl : LinearIndependent ℝ (fun i : s ↦ p i)
    · refine ⟨s.filter (fun i ↦ 0 < w i), w, filter_subset _ _, ?_,
        fun i hi ↦ (mem_filter.mp hi).2, ?_⟩
      · exact (card_filter_le _ _).trans (by simpa using hl.fintype_card_le_finrank)
      · symm
        exact sum_subset (filter_subset _ _) fun i hi hni ↦ by
          have he := le_of_not_gt fun h ↦ hni (mem_filter.mpr ⟨hi, h⟩)
          rw [he.antisymm (hw i hi), zero_smul]
    obtain ⟨c, hc, j, hj, hjc⟩ := dependence_with_pos s p hl
    obtain ⟨a, ha, hmin⟩ := exists_min_image (s.filter (fun i ↦ 0 < c i))
      (fun i ↦ w i / c i) ⟨j, mem_filter.mpr ⟨hj, hjc⟩⟩
    obtain ⟨has, hac⟩ := mem_filter.mp ha
    let r := w a / c a
    have hr : 0 ≤ r := div_nonneg (hw a has) hac.le
    let u (i : X) := w i - r * c i
    have hu (i : X) (hi : i ∈ s) : 0 ≤ u i := by
      apply sub_nonneg.mpr
      by_cases hp : 0 < c i
      · exact (le_div_iff₀ hp).mp (hmin i (mem_filter.mpr ⟨hi, hp⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_gt hp)).trans (hw i hi)
    have hua : u a = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hac.ne').symm
    obtain ⟨t, v, ht, hcard, hv, he⟩ :=
      ih (s.erase a) (erase_ssubset has) u (fun i hi ↦ hu i (mem_of_mem_erase hi))
    refine ⟨t, v, ht.trans (erase_subset _ _), hcard, hv, ?_⟩
    rw [← he, sum_erase_eq_sub has, hua, zero_smul, sub_zero]
    simp only [u, sub_smul, mul_smul, sum_sub_distrib, ← Finset.smul_sum, hc, smul_zero, sub_zero]

/-- Restriction of the test space to the finite set of sample nodes. -/
def sampleRestriction (W : Submodule ℝ (X → ℝ)) (s : Finset X) : W →ₗ[ℝ] (s → ℝ) where
  toFun f i := f.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Theorem 1 of arXiv:1611.02065, allowing an empty formula for a zero moment vector.
The test space need only be finite dimensional after restriction to the sample. -/
theorem finite_subsampling (W : Submodule ℝ (X → ℝ)) (s : Finset X) (w : X → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ (t : Finset X) (v : X → ℝ), t ⊆ s ∧ t.card ≤ finrank ℝ (sampleRestriction W s).range ∧
      (∀ i ∈ t, 0 < v i) ∧ ∀ f ∈ W, ∑ i ∈ s, w i * f i = ∑ i ∈ t, v i * f i := by
  classical
  let R := sampleRestriction W s
  let p (x : X) : Dual ℝ R.range :=
    if hx : x ∈ s then (LinearMap.proj (⟨x, hx⟩ : s)).comp R.range.subtype else 0
  obtain ⟨t, v, ht, hcard, hv, he⟩ := thin_positive_dependence p s w hw
  rw [Subspace.dual_finrank_eq] at hcard
  refine ⟨t, v, ht, hcard, hv, fun f hf ↦ ?_⟩
  let g := R.rangeRestrict ⟨f, hf⟩
  have hval (x : X) (hx : x ∈ s) : p x g = f x := by
    dsimp only [p]
    rw [dite_eq_left hx]
    rfl
  have h := congrArg (fun u : Dual ℝ R.range ↦ u g) he
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
  calc
    _ = ∑ x ∈ s, w x * p x g := sum_congr rfl fun x hx ↦ by rw [hval x hx]
    _ = ∑ x ∈ t, v x * p x g := h
    _ = _ := sum_congr rfl fun x hx ↦ by rw [hval x (ht hx)]

/-- Theorem 1 of arXiv:1611.02065 with a nonempty output when some moment is nonzero. -/
theorem finite_subsampling_nonempty (W : Submodule ℝ (X → ℝ)) (s : Finset X) (w : X → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hne : ∃ f ∈ W, ∑ i ∈ s, w i * f i ≠ 0) :
    ∃ (t : Finset X) (v : X → ℝ), t ⊆ s ∧ t.Nonempty ∧
      t.card ≤ finrank ℝ (sampleRestriction W s).range ∧ (∀ i ∈ t, 0 < v i) ∧
      ∀ f ∈ W, ∑ i ∈ s, w i * f i = ∑ i ∈ t, v i * f i := by
  obtain ⟨t, v, ht, hcard, hv, he⟩ := finite_subsampling W s w hw
  refine ⟨t, v, ht, ?_, hcard, hv, he⟩
  obtain ⟨f, hf, h⟩ := hne
  exact nonempty_of_ne_empty fun heq ↦ h ((he f hf).trans (by rw [heq, sum_empty]))

/-- In Theorem 1 of arXiv:1611.02065, a positive sample on a nonempty set admits
mass-preserving subsampling if the test space contains the constants. -/
theorem finite_subsampling_of_one_mem (W : Submodule ℝ (X → ℝ)) (hone : (1 : X → ℝ) ∈ W)
    (s : Finset X) (hs : s.Nonempty) (w : X → ℝ) (hw : ∀ i ∈ s, 0 < w i) :
    ∃ (t : Finset X) (v : X → ℝ), t ⊆ s ∧ t.Nonempty ∧
      t.card ≤ finrank ℝ (sampleRestriction W s).range ∧ (∀ i ∈ t, 0 < v i) ∧
      ∑ i ∈ s, w i = ∑ i ∈ t, v i ∧
      ∀ f ∈ W, ∑ i ∈ s, w i * f i = ∑ i ∈ t, v i * f i := by
  have h : ∑ i ∈ s, w i * (1 : X → ℝ) i ≠ 0 := by simpa using (sum_pos hw hs).ne'
  obtain ⟨t, v, ht, hne, hcard, hv, he⟩ :=
    finite_subsampling_nonempty W s w (fun i hi ↦ (hw i hi).le) ⟨1, hone, h⟩
  exact ⟨t, v, ht, hne, hcard, hv, by simpa using he 1 hone, he⟩

/-- With two unit weights and test space spanned by the values −1 and 1, the moment
vector vanishes. No nonempty positive formula respects the dimension bound. -/
theorem zero_moment_subsampling_example :
    ∃ W : Submodule ℝ (Bool → ℝ),
      finrank ℝ (sampleRestriction W univ).range = 1 ∧ (∀ f ∈ W, ∑ i, f i = 0) ∧
      ¬∃ (t : Finset Bool) (v : Bool → ℝ), t.Nonempty ∧
        t.card ≤ finrank ℝ (sampleRestriction W univ).range ∧ (∀ i ∈ t, 0 < v i) ∧
        ∀ f ∈ W, ∑ i, f i = ∑ i ∈ t, v i * f i := by
  let g : Bool → ℝ := fun i ↦ if i then -1 else 1
  let W := Submodule.span ℝ ({g} : Set (Bool → ℝ))
  have hg : g ≠ 0 := fun h ↦ one_ne_zero (congrFun h false)
  have hinj : Function.Injective (sampleRestriction W univ) := by
    intro f f' h
    exact Subtype.ext (funext fun x ↦ congrFun h ⟨x, mem_univ _⟩)
  have hd : finrank ℝ (sampleRestriction W univ).range = 1 :=
    (LinearMap.finrank_range_of_inj hinj).trans (finrank_span_singleton hg)
  have hz (f : Bool → ℝ) (hf : f ∈ W) : ∑ i, f i = 0 := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hf
    simp [g]
  refine ⟨W, hd, hz, ?_⟩
  rintro ⟨t, v, ht, hc, hv, he⟩
  obtain ⟨i, rfl⟩ := card_eq_one.mp ((hc.trans_eq hd).antisymm (card_pos.mpr ht))
  have hmem : g ∈ W := Submodule.subset_span (Set.mem_singleton _)
  have heq := he g hmem
  rw [hz g hmem, sum_singleton] at heq
  exact mul_ne_zero (hv i (mem_singleton_self _)).ne' (by cases i <;> simp [g]) heq.symm

end ZeroMeanRoots
