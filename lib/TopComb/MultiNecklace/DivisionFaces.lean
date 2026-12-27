module

public import TopComb.MultiNecklace.ConfigurationSpace
public import Mathlib.Topology.Order.Lattice

/-!
# The product of simplices as a cone over a union of facets

Let `F i` be a nonempty set of vertices of the simplex `Δ_{m i}`, for every `i`. The set
`facetUnion F` of the divisions `t` with `t i a = 0` for some `i` and some `a ∈ F i` is a union of
facets of the product of simplices `∏ i, Δ_{m i}`. The product is the cone over `facetUnion F` whose
apex `facetCenter F` is the barycenter of the face `∏ i, F i`. The gauge of this cone is
`facetGauge F`: it is positively homogeneous (`facetGauge_smul`), takes values in `[0, 1]` on the
product, vanishes only at the apex (`eq_zero_of_facetGauge_eq_zero`), and is `1` exactly on
`facetUnion F` (`facetGauge_eq_one_iff`).

These sets are the intersections of a cell with the preceding ones in the shelling of the
configuration space `Ω(m; G)` of arXiv:math/0610800.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb.MultiNecklace

variable {ι : Type*} {m : ι → ℕ} (F : ∀ i, Finset (Fin (m i + 1)))

/-- The union of the facets `t i a = 0`, for `a ∈ F i`, of the product of simplices
`∏ i, Δ_{m i}`. -/
def facetUnion : Set (∀ i, Fin (m i + 1) → ℝ) :=
  {t | t ∈ divisions m ∧ ∃ i, ∃ a ∈ F i, t i a = 0}

/-- The barycenter of the face `∏ i, F i` of the product of simplices. -/
def facetCenter (i : ι) (a : Fin (m i + 1)) : ℝ :=
  if a ∈ F i then ((F i).card : ℝ)⁻¹ else 0

variable {F}

theorem card_mul_facetCenter {i : ι} {a : Fin (m i + 1)} (ha : a ∈ F i) :
    ((F i).card : ℝ) * facetCenter F i a = 1 := by
  have h : ((F i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem ha)
  rw [facetCenter, ite_eq_left ha, mul_inv_cancel₀ h]

theorem facetCenter_of_notMem {i : ι} {a : Fin (m i + 1)} (ha : a ∉ F i) :
    facetCenter F i a = 0 :=
  ite_eq_right ha

theorem sum_facetCenter {i : ι} (hF : (F i).Nonempty) : ∑ a ∈ F i, facetCenter F i a = 1 := by
  have h : ((F i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hF.card_pos.ne'
  unfold facetCenter
  rw [Finset.sum_congr rfl fun a ha => ite_eq_left ha, Finset.sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ h]

theorem sum_facetCenter_univ {i : ι} (hF : (F i).Nonempty) : ∑ a, facetCenter F i a = 1 := by
  rw [← sum_facetCenter hF]
  exact (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => facetCenter_of_notMem ha).symm

theorem facetCenter_mem (hF : ∀ i, (F i).Nonempty) : facetCenter F ∈ divisions m := by
  refine fun i => ⟨fun a => ?_, sum_facetCenter_univ (hF i)⟩
  unfold facetCenter
  split_ifs <;> positivity

/-- The sum of the coordinates of `u` over `F i` is at most `0` if `facetCenter F + u` is a
division. -/
theorem sum_le_zero {u : ∀ i, Fin (m i + 1) → ℝ} (hF : ∀ i, (F i).Nonempty)
    (hu : facetCenter F + u ∈ divisions m) (i : ι) : ∑ a ∈ F i, u i a ≤ 0 := by
  have h1 : ∑ a ∈ F i, (facetCenter F i a + u i a) ≤ ∑ a, (facetCenter F i a + u i a) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => (hu i).1 a
  have h2 : ∑ a, (facetCenter F i a + u i a) = 1 := (hu i).2
  rw [h2, Finset.sum_add_distrib, sum_facetCenter (hF i)] at h1
  linarith

theorem sum_eq_zero_of_mem {u : ∀ i, Fin (m i + 1) → ℝ} (hF : ∀ i, (F i).Nonempty)
    (hu : facetCenter F + u ∈ divisions m) (i : ι) : ∑ a, u i a = 0 := by
  have h1 : ∑ a, (facetCenter F i a + u i a) = 1 := (hu i).2
  rwa [Finset.sum_add_distrib, sum_facetCenter_univ (hF i), add_eq_left] at h1

/-! ### The gauge -/

section Gauge

variable [Fintype ι]

theorem sigma_nonempty [Nonempty ι] (hF : ∀ i, (F i).Nonempty) :
    (Finset.univ.sigma F).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨a, ha⟩ := hF i
  exact ⟨⟨i, a⟩, by simp [ha]⟩

variable (F) in
/-- The gauge of the product of simplices as a cone with apex `facetCenter F`: the largest of the
numbers `-|F i| * u i a`, for `a ∈ F i`. -/
def facetGauge (h : (Finset.univ.sigma F).Nonempty) (u : ∀ i, Fin (m i + 1) → ℝ) : ℝ :=
  (Finset.univ.sigma F).sup' h fun x => -((F x.1).card : ℝ) * u x.1 x.2

variable {h : (Finset.univ.sigma F).Nonempty} {u : ∀ i, Fin (m i + 1) → ℝ}

theorem facetGauge_le_iff {r : ℝ} :
    facetGauge F h u ≤ r ↔ ∀ i, ∀ a ∈ F i, -((F i).card : ℝ) * u i a ≤ r := by
  simp only [facetGauge, Finset.sup'_le_iff, Sigma.forall, Finset.mem_sigma, Finset.mem_univ,
    true_and]

theorem le_facetGauge {i : ι} {a : Fin (m i + 1)} (ha : a ∈ F i) :
    -((F i).card : ℝ) * u i a ≤ facetGauge F h u :=
  facetGauge_le_iff.1 le_rfl i a ha

variable (h u) in
theorem exists_facetGauge_eq : ∃ i, ∃ a ∈ F i, facetGauge F h u = -((F i).card : ℝ) * u i a := by
  obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup' h fun x => -((F x.1).card : ℝ) * u x.1 x.2
  exact ⟨x.1, x.2, (Finset.mem_sigma.1 hx).2, he⟩

variable (h) in
theorem continuous_facetGauge : Continuous (facetGauge F h) := by
  refine Continuous.finset_sup'_apply h fun x _ => continuous_const.mul ?_
  exact (continuous_apply x.2).comp (continuous_apply x.1)

theorem facetGauge_smul {c : ℝ} (hc : 0 ≤ c) (u : ∀ i, Fin (m i + 1) → ℝ) :
    facetGauge F h (c • u) = c * facetGauge F h u := by
  have he (i : ι) (a : Fin (m i + 1)) :
      -((F i).card : ℝ) * (c • u) i a = c * (-((F i).card : ℝ) * u i a) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  refine le_antisymm (facetGauge_le_iff.2 fun i a ha => ?_) ?_
  · rw [he]
    exact mul_le_mul_of_nonneg_left (le_facetGauge ha) hc
  · obtain ⟨i, a, ha, hu⟩ := exists_facetGauge_eq h u
    rw [hu, ← he]
    exact le_facetGauge ha

theorem facetGauge_nonneg_of_sum_le (hF : ∀ i, (F i).Nonempty) {i : ι}
    (hu : ∑ a ∈ F i, u i a ≤ 0) : 0 ≤ facetGauge F h u := by
  obtain ⟨a, ha, hle⟩ : ∃ a ∈ F i, u i a ≤ 0 := by
    by_contra! hlt
    exact absurd (Finset.sum_pos hlt (hF i)) hu.not_gt
  refine le_trans ?_ (le_facetGauge ha)
  have : (0 : ℝ) ≤ (F i).card := Nat.cast_nonneg _
  nlinarith

theorem apply_eq_zero_of_facetGauge_eq_zero {i : ι} (hu : ∑ a ∈ F i, u i a ≤ 0)
    (h0 : facetGauge F h u = 0) {a : Fin (m i + 1)} (ha : a ∈ F i) : u i a = 0 := by
  have hpos : ∀ a ∈ F i, 0 ≤ u i a := fun a ha => by
    have h1 := le_facetGauge (h := h) (u := u) ha
    have h2 : (0 : ℝ) < (F i).card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, ha⟩)
    rw [h0] at h1
    by_contra! h3
    nlinarith
  exact (Finset.sum_eq_zero_iff_of_nonneg hpos).1 (hu.antisymm (Finset.sum_nonneg hpos)) a ha

theorem facetGauge_nonneg [Nonempty ι] (hF : ∀ i, (F i).Nonempty)
    (hu : facetCenter F + u ∈ divisions m) : 0 ≤ facetGauge F h u :=
  facetGauge_nonneg_of_sum_le hF (sum_le_zero hF hu (Classical.arbitrary ι))

theorem facetGauge_le_one (hu : facetCenter F + u ∈ divisions m) : facetGauge F h u ≤ 1 := by
  refine facetGauge_le_iff.2 fun i a ha => ?_
  have h1 : (0 : ℝ) ≤ (F i).card * (facetCenter F i a + u i a) :=
    mul_nonneg (Nat.cast_nonneg _) ((hu i).1 a)
  rw [mul_add, card_mul_facetCenter ha] at h1
  linarith

theorem eq_zero_of_facetGauge_eq_zero (hF : ∀ i, (F i).Nonempty)
    (hu : facetCenter F + u ∈ divisions m) (h0 : facetGauge F h u = 0) : u = 0 := by
  have hF0 : ∀ i, ∀ a ∈ F i, u i a = 0 := fun i a =>
    apply_eq_zero_of_facetGauge_eq_zero (sum_le_zero hF hu i) h0
  have hpos : ∀ i a, 0 ≤ u i a := fun i a => by
    by_cases ha : a ∈ F i
    · exact (hF0 i a ha).ge
    · have h1 : 0 ≤ facetCenter F i a + u i a := (hu i).1 a
      rwa [facetCenter_of_notMem ha, zero_add] at h1
  funext i a
  have h1 : ∑ a, (facetCenter F i a + u i a) = 1 := (hu i).2
  rw [Finset.sum_add_distrib, sum_facetCenter_univ (hF i), add_eq_left] at h1
  exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hpos i a).1 h1 a (Finset.mem_univ a)

/-- If the coordinates of `u` have sum `0` and are nonnegative outside of `F`, then
`facetCenter F + u` is a division if the gauge of `u` is at most `1`. -/
theorem facetCenter_add_mem (hF : ∀ i, (F i).Nonempty) (hsum : ∀ i, ∑ a, u i a = 0)
    (hpos : ∀ i, ∀ a ∉ F i, 0 ≤ u i a) (hle : facetGauge F h u ≤ 1) :
    facetCenter F + u ∈ divisions m := by
  refine fun i => ⟨fun a => ?_, ?_⟩
  · change 0 ≤ facetCenter F i a + u i a
    by_cases ha : a ∈ F i
    · have h1 := (le_facetGauge ha).trans hle
      have h2 : (0 : ℝ) < (F i).card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, ha⟩)
      have h3 := card_mul_facetCenter ha
      by_contra! h4
      nlinarith
    · rw [facetCenter_of_notMem ha, zero_add]
      exact hpos i a ha
  · change ∑ a, (facetCenter F i a + u i a) = 1
    rw [Finset.sum_add_distrib, sum_facetCenter_univ (hF i), hsum i, add_zero]

theorem facetCenter_add_smul_mem (hF : ∀ i, (F i).Nonempty)
    (hu : facetCenter F + u ∈ divisions m) {c : ℝ} (hc : 0 ≤ c) (hle : c * facetGauge F h u ≤ 1) :
    facetCenter F + c • u ∈ divisions m := by
  refine facetCenter_add_mem (h := h) hF (fun i => ?_) (fun i a ha => ?_)
    (by rwa [facetGauge_smul hc])
  · change ∑ a, c * u i a = 0
    rw [← Finset.mul_sum, sum_eq_zero_of_mem hF hu, mul_zero]
  · have h1 : 0 ≤ facetCenter F i a + u i a := (hu i).1 a
    rw [facetCenter_of_notMem ha, zero_add] at h1
    exact mul_nonneg hc h1

/-- The part of the product where the gauge is `1` is the union of the facets belonging to `F`. -/
theorem facetGauge_eq_one_iff (hu : facetCenter F + u ∈ divisions m) :
    facetGauge F h u = 1 ↔ facetCenter F + u ∈ facetUnion F := by
  have key {i : ι} {a : Fin (m i + 1)} (ha : a ∈ F i) :
      (facetCenter F + u) i a = 0 ↔ -((F i).card : ℝ) * u i a = 1 := by
    have h1 := card_mul_facetCenter ha
    have h2 : ((F i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem ha)
    change facetCenter F i a + u i a = 0 ↔ _
    constructor
    · intro h3
      linear_combination h1 - ((F i).card : ℝ) * h3
    · intro h3
      refine (mul_eq_zero.1 ?_).resolve_left h2
      linear_combination h1 - h3
  constructor
  · intro h1
    obtain ⟨i, a, ha, he⟩ := exists_facetGauge_eq h u
    exact ⟨hu, i, a, ha, (key ha).2 (he ▸ h1)⟩
  · rintro ⟨-, i, a, ha, h0⟩
    exact (facetGauge_le_one hu).antisymm (((key ha).1 h0).ge.trans (le_facetGauge ha))

end Gauge

end TopComb.MultiNecklace
