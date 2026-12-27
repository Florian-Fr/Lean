module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Convex.MomentHyperplanes
public import TopComb.Piercing.FractionalNumberBounds

/-!
# Chapter 10: Transversals of families of convex sets

J. Matoušek, *Lectures on Discrete Geometry*, Sections 10.4 and 10.5, pp. 254–258.
-/

public section

open Finset MeasureTheory TopComb TopComb.Piercing

namespace LecturesOnDiscreteGeometry

/-- **Corollary 10.4.4** (p. 254). For a finite system of nonempty convex sets in `ℝ^d` the
transversal number is at most `f(d, 1 / τ*)`, where `f(d, ε) = (2 (d + 1))^d / ε^(d + 1)` is the
bound in the weak epsilon net theorem 10.4.2. -/
theorem corollary_10_4_4 {ι : Type*} [Fintype ι] {d : ℕ}
    {F : ι → Set (EuclideanSpace ℝ (Fin d))} (hF : ∀ i, Convex ℝ (F i))
    (hne : ∀ i, (F i).Nonempty) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)), (#N : ℝ) ≤
      (2 * (d + 1)) ^ d / (1 / fractionalTransversalNumber F) ^ (d + 1) ∧
        ∀ i, ∃ x ∈ N, x ∈ F i := by
  have h := exists_piercing_le_of_convex hF hne
  rwa [finrank_euclideanSpace_fin] at h

/-- **The condition `q ≥ d + 1`** (p. 256). For `d ≥ 1` and every `n` there are `n` hyperplanes in
`ℝ^d` such that any `d` of them have a common point, which is the `(d, d)`-condition, and no point
lies on more than `d` of them. A transversal of `k` points satisfies `n ≤ d k`, so the number of the
points in the transversals is not bounded. -/
theorem page_256_hyperplanes {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∃ F : Fin n → Set (EuclideanSpace ℝ (Fin d)),
      (∀ i, ∃ (φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin d))) (b : ℝ),
        φ ≠ 0 ∧ F i = {x | φ x = b}) ∧
      (∀ s : Finset (Fin n), #s = d → ∃ t ⊆ s, #t = d ∧ (⋂ i ∈ t, F i).Nonempty) ∧
      ∀ N : Finset (EuclideanSpace ℝ (Fin d)), (∀ i, ∃ x ∈ N, x ∈ F i) → n ≤ d * #N := by
  classical
  let F (i : Fin n) : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | WithLp.ofLp x ∈ momentHyperplane d (i : ℝ)}
  have hinj : Function.Injective fun i : Fin n => (i : ℝ) := fun i j h =>
    Fin.ext (Nat.cast_injective h)
  refine ⟨F, fun i => ?_, fun s hs => ⟨s, Subset.rfl, hs, ?_⟩, fun N hN => ?_⟩
  · let φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin d)) :=
      ∑ j : Fin d, ((i : ℝ) ^ (j : ℕ)) • (EuclideanSpace.proj j).toLinearMap
    have hφ (x : EuclideanSpace ℝ (Fin d)) : φ x = ∑ j : Fin d, (i : ℝ) ^ (j : ℕ) * x j := by
      simp [φ, LinearMap.sum_apply]
    refine ⟨φ, (i : ℝ) ^ d, fun h0 => ?_, ?_⟩
    · have h1 := hφ (EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1)
      rw [h0] at h1
      simp at h1
    · ext x
      change _ ↔ φ x = _
      rw [hφ]
      exact mem_momentHyperplane
  · obtain ⟨x, hx⟩ := exists_forall_mem_momentHyperplane (d := d)
      (s := s.image fun i : Fin n => (i : ℝ))
      (card_image_le.trans hs.le)
    exact ⟨WithLp.toLp 2 x, Set.mem_iInter₂.2 fun i hi => hx _ (mem_image_of_mem _ hi)⟩
  · have h1 : (univ : Finset (Fin n)) ⊆ N.biUnion fun x => univ.filter fun i => x ∈ F i := by
      intro i _
      obtain ⟨x, hx, hxi⟩ := hN i
      exact mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨mem_univ _, hxi⟩⟩
    calc n = #(univ : Finset (Fin n)) := by simp
      _ ≤ #N * d := (card_le_card h1).trans (card_biUnion_le_card_mul _ _ d fun x _ => ?_)
      _ = d * #N := mul_comm _ _
    rw [← card_image_of_injective _ hinj]
    refine card_le_of_forall_mem_momentHyperplane (x := WithLp.ofLp x) fun t ht => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 ht
    exact (mem_filter.1 hi).2

/-- **Lemma 10.5.2** (p. 256), bounded `ν*`. For a finite family of nonempty convex sets in `ℝ^d`
with the `(p, d + 1)`-condition, `p ≥ d + 1`, the number `ν*` is at most `(d + 1) C(d (p - 1) + 1, d
+ 1)`. -/
theorem lemma_10_5_2 {ι : Type*} [Fintype ι] {d p : ℕ} (hp : d + 1 ≤ p)
    {F : ι → Set (EuclideanSpace ℝ (Fin d))} (hF : ∀ i, Convex ℝ (F i))
    (hne : ∀ i, (F i).Nonempty)
    (h : ∀ s : Finset ι, #s = p → ∃ t ⊆ s, #t = d + 1 ∧ (⋂ i ∈ t, F i).Nonempty) :
    fractionalMatchingNumber F ≤ (d + 1) * ((d * (p - 1) + 1).choose (d + 1) : ℕ) := by
  have h1 := fractionalMatchingNumber_le_of_hasPQProperty hF hne (p := p)
    (by rwa [finrank_euclideanSpace_fin]) (by rwa [finrank_euclideanSpace_fin])
  rwa [finrank_euclideanSpace_fin] at h1

open scoped Classical in
/-- **Families of sets of large measure** (p. 256). Let `μ` be a probability measure. Measurable
sets of measure more than `1 / 2` satisfy the `(4, 3)`-condition, and measurable sets of measure
more than `c` satisfy the `(p, 3)`-condition if `p c ≥ 2`. Conversely, for every finite family of
nonempty convex sets in the plane with the `(4, 3)`-condition there are nonnegative weights with the
sum `1` on finitely many points such that every member of the family has weight at least `1 / 105`.
-/
theorem page_256_measure {ι : Type*} :
    (∀ (X : Type*) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (F : ι → Set X),
      (∀ i, MeasurableSet (F i)) →
      ((∀ i, 1 / 2 < μ.real (F i)) →
        ∀ s : Finset ι, #s = 4 → ∃ t ⊆ s, #t = 3 ∧ (⋂ i ∈ t, F i).Nonempty) ∧
      ∀ (c : ℝ) (p : ℕ), 2 ≤ p * c → (∀ i, c < μ.real (F i)) →
        ∀ s : Finset ι, #s = p → ∃ t ⊆ s, #t = 3 ∧ (⋂ i ∈ t, F i).Nonempty) ∧
    ∀ [Finite ι] (F : ι → Set (EuclideanSpace ℝ (Fin 2))), (∀ i, Convex ℝ (F i)) →
      (∀ i, (F i).Nonempty) →
      (∀ s : Finset ι, #s = 4 → ∃ t ⊆ s, #t = 3 ∧ (⋂ i ∈ t, F i).Nonempty) →
      ∃ w : EuclideanSpace ℝ (Fin 2) →₀ ℝ, (∀ x, 0 ≤ w x) ∧ ∑ x ∈ w.support, w x = 1 ∧
        ∀ i, 1 / 105 ≤ ∑ x ∈ w.support with x ∈ F i, w x := by
  constructor
  · intro X _ μ _ F hF
    refine ⟨fun h => hasPQProperty_of_lt_measureReal μ hF h (by norm_num) (by norm_num),
      fun c p hp h => hasPQProperty_of_lt_measureReal μ hF h ?_ (by push_cast; linarith)⟩
    rcases Nat.eq_zero_or_pos p with rfl | h0
    · norm_num at hp
    · exact h0
  · intro _ F hF hne h
    have := Fintype.ofFinite ι
    have h1 := lemma_10_5_2 (by norm_num) hF hne h
    have h2 : (2 * (4 - 1) + 1).choose (2 + 1) = 35 := by decide
    rw [h2] at h1
    obtain ⟨w, y, hw, hy, hwy⟩ := exists_isFractionalTransversal_isFractionalMatching hne
    have h3 : mass w Set.univ ≤ 105 := by
      refine le_trans (hwy.le.trans ?_) (h1.trans (by norm_num))
      refine le_csSup ⟨mass w Set.univ, ?_⟩ ⟨y, hy, rfl⟩
      rintro _ ⟨z, hz, rfl⟩
      exact hz.sum_le hw
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · refine ⟨Finsupp.single 0 1, fun x => ?_, ?_, fun i => hι.elim i⟩
      · rw [Finsupp.single_apply]
        split_ifs <;> simp
      · rw [Finsupp.support_single _ one_ne_zero, sum_singleton, Finsupp.single_eq_same]
    set v := mass w Set.univ with hv
    have hv0 : 0 < v := by
      refine zero_lt_one.trans_le ((hw.2 i₀).trans ?_)
      rw [hv, mass_univ, mass]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hw.1 x
    refine ⟨v⁻¹ • w, smul_nonneg (inv_nonneg.2 hv0.le) hw.1, ?_, fun i => ?_⟩
    · rw [← mass_univ, mass_smul (inv_ne_zero hv0.ne'), ← hv, inv_mul_cancel₀ hv0.ne']
    · change 1 / 105 ≤ mass (v⁻¹ • w) (F i)
      rw [mass_smul (inv_ne_zero hv0.ne'), inv_mul_eq_div]
      exact div_le_div₀ (zero_le_one.trans (hw.2 i)) (hw.2 i) hv0 h3

/-- **The bound from the fractional Helly theorem alone** (p. 258). A family of `n` nonempty convex
sets in `ℝ^d` with the `(p, d + 1)`-condition, `p ≥ d + 1`, has a transversal of at most
`C ln n + 1` points for `C = (d + 1) C(d (p - 1) + 1, d + 1)`. The points are chosen one after
another such that each lies in many of the sets that are not met by the points chosen before. -/
theorem page_258_logarithm {n d p : ℕ} (hp : d + 1 ≤ p)
    {F : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hF : ∀ i, Convex ℝ (F i))
    (hne : ∀ i, (F i).Nonempty)
    (h : ∀ s : Finset (Fin n), #s = p → ∃ t ⊆ s, #t = d + 1 ∧ (⋂ i ∈ t, F i).Nonempty) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      (#N : ℝ) ≤ (d + 1) * ((d * (p - 1) + 1).choose (d + 1) : ℕ) * Real.log n + 1 ∧
        ∀ i, ∃ x ∈ N, x ∈ F i := by
  have h0 := exists_piercing_le_log_div_of_hasPQProperty hF hne (p := p)
    (by rwa [finrank_euclideanSpace_fin]) (by rwa [finrank_euclideanSpace_fin])
  rwa [finrank_euclideanSpace_fin, Fintype.card_fin] at h0

end LecturesOnDiscreteGeometry
