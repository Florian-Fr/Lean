module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Leray.ExtremalFamilies

/-!
# Chapter 8: The exact form of the fractional Helly theorem

J. Matoušek, *Lectures on Discrete Geometry*, Section 8.1, pp. 197–198.

A family of `n` convex sets in `ℝ^d` with at most `m` sets through each point has the largest
possible number of intersecting subfamilies of each size if it consists of `n - m + d` hyperplanes
in general position and `m - d` copies of `ℝ^d`. General position means that finitely many of the
hyperplanes have a common point if and only if there are at most `d` of them.
-/

public section

open Finset TopComb TopComb.Leray
open scoped RealInnerProductSpace

namespace LecturesOnDiscreteGeometry

variable {d m n : ℕ}

private theorem card_filter_lt (hdm : d ≤ m) (hmn : m ≤ n) :
    #{i : Fin n | (i : ℕ) < n - m + d} = n - m + d := by
  rw [Fin.card_filter_val_lt]
  omega

/-- The hyperplanes of the moment curve are in general position. -/
private theorem exists_hyperplanes (hd : 1 ≤ d) (n : ℕ) :
    ∃ (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ), (∀ i, a i ≠ 0) ∧
      ∀ s : Finset (Fin n), (⋂ i ∈ s, {x | ⟪a i, x⟫ = b i}).Nonempty ↔ #s ≤ d := by
  have h := (isExtremalFamily_momentHyperplane d (univ : Finset (Fin n)) (t := fun i => (i : ℝ))
    fun i j hij => Fin.ext (Nat.cast_injective hij)).2
  refine ⟨fun i => WithLp.toLp 2 (momentNormal d i), fun i => (i : ℝ) ^ d, fun i h0 => ?_,
    fun s => ?_⟩
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v ⟨0, hd⟩) h0
    simp [momentNormal] at h1
  · rw [← h s (subset_univ s)]
    have hmem : ∀ (i : Fin n) (x : Fin d → ℝ),
        ⟪(WithLp.toLp 2 (momentNormal d i) : EuclideanSpace ℝ (Fin d)), WithLp.toLp 2 x⟫ =
          (i : ℝ) ^ d ↔ x ∈ momentHyperplane d (i : ℝ) := fun i x => by
      rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
      rfl
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨WithLp.ofLp x, Set.mem_iInter₂.2 fun i hi => ?_⟩
      simp only [mem_univ, ite_true]
      exact (hmem i _).1 (Set.mem_iInter₂.1 hx i hi)
    · rintro ⟨x, hx⟩
      refine ⟨WithLp.toLp 2 x, Set.mem_iInter₂.2 fun i hi => (hmem i x).2 ?_⟩
      simpa using Set.mem_iInter₂.1 hx i hi

private theorem isExtremalFamily_of_hyperplanes {k : ℕ} {a : Fin n → EuclideanSpace ℝ (Fin d)}
    {b : Fin n → ℝ} (h : ∀ s : Finset (Fin n), (∀ i ∈ s, (i : ℕ) < k) →
      ((⋂ i ∈ s, {x | ⟪a i, x⟫ = b i}).Nonempty ↔ #s ≤ d)) :
    IsExtremalFamily d {i : Fin n | (i : ℕ) < k}
      (fun i => if (i : ℕ) < k then {x | ⟪a i, x⟫ = b i} else Set.univ) := by
  refine ⟨fun i hi => ite_eq_right (by simpa using hi), fun s hs => ?_⟩
  have h1 : ∀ i ∈ s, (i : ℕ) < k := fun i hi => (mem_filter.1 (hs hi)).2
  rw [← h s h1]
  refine iff_of_eq (congrArg Set.Nonempty (Set.iInter₂_congr fun i hi => ite_eq_left (h1 i hi)))

/-- **The exact form of the fractional Helly theorem** (p. 197). Let `d ≤ m ≤ n`.

* If every point lies in at most `m` of the convex sets `F_1, …, F_n` in `ℝ^d`, then the number of
  intersecting `(d + 1)`-tuples is at most `C(n, d + 1) - C(n - m + d, d + 1)`.
* For `n - m + d` hyperplanes in general position and `m - d` copies of `ℝ^d` the largest number of
  sets with a common point is `m`, and the number of intersecting `(d + 1)`-tuples is equal to this
  bound.
* For `d ≥ 1` there are such hyperplanes. -/
theorem page_197_exact_form (hdm : d ≤ m) (hmn : m ≤ n) :
    (∀ F : Fin n → Set (EuclideanSpace ℝ (Fin d)), (∀ i, Convex ℝ (F i)) →
      (∀ x, {i | x ∈ F i}.ncard ≤ m) →
        {I : Finset (Fin n) | #I = d + 1 ∧ (⋂ i ∈ I, F i).Nonempty}.ncard +
          (n - m + d).choose (d + 1) ≤ n.choose (d + 1)) ∧
    (∀ (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ),
      (∀ s : Finset (Fin n), (∀ i ∈ s, (i : ℕ) < n - m + d) →
        ((⋂ i ∈ s, {x | ⟪a i, x⟫ = b i}).Nonempty ↔ #s ≤ d)) →
      ∀ F : Fin n → Set (EuclideanSpace ℝ (Fin d)),
        (F = fun i : Fin n => if (i : ℕ) < n - m + d then {x | ⟪a i, x⟫ = b i} else Set.univ) →
        IsGreatest (Set.range fun x => {i | x ∈ F i}.ncard) m ∧
          {I : Finset (Fin n) | #I = d + 1 ∧ (⋂ i ∈ I, F i).Nonempty}.ncard +
            (n - m + d).choose (d + 1) = n.choose (d + 1)) ∧
    (1 ≤ d → ∃ (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ), (∀ i, a i ≠ 0) ∧
      ∀ s : Finset (Fin n), (⋂ i ∈ s, {x | ⟪a i, x⟫ = b i}).Nonempty ↔ #s ≤ d) := by
  refine ⟨fun F hF h => ?_, ?_, fun hd => exists_hyperplanes hd n⟩
  · simpa using ncard_inter_nonempty_add_choose_le_of_convex hF (by simpa using hdm)
      (by simpa using hmn) h
  · rintro a b h _ rfl
    have h1 := isExtremalFamily_of_hyperplanes h
    have hB := card_filter_lt hdm hmn
    have hn : m ≤ Fintype.card (Fin n) := by simpa using hmn
    refine ⟨h1.isGreatest_ncard hdm hn (by simpa using hB), ?_⟩
    simpa using h1.ncard_inter_nonempty_add_choose_eq hdm hn (by simpa using hB)

/-- **The upper bound theorem for families of convex sets** (p. 198). Let `d ≤ r ≤ n`, and let no
`r + 1` of the convex sets `F_1, …, F_n` in `ℝ^d` have a common point. Then the number `f_k` of the
sets of `k + 1` indices with intersecting sets is at most the sum of `C(r - d, k + 1 - j)
C(n - r + d, j)` over all `j ≤ d` with `j ≤ k + 1`. Equality holds for all `k` if the family
consists of `n - r + d` hyperplanes in general position and `r - d` copies of `ℝ^d`. -/
theorem page_198_upper_bound_theorem {r : ℕ} (hdr : d ≤ r) (hrn : r ≤ n) :
    (∀ F : Fin n → Set (EuclideanSpace ℝ (Fin d)), (∀ i, Convex ℝ (F i)) →
      (∀ I : Finset (Fin n), #I = r + 1 → ¬ (⋂ i ∈ I, F i).Nonempty) → ∀ k,
        {I : Finset (Fin n) | #I = k + 1 ∧ (⋂ i ∈ I, F i).Nonempty}.ncard ≤
          ∑ j ∈ range (min d (k + 1) + 1),
            (r - d).choose (k + 1 - j) * (n - r + d).choose j) ∧
    ∀ (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ),
      (∀ s : Finset (Fin n), (∀ i ∈ s, (i : ℕ) < n - r + d) →
        ((⋂ i ∈ s, {x | ⟪a i, x⟫ = b i}).Nonempty ↔ #s ≤ d)) →
      ∀ F : Fin n → Set (EuclideanSpace ℝ (Fin d)),
        (F = fun i : Fin n => if (i : ℕ) < n - r + d then {x | ⟪a i, x⟫ = b i} else Set.univ) →
        (∀ I : Finset (Fin n), #I = r + 1 → ¬ (⋂ i ∈ I, F i).Nonempty) ∧
        ∀ k, {I : Finset (Fin n) | #I = k + 1 ∧ (⋂ i ∈ I, F i).Nonempty}.ncard =
          ∑ j ∈ range (min d (k + 1) + 1),
            (r - d).choose (k + 1 - j) * (n - r + d).choose j := by
  have hn : r ≤ Fintype.card (Fin n) := by simpa using hrn
  constructor
  · classical
    intro F hF h k
    have h1 : ∀ x, {i | x ∈ F i}.ncard ≤ r := fun x => by
      by_contra! hlt
      rw [Set.ncard_eq_toFinset_card'] at hlt
      obtain ⟨I, hI, hIc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hlt)
      exact h I hIc ⟨x, Set.mem_iInter₂.2 fun i hi => by simpa using hI hi⟩
    simpa using ncard_inter_nonempty_le_of_convex hF (by simpa using hdr) hn h1 (k + 1)
  · rintro a b h _ rfl
    have h1 := isExtremalFamily_of_hyperplanes h
    have hB := card_filter_lt hdr hrn
    refine ⟨fun I hI hne => ?_, fun k => ?_⟩
    · obtain ⟨x, hx⟩ := hne
      have h2 := (h1.isGreatest_ncard hdr hn (by simpa using hB)).2 (Set.mem_range_self x)
      have h3 := Set.ncard_le_ncard (s := (I : Set (Fin n))) (t := {i | x ∈ if (i : ℕ) < n - r + d
        then {x | ⟪a i, x⟫ = b i} else Set.univ}) (fun i hi => Set.mem_iInter₂.1 hx i hi)
        (Set.toFinite _)
      rw [Set.ncard_coe_finset, hI] at h3
      exact absurd (h3.trans h2) (by omega)
    · simpa using h1.ncard_inter_nonempty_eq hdr hn (by simpa using hB) (k + 1)

end LecturesOnDiscreteGeometry
