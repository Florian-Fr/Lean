module

public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.AbstractConvexity.Euclidean

/-!
# Chapter 1: The theorems of Radon and Helly

J. Matoušek, *Lectures on Discrete Geometry*, Section 1.3, pp. 9–12.
-/

public section

open Finset Module

namespace LecturesOnDiscreteGeometry

variable {d : ℕ}

/-- **Theorem 1.3.1** (p. 9), Radon's lemma. Every set `A` of `d + 2` points in `ℝ^d` is the union
of two disjoint subsets whose convex hulls have a common point. -/
theorem theorem_1_3_1 (A : Finset (EuclideanSpace ℝ (Fin d))) (hA : #A = d + 2) :
    ∃ A₁ A₂ : Finset (EuclideanSpace ℝ (Fin d)), Disjoint A₁ A₂ ∧
      (A₁ ∪ A₂ : Set (EuclideanSpace ℝ (Fin d))) = A ∧
      (convexHull ℝ (A₁ : Set (EuclideanSpace ℝ (Fin d))) ∩
        convexHull ℝ (A₂ : Set (EuclideanSpace ℝ (Fin d)))).Nonempty := by
  classical
  have h : ¬ AffineIndependent ℝ ((↑) : A → EuclideanSpace ℝ (Fin d)) := fun h => by
    have h1 := h.card_le_finrank_succ
    have h2 := Submodule.finrank_le
      (vectorSpan ℝ (Set.range ((↑) : A → EuclideanSpace ℝ (Fin d))))
    simp only [Fintype.card_coe, finrank_euclideanSpace_fin] at h1 h2
    omega
  obtain ⟨I, x, h1, h2⟩ := Convex.radon_partition h
  have h3 : ((↑) : A → EuclideanSpace ℝ (Fin d)) '' Iᶜ = (A : Set _) \ (↑) '' I := by
    ext x
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff, SetLike.mem_coe]
    exact ⟨fun ⟨a, ha, h⟩ => ⟨h ▸ a.2, fun ⟨b, hb, h'⟩ => ha (Subtype.ext (h.trans h'.symm) ▸ hb)⟩,
      fun ⟨h, h'⟩ => ⟨⟨x, h⟩, fun ha => h' ⟨_, ha, rfl⟩, rfl⟩⟩
  have h4 : ((↑) : A → EuclideanSpace ℝ (Fin d)) '' I ⊆ A := by
    rintro _ ⟨a, -, rfl⟩
    exact a.2
  refine ⟨{x ∈ A | x ∈ ((↑) : A → EuclideanSpace ℝ (Fin d)) '' I},
    {x ∈ A | x ∉ ((↑) : A → EuclideanSpace ℝ (Fin d)) '' I}, disjoint_filter_filter_not _ _ _, ?_,
    x, ?_, ?_⟩
  · rw [← coe_union, filter_union_filter_not_eq]
  · rw [coe_filter]
    refine convexHull_mono ?_ h1
    exact fun y hy => ⟨h4 hy, hy⟩
  · rw [coe_filter]
    refine convexHull_mono ?_ h2
    rw [h3]
    exact fun y hy => hy

/-- **Theorem 1.3.2** (p. 10), Helly's theorem. Let `C_1, …, C_n` be convex sets in `ℝ^d`,
`n ≥ d + 1`, such that every `d + 1` of them have a common point. Then all of them have a common
point. -/
theorem theorem_1_3_2 {n : ℕ} (hn : d + 1 ≤ n) (C : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (hC : ∀ i, Convex ℝ (C i))
    (h : ∀ I : Finset (Fin n), #I = d + 1 → (⋂ i ∈ I, C i).Nonempty) : (⋂ i, C i).Nonempty := by
  simpa using Convex.helly_theorem (𝕜 := ℝ) (F := C) (s := univ) (by simpa using hn)
    (fun i _ => hC i) fun I _ hI => h I (by simpa using hI)

/-- **Helly's theorem in contrapositive form** (p. 10). If convex sets `C_1, …, C_n` in `ℝ^d` have
empty intersection, then some at most `d + 1` of them have empty intersection. -/
theorem page_10_helly_witness {n : ℕ} (C : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (hC : ∀ i, Convex ℝ (C i)) (h : ⋂ i, C i = ∅) :
    ∃ I : Finset (Fin n), #I ≤ d + 1 ∧ ⋂ i ∈ I, C i = ∅ := by
  by_contra! h'
  have h1 := Convex.helly_theorem' (𝕜 := ℝ) (F := C) (s := univ) (fun i _ => hC i)
    fun I _ hI => h' I (by simpa using hI)
  simp [h] at h1

/-- **Theorem 1.3.3** (p. 11), Helly's theorem for infinite families. Let `𝒞` be an infinite family
of compact convex sets in `ℝ^d` such that any `d + 1` of them have a common point. Then all sets of
`𝒞` have a common point. -/
theorem theorem_1_3_3 {𝒞 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒞 : 𝒞.Infinite)
    (hC : ∀ C ∈ 𝒞, Convex ℝ C) (hc : ∀ C ∈ 𝒞, IsCompact C)
    (h : ∀ G : Finset (Set (EuclideanSpace ℝ (Fin d))), (G : Set (Set _)) ⊆ 𝒞 → #G = d + 1 →
      (⋂₀ (G : Set (Set (EuclideanSpace ℝ (Fin d))))).Nonempty) : (⋂₀ 𝒞).Nonempty :=
  Convex.helly_theorem_set_compact (𝕜 := ℝ) (by simp [h𝒞.encard_eq]) hC hc fun G hG hG' =>
    h G hG (by simpa using hG')

open TopComb.AbstractConvexity in
/-- **The Helly number of the convex sets** (p. 12). The convex sets in `ℝ^d` have Helly number
`d + 1`: a finite family of convex sets has a common point if any `d + 1` or fewer of them have one.
In the library this is the bound `d + 1` for the Helly number of the convexity space of `ℝ^d`. -/
theorem page_12_helly_number_convex (d : ℕ) :
    hellyNumber (Convex.ConvexStructure.ofModule (EuclideanSpace ℝ (Fin d))).toClosureSpace ≤
        (d + 1 : ℕ) ∧
      ∀ F : Finset (Set (EuclideanSpace ℝ (Fin d))), (∀ A ∈ F, Convex ℝ A) →
        (∀ G ⊆ F, #G ≤ d + 1 → (⋂₀ (G : Set (Set (EuclideanSpace ℝ (Fin d))))).Nonempty) →
          (⋂₀ (F : Set (Set (EuclideanSpace ℝ (Fin d))))).Nonempty := by
  have h := hellyBound_ofModule (E := EuclideanSpace ℝ (Fin d))
  rw [finrank_euclideanSpace_fin] at h
  exact ⟨hellyNumber_le_iff.2 h, h⟩

end LecturesOnDiscreteGeometry
