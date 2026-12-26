module

public import TopComb.CohenMacaulay.Sphere
public import TopComb.ComplexClasses.Dimension
public import TopComb.ConstructibleComplexes.Pseudomanifolds
public import TopComb.LocalHomology.GorensteinStar

/-!
# Constructible triangulations of spheres

* `TopComb.IsGorensteinStar.encard_incidentFacets`: in a finite complex of dimension `d` with the
  local homology of a sphere every face with `d` vertices is contained in exactly two facets.
* `TopComb.ComplexClasses.isCombinatorialSphere_of_homeomorph_sphere`: a constructible triangulation
  of the sphere is a combinatorial sphere, and therefore homotopy Cohen–Macaulay.

This is in A. Björner, *Topological methods*, Handbook of Combinatorics, 1995, item 11.10 (ii).
-/

public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex

namespace TopComb

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- In a Gorenstein* complex of dimension `d` every face with `d` vertices is contained in exactly
two facets. For `d = 0` this holds for the empty face: there are two vertices. -/
theorem IsGorensteinStar.encard_incidentFacets {k : Type*} [Field k] [Finite ι] [DecidableEq ι]
    (h : IsGorensteinStar k K d) {ρ : Finset ι} (hρ : ρ ∈ augFaces K) (hc : ρ.card = d) :
    (K.incidentFacets d ρ).encard = 2 := by
  obtain ⟨o⟩ := exists_linearOrder ι
  have hdec : ‹DecidableEq ι› = o.toDecidableEq := Subsingleton.elim _ _
  subst hdec
  obtain ⟨h₁, h₂⟩ := h.2 ρ hρ
  have hd : d + 1 - ρ.card = 1 := by omega
  have hle : ∀ τ ∈ link K ρ, τ.card ≤ 1 := fun τ hτ => hd ▸ card_add_card_le_of_mem_link h.1 hτ
  have h₃ := finrank_cyclesOfCard_eq_eulerChar (link_faces_finite ρ) hle (hd ▸ h₁)
  have h₄ := neg_reducedEulerChar_eq_sum_ncard (link_faces_finite (K := K) ρ) hle
  have h₅ : SetChain.faces (augFaces (link K ρ)) 0 = {∅} := by
    refine Set.ext fun s => ⟨fun h => card_eq_zero.mp h.2, ?_⟩
    rintro rfl
    exact ⟨.inl rfl, rfl⟩
  rw [hd] at h₂
  rw [h₂ o] at h₃
  rw [reducedEulerChar_def] at h₄
  rw [sum_range_succ, sum_range_one, h₅, Set.ncard_singleton] at h₄
  have h₆ : (SetChain.faces (augFaces (link K ρ)) 1).ncard = 2 := by
    push_cast at h₃ h₄
    omega
  have h₇ : K.incidentFacets d ρ = (· ∪ ρ) '' SetChain.faces (augFaces (link K ρ)) 1 := by
    ext σ
    rw [mem_incidentFacets_iff]
    constructor
    · rintro ⟨hσ, hsub, hcσ⟩
      have hcd : (σ \ ρ).card = 1 := by rw [card_sdiff_of_subset hsub]; omega
      have hu : σ \ ρ ∪ ρ = σ := sdiff_union_of_subset hsub
      refine ⟨σ \ ρ, ⟨.inr (mem_link.2 ⟨?_, sdiff_disjoint, hu.symm ▸ hσ⟩), hcd⟩, hu⟩
      exact (K.isRelLowerSet_faces hσ).2 sdiff_subset (card_pos.1 (by omega))
    · rintro ⟨τ, ⟨hτ, hcτ⟩, rfl⟩
      have hτ' := mem_link.1 ((mem_augFaces_of_nonempty (card_pos.1 (by omega))).1 hτ)
      refine ⟨hτ'.2.2, subset_union_right, ?_⟩
      rw [card_union_of_disjoint hτ'.2.1, hc, hcτ, add_comm]
  have hinj : Set.InjOn (· ∪ ρ) (SetChain.faces (augFaces (link K ρ)) 1) := by
    intro τ hτ τ' hτ' heq
    have hdis {τ : Finset ι} (hτ : τ ∈ SetChain.faces (augFaces (link K ρ)) 1) : Disjoint τ ρ :=
      have hne : τ.Nonempty := card_pos.1 (by rw [hτ.2]; exact one_pos)
      (mem_link.1 ((mem_augFaces_of_nonempty hne).1 hτ.1)).2.1
    have := congrArg (· \ ρ) heq
    simpa [union_sdiff_cancel_right (hdis hτ), union_sdiff_cancel_right (hdis hτ')] using this
  rw [h₇, hinj.encard_image, ← (Set.toFinite _).cast_ncard_eq, h₆]
  rfl

namespace ComplexClasses

/-- **A constructible triangulation of a sphere is a combinatorial sphere.** -/
theorem isCombinatorialSphere_of_homeomorph_sphere [Finite ι] [DecidableEq ι] {n : ℕ}
    (hK : IsConstructible K n)
    (e : Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    IsCombinatorialSphere K d := by
  have h := LocalHomology.isGorensteinStar_of_homeomorph_sphere (k := ℚ) e
  have hd : HasDimension K d := by
    obtain ⟨σ, hσ, hc⟩ := h.exists_card_eq
    refine ⟨⟨σ, .inr hσ, by push_cast [hc]; ring⟩, ?_⟩
    rintro _ ⟨τ, rfl | hτ, rfl⟩
    · simp
    · have := h.1 τ hτ
      omega
  obtain rfl : n = d + 1 := by
    have := hK.hasDimension.unique hd
    omega
  exact hK.isCombinatorialSphere fun ρ hρ hc => h.encard_incidentFacets hρ hc

end ComplexClasses

end TopComb
