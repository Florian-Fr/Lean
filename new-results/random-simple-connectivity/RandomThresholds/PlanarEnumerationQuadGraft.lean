import RandomThresholds.PlanarEnumerationQuadChain
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] {t f e : Finset V} {A B : PC V}

/-- A missing triangle other than the gluing triangle is entirely in one
capped block; this excludes new missing triangles crossing a graft. -/
theorem missing_graft_side (ht : t.card=3)
    (hI : A ⊓ B = simplexBoundary t) (hA : simplexBoundary t ≤ A)
    (hB : simplexBoundary t ≤ B)
    (hf : MissingTriangle (A ⊔ B) f) (hne : f ≠ t) :
    MissingTriangle (A ⊔ simplex t) f ∨ MissingTriangle (B ⊔ simplex t) f := by
  have hnt : ¬ f ⊆ t := fun hs => hne (eq_of_subset_of_card_le hs (by rw [ht,hf.1]))
  obtain ⟨v,hvf,hvt⟩ := Finset.not_subset.mp hnt
  have hv := singleton_in_missing_boundary hf hvf
  have helper : ∀ P Q : PC V, P ⊓ Q = simplexBoundary t →
      simplexBoundary t ≤ P → ({v} : Finset V) ∈ P →
      MissingTriangle (P ⊔ Q) f → MissingTriangle (P ⊔ simplex t) f := by
    intro P Q hPQ hP hvP H
    have hvQ : ({v} : Finset V) ∉ Q := by
      intro hm
      have hi : ({v} : Finset V) ∈ P ⊓ Q := mem_inf.mpr ⟨hvP,hm⟩
      rw [hPQ] at hi
      exact hvt ((mem_simplexBoundary.mp hi).2.subset (by simp))
    have hwP : ∀ w∈f, ({w} : Finset V) ∈ P := by
      intro w hw
      have he := pair_in_missing_boundary H hvf hw
      rcases mem_sup.mp he with hp | hq
      · exact (P.isRelLowerSet_faces hp).2 (by simp) (by simp)
      · exact False.elim (hvQ ((Q.isRelLowerSet_faces hq).2 (by simp) (by simp)))
    refine ⟨H.1,?_,?_⟩
    · intro s hs
      have ⟨hsne,hsf⟩ := mem_simplexBoundary.mp hs
      apply mem_sup.mpr
      left
      rcases mem_sup.mp (H.2.1 hs) with hp | hq
      · exact hp
      · have hst : s ⊆ t := by
          intro w hw
          have hwq := (Q.isRelLowerSet_faces hq).2 (singleton_subset_iff.mpr hw) (by simp)
          have hwp := hwP w (hsf.subset hw)
          have hi : ({w} : Finset V) ∈ P ⊓ Q := mem_inf.mpr ⟨hwp,hwq⟩
          rw [hPQ] at hi
          exact (mem_simplexBoundary.mp hi).2.subset (by simp)
        apply hP
        refine mem_simplexBoundary.mpr ⟨hsne,Finset.ssubset_iff_subset_ne.mpr ⟨hst,?_⟩⟩
        intro he
        have hc := congrArg Finset.card he
        have hl := card_lt_card hsf
        rw [ht] at hc
        rw [H.1] at hl
        omega
    · intro h
      rcases mem_sup.mp h with hp | hq
      · exact H.2.2 (mem_sup.mpr (Or.inl hp))
      · exact hnt (mem_simplex.mp hq).2
  rcases mem_sup.mp hv with h | h
  · exact Or.inl (helper A B hI hA h hf)
  · exact Or.inr (helper B A (by rw [inf_comm,hI]) hB h (by rwa [sup_comm]))

/-- In grafting a chain of irreducible capped quadrangles, all missing
triangles still contain the common diagonal. -/
theorem graft_missing_include_edge (ht : t.card=3) (he : e ⊆ t)
    (P : CappedPair t)
    (h₁ : ∀ f, MissingTriangle P.first f → e ⊆ f)
    (h₂ : ∀ f, MissingTriangle P.second f → e ⊆ f) :
    ∀ f, MissingTriangle (graftTriangle ht P).sphere f → e ⊆ f := by
  intro f hf
  by_cases hft : f=t
  · exact hft.symm ▸ he
  let A := sdiffFacets P.first (simplex t) 2
  let B := sdiffFacets P.second (simplex t) 2
  have htmem : t ∈ P.first ⊓ P.second := by
    rw [P.intersection]
    exact mem_simplex.mpr ⟨card_pos.mp (by omega),Subset.rfl⟩
  have ht1 := (mem_inf.mp htmem).1
  have ht2 := (mem_inf.mp htmem).2
  have hbA := erase_triangle_boundary ht P.first_isSphere ht1
  have hbB := erase_triangle_boundary ht P.second_isSphere ht2
  have hA : simplexBoundary t ≤ A := hbA ▸ pseudomanifoldBoundary_le A 2
  have hB : simplexBoundary t ≤ B := hbB ▸ pseudomanifoldBoundary_le B 2
  have hI : A ⊓ B = simplexBoundary t := by
    apply SetLike.ext
    intro s
    rw [mem_inf,mem_simplexBoundary]
    constructor
    · rintro ⟨ha,hb⟩
      have hs : s ∈ P.first ⊓ P.second :=
        mem_inf.mpr ⟨sdiffFacets_le _ _ _ ha,sdiffFacets_le _ _ _ hb⟩
      rw [P.intersection] at hs
      obtain ⟨hne,hsub⟩ := mem_simplex.mp hs
      exact ⟨hne,Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub,fun he => triangle_not_erase P.first ht (show t ∈ A from he ▸ ha)⟩⟩
    · intro hs
      exact ⟨hA (mem_simplexBoundary.mpr hs),hB (mem_simplexBoundary.mpr hs)⟩
  have hAA : A ⊔ simplex t = P.first :=
    (sup_comm _ _).trans (sup_eraseFacets_eq_self P.first_isSphere.isPure (simplex_le_of_triangle ht1))
  have hBB : B ⊔ simplex t = P.second :=
    (sup_comm _ _).trans (sup_eraseFacets_eq_self P.second_isSphere.isPure (simplex_le_of_triangle ht2))
  change MissingTriangle (A ⊔ B) f at hf
  rcases missing_graft_side ht hI hA hB hf hft with hm | hm
  · exact h₁ f (hAA ▸ hm)
  · exact h₂ f (hBB ▸ hm)

#print axioms missing_graft_side
#print axioms graft_missing_include_edge
end RandomThresholds.PlanarEnumeration
