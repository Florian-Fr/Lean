module

public import TopComb.RelativeSqueezed.Main

/-!
# Sewing a vertex onto a ball in a neighborly sphere

The complementary ball and the given ball share a boundary. Coning the
boundary gives the stellar sphere with one additional vertex in Lemma 4.1.
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyNeighborly PreAbstractSimplicialComplex TopComb.StellarMoves
open PaperLib.PreAbstractSimplicialComplex

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

variable {d : ℕ} {S B : PreAbstractSimplicialComplex ℕ}

/-- Replacement of `B` by the cone on its boundary, with the fresh vertex
numbered `n` when the old vertices are numbered from zero. -/
def sew (S B : PreAbstractSimplicialComplex ℕ) (n d : ℕ) :=
  sdiffFacets S B (d-1) ⊔ disjJoin (point n) (B.pseudomanifoldBoundary (d-1))

/-- **Lemma 4.1**. Sewing preserves maximal neighborliness. -/
theorem sewing (hd : 2 ≤ d) (hs : Sphere d (d/2) n S)
    (hb : B.IsCombinatorialBall (d-1)) (hle : B ≤ S)
    (hw : ∀ T : Finset ℕ, T ⊆ range n → T.Nonempty → T.card ≤ d/2-1 → T ∈ B)
    (hr : ∀ T ∈ B, T.card ≤ d-d/2 → T ∈ B.pseudomanifoldBoundary (d-1)) :
    Sphere d (d/2) (n+1) (sew S B n d) := by
  let D := sdiffFacets S B (d-1)
  have hd' : 1 ≤ d-1 := by omega
  have hD : D.IsCombinatorialBall (d-1) :=
    hs.sphere.isCombinatorialBall_eraseFacets hd' hb hle
  have ha : {n} ∉ D := fun hm =>
    Nat.lt_irrefl _ (mem_range.mp (hs.ground _ (sdiffFacets_le _ _ _ hm)
      (mem_singleton_self _)))
  have he : sew S B n d = coneOff D n := by
    rw [sew,← pseudomanifoldBoundary_eraseFacets hd' hs.sphere hle,coneOff,
      ← pseudomanifoldBoundary_eq_manifoldBoundary hD.isCombinatorialManifold hd']
  refine ⟨he.symm ▸ isCombinatorialSphere_coneOff hD ha,?_,?_⟩
  · intro T ht i hi
    rw [he] at ht
    by_cases h : i = n
    · exact mem_range.mpr (by omega)
    have hi' : {i} ∈ deletion (coneOff D n) {n} :=
      mem_deletion.mpr ⟨mem_of_subset ht (singleton_subset_iff.mpr hi)
        (singleton_nonempty _),by simp [Ne.symm h]⟩
    rw [deletion_coneOff ha] at hi'
    exact range_mono (Nat.le_succ n)
      (hs.ground _ (sdiffFacets_le _ _ _ hi') (mem_singleton_self _))
  intro T ht hne hc
  rw [sew,mem_sup]
  by_cases hn : n ∈ T
  · right
    rw [mem_disjJoin_iff]
    by_cases h : T = {n}
    · exact .inl (mem_point.mpr h)
    have hh : T.erase n ⊆ range n := by
      intro i hi
      have := mem_range.mp (ht (mem_of_mem_erase hi))
      have := (mem_erase.mp hi).1
      exact mem_range.mpr (by omega)
    have hp := card_erase_of_mem hn
    have hm : (T.erase n).Nonempty := nonempty_iff_ne_empty.mpr fun hg =>
      ((erase_eq_empty_iff _ _).mp hg).elim hne.ne_empty h
    exact .inr (.inr ⟨_,mem_point.mpr rfl,T.erase n,
      hr _ (hw _ hh hm (by omega)) (by omega),by rw [singleton_union,insert_erase hn]⟩)
  have hh : T ⊆ range n := by
    intro i hi
    have := mem_range.mp (ht hi)
    have := ne_of_mem_of_not_mem hi hn
    exact mem_range.mpr (by omega)
  by_cases h : T ∈ B
  · exact .inr (mem_disjJoin_iff.mpr (.inr (.inl (hr _ h (by omega)))))
  obtain ⟨F,hF,hsub,hc'⟩ := hs.sphere.isPure.exists_coface (hs.neighbor _ hh hne hc)
  exact .inl (mem_sdiffFacets_iff.mpr ⟨hne,F,hF,hc',fun hm => h (mem_of_subset hm hsub hne),hsub⟩)

end TopComb.RelativeSqueezed
