module

public import TopComb.OneStress.Core

/-!
# The cycle factor

The induced complex off the universal set is the link of each ridge
of the simplex on that set. It is therefore a cycle.
-/

@[expose] public section

noncomputable section

open TopComb.FaceRing TopComb.GTheorem TopComb.GNumbers TopComb.TriangulatedSurfaces
open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex Finset Module
open scoped Classical

namespace TopComb.OneStress

variable {ι k : Type*} [Field k] [CharP k 2] [DecidableEq ι] [Fintype ι]
  {K L : PreAbstractSimplicialComplex ι} {n : ℕ}

variable {U E : Finset ι} {x : ι}

open TopComb.Pseudomanifold

/-- The complex is the join of a cycle with the boundary of an
`(n-1)`-simplex. The face criterion uses the actual vertex labels. -/
def CycleJoin (K : PreAbstractSimplicialComplex ι) (n : ℕ) : Prop :=
  ∃ U : Finset ι, ∃ C : PreAbstractSimplicialComplex ι,
    U.card = n ∧ IsCycleComplex C ∧ verts C = rest K U ∧
    ∀ T, T ∈ K ↔ T.Nonempty ∧ ¬ U ⊆ T ∧ T \ U ∈ augFaces C

omit [CharP k 2] in
theorem cycle_of_sphere (h : IsGorensteinStar k K 1) : IsCycleComplex K := by
  refine isCycleComplex_iff.mpr ⟨Set.toFinite _, ?_, ?_⟩
  · refine isClosedWeakPseudomanifold_iff_encard.mpr
      ⟨h.isPure, fun R hR => ?_⟩
    obtain ⟨ha,hc⟩ := isRidge_iff.mp hR
    exact h.encard_incidentFacets (.inr ha) hc
  · have h₁ := (h.2 ∅ empty_mem_augFaces).1
    rw [link_empty, card_empty] at h₁
    exact isAcyclicBelow_two_iff.mp (h₁.mono (by omega))

namespace Prime

variable (H : Prime k K n) (hu : Core K n U) (hm : n + 3 < (verts K).card)
include H hu hm

theorem link_iff (hx : x ∈ U) :
    E ∈ K.link (U.erase x) ↔ E ∈ K ∧ E ⊆ rest K U := by
  constructor
  · rw [mem_link]
    rintro ⟨hk,hd,hke⟩
    refine ⟨hk,fun v hv => mem_sdiff.mpr ⟨subverts hk hv, fun hvu => ?_⟩⟩
    have he : v = x := by
      by_contra h
      exact disjoint_left.mp hd hv (mem_erase.mpr ⟨h,hvu⟩)
    subst v
    apply H.missing hu hm
    have hs : U ⊆ E ∪ U.erase x := by
      intro u hu'
      by_cases h : u = x
      · exact mem_union_left _ (h.symm ▸ hv)
      exact mem_union_right _ (mem_erase.mpr ⟨h,hu'⟩)
    exact face_of hke hs ⟨x,hx⟩
  · rintro ⟨hk,hs⟩
    refine mem_link.mpr ⟨hk,disjoint_left.mpr (fun v hv hv' =>
      (outside.mp (hs hv)).2 (mem_of_mem_erase hv')), ?_⟩
    rw [union_comm]
    exact H.extend hu hm hx hs (.inr hk)

theorem cycle_join : CycleJoin K n := by
  have hn := H.dim
  have hc := hu.size
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  let C := K.link (U.erase x)
  have hs : U.erase x ∈ K := by
    simpa using H.extend hu hm hx (empty_subset _) empty_mem_augFaces
  have hc' : (U.erase x).card = n-1 := by rw [card_erase_of_mem hx,hc]
  have hs' := H.sphere.link hs (by omega)
  rw [show n - (U.erase x).card = 1 by omega] at hs'
  refine ⟨U, C, hc, cycle_of_sphere hs'.isGorensteinStar, ?_, fun T => ?_⟩
  · ext v
    unfold C
    rw [vertex, H.link_iff hu hm hx, singleton_subset_iff]
    exact ⟨fun h => h.2, fun h => ⟨(outside.mp h).1,h⟩⟩
  constructor
  · intro ht
    refine ⟨(K.isRelLowerSet_faces ht).1,fun h => H.missing hu hm (face_of ht h ⟨x,hx⟩),?_⟩
    by_cases h : (T \ U).Nonempty
    · exact .inr ((H.link_iff hu hm hx).mpr ⟨face_of ht sdiff_subset h,
        sdiff_subset_sdiff (subverts ht) (Subset.refl _)⟩)
    exact .inl (not_nonempty_iff_eq_empty.mp h)
  · rintro ⟨ht,hsub,he⟩
    obtain ⟨y,hy,hy'⟩ := not_subset.mp hsub
    have hj : T \ U ⊆ rest K U ∧ T \ U ∈ augFaces K := by
      rcases he with h | h
      · rw [h]
        exact ⟨empty_subset _,empty_mem_augFaces⟩
      obtain ⟨hk,hs⟩ := (H.link_iff hu hm hx).mp h
      exact ⟨hs,.inr hk⟩
    refine face_of (H.extend hu hm hy hj.1 hj.2) ?_ ht
    intro v hv
    by_cases h : v ∈ U
    · exact mem_union_left _ (mem_erase.mpr ⟨ne_of_mem_of_not_mem hv hy',h⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hv,h⟩)

end Prime

end TopComb.OneStress
