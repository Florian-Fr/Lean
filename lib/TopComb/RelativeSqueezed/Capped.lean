module

public import TopComb.RelativeSqueezed.Cut
public import TopComb.RelativeSqueezed.Simplex

/-!
# Capping the complement of a k-stacked ball
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyNeighborly PreAbstractSimplicialComplex TopComb.StellarMoves
open PaperLib.PreAbstractSimplicialComplex

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

variable {K : PreAbstractSimplicialComplex ℕ}

/-- The complementary sphere tracks the faces on at most `k−1` vertices. -/
structure Capped (n k : ℕ) (I : Finset (Finset ℕ)) (K : PreAbstractSimplicialComplex ℕ) :
    Prop where
  sph : K.IsCombinatorialSphere (2*k-1)
  apex : {n+2} ∈ K
  away : ∀ T : Finset ℕ, T.card = 2*k → n+2 ∉ T →
    (T ∈ K ↔ T ∈ circle n k ∧ T ∉ body I)
  small : ∀ T ∈ circle n k, T.card < k → T ∈ K

namespace Capped

variable (h : Capped n k I K) (hk : 1 ≤ k)
include h hk

theorem deletes :
    (deletion K {n+2}).IsCombinatorialBall (2*k-1) ∧
    (deletion K {n+2}).pseudomanifoldBoundary (2*k-1) = link K {n+2} := by
  have hs := h.sph
  rw [show 2*k-1 = 2*k-2+1 by omega] at hs ⊢
  exact ⟨Pseudomanifold.IsCombinatorialSphere.isCombinatorialBall_deletion hs h.apex,
    Pseudomanifold.IsCombinatorialSphere.pseudomanifoldBoundary_deletion hs h.apex⟩

theorem contained : deletion K {n+2} ≤ circle n k := by
  intro T ht
  obtain ⟨U,hu,hs,hc⟩ := (h.deletes hk).1.isPure.exists_coface ht
  rw [mem_deletion,singleton_subset_iff] at hu
  exact mem_of_subset ((h.away U (by omega) hu.2).mp hu.1).1 hs (nonempty_of_mem ht)

variable (hi : ∀ X ∈ I, Tag n k X) (hn : 2*k ≤ n)
include hi hn

theorem complement : sdiffFacets (circle n k) (deletion K {n+2}) (2*k-1) = body I := by
  apply SetLike.ext
  intro T
  rw [mem_sdiffFacets_iff]
  constructor
  · rintro ⟨he,U,hu,hc,hm,hs⟩
    have hp := no_apex hk hn hu
    rw [mem_deletion,singleton_subset_iff,h.away _ (by omega) hp] at hm
    exact mem_of_subset (Classical.byContradiction fun hx => hm ⟨⟨hu,hx⟩,hp⟩) hs he
  · intro ht
    obtain ⟨he,X,hx,hs⟩ := mem_body.mp ht
    have hf := in_circle hk hn (hi X hx)
    have hc := facet_size (hi X hx)
    refine ⟨he,facet X,hf,by omega,?_,hs⟩
    intro hm
    have hnot := ((h.away _ hc (no_apex hk hn hf)).mp (mem_deletion.mp hm).1).2
    exact hnot (mem_body.mpr ⟨card_pos.mp (by omega),X,hx,Subset.rfl⟩)

theorem boundary : (body I).pseudomanifoldBoundary (2*k-1) = link K {n+2} := by
  rw [← h.complement hk hi hn, pseudomanifoldBoundary_eraseFacets (by omega)
    (circle_sphere hk hn).sphere (h.contained hk)]
  exact (h.deletes hk).2

theorem result : (body I).IsCombinatorialBall (2*k-1) ∧
    ∀ T ∈ body I, T.card < k → T ∈ (body I).pseudomanifoldBoundary (2*k-1) := by
  constructor
  · rw [← h.complement hk hi hn]
    exact (circle_sphere hk hn).sphere.isCombinatorialBall_eraseFacets (by omega)
      (h.deletes hk).1 (h.contained hk)
  intro T ht hc
  have hm := body_le hk hn hi ht
  rw [h.boundary hk hi hn,← (h.deletes hk).2,← inf_eraseFacets_eq_pseudomanifoldBoundary
    (by omega) (circle_sphere hk hn).sphere (h.deletes hk).1.isCombinatorialManifold
    (h.contained hk),h.complement hk hi hn]
  exact mem_inf.mpr ⟨ht,mem_deletion.mpr ⟨h.small _ hm hc,
    fun ha => no_apex hk hn hm (singleton_subset_iff.mp ha)⟩⟩

end Capped

theorem cap_layer (hi : Lower n k I) (he : I.Nonempty) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    ∃ K, Capped n k (layer I) K := by
  rcases hk.eq_or_lt with h|h
  · subst k
    have hm := (hi.relative_ball he le_rfl hn).1
    have hs := sub_circle hi le_rfl hn
    let D := outside n 1 (layer I)
    have hd : D.IsCombinatorialBall 1 :=
      (circle_sphere (by decide) hn).sphere.isCombinatorialBall_eraseFacets (by decide) hm hs
    have hp : {n+2} ∉ D :=
      fun h => no_apex le_rfl hn (sdiffFacets_le _ _ _ h) (mem_singleton_self _)
    refine ⟨_,isCombinatorialSphere_coneOff hd hp,singleton_mem_coneOff,?_,?_⟩
    · intro T ht ha
      have hh := congrArg (fun K : PreAbstractSimplicialComplex ℕ => T ∈ K) (deletion_coneOff hp)
      simp only [mem_deletion,singleton_subset_iff,ha,not_false_eq_true,and_true] at hh
      exact (iff_of_eq hh).trans (outside_top le_rfl ht)
    intro T ht hc
    have := card_pos.mpr (nonempty_of_mem ht)
    omega
  obtain ⟨K,hK⟩ := sweep hi he h hn
  exact ⟨K,hK.sph,hK.apex,hK.away,fun T hT hc => hK.small T hT hc.le⟩

end TopComb.RelativeSqueezed
