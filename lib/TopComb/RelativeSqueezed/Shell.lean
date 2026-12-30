module

public import TopComb.RelativeSqueezed.Ideal
public import TopComb.GTheorem.SqueezedBall

/-!
# The ordinary squeezed ball of an ideal
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyNeighborly PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

private theorem overlap {x : ℕ} (hx : Tag n k X) (hz : Tag n k Z)
    (hsub : (tile X).erase (x+1) ⊆ tile Z) (hw : weight Z < weight X) :
    facet Z ∩ facet X = (facet X).erase (x+2) := by
  have he (U : Finset ℕ) : facet U = up (tile U) := by simp [facet,tile,up,image_union]
  have h₁ : x+1 ∉ tile Z := by
    intro h
    have hh : tile X ⊆ tile Z := fun i hi => by
      by_cases heq : i = x+1
      · exact heq.symm ▸ h
      exact hsub (mem_erase.mpr ⟨heq,hi⟩)
    have heq := tile_inj hx.spaced hz.spaced (eq_of_subset_of_card_le hh
      (by rw [hx.spaced.card_tile,hz.spaced.card_tile,hx.card,hz.card]))
    exact hw.ne (congrArg weight heq.symm)
  rw [he,he]
  ext i
  cases i with
  | zero => simp
  | succ i =>
    simp only [mem_inter,mem_up,mem_erase]
    rw [show (i+1 ≠ x+2) = (i ≠ x+1) by apply propext; omega]
    exact ⟨fun h => ⟨ne_of_mem_of_not_mem h.1 h₁,h.2⟩,
      fun h => ⟨hsub (mem_erase.mpr h),h.2⟩⟩

theorem Lower.shell (hi : Lower n k I) (hk : 1 ≤ k) :
    (body I).IsShellable (2*k-1) := by
  obtain ⟨F,hF,hmem,hmono⟩ := GTheorem.exists_monotone_enumeration I weight
  have hm (i) : F i ∈ I := (hmem _).mpr ⟨i,rfl⟩
  apply isShellable_iff.mpr
  refine ⟨_,fun i => facet (F i),isShellingOrder_iff_finset.mpr ⟨fun i => ?_,?_⟩,?_⟩
  · rw [facet_size (hi.tag _ (hm i))]
    omega
  · intro i j hij
    have hx := hi.tag _ (hm j)
    have hy := hi.tag _ (hm i)
    have hc := hx.card.trans hy.card.symm
    have hne : ¬ Below (F j) (F i) :=
      fun h => (h.strict hc (fun e => hij.ne (hF e.symm))).not_ge (hmono _ _ hij.le)
    obtain ⟨x,hx',ho,hg⟩ := gap hx.spaced hy.spaced hc hne
    obtain ⟨Z,hz,hzx,hw,hs⟩ := slide hx hx' hg
    obtain ⟨l,rfl⟩ := (hmem _).mp (hi.down (hm j) hz hzx)
    have he := overlap hx hz hs hw
    refine ⟨l,x+2,not_le.mp fun h => hw.not_ge (hmono _ _ h),?_,?_,he⟩
    · exact mem_union.mpr (.inr (mem_up.mpr (mem_up.mpr hx')))
    rw [he]
    refine subset_erase.mpr ⟨inter_subset_right,fun h => ho ?_⟩
    have hm' := (mem_inter.mp h).1
    rwa [show facet (F i) = up (tile (F i)) by simp [facet,tile,up,image_union],mem_up] at hm'
  apply SetLike.ext
  intro T
  simp only [mem_body,mem_ofFacets_iff,hmem]
  aesop

theorem Lower.ball (hi : Lower n k I) (he : I.Nonempty) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    (body I).IsCombinatorialBall (2*k-1) := by
  have hc := circle_sphere hk hn
  have hl := body_le hk hn hi.tag
  have hs := hi.shell hk
  have hw : (body I).IsWeakPseudomanifold (2*k-1) := by
    refine isWeakPseudomanifold_iff.mpr ⟨hs.isPure,fun R hr => ?_⟩
    rw [isRidge_iff] at hr
    have hr' : (circle n k).IsRidge (2*k-1) R := isRidge_iff.mpr ⟨hl hr.1,hr.2⟩
    refine le_trans (Set.encard_le_encard ?_)
      ((isWeakPseudomanifold_iff.mp hc.sphere.isPseudomanifold.isWeakPseudomanifold).2 hr')
    intro F hf
    rw [mem_incidentFacets_iff] at hf ⊢
    exact ⟨hl hf.1,hf.2⟩
  have hb : body I ≠ ⊥ := by
    obtain ⟨X,hx⟩ := he
    have hne : (facet X).Nonempty := card_pos.mp (by rw [facet_size (hi.tag _ hx)]; omega)
    have h : facet X ∈ body I := mem_body.mpr ⟨hne,X,hx,Subset.rfl⟩
    intro hen
    rw [hen] at h
    exact h
  apply (isCombinatorialBall_or_isCombinatorialSphere_of_isShellable
    (by omega) hb hs hw).resolve_right
  intro h
  have h0 := hc.neighbor {0} (singleton_subset_iff.mpr (mem_range.mpr (by omega)))
    (singleton_nonempty _) (by simp; omega)
  rw [← eq_of_le_of_isCombinatorialSphere hl h hc.sphere] at h0
  obtain ⟨_,X,hx,hsub⟩ := mem_body.mp h0
  exact Nat.not_succ_le_zero _ (ground (hi.tag _ hx) (singleton_subset_iff.mp hsub)).1

end TopComb.RelativeSqueezed
