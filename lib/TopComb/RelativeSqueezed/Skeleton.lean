module

public import TopComb.RelativeSqueezed.Witness

/-!
# Small faces before the first exchange
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyNeighborly PreAbstractSimplicialComplex TopComb.StellarMoves
open PaperLib.PreAbstractSimplicialComplex

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

/-- The complementary subcomplex in the cyclic sphere with two extra vertices. -/
def outside (n k : ℕ) (I : Finset (Finset ℕ)) :=
  sdiffFacets (circle n k) (body I) (2*k-1)

theorem outside_top (hk : 1 ≤ k) (hc : T.card = 2*k) :
    T ∈ outside n k I ↔ T ∈ circle n k ∧ T ∉ body I := by
  rw [outside,mem_sdiffFacets_iff]
  constructor
  · rintro ⟨_,U,hu,hc',ho,hs⟩
    rw [eq_of_subset_of_card_le hs (by omega)]
    exact ⟨hu,ho⟩
  exact fun ⟨hm,ho⟩ => ⟨card_pos.mp (by omega),_,hm,by omega,ho,Subset.rfl⟩

theorem outside_of_avoids (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (ht : T ∈ circle n k) (ho : T ∉ body I) : T ∈ outside n k I := by
  obtain ⟨U,hu,hsub,hc⟩ := (circle_sphere hk hn).sphere.isPure.exists_coface ht
  exact mem_sdiffFacets_iff.mpr ⟨nonempty_of_mem ht,U,hu,hc,
    fun hm => ho (mem_of_subset hm hsub (nonempty_of_mem ht)),hsub⟩

private theorem through_one (hi : Lower n k I) (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (ht : T ∈ circle n k) (hc : T.card ≤ k) (h1 : 1 ∈ T) :
    T ∈ outside n k I := by
  have h₀ : insert 0 T ∈ circle n k := by
    apply (circle_iff hk hn (insert_subset (mem_range.mpr (by omega))
      ((circle_sphere hk hn).ground _ ht)) (by have := card_insert_le 0 T; omega)).mpr
    refine ⟨insert_nonempty _ _,?_⟩
    intro Y hy hs _
    have hsmall : (insert 0 T).card ≤ k+1 := (card_insert_le _ _).trans (by omega)
    have hne : Y ≠ insert 0 T := fun e =>
      hs 0 (e.symm ▸ mem_insert_self _ _) (e.symm ▸ mem_insert_of_mem h1)
    have := card_lt_card (ssubset_of_subset_of_ne hy hne)
    omega
  refine mem_of_subset (outside_of_avoids hk hn h₀ ?_) (subset_insert _ _) (nonempty_of_mem ht)
  intro hm
  obtain ⟨_,X,hx,hs⟩ := mem_body.mp hm
  have := ground (hi.tag X hx) (hs (mem_insert_self _ _))
  omega

private theorem avoids_one (hi : Lower n k I) (hb : ∀ X ∈ I, 0 ∈ X)
    (hk : 1 ≤ k) (hn : 2*k ≤ n) (ht : T ∈ body I) (hc : T.card ≤ k) (h1 : 1 ∉ T) :
    T ∈ outside n k I := by
  obtain ⟨he,X,hx,hsub⟩ := mem_body.mp ht
  have h₀ : 0 ∉ T := fun hm => by have := ground (hi.tag X hx) (hsub hm); omega
  obtain ⟨Z,rfl⟩ := decr h₀
  obtain ⟨Y,rfl⟩ := decr (show 0 ∉ Z from fun h => h1 (mem_up.mpr h))
  have hr : Y ⊆ range n := by
    intro i hi'
    have := ground (hi.tag X hx) (hsub (mem_up.mpr (mem_up.mpr hi')))
    exact mem_range.mpr (by omega)
  rw [card_up,card_up] at hc
  obtain ⟨D,hc',hl,hsp,hs⟩ := Polytope.exists_dominoes hr
    (fun _ hs _ => (card_le_card hs).trans hc) hn
  have hd : Tag n k D := ⟨hc',hsp,hl⟩
  let U := tile (up (up D))
  have hU : U.card = 2*k := by
    unfold U
    rw [hd.spaced.shift.shift.card_tile]
    simp [hc']
  have hv : U ⊆ range (n+2) := by
    intro i him
    rcases mem_union.mp him with h|h
    · exact mem_range.mpr (by have := hd.right _ h; omega)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (by have := hd.right _ hj; omega)
  have hf : U ∈ circle n k := by
    apply (circle_iff hk hn hv (by omega)).mpr
    refine ⟨card_pos.mp (by omega),fun W hw hW _ => ?_⟩
    exact (Spaced.card_le hW hw).trans_eq (by simp [hc'])
  have hu : up (up Y) ⊆ U := by
    have hD : up (up (tile D)) = U := by simp [U,tile,up,image_union]
    rw [← hD]
    exact image_mono _ (image_mono _ hs)
  refine mem_of_subset ((outside_top hk hU).mpr ⟨hf,?_⟩) hu he
  intro hm
  obtain ⟨W,hw,heq,_⟩ := (top_body hi.tag hU).mp hm
  have hone : 1 ∈ U := heq.symm ▸ (show 1 ∈ facet W from
    mem_union.mpr (.inl (mem_up.mpr (hb _ hw))))
  simp [U,tile] at hone

theorem initial_small (hi : Lower n k I) (hb : ∀ X ∈ I, 0 ∈ X)
    (hk : 1 ≤ k) (hn : 2*k ≤ n) (ht : T ∈ circle n k) (hc : T.card ≤ k) :
    T ∈ outside n k I := by
  by_cases h : T ∈ body I
  · by_cases h1 : 1 ∈ T
    · exact through_one hi hk hn ht hc h1
    exact avoids_one hi hb hk hn h hc h1
  exact outside_of_avoids hk hn ht h

end TopComb.RelativeSqueezed
