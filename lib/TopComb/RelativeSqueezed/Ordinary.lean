module

public import TopComb.RelativeSqueezed.General

/-!
# The ordinary squeezed ball as the empty inner ideal
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyNeighborly PreAbstractSimplicialComplex TopComb.StellarMoves
open PaperLib.PreAbstractSimplicialComplex

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

variable {S S' : Finset (Finset ℕ)}

/-- Theorem 2.4(1), shellability, PL and stackedness. -/
theorem ordinary (hs : Family n k S) (he : S.Nonempty) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    (squeezed n k S).IsShellable (2*k-1) ∧ Stacked k (k-1) (squeezed n k S) := by
  have hi := ideal_lower n k S
  have h : Cut n k (ideal n k S) ∅ :=
    ⟨hi,⟨by simp,by simp⟩,by simp⟩
  have hr := h.result (hs.nonempty he) hk hn
  rw [sdiff_empty] at hr
  exact ⟨hi.shell hk,hr.1,fun T ht hc => hr.2 T ht (by omega)⟩

private theorem terminal (hx : Tag n k X) (hy : Tag n k Y)
    (hf : facet X = Icc (n-2*k+1) n) : Below Y X := by
  intro a
  have h0 : (tail Y a).card ≤ k := (card_le_card (filter_subset _ _)).trans_eq hy.card
  have hs : Spaced (tail Y a) := fun i h h' => hy.spaced _ (mem_tail.mp h).1 (mem_tail.mp h').1
  have ht : Spaced (tail X a) := fun i h h' => hx.spaced _ (mem_tail.mp h).1 (mem_tail.mp h').1
  have hsub : tile (tail Y a) ⊆ Ico a n := by
    intro i h
    rcases mem_union.mp h with h|h
    · obtain ⟨h,hl⟩ := mem_tail.mp h
      exact mem_Ico.mpr ⟨hl,by have := hy.lt _ h; omega⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨hj,ha⟩ := mem_tail.mp hj
    exact mem_Ico.mpr ⟨by omega,hy.lt _ hj⟩
  have hcount := card_le_card hsub
  rw [hs.card_tile,Nat.card_Ico] at hcount
  have hcover : Icc (n - 2*(tail Y a).card + 2) n ⊆ facet (tail X a) := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_Icc.mp hi
    have hm : i ∈ facet X := by rw [hf]; exact mem_Icc.mpr ⟨by omega,hb⟩
    rcases mem_union.mp hm with h|h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_union.mpr (.inl (mem_up.mpr (mem_tail.mpr ⟨hj,by omega⟩)))
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
    exact mem_union.mpr (.inr (mem_up.mpr (mem_up.mpr (mem_tail.mpr ⟨ht,by omega⟩))))
  have hnum := card_le_card hcover
  rw [Nat.card_Icc,facet,ht.shift.card_tile,card_up] at hnum
  omega

/-- Theorem 2.4(1), neighborliness of the maximum ideal. -/
theorem ordinary_neighbor (hs : Family n k S) (hn : 2*k ≤ n) (hx : X ∈ S)
    (hf : facet X = Icc (n-2*k+1) n) (ht : T ⊆ Icc 1 n) (he : T.Nonempty)
    (hc : T.card ≤ k) : T ∈ squeezed n k S := by
  obtain ⟨Z,rfl⟩ := decr (show 0 ∉ T from fun h => by have := mem_Icc.mp (ht h); omega)
  have hr : Z ⊆ range n := fun _ h => mem_range.mpr (mem_Icc.mp (ht (mem_up.mpr h))).2
  rw [card_up] at hc
  obtain ⟨Y,hy,hl,hg,hu⟩ := Polytope.exists_dominoes hr
    (fun _ h _ => (card_le_card h).trans hc) hn
  have hY : Tag n k Y := ⟨hy,hg,hl⟩
  refine mem_body.mpr ⟨he,Y,mem_ideal.mpr ⟨hY,_,hx,terminal (hs.tag _ hx) hY hf⟩,?_⟩
  rw [show facet Y = up (tile Y) by simp [facet,tile,up,image_union]]
  exact image_mono _ hu

/-- Theorem 2.4(2), boundary determination for ordinary squeezed balls. -/
theorem ordinary_boundary (hs : Family n k S) (hs' : Family n k S') (he : S.Nonempty)
    (he' : S'.Nonempty) (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (h : (squeezed n k S).pseudomanifoldBoundary (2*k-1) =
      (squeezed n k S').pseudomanifoldBoundary (2*k-1)) :
    squeezed n k S = squeezed n k S' := by
  have hc := circle_sphere hk hn
  have h0 := hc.neighbor {0} (singleton_subset_iff.mpr (mem_range.mpr (by omega)))
    (singleton_nonempty _) (by simp; omega)
  obtain ⟨T,ht,h₀,hc'⟩ := hc.sphere.isPure.exists_coface h0
  have no (P : Finset (Finset ℕ)) : T ∉ squeezed n k P := by
    intro hm
    obtain ⟨_,X,hx,hsub⟩ := mem_body.mp hm
    have := ground ((ideal_lower _ _ _).tag _ hx) (hsub (singleton_subset_iff.mp h₀))
    omega
  exact unique (by omega) hc.sphere (body_le hk hn (ideal_lower _ _ _).tag)
    (body_le hk hn (ideal_lower _ _ _).tag) (ordinary hs he hk hn).2.1.isPure
    (ordinary hs' he' hk hn).2.1.isPure h ht hc' (iff_of_false (no _) (no _))

end TopComb.RelativeSqueezed
