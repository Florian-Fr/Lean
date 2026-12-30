module

public import TopComb.RelativeSqueezed.Ideal
public import TopComb.ManyNeighborly.Balls

/-!
# The coned complement

The ambient cyclic sphere has two extra vertices, one on each side of the
interval of labels. The final vertex `n+2` caps the complementary ball.
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyNeighborly PreAbstractSimplicialComplex TopComb.StellarMoves
open PaperLib.PreAbstractSimplicialComplex

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

variable {K : PreAbstractSimplicialComplex ℕ}

/-- All possible configurations beginning at the first position belong to the ideal. -/
def Wide (n k : ℕ) (I : Finset (Finset ℕ)) :=
  ∀ X, Tag n k X → 0 ∈ X → X ∈ I

/-- A sphere whose antistar is the complement of the relative layer.
The skeleton of the cyclic sphere survives, and, in the wide case,
the link of the apex contains the skeleton specified by Theorem 3.1. -/
structure Witness (n k : ℕ) (I : Finset (Finset ℕ)) (K : PreAbstractSimplicialComplex ℕ) :
    Prop where
  sph : K.IsCombinatorialSphere (2*k-1)
  apex : {n+2} ∈ K
  away : ∀ T : Finset ℕ, T.card = 2*k → n+2 ∉ T →
    (T ∈ K ↔ T ∈ circle n k ∧ T ∉ relative I)
  small : ∀ T ∈ circle n k, T.card ≤ k → T ∈ K
  full : Wide n k I → ∀ T : Finset ℕ, T ⊆ Icc 1 n → T.Nonempty →
    T.card ≤ k-1 → insert (n+2) T ∈ K

theorem no_apex (hk : 1 ≤ k) (hn : 2*k ≤ n) (ht : T ∈ circle n k) : n+2 ∉ T :=
  fun h => Nat.lt_irrefl _ (mem_range.mp ((circle_sphere hk hn).ground _ ht h))

theorem sub_circle (hi : Lower n k I) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    relative I ≤ circle n k := body_le hk hn fun _ h => hi.tag _ (mem_layer.mp h).1

theorem Witness.deletes (h : Witness n k I K) (hk : 1 ≤ k) :
    (deletion K {n+2}).IsCombinatorialBall (2*k-1) ∧
    (deletion K {n+2}).pseudomanifoldBoundary (2*k-1) = link K {n+2} := by
  have hs := h.sph
  rw [show 2*k-1 = 2*k-2+1 by omega] at hs ⊢
  exact ⟨Pseudomanifold.IsCombinatorialSphere.isCombinatorialBall_deletion hs h.apex,
    Pseudomanifold.IsCombinatorialSphere.pseudomanifoldBoundary_deletion hs h.apex⟩

theorem Witness.contained (h : Witness n k I K) (hk : 1 ≤ k) :
    deletion K {n+2} ≤ circle n k := by
  intro T ht
  obtain ⟨U,hu,hs,hc⟩ := (h.deletes hk).1.isPure.exists_coface ht
  rw [mem_deletion,singleton_subset_iff] at hu
  exact mem_of_subset ((h.away U (by omega) hu.2).mp hu.1).1 hs (nonempty_of_mem ht)

theorem Witness.complement (h : Witness n k I K) (hi : Lower n k I) (hk : 1 ≤ k)
    (hn : 2*k ≤ n) :
    sdiffFacets (circle n k) (deletion K {n+2}) (2*k-1) = relative I := by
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
    have hg := hi.tag _ (mem_layer.mp hx).1
    have hf := in_circle hk hn hg
    have hc := facet_size hg
    refine ⟨he,facet X,hf,by omega,?_,hs⟩
    intro hm
    have hnot := ((h.away _ hc (no_apex hk hn hf)).mp (mem_deletion.mp hm).1).2
    exact hnot ((facet_mem hi hk hg).mpr hx)

theorem Witness.ball (h : Witness n k I K) (hi : Lower n k I) (hk : 1 ≤ k)
    (hn : 2*k ≤ n) : (relative I).IsCombinatorialBall (2*k-1) := by
  rw [← h.complement hi hk hn]
  exact (circle_sphere hk hn).sphere.isCombinatorialBall_eraseFacets (by omega)
    (h.deletes hk).1 (h.contained hk)

theorem Witness.boundary (h : Witness n k I K) (hi : Lower n k I) (hk : 1 ≤ k)
    (hn : 2*k ≤ n) :
    (relative I).pseudomanifoldBoundary (2*k-1) = link K {n+2} := by
  rw [← h.complement hi hk hn, pseudomanifoldBoundary_eraseFacets (by omega)
    (circle_sphere hk hn).sphere (h.contained hk)]
  exact (h.deletes hk).2

theorem Witness.stacked (h : Witness n k I K) (hi : Lower n k I) (hk : 1 ≤ k)
    (hn : 2*k ≤ n) (ht : T ∈ relative I) (hc : T.card ≤ k) :
    T ∈ (relative I).pseudomanifoldBoundary (2*k-1) := by
  have hm := sub_circle hi hk hn ht
  rw [h.boundary hi hk hn,← (h.deletes hk).2,← inf_eraseFacets_eq_pseudomanifoldBoundary
    (by omega) (circle_sphere hk hn).sphere (h.deletes hk).1.isCombinatorialManifold
    (h.contained hk),h.complement hi hk hn]
  exact mem_inf.mpr ⟨ht,mem_deletion.mpr ⟨h.small _ hm hc,
    fun h' => no_apex hk hn hm (singleton_subset_iff.mp h')⟩⟩

end TopComb.RelativeSqueezed
