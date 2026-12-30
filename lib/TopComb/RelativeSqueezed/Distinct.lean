module

public import TopComb.RelativeSqueezed.Main

/-!
# Recovering an antichain from its relative ball and sphere
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyNeighborly PreAbstractSimplicialComplex TopComb.StellarMoves
open PaperLib.PreAbstractSimplicialComplex

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

variable {S S' : Finset (Finset ℕ)}

theorem Family.maximal (hs : Family n k S) (hk : 1 ≤ k) (hx : X ∈ S) :
    X ∈ layer (ideal n k S) := by
  refine mem_layer.mpr ⟨hs.sub hx,fun hh => ?_⟩
  obtain ⟨_,Y,hy,hl⟩ := mem_ideal.mp hh
  obtain rfl := hs.anti _ hx _ hy ((below_up X).trans hl)
  have hn : up X ≠ X := by
    intro e
    have hh := congrArg weight e
    rw [weight_up,(hs.tag _ hx).card] at hh
    omega
  have hlt := hl.strict card_up hn
  rw [weight_up] at hlt
  omega

theorem Family.compare (hs : Family n k S) (hs' : Family n k S') (hk : 1 ≤ k)
    (h : ball n k S ≤ ball n k S') (hx : X ∈ S) : ∃ Y ∈ S', Below X Y := by
  rw [hs.difference hk,hs'.difference hk] at h
  have hf := (facet_mem (ideal_lower n k S) hk (hs.tag _ hx)).mpr (hs.maximal hk hx)
  have hm := (facet_mem (ideal_lower n k S') hk (hs.tag _ hx)).mp (h hf)
  exact (mem_ideal.mp (mem_layer.mp hm).1).2

private theorem recover (hs : Family n k S) (hs' : Family n k S') (hk : 1 ≤ k)
    (h : ball n k S = ball n k S') : S ⊆ S' := by
  intro X hx
  obtain ⟨Y,hy,hl⟩ := hs.compare hs' hk h.le hx
  obtain ⟨Z,hz,hg⟩ := hs'.compare hs hk h.ge hy
  obtain rfl := hs.anti _ hx _ hz (hl.trans hg)
  by_contra hno
  have hc := (hs.tag _ hx).card.trans (hs'.tag _ hy).card.symm
  have hn : X ≠ Y := fun e => hno (e.symm ▸ hy)
  exact (hl.strict hc hn).not_ge (hg.strict hc.symm (Ne.symm hn)).le

/-- The injectivity used in the proof of Theorem 4.2. -/
theorem ball_injective (hs : Family n k S) (hs' : Family n k S') (hk : 1 ≤ k)
    (h : ball n k S = ball n k S') : S = S' :=
  Subset.antisymm (recover hs hs' hk h) (recover hs' hs hk h.symm)

/-- Relative squeezed spheres from distinct nonempty antichains are distinct. -/
theorem sphere_injective (hs : Family n k S) (hs' : Family n k S') (he : S.Nonempty)
    (he' : S'.Nonempty) (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (h : (ball n k S).pseudomanifoldBoundary (2*k-1) =
      (ball n k S').pseudomanifoldBoundary (2*k-1)) : S = S' :=
  ball_injective hs hs' hk (determined hs hs' he he' hk hn h)

end TopComb.RelativeSqueezed
