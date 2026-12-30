module

public import TopComb.RelativeSqueezed.Stretch
public import TopComb.RelativeSqueezed.Antichain

/-!
# Differences of two squeezed balls
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyNeighborly PreAbstractSimplicialComplex TopComb.StellarMoves
open PaperLib.PreAbstractSimplicialComplex

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

variable {L S S' : Finset (Finset ℕ)}

/-- Once the paired switches end, one exchange suffices at each step. -/
theorem Cut.witness (h : Cut n k I L) (he : I.Nonempty) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    ∃ K, Capped n k (I \ L) K := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases hm : ∀ X, up X ∈ I → X ∈ L
    · rw [h.seed_eq hm]
      exact cap_layer h.outer he hk hn
    obtain ⟨X,ho,hx,h₀,hc,ha⟩ := h.step he hk hm
    obtain ⟨K,hK⟩ := ih _ (erase_ssubset hx) hc h₀
    exact ⟨_,hc.expand ha hK hk hn ho⟩

/-- **Lemma 3.11**, first assertion in coordinates starting at one. -/
theorem Cut.result (h : Cut n k I L) (he : I.Nonempty) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    (body (I \ L)).IsCombinatorialBall (2*k-1) ∧
      ∀ T ∈ body (I \ L), T.card < k → T ∈ (body (I \ L)).pseudomanifoldBoundary (2*k-1) := by
  obtain ⟨K,hK⟩ := h.witness he hk hn
  exact hK.result hk h.tag hn

/-- Strict comparison of antichains in §2.3. -/
def Before (S' S : Finset (Finset ℕ)) :=
  ∀ X ∈ S', ∃ Y ∈ S, Below (up X) Y

theorem Before.cut (hs : Family n k S) (h : Before S' S) :
    Cut n k (ideal n k S) (ideal n k S') := by
  refine ⟨ideal_lower _ _ _, ideal_lower _ _ _,?_⟩
  intro X hx
  obtain ⟨hx,U,hu,hl⟩ := mem_ideal.mp hx
  obtain ⟨Y,hy,hh⟩ := h U hu
  have hle := (below_shift.mpr hl).trans hh
  exact mem_ideal.mpr ⟨lower_tag (hs.tag _ hy) (card_up.trans hx.card) hx.spaced.shift hle,
    Y,hy,hle⟩

theorem difference (hi : Lower n k I) (hl : Lower n k L) (hk : 1 ≤ k) :
    sdiffFacets (body I) (body L) (2*k-1) = body (I \ L) := by
  apply SetLike.ext
  intro T
  rw [mem_sdiffFacets_iff,mem_body]
  have he (X : Finset ℕ) (hx : X ∈ I) : facet X ∈ body L ↔ X ∈ L := by
    have hX := hi.tag _ hx
    rw [top_body hl.tag (facet_size hX)]
    refine ⟨?_,fun h => ⟨_,h,rfl,card_pos.mp (by rw [facet_size hX]; omega)⟩⟩
    rintro ⟨Y,hy,heq,_⟩
    rwa [facet_inj hX (hl.tag _ hy) heq]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨F,hf,hc,ho,htf⟩
    obtain ⟨X,hx,rfl,_⟩ := (top_body hi.tag (by omega : F.card = 2*k)).mp hf
    exact ⟨X,mem_sdiff.mpr ⟨hx,mt (he X hx).mpr ho⟩,htf⟩
  rintro ⟨X,hx,h⟩
  obtain ⟨hx,hno⟩ := mem_sdiff.mp hx
  have hc := facet_size (hi.tag _ hx)
  exact ⟨facet X,mem_body.mpr ⟨card_pos.mp (by omega),X,hx,Subset.rfl⟩,by omega,
    mt (he X hx).mp hno,h⟩

/-- The general difference for two strictly comparable antichains. -/
theorem separated (hs : Family n k S) (he : S.Nonempty) (h : Before S' S)
    (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    let B := sdiffFacets (squeezed n k S) (squeezed n k S') (2*k-1)
    B.IsCombinatorialBall (2*k-1) ∧ ∀ T ∈ B, T.card < k → T ∈ B.pseudomanifoldBoundary (2*k-1) := by
  dsimp only [squeezed]
  rw [difference (ideal_lower _ _ _) (ideal_lower _ _ _) hk]
  exact (h.cut hs).result (hs.nonempty he) hk hn

end TopComb.RelativeSqueezed
