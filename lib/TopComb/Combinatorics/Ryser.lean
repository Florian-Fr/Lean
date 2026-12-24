module

public import TopComb.Combinatorics.TripartiteLinks
public import TopComb.Combinatorics.MatchingWidthPartial

/-!
# Ryser's conjecture for tripartite hypergraphs

Ron Aharoni, *Ryser's conjecture for tripartite 3-graphs*, Combinatorica 21 (2001),
1–4. If every cover has size greater than twice the matching number, the bipartite
links satisfy the matching-width criterion with deficiency one less than the number
of unmatched vertices in the first class. Lifting the resulting representatives
increases the matching number, a contradiction.
-/

@[expose] public section

open Finset

namespace TopComb

namespace Tripartite.Parts

theorem ryser {V : Type} [Fintype V] [DecidableEq V] {H : Hypergraph V}
    (P : Parts H) : H.vertexCoverNum ≤ 2 * H.matchingNum := by
  classical
  let n := Fintype.card (P.part 0)
  let ν := H.matchingNum.toNat
  have he : (ν : ℕ∞) = H.matchingNum := ENat.natCast_toNat (H.matchingNum_lt_top (Set.toFinite _)).ne
  have hn : H.vertexCoverNum ≤ (n : ℕ∞) := by
    simpa only [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, n] using P.first_cover
  by_contra! hbad
  rw [← he] at hbad
  have hlt : 2 * ν < n := by exact_mod_cast hbad.trans_le hn
  let d := n - (ν + 1)
  have hw : ∀ I : Finset (P.part 0), I.Nonempty →
      MatchingWidth.MatchingWidthGE (I.biUnion P.link) (I.card - d) := by
    intro I _
    obtain ⟨M, hm, hd, hl⟩ := P.link_matching I
    have hc : 2 * ν < M.card + (n - I.card) := by exact_mod_cast hbad.trans_le hl
    have hi : I.card ≤ n := card_le_univ _
    apply MatchingWidth.of_large_matching hm hd
    · intro B hb
      obtain ⟨i, -, hbi⟩ := mem_biUnion.mp hb
      exact (P.link_size hbi).le
    · unfold d
      omega
  obtain ⟨S, hs, A, ha, hd⟩ := MatchingWidth.exists_partial_representatives P.link d hw
  have hb := P.lift_matching S A ha hd
  rw [← he, Nat.cast_le] at hb
  change n ≤ S.card + d at hs
  unfold d at hs
  omega

end Tripartite.Parts

/-- Aharoni's theorem in the formulation of the Ryser conjecture in PaperLib. -/
theorem ryserConjectureFor_three : Hypergraph.RyserConjectureFor 3 := by
  intro n H hp
  obtain ⟨P, hdis, hun, hone⟩ := hp
  simpa using (Tripartite.Parts.ryser (H := H) ⟨P, hdis, hun, hone⟩)

/-- A finite tripartite hypergraph admits a vertex cover of size at most twice
the size of a largest matching. -/
theorem ryser_tripartite {V : Type*} {H : Hypergraph V} (hfin : H.vertexSet.Finite)
    (hp : H.IsPartite 3) : H.vertexCoverNum ≤ 2 * H.matchingNum := by
  simpa using ryserConjectureFor_three.vertexCoverNum_le hfin hp

end TopComb
