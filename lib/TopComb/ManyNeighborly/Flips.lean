module

public import TopComb.StellarMoves.Pachner
public import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere

/-!
# Bistellar exchanges and a distinguished vertex

In a sphere, one facet off the distinguished vertex above a ridge forces the
other facet to use that vertex. A comparison of two such sets of facets checks
the second move of an exchange.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb.StellarMoves

namespace TopComb.ManyNeighborly

variable {d p : ℕ} {K L : PreAbstractSimplicialComplex ℕ} {P D T R : Finset ℕ}

private theorem cofacets (h : K.IsCombinatorialSphere d) (hr : R ∈ K) (hc : R.card = d) :
    ∃ U V, U ≠ V ∧ ∀ T, (T ∈ K ∧ R ⊆ T ∧ T.card = d+1) ↔ T = U ∨ T = V := by
  obtain ⟨hw,hb⟩ := isClosedWeakPseudomanifold_iff.mp h.isClosedWeakPseudomanifold
  have he : K.IsRidge d R := isRidge_iff.mpr ⟨hr,hc⟩
  obtain ⟨-,U,V,hne,heq⟩ := isInteriorRidge_iff_exists_pair.mp
    ((hw.isBoundaryRidge_or_isInteriorRidge he).resolve_left
      (pseudomanifoldBoundary_eq_bot_iff.mp hb R))
  exact ⟨U,V,hne, fun T => by rw [← mem_incidentFacets_iff, heq]; rfl⟩

private theorem apex_of_unique (h : K.IsCombinatorialSphere d)
    (hr : R ∈ K) (hc : R.card = d)
    (hu' : ∀ U, U ∈ K → R ⊆ U → U.card = d+1 → p ∉ U → U = T) : insert p R ∈ K := by
  obtain ⟨U,V,hne,he⟩ := cofacets h hr hc
  obtain ⟨hu,hs,hl⟩ := (he U).mpr (.inl rfl)
  obtain ⟨hv,hs',hl'⟩ := (he V).mpr (.inr rfl)
  by_cases hpu : p ∈ U
  · exact mem_of_subset hu (insert_subset hpu hs) (insert_nonempty _ _)
  by_cases hpv : p ∈ V
  · exact mem_of_subset hv (insert_subset hpv hs') (insert_nonempty _ _)
  exact (hne ((hu' U hu hs hl hpu).trans (hu' V hv hs' hl' hpv).symm)).elim

/-- The link criterion for bistellar moves, checked on ridges. -/
theorem flip (h : K.IsCombinatorialSphere d) (hp : P.Nonempty) (hd : 2 ≤ D.card)
    (he : P.card + D.card = d + 2) (hs : Disjoint P D) (hn : D ∉ K)
    (hf : ∀ x ∈ D, P ∪ D.erase x ∈ K) :
    (bistellarMove K P D).IsCombinatorialSphere d := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by omega)
  have hm := mem_of_subset (hf x hx) subset_union_left hp
  have hle : simplexBoundary D ≤ link K P := by
    intro U hu
    obtain ⟨hne,hss⟩ := mem_simplexBoundary.mp hu
    obtain ⟨x,hx,hxu⟩ := not_subset.mp hss.2
    have hu' : U ∪ P ∈ K := by
      rw [union_comm]
      exact mem_of_subset (hf x hx) (union_subset_union (Subset.refl _)
        (subset_erase.mpr ⟨hss.1,hxu⟩)) (hp.mono subset_union_left)
    exact mem_link.mpr ⟨mem_of_subset hu' subset_union_left hne,
      disjoint_of_subset_left hss.1 hs.symm, hu'⟩
  have hl := eq_of_le_of_isCombinatorialSphere hle
    (isCombinatorialSphere_simplexBoundary (n := d - P.card) (by omega))
    (h.isCombinatorialSphere_link hm (by omega))
  have hb : IsBistellarMove K (bistellarMove K P D) :=
    ⟨P,D,hm,⟨x,hx⟩,hn,hl.symm,rfl⟩
  exact (hb.stellarEquivalent h.finite_faces).isCombinatorialSphere_iff.mp h

/-- A facet unique off `p` through `P` allows the first flip. -/
theorem remove (h : K.IsCombinatorialSphere d) (hp : P.Nonempty) (hd : D.Nonempty)
    (he : P.card + D.card = d + 1) (hs : Disjoint P D) (hdp : p ∉ D)
    (hn : insert p D ∉ K) (hm : P ∪ D ∈ K)
    (hu : ∀ U, U ∈ K → P ⊆ U → U.card = d+1 → p ∉ U → U = P ∪ D) (hsp : p ∉ P) :
    (bistellarMove K P (insert p D)).IsCombinatorialSphere d := by
  have hdp' := card_insert_of_notMem hdp
  have := card_pos.mpr hd
  apply flip h hp (by omega) (by omega) (disjoint_insert_right.mpr ⟨hsp,hs⟩) hn
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · rwa [erase_insert hdp]
  have hne : x ≠ p := ne_of_mem_of_not_mem hx hdp
  rw [erase_insert_of_ne hne.symm, union_insert]
  have hr : P ∪ D.erase x ∈ K := mem_of_subset hm
    (union_subset_union (Subset.refl _) (erase_subset x D)) (hp.mono subset_union_left)
  apply apex_of_unique (T := P ∪ D) h hr
  · rw [card_union_of_disjoint (disjoint_of_subset_right (erase_subset _ _) hs),
      card_erase_of_mem hx]
    omega
  · exact fun U hU hru => hu U hU (subset_union_left.trans hru)

private theorem missing_apex (h : K.IsCombinatorialSphere d)
    (hl : L.IsCombinatorialSphere d) (ht : T ∈ L) (hr : R ⊆ T) (hc : R.card = d)
    (htc : T.card = d + 1) (hp : insert p R ∉ L) (hd : 1 ≤ d)
    (hs : ∀ U, R ⊆ U → U.card = d+1 → p ∉ U → (U ∈ K ↔ U ∈ L ∧ U ≠ T)) :
    insert p R ∈ K := by
  have hrn := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨U,V,hne,he⟩ := cofacets hl (mem_of_subset ht hr hrn) hc
  have htp := (he T).mp ⟨ht,hr,htc⟩
  obtain ⟨W,hw,hwt,hw'⟩ : ∃ W, W ∈ L ∧ W ≠ T ∧ R ⊆ W ∧ W.card = d+1 := by
    rcases htp with rfl|rfl
    · obtain ⟨h₁,h₂,h₃⟩ := (he V).mpr (.inr rfl)
      exact ⟨V,h₁,hne.symm,h₂,h₃⟩
    · obtain ⟨h₁,h₂,h₃⟩ := (he U).mpr (.inl rfl)
      exact ⟨U,h₁,hne,h₂,h₃⟩
  have hpw : p ∉ W := fun hp' =>
    hp (mem_of_subset hw (insert_subset hp' hw'.1) (insert_nonempty _ _))
  have hkw := (hs _ hw'.1 hw'.2 hpw).mpr ⟨hw,hwt⟩
  apply apex_of_unique (T := W) h (mem_of_subset hkw hw'.1 hrn) hc
  intro Z hz hrz hcz hpz
  obtain ⟨hz',hzt⟩ := (hs _ hrz hcz hpz).mp hz
  have hwuv := (he W).mp ⟨hw,hw'⟩
  have hzuv := (he Z).mp ⟨hz',hrz,hcz⟩
  rcases htp with h|h <;> rcases hwuv with a|a <;> rcases hzuv with b|b <;> grind

/-- Compared to `L`, only the facet `P ∪ D` is missing in the non-apical
part through `P`. The inverse type of flip puts that facet back. -/
theorem restore (h : K.IsCombinatorialSphere d) (hl : L.IsCombinatorialSphere d)
    (hd : 2 ≤ D.card) (he : P.card + D.card = d + 1)
    (hs : Disjoint P D) (hp : p ∉ P) (hdp : p ∉ D) (hn : D ∉ K)
    (ht : P ∪ D ∈ L) (hx : insert p P ∉ L)
    (hu : ∀ U, P ⊆ U → U.card = d+1 → p ∉ U → (U ∈ K ↔ U ∈ L ∧ U ≠ P ∪ D)) :
    (bistellarMove K (insert p P) D).IsCombinatorialSphere d := by
  have := card_insert_of_notMem hp
  apply flip h (insert_nonempty _ _) hd (by omega) (disjoint_insert_left.mpr ⟨hdp,hs⟩) hn
  intro x hxd
  rw [insert_union]
  apply missing_apex h hl ht (union_subset_union (Subset.refl _) (erase_subset _ _))
  · rw [card_union_of_disjoint (disjoint_of_subset_right (erase_subset _ _) hs),
      card_erase_of_mem hxd]
    omega
  · rwa [card_union_of_disjoint hs]
  · exact fun hm => hx (mem_of_subset hm (insert_subset_insert _ subset_union_left)
      (insert_nonempty _ _))
  · omega
  · exact fun U hr => hu U (subset_union_left.trans hr)

end TopComb.ManyNeighborly
