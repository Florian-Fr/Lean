module

public import TopComb.RelativeSqueezed.Transition

/-!
# The unique facet through the middle translate
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyNeighborly PreAbstractSimplicialComplex TopComb.StellarMoves
open PaperLib.PreAbstractSimplicialComplex

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

variable {K : PreAbstractSimplicialComplex ℕ}

/-- The last vertex of the ambient cyclic sphere is unavailable at a separated
transversal in the interior of the path. Thus only dominoes along the path occur. -/
theorem middle_cover (hx : Tag n k X) (hk : 1 ≤ k) (hn : 2*k ≤ n) (hc : T.card = 2*k)
    (ht : T ∈ circle n k) (hu : up X ⊆ T) :
    ∃ Z, Tag (n+1) k Z ∧ T = tile Z ∧ Below Z (up X) ∧ Below X Z := by
  have hp : n+1 ∉ T := fun hm =>
    circle_missing hk hn hx (mem_of_subset ht (insert_subset hm hu) (insert_nonempty _ _))
  obtain ⟨Z,hz,rfl⟩ := (circle_away hk hn hc hp).mp ht
  have hh := matching hx.spaced.shift hu (by rw [card_up,hx.card,hz.card])
  exact ⟨Z,hz,rfl,hh.1,below_shift.mp hh.2⟩

namespace Extension

variable (h : Extension n k I J X) (hs : Witness n k I K) (hk : 1 ≤ k) (hn : 2*k ≤ n)
include h hs hk hn

theorem middle (hc : T.card = 2*k) (hp : n+2 ∉ T) (hu : up (up X) ⊆ T) :
    T ∈ K ↔ T = facet (up X) := by
  rw [hs.away T hc hp]
  constructor
  · rintro ⟨ht,hno⟩
    obtain ⟨Z,hz,rfl,hl,hh⟩ := middle_cover h.hi hk hn hc ht hu
    obtain ⟨Y,rfl⟩ := decr (below_pos hh (h.lo.card.trans hz.card.symm))
    have hy : Tag n k Y := by
      have he := tag_down hz
      exact ⟨he.card,he.spaced,fun i hi => Nat.lt_of_succ_lt_succ (hz.lt _ (mem_up.mpr hi))⟩
    by_cases he : Y = up X
    · rw [he]; rfl
    have hm := h.of_ne (h.next.down h.high hy (below_shift.mp hl)) he
    exact (hno ((facet_mem h.old hk hy).mpr (mem_layer.mpr
      ⟨hm,fun hw => h.maximal hw hh⟩))).elim
  · intro he
    rw [he]
    exact ⟨in_circle hk hn h.hi,fun g => h.fresh (mem_layer.mp
      ((facet_mem h.old hk h.hi).mp g)).1⟩

theorem absent : mark (n+1) (up X) ∉ K := by
  intro hm
  have hx := h.hi
  have hp : n+2 ∉ up (up (up X)) := fun e => by
    have := hx.right _ e
    omega
  have ht : up (up (up X)) ∈ link K {n+2} := by
    rw [mem_link,union_comm,singleton_union]
    exact ⟨mem_of_subset hm (subset_insert _ _) (card_pos.mp (by simp [hx.card]; omega)),
      disjoint_singleton_right.mpr hp,hm⟩
  rw [← hs.boundary h.old hk hn] at ht
  obtain ⟨_,Y,hy,he⟩ := mem_body.mp (pseudomanifoldBoundary_le _ _ ht)
  have hh := (mem_layer.mp hy).1
  have h₁ := matching hx.spaced.shift.shift he
    (by simp [h.lo.card,(h.old.tag _ hh).card])
  exact h.maximal hh (below_shift.mp (below_shift.mp h₁.2))

end Extension

end TopComb.RelativeSqueezed
