module

public import TopComb.Elser.Leaves

/-! # Nonvanishing in terms of the block structure -/

@[expose] public section
noncomputable section
namespace TopComb.Elser
open Finset
open scoped Classical

variable {V E : Type}

variable {G : Graph V E} {D : Finset E} {A U W : Finset V} {x y : V} {e : E}

theorem hit_two (h : G.Hits U) (hs : U ⊆ G.v) (hn : 2 ≤ #G.v) : 2 ≤ #U := by
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < #G.v)
  obtain ⟨x,hx,_⟩ := h (side_whole hz hn)
  obtain ⟨y,hy,hy'⟩ := h (side_whole (hs hx) hn)
  exact one_lt_card.mpr ⟨y,hy,x,hx,(mem_erase.mp hy').1⟩

/-- Theorem 1.2(b) of arXiv:1905.11330, including the lower bound on
the number of leaf blocks. -/
theorem cut_signs (hg : G.Conn) (hl : G.Loopless) (hn : 2 ≤ #G.v)
    (hc : ∃ z, G.Cut z) :
    2 ≤ #G.leaves ∧ ∀ k, G.els k ≠ 0 ↔ #G.leaves ≤ k := by
  obtain ⟨U,hs,he,hu⟩ := exists_marks hg hc
  have ht := hit_two hu hs hn
  refine ⟨by omega,fun k => ?_⟩
  by_cases hk : 0 < k
  · have h := els_nonneg hg hk
    constructor
    · intro hne
      obtain ⟨W,_,_,hw,hm⟩ := (positive_iff hg hl hk).mp (by omega)
      exact (leaves_le hm).trans hw
    · intro hle
      exact ((positive_iff hg hl hk).mpr ⟨U,hs,card_pos.mp (by omega),he.le.trans hle,hu⟩).ne'
  have h := strict_zero hg hl hn
  have hn' : ¬ G.Solid := by
    obtain ⟨x,hx⟩ := hc
    exact fun hd => hx.2 (hd _ hx.1)
  have h' := h.2.not.mpr hn'
  have h₀ := h.1
  have : k = 0 := by omega
  subst k
  omega

end TopComb.Elser
