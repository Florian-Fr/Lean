module

public import TopComb.PuzzleStability.Lines

/-!
# Rectangular grids with a marked edge

The complement of a horizontal edge is connected if the width is
at least three, if the edge lies on the top boundary, or if the
height is two.
-/

@[expose] public section

noncomputable section

open Finset Equiv

namespace TopComb.PuzzleStability

variable {α : Type} [DecidableEq α] {n : ℕ} {E : α → α → Prop}

variable {w h : ℕ}

namespace Grid

variable (G : Grid E w h) {i j : Fin w} {r s : Fin h}

theorem escape (i j : Fin w) (u : Fin w) (v : Fin h)
    (hs : s ≠ r) (hv : v ≠ r) (hsize : 3 ≤ w ∨ r.val = 0 ∨ h = 2) :
    G.route i j r n (G.site (u,v)) (G.site (i,s)) := by
  rcases hsize with hw | hr | hh
  · have hc : ∃ c : Fin w, c ≠ i ∧ c ≠ j := by
      by_cases ha : i.val ≠ 0 ∧ j.val ≠ 0
      · exact ⟨⟨0,by omega⟩,by simp [Fin.ext_iff]; omega,
          by simp [Fin.ext_iff]; omega⟩
      by_cases hb : i.val ≠ 1 ∧ j.val ≠ 1
      · exact ⟨⟨1,by omega⟩,by simp [Fin.ext_iff]; omega,
          by simp [Fin.ext_iff]; omega⟩
      exact ⟨⟨2,by omega⟩,by simp [Fin.ext_iff]; omega,
          by simp [Fin.ext_iff]; omega⟩
    obtain ⟨c,hc⟩ := hc
    exact ((G.across i j r _ hv u c).trans (G.along i j r _ hc v s)).trans
      (G.across i j r _ hs c i)
  · refine (G.across i j r _ hv u i).trans ?_
    refine line trans_equiv (fun y => G.site (i,y)) 1
      (fun x y hx he => ?_) v s (by omega) (by omega)
    exact Transport.adjacent (G.column i x y (.inl he))
      (by simp [G.site.injective.eq_iff,show x ≠ r by omega])
      (by simp [G.site.injective.eq_iff,show y ≠ r by omega])
  have he : v = s := by omega
  subst v
  exact G.across i j r _ hs u i

theorem to_target (i j : Fin w) (hs : s ≠ r) (hsize : 3 ≤ w ∨ r.val = 0 ∨ h = 2)
    (x : α) (hx : x ≠ G.site (i,r) ∧ x ≠ G.site (j,r)) :
    G.route i j r n x (G.site (i,s)) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := G.site.surjective x
  by_cases hv : v = r
  · subst v
    have hu : u ≠ i ∧ u ≠ j := by simpa [G.site.injective.eq_iff] using hx
    exact (G.along i j r u hu r s).trans (G.across i j r _ hs u i)
  exact G.escape i j u v hs hv hsize

variable [Fintype α]

theorem pair (hn : n + 2 ≤ Fintype.card α) (he : Next i j) (hh : 2 ≤ h)
    (hsize : 3 ≤ w ∨ r.val = 0 ∨ h = 2) :
    Exchange E n (G.site (i,r)) (G.site (j,r)) := by
  obtain ⟨s,hs⟩ := neighbor hh r
  refine around hn (G.row i j r he) (G.column i r s hs) (G.column j r s hs)
    (G.row i j s he) ?_ ?_ ?_ (fun x y hx hy => ?_)
  · simp [G.site.injective.eq_iff,hs.ne.symm]
  · simp [G.site.injective.eq_iff,hs.ne.symm]
  · simp [G.site.injective.eq_iff,he.ne]
  exact (G.to_target i j hs.ne.symm hsize x hx).trans (G.to_target i j hs.ne.symm hsize y hy).symm

theorem row_exchange (hn : n + 2 ≤ Fintype.card α) (hh : 2 ≤ h)
    (hsize : 3 ≤ w ∨ r.val = 0 ∨ h = 2) (i j : Fin w) :
    Exchange E n (G.site (i,r)) (G.site (j,r)) :=
  line exch_equiv (fun x => G.site (x,r)) 0
    (fun _ _ _ he => G.pair hn (.inl he) hh hsize) i j (Nat.zero_le _) (Nat.zero_le _)

end Grid

end TopComb.PuzzleStability
