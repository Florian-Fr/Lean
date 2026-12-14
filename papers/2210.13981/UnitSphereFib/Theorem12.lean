module

public import UnitSphereFib.Lemma22Linked
public import UnitSphereFib.Adams

@[expose] public section

/-!
# Theorem 1.2, the case `d = 2n + 1`

A unit `n`-sphere fibration of a nonempty open set `E ⊆ ℝ^{2n+1}` restricts to a fibration of the
connected component of a point in `E` (for `n ≥ 1` the fibers are connected). On that component
the fibers are pairwise linked (`lemma_2_2_linked`), and Lemma 2.3 gives `n ∈ {1, 3, 7}`
(`lemma_2_3_of_linked`).
-/

namespace UnitSphereFib

open Set

variable {d n : ℕ}

theorem UnitSphere.isPathConnected_carrier (S : UnitSphere d n) (hn : 1 ≤ n) :
    IsPathConnected S.carrier :=
  isPathConnected_roundSphere (by rw [S.finrank_plane]; omega) S.center zero_le_one

namespace IsFibration

variable {E : Set (Euc d)} {F : Euc d → UnitSphere d n}

/-- For `n ≥ 1`, a unit `n`-sphere fibration of `E` restricts to the connected component in `E`
of any point. -/
theorem connectedComponentIn (hF : IsFibration E n F) (hn : 1 ≤ n) (p : Euc d) :
    IsFibration (connectedComponentIn E p) n F where
  mem x hx := hF.mem x (connectedComponentIn_subset E p hx)
  subset x hx := by
    have hxE := connectedComponentIn_subset E p hx
    rw [connectedComponentIn_eq hx]
    exact ((F x).isPathConnected_carrier hn).isConnected.isPreconnected.subset_connectedComponentIn
      (hF.mem x hxE) (hF.subset x hxE)
  eq_of_mem x hx := hF.eq_of_mem x (connectedComponentIn_subset E p hx)
  continuousOn_center := hF.continuousOn_center.mono (connectedComponentIn_subset E p)
  continuousOn_proj := hF.continuousOn_proj.mono (connectedComponentIn_subset E p)

end IsFibration

/-- **Theorem 1.2 of arXiv:2210.13981, the case `d = 2n + 1`.** If a nonempty open set
`E ⊆ ℝ^d`, `d = 2n + 1`, is fibered by unit `n`-spheres, then `n ∈ {0, 1, 3, 7}`. -/
theorem theorem_1_2_eq {E : Set (Euc d)} {F : Euc d → UnitSphere d n} (hd : d = 2 * n + 1)
    (hE : IsOpen E) (hne : E.Nonempty) (hF : IsFibration E n F) :
    n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7 := by
  subst hd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inl rfl
  obtain ⟨p, hp⟩ := hne
  have hF' := hF.connectedComponentIn hn p
  have hO : IsOpen (connectedComponentIn E p) := hE.connectedComponentIn
  have hC : IsConnected (connectedComponentIn E p) := isConnected_connectedComponentIn_iff.2 hp
  exact Or.inr (lemma_2_3_of_linked hn hO hC.nonempty hF' (lemma_2_2_linked hO hC hF'))

end UnitSphereFib
