module

public import TopComb.SkeletonConnectivity.Bipyramid

/-! # The universal connectivity of the skeleton graphs of polytopes -/

@[expose] public section

namespace TopComb.SkeletonConnectivity
open Set Convex Polytopes

/-- A connectivity bound valid for all `d`-polytopes in real coordinate spaces
of arbitrary dimension. -/
def Universal (d k m : ℕ) : Prop :=
  ∀ (N : ℕ) (P : Set (Fin N → ℝ)), IsPolytope P → affineDim P = d →
    (skeleton P k).IsVertexConnected m

theorem upper {d k m : ℕ} (hk : k < d) (h : Universal d k m) : m ≤ bound d k := by
  unfold bound
  split
  · rename_i he
    subst d
    obtain ⟨P, hP, hp⟩ := simplex_model (k+2) (by omega)
    have hn := nonempty_of_rank (show 0 < faceRank P by omega)
    have hd : affineDim P = k+1 := by rw [faceRank_of_nonempty hn] at hp; omega
    obtain ⟨x, y, hxy⟩ := apexes hP.1 hn (by rw [Module.finrank_pi, Fintype.card_fin]; omega)
    exact bipyramid_upper hP hxy hp (h _ _ (isPolytope_bipyramid hP.1 x y)
      (by rw [hxy.affineDim_bipyramid, hd]))
  · obtain ⟨P, hP, hp⟩ := simplex_model (d+1) (by omega)
    have hn := nonempty_of_rank (show 0 < faceRank P by omega)
    have hd : affineDim P = d := by rw [faceRank_of_nonempty hn] at hp; omega
    exact simplex_upper hP hp hk (h _ P hP.1 hd)

/-- Theorem 1.1 of arXiv:0801.0939. For `0 ≤ k < d`, the greatest connectivity
valid on every `d`-polytope is `d` in codimension two, and `(k+1)(d-k)` otherwise. -/
theorem sharp {d k : ℕ} (hk : k < d) :
    IsGreatest {m | Universal d k m} (if k+2 = d then d else (k+1)*(d-k)) :=
  ⟨fun _ _ hP hd => lower hP hd hk, fun _ hm => upper hk hm⟩

end TopComb.SkeletonConnectivity
