module

public import TopComb.TernaryGraphs.Classes

/-! # Three classes and a cyclic orientation (arXiv:2011.10939, Lemma 3.7) -/

@[expose] public section

namespace TopComb.TernaryGraphs
open Finset

/-- A proper three-coloring with neighbors in the next color at every vertex. -/
def Cyclic {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V → ℕ, (∀ v, c v < 3) ∧ (∀ {u v}, G.Adj u v → c u ≠ c v) ∧
    ∀ v, ∃ w, G.Adj v w ∧ c w = (c v + 1) % 3

namespace Diagram

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} (D : Diagram G)

theorem diff {x y} (h : ¬ D.Same x y) : x ≠ y := by
  rintro rfl
  exact h (D.same_refl _)

theorem link_outside {x y} (h : ¬ D.Same x y) : D.val {x} {y} = D.l x := by
  have h₁ := D.link_pair (D.diff h)
  have h₂ : 0 ≤ D.l x := (D.first _).1
  unfold Legal at h₁
  unfold Same at h
  omega

theorem del_outside {x y} (h : ¬ D.Same x y) : D.val ∅ {x,y} = -1 := by
  have h₁ := D.del_pair (D.diff h)
  rw [D.link_outside h] at h₁
  have h₂ : 0 ≤ D.b y := (D.first _).2
  have h₃ : 0 ≤ D.l x := (D.first _).1
  unfold Legal at h₁
  omega

theorem link_away {x z w} (hzw : G.Adj z w) (hz : ¬ D.Same x z) (hw : ¬ D.Same x w) :
    D.val {x} {z,w} = D.l x := by
  have h₁ := D.tri {w,x} ∅ (.inl (insert_nonempty _ _)) z
    (by simp [hzw.ne, (D.diff hz).symm]) (by simp)
  have h₂ := D.tri {x} {z} (.inl (singleton_nonempty _)) w
    (by simp [(D.diff hw).symm]) (by simp [hzw.ne.symm])
  rw [D.edge hzw, show D.val {w,x} ∅ = -1 from not_not.mp
    (show ¬ D.Same w x from fun h => hw (D.same_symm h))] at h₁
  rw [D.link_outside hz, Finset.pair_comm w z] at h₂
  have he : D.val {w,x} {z} = -1 := by
    rw [insert_empty_eq] at h₁
    unfold Legal at h₁
    omega
  have hp : 0 ≤ D.l x := (D.first _).1
  unfold Legal at h₂
  omega

variable [Fintype V]

/-- Lemma 3.7. Two edges cannot meet four distinct classes. -/
theorem edges_meet {x y z w} (hxy : G.Adj x y) (hzw : G.Adj z w)
    (hz : ¬ D.Same x z) (hw : ¬ D.Same x w) : D.Same y z ∨ D.Same y w := by
  by_contra! h
  have h₁ := D.tri ∅ {z,w} (.inr (insert_nonempty _ _)) y (by simp)
    (by simp [D.diff h.1, D.diff h.2])
  rw [D.del_outside (D.not_same_of_adj hzw), insert_empty_eq, D.link_away hzw h.1 h.2] at h₁
  have h₂ := D.tri {x} {z,w} (.inl (singleton_nonempty _)) y
    (by simp [hxy.ne.symm]) (by simp [D.diff h.1, D.diff h.2])
  rw [D.link_away hzw hz hw, show D.val {y,x} {z,w} = -1 from D.edge hxy.symm ∅ _] at h₂
  have h₃ := D.tri ∅ {y,z,w} (.inr (insert_nonempty _ _)) x (by simp)
    (by simp [hxy.ne, D.diff hz, D.diff hw])
  rw [insert_empty_eq] at h₃
  have he := (D.equal_labels hxy).1
  have hp : 0 ≤ D.l x := (D.first _).1
  unfold Legal at *
  omega

/-- Two edges from `x` to distinct classes exhaust the classes. -/
theorem cover {x y z} (hy : G.Adj x y) (hz : G.Adj x z) (hn : ¬ D.Same y z) (v) :
    D.Same v x ∨ D.Same v y ∨ D.Same v z := by
  by_contra! h
  have he (u) (hu : G.Adj v u) : D.Same u x := by
    rcases D.edges_meet hu hy h.1 h.2.1 with h' | hy'
    · exact h'
    rcases D.edges_meet hu hz h.1 h.2.2 with h' | hz'
    · exact h'
    exact (hn (D.same_trans (D.same_symm hy') hz')).elim
  obtain ⟨a, b, ha, hb, hab⟩ := D.two_neighbors v
  exact hab (D.same_trans (he a ha) (D.same_symm (he b hb)))

include D in
/-- A cyclic orientation of the edges of a minimal obstruction. -/
theorem cyclic [Nonempty V] : Cyclic G := by
  classical
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨y, z, hy, hz, hn⟩ := D.two_neighbors x
  let c := fun v => if D.Same v x then 0 else if D.Same v y then 1 else (2 : ℕ)
  have hc (v) : c v < 3 := by unfold c; split_ifs <;> omega
  have he {u v} (h : c u = c v) : D.Same u v := by
    have hu := D.cover hy hz hn u
    have hv := D.cover hy hz hn v
    unfold c at h
    split_ifs at h <;> first | omega | grind [same_trans, same_symm]
  have hp {u v} (h : G.Adj u v) : c u ≠ c v := fun h' => D.not_same_of_adj h (he h')
  refine ⟨c, hc, fun {u v} h => hp h, fun v => ?_⟩
  obtain ⟨a, b, ha, hb, hab⟩ := D.two_neighbors v
  have hne : c a ≠ c b := fun h => hab (he h)
  have ha' := hp ha
  have hb' := hp hb
  have := hc v
  have := hc a
  have := hc b
  by_cases h : c a = (c v + 1) % 3
  · exact ⟨a, ha, h⟩
  exact ⟨b, hb, by omega⟩

end Diagram
end TopComb.TernaryGraphs
