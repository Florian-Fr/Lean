module

public import TopComb.TernaryGraphs.Blocks

/-! # The auxiliary equivalence classes of arXiv:2011.10939, §3 -/

@[expose] public section

namespace TopComb.TernaryGraphs.Diagram
open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} (D : Diagram G)

/-- Lemma 3.2 in the notation of the diagram. -/
theorem square {X Y : Finset V} (h : X.Nonempty ∨ Y.Nonempty) {u v : V} (huv : u ≠ v)
    (hu : u ∉ X) (hu' : u ∉ Y) (hv : v ∉ X) (hv' : v ∉ Y)
    (hp : 0 ≤ D.val X Y) (ha : D.val (insert u X) Y ≠ -1)
    (hc : D.val (insert v X) Y = -1) : D.val (insert v (insert u X)) Y = -1 := by
  have h₁ := D.tri X Y h u hu hu'
  have h₂ := D.tri X Y h v hv hv'
  have h₃ := D.tri (insert u X) Y (.inl (insert_nonempty _ _)) v (by simp [huv.symm, hv]) hv'
  have h₄ := D.tri (insert v X) Y (.inl (insert_nonempty _ _)) u (by simp [huv, hu]) hu'
  have h₅ := D.tri X (insert u Y) (.inr (insert_nonempty _ _)) v hv (by simp [huv.symm, hv'])
  have h₆ := D.tri X (insert v Y) (.inr (insert_nonempty _ _)) u hu (by simp [huv, hu'])
  rw [Finset.insert_comm u v] at h₄ h₆
  unfold Legal at *
  omega

/-- The auxiliary relation, including the diagonal. -/
def Same (x y : V) : Prop := D.pair x y ≠ -1

theorem same_refl (x) : D.Same x x := by
  have he : D.pair x x = D.val {x} ∅ := by simp [pair]
  unfold Same
  have := D.first x
  omega

theorem same_symm {x y} (h : D.Same x y) : D.Same y x := by
  rwa [Same, pair_comm]

theorem not_same_of_adj {x y} (h : G.Adj x y) : ¬ D.Same x y :=
  fun hs => hs (D.edge_pair h)

theorem same_trans {x y z} (hxy : D.Same x y) (hyz : D.Same y z) : D.Same x z := by
  by_contra h
  have hxz : x ≠ z := by rintro rfl; exact h (D.same_refl _)
  have hxy' : y ≠ x := by rintro rfl; exact h hyz
  have hyz' : y ≠ z := by rintro rfl; exact h hxy
  have hxz' : D.pair x z = -1 := not_not.mp h
  have ht := D.square (.inl (singleton_nonempty x)) hyz' (by simp [hxy']) (by simp)
    (by simp [hxz.symm]) (by simp) (D.first x).1 (D.same_symm hxy)
    (show D.pair z x = -1 by rw [D.pair_comm, hxz'])
  have hm := D.link_pair hxz
  have hm' := D.link_pair hyz'
  have hx : 0 ≤ D.l x := (D.first _).1
  have hy : 0 ≤ D.l y := (D.first _).1
  have hn : D.val {x} {z} ≠ -1 := by unfold Legal at hm; omega
  have hn' : D.val {y} {z} = -1 := by
    unfold Legal at hm'
    unfold Same at hyz
    omega
  have hp := D.square (.inr (singleton_nonempty z)) hxy'.symm (by simp) (by simp [hxz])
    (by simp) (by simp [hyz']) (D.first z).2 hn hn'
  have he := D.tri {y,x} ∅ (.inl (insert_nonempty _ _)) z
    (by simp [hyz'.symm, hxz.symm]) (by simp)
  have hne : D.val {y,x} ∅ ≠ -1 := D.same_symm hxy
  change D.val {y,x} (insert z ∅) = -1 at hp
  unfold Legal at he
  omega

variable [Fintype V]

theorem first_le (v) : D.l v + 1 ≤ D.b v := by
  classical
  by_contra! h
  let U : Finset V := {u | G.Adj v u}
  obtain ⟨w, hw⟩ := D.neighbor v
  have hne : U.Nonempty := ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩⟩
  have hs (u) (hu : u ∈ U) : D.l u = D.b v - 1 ∧ D.b u = D.l v + 1 := by
    have he : G.Adj v u := (mem_filter.mp hu).2
    have h₁ := D.edge_label he
    have h₂ := D.edge_label he.symm
    omega
  have h₀ := D.cone v U (by simp [U]) (fun u hu => mem_filter.mpr ⟨mem_univ _, hu⟩)
  have := block hne hs (by omega) (by intro; omega)
  omega

/-- Across every edge both first labels are constant. -/
theorem equal_labels {u v} (h : G.Adj u v) : D.l u = D.l v ∧ D.b u = D.b v := by
  have := D.edge_label h
  have := D.edge_label h.symm
  have := D.first_le u
  have := D.first_le v
  omega

/-- Every neighborhood meets at least two distinct auxiliary classes. -/
theorem two_neighbors (v) : ∃ x y, G.Adj v x ∧ G.Adj v y ∧ ¬ D.Same x y := by
  classical
  by_contra! h
  let U : Finset V := {u | G.Adj v u}
  obtain ⟨w, hw⟩ := D.neighbor v
  have hne : U.Nonempty := ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩⟩
  have hs (u) (hu : u ∈ U) : D.l u = D.l v ∧ D.b u = D.b v :=
    D.equal_labels ((mem_filter.mp hu).2.symm)
  have h₀ := D.cone v U (by simp [U]) (fun u hu => mem_filter.mpr ⟨mem_univ _, hu⟩)
  have := block hne hs (D.first_le v) (fun _ _ hx _ hy =>
    h _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  omega

end TopComb.TernaryGraphs.Diagram
