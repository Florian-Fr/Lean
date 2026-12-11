module

public import TopologicalFLM.SetWeights

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Exchange.Family
open LP
variable {α : Type*} [DecidableEq α] (F : Family α)

theorem insert_delta (A : Finset α) (i : α) (h : i ∉ A) :
    δ (insert i A) = δ A + δ {i} := by
  funext j
  by_cases he : j = i
  · subst j; simp [δ,h]
  simp [δ,he]

/-- Transfer one element from B to A. A singleton donor gives a strict cost improvement.
Otherwise the new optimal support includes a smaller donor and the original A. -/
theorem move [Fintype α] (A B : F.V) (h : F.Safe {A,B}) (hd : Disjoint A.val B.val)
    (i : α) (hi : i ∈ B.val) (hu : insert i A.val ∈ F.sets) :
    ∃ D : F.V, F.Safe {A,D} ∧ Disjoint A.val D.val ∧ D.val.card < B.val.card := by
  let U : F.V := ⟨_,hu⟩
  have hn : i ∉ A.val := fun he => Finset.disjoint_left.mp hd he hi
  let g := F.one U - F.one A - F.one B
  have hm : F.M g = δ {i} - δ B.val := by
    simp [g,U,insert_delta A.val i hn]
  have hc : F.cost g = -1 := by simp [g]
  have hf : feasible {A,B} g := by
    intro j hj
    simp only [mem_insert_iff,mem_singleton_iff,not_or] at hj
    simpa [g,one,Pi.single_apply,hj.1,hj.2] using F.one_nn U j
  rcases Finset.eq_empty_or_nonempty (B.val.erase i) with he|ne
  · have he' : B.val = {i} := by rw [← Finset.insert_erase hi,he]; rfl
    have contra := (h g (by rw [hm,he',sub_self]) hf).1
    rw [hc] at contra
    linarith
  let D : F.V := ⟨_,F.sub _ B.property _ (Finset.erase_subset i _) ne⟩
  have eq : δ B.val = δ D.val + δ {i} := by
    simpa [D,Finset.insert_erase hi] using insert_delta (B.val.erase i) i (by simp)
  have hf' : feasible {A,B} (g + F.one D) := fun j hj => add_nonneg (hf j hj) (F.one_nn D j)
  have hh := expand h (h := g + F.one D) (by rw [map_add,hm,m_one,eq]; abel)
    (by simp [hc]) hf'
  refine ⟨D,hh.sub ?_,hd.mono_right (Finset.erase_subset i _),Finset.card_erase_lt_of_mem hi⟩
  rintro j (rfl|hj)
  · exact Or.inl (mem_insert _ _)
  rw [mem_singleton_iff] at hj
  subst j
  by_cases hit : D ∈ ({A,B} : Set F.V)
  · exact Or.inl hit
  right
  change 0 < g D + F.one D D
  simpa [one] using add_pos_of_nonneg_of_pos (hf D hit) zero_lt_one

theorem intersects [Fintype α] (A B : F.V) (h : F.Safe {A,B}) : ¬Disjoint A.val B.val := by
  suffices ∀ n (a b : F.V), a.val.card + b.val.card = n → F.Safe {a,b} → ¬Disjoint a.val b.val by
    exact this _ A B rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hn hab hd
    rcases F.exchange _ a.property _ b.property hd with ⟨i,hi,he⟩|⟨i,hi,he⟩
    · obtain ⟨D,hD,hd',hlt⟩ := F.move a b hab hd i hi he
      exact ih (a.val.card + D.val.card) (by omega) a D rfl hD hd'
    · rw [pair_comm] at hab
      obtain ⟨D,hD,hd',hlt⟩ := F.move b a hab hd.symm i hi he
      exact ih (b.val.card + D.val.card) (by omega) b D rfl hD hd'

end Exchange.Family

end TopologicalFLM
