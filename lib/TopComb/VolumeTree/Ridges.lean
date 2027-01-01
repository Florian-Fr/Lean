module

public import TopComb.VolumeTree.Nodes

/-!
# The component prior to a dual merge

The linear condition that all later rows vanish says that the coefficient
at each node equals the coefficient at its current root.
-/

@[expose] public section

noncomputable section

open Finsupp TauCeti TauCeti.OrderedSimplicialChain TopComb.PersistentVolume

namespace TopComb.VolumeTree

variable {V P : Type*} [LinearOrder V] [Fintype V] [LinearOrder P] {K : AbstractSimplicialComplex V}
  {X : Filtration K P} {q : ℕ}
  {b : K.RealizationCell q} {d : K.RealizationCell (q + 1)}
  {z : OrderedSimplicialChain K (ZMod 2) (q + 1)}

namespace Dual

variable (D : Dual X q)

/-- Enumerate a finite type in increasing order of an injective label. -/
def ordered {α : Type*} [Finite α] (f : α → P) (hf : Function.Injective f) : List α :=
  letI := LinearOrder.lift' f hf
  letI := Fintype.ofFinite α
  Finset.univ.sort

theorem ordered_spec {α : Type*} [Finite α] (f : α → P) (hf : Function.Injective f) :
    (∀ a, a ∈ ordered f hf) ∧ (ordered f hf).Pairwise (fun a b => f a < f b) := by
  let := LinearOrder.lift' f hf
  let := Fintype.ofFinite α
  exact ⟨fun a => by simp [ordered], (Finset.univ (α := α)).sortedLT_sort.pairwise⟩

/-- The ridge list, ordered by time. -/
def rows (X : Filtration K P) (q : ℕ) : List (K.RealizationCell q) :=
  ordered X.time (X.time_injective q)

/-- The labelled forest returned by the descending scan. -/
def tree : Forest (K.RealizationCell q) (Node X q) := D.run (rows X q)

/-- State of the scan immediately before processing the row `b`. -/
def before (b : K.RealizationCell q) : Forest (K.RealizationCell q) (Node X q) :=
  D.run ((rows X q).filter fun i => X.time b < X.time i)

theorem valid : D.tree.Valid := D.toEnds.valid _

theorem valid_before (b : K.RealizationCell q) : (D.before b).Valid := D.toEnds.valid _

omit [LinearOrder V] in
theorem mem_rows (b : K.RealizationCell q) : b ∈ rows X q := by
  exact (ordered_spec X.time (X.time_injective q)).1 b

omit [LinearOrder V] in
theorem increasing (X : Filtration K P) (q : ℕ) :
    (rows X q).Pairwise (fun a b => X.time a < X.time b) := by
  exact (ordered_spec X.time (X.time_injective q)).2

theorem split_at (b : K.RealizationCell q) :
    ∃ A L, rows X q = A ++ b :: L ∧ b ∉ A ∧ b ∉ L ∧ D.before b = D.run L := by
  obtain ⟨A, L, he⟩ := List.mem_iff_append.mp (mem_rows (X := X) b)
  have hi := increasing X q
  rw [he, List.pairwise_append, List.pairwise_cons] at hi
  have ha : ∀ i ∈ A, X.time i < X.time b := fun i h => hi.2.2 i h _ List.mem_cons_self
  have hl := hi.2.1.1
  refine ⟨A, L, he, fun h => (ha _ h).false, fun h => (hl _ h).false, ?_⟩
  have h₁ : A.filter (fun i => decide (X.time b < X.time i)) = [] :=
    List.filter_eq_nil_iff.mpr fun i h => by simp [(ha i h).not_gt]
  have h₂ : L.filter (fun i => decide (X.time b < X.time i)) = L :=
    List.filter_eq_self.mpr fun i h => by simp [hl i h]
  simp [before, he, List.filter_append, h₁, h₂]

theorem edge_iff (b : K.RealizationCell q) (x y : Node X q) :
    (b, x, y) ∈ D.tree.edges ↔
      D.lo (D.before b) b < D.hi (D.before b) b ∧
      x = D.lo (D.before b) b ∧ y = D.hi (D.before b) b := by
  obtain ⟨A, L, he, ha, hl, hs⟩ := D.split_at b
  rw [tree, he, hs]
  exact D.toEnds.link_iff b A L ha hl x y

theorem descendants {x y : Node X q} (he : (b, x, y) ∈ D.tree.edges) (v : Node X q) :
    D.tree.Below v x ↔ (D.before b).root v = x := by
  obtain ⟨h, rfl, rfl⟩ := (D.edge_iff _ _ _).mp he
  obtain ⟨A, L, ha, -, -, hs⟩ := D.split_at b
  rw [tree, ha, hs]
  rw [hs] at h
  exact D.toEnds.below_iff b A L h v

omit [Fintype V] in
theorem row_zero (b : K.RealizationCell q) (z : OrderedSimplicialChain K (ZMod 2) (q + 1)) :
    boundary (ZMod 2) q z b = 0 ↔ read z (D.left b) = read z (D.right b) := by
  rw [D.row]
  exact (by decide : ∀ a b : ZMod 2, a + b = 0 ↔ a = b) _ _

theorem constant_iff :
    (∀ a : K.RealizationCell q, X.time b < X.time a → boundary (ZMod 2) q z a = 0) ↔
      ∀ x, read z x = read z ((D.before b).root x) := by
  unfold before
  rw [← D.toEnds.invariant]
  simp only [List.mem_filter, mem_rows, true_and, decide_eq_true_eq, D.row_zero]

theorem leading_iff (hz : ∀ x, read z x = read z ((D.before b).root x)) :
    boundary (ZMod 2) q z b ≠ 0 ↔
    read z (D.lo (D.before b) b) ≠ read z (D.hi (D.before b) b) := by
  rw [Ne, D.row_zero, hz (D.left b), hz (D.right b)]
  rcases D.toEnds.sides (D.before b) b with ⟨hl, hh⟩ | ⟨hl, hh⟩ <;> rw [hl, hh]
  exact ne_comm

end Dual
end TopComb.VolumeTree
