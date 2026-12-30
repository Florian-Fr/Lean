module

public import TopComb.Simplicial.BierComplex
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Independent sets of the graph of a Bier sphere

Section 5 of arXiv:2608.05568. The graph is restricted to the actual vertices of the
complex. A mixed independent set must consist of a single matched pair.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph TopComb.Bier
open scoped Classical

namespace TopComb.BierIndependence

section

variable {V : Type*} [Fintype V] [DecidableEq V] {L : Set (Finset V)}

/-- Vertices occurring as faces. -/
def active (L : Set (Finset V)) : Finset V := univ.filter fun v => {v} ∈ L

omit [DecidableEq V] in
@[simp] theorem mem_active {v : V} : v ∈ active L ↔ {v} ∈ L := by simp [active]

/-- The one-skeleton with all unused labels removed. -/
def graph (L : Set (Finset V)) : SimpleGraph (active L) where
  Adj x y := x ≠ y ∧ {x.val, y.val} ∈ L
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Independent sets written in ground-set labels. -/
def Free (L : Set (Finset V)) (s : Finset V) : Prop :=
  s ⊆ active L ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → {a,b} ∉ L

theorem Free.card_le {s : Finset V} (hs : Free L s) : #s ≤ (graph L).indepNum := by
  let f : ↥s ↪ ↥(active L) := ⟨fun x => ⟨x.val, hs.1 x.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun t : ↥(active L) => t.val) h)⟩
  have hi : (graph L).IsIndepSet (s.attach.map f : Finset _) := by
    intro x hx y hy hxy hadj
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := mem_map.mp hy
    exact hs.2 _ a.property _ b.property (fun h => hxy (congrArg f (Subtype.ext h))) hadj.2
  simpa using hi.card_le_indepNum

theorem exists_largest (L : Set (Finset V)) :
    ∃ s, Free L s ∧ #s = (graph L).indepNum := by
  obtain ⟨s, hs⟩ := maximumIndepSet_exists (G := graph L)
  let f := Function.Embedding.subtype fun x => x ∈ active L
  refine ⟨s.map f, ⟨?_, ?_⟩, by rw [card_map, maximumIndepSet_card_eq_indepNum _ hs]⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    exact a.property
  · intro x hx y hy hxy he
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    have hn : a ≠ b := fun h => hxy (congrArg f h)
    exact hs.isIndepSet ha hb hn ⟨hn, he⟩

end

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Set (Finset V)}

omit [Fintype V] [DecidableEq V] in
@[local simp] private theorem singleLeft_inl (v : V) :
    ({Sum.inl v} : Finset (V ⊕ V)).toLeft = {v} := by ext; simp

omit [Fintype V] [DecidableEq V] in
@[local simp] private theorem singleLeft_inr (v : V) :
    ({Sum.inr v} : Finset (V ⊕ V)).toLeft = ∅ := by ext; simp

omit [Fintype V] [DecidableEq V] in
@[local simp] private theorem singleRight_inl (v : V) :
    ({Sum.inl v} : Finset (V ⊕ V)).toRight = ∅ := by ext; simp

omit [Fintype V] [DecidableEq V] in
@[local simp] private theorem singleRight_inr (v : V) :
    ({Sum.inr v} : Finset (V ⊕ V)).toRight = {v} := by ext; simp

theorem dual_dual (K : Set (Finset V)) : alexanderDual (alexanderDual K) = K := by
  ext s
  simp [mem_alexanderDual]

/-- The actual vertex set as a disjoint sum, including the case of missing labels. -/
theorem active_bier (h0 : ∅ ∈ K) (h1 : univ ∉ K) :
    active (bierComplex K) = (active K).disjSum (active (alexanderDual K)) := by
  ext x
  cases x <;> simp [bierComplex, mem_alexanderDual, h0, h1]

/-- Proposition 5.2 on a single shore. -/
theorem left_pair (h1 : univ ∉ K) (a b : V) :
    {Sum.inl a, Sum.inl b} ∈ bierComplex K ↔ {a,b} ∈ K := by
  simp [bierComplex, mem_alexanderDual, h1]

theorem right_pair (h0 : ∅ ∈ K) (a b : V) :
    {Sum.inr a, Sum.inr b} ∈ bierComplex K ↔ {a,b} ∈ alexanderDual K := by
  simp [bierComplex, h0]

/-- Proposition 5.2 on opposite shores. -/
theorem mixed_pair (K : Set (Finset V)) (a b : V) :
    {Sum.inl a, Sum.inr b} ∈ bierComplex K ↔
      a ∈ active K ∧ b ∈ active (alexanderDual K) ∧ a ≠ b := by
  simp [bierComplex]

/-- Proposition 5.3, in the form of a classification of all independent sets. -/
theorem free_bier (h0 : ∅ ∈ K) (h1 : univ ∉ K) (s t : Finset V) :
    Free (bierComplex K) (s.disjSum t) ↔
      Free K s ∧ Free (alexanderDual K) t ∧ ∀ i ∈ s, ∀ j ∈ t, i = j := by
  have he : s.disjSum t ⊆ active (bierComplex K) ↔
      s ⊆ active K ∧ t ⊆ active (alexanderDual K) := by
    rw [active_bier h0 h1, disjSum_subset, toLeft_disjSum, toRight_disjSum]
  constructor
  · rintro ⟨h,hi⟩
    obtain ⟨hl,hr⟩ := he.mp h
    refine ⟨⟨hl, ?_⟩, ⟨hr, ?_⟩, ?_⟩
    · intro a ha b hb hn hab
      exact hi (.inl a) (by simpa) (.inl b) (by simpa) (by simpa)
        ((left_pair h1 a b).mpr hab)
    · intro a ha b hb hn hab
      exact hi (.inr a) (by simpa) (.inr b) (by simpa) (by simpa)
        ((right_pair h0 a b).mpr hab)
    · intro a ha b hb
      by_contra hn
      exact hi (.inl a) (by simpa) (.inr b) (by simpa) (by simp)
        ((mixed_pair K a b).mpr ⟨hl ha, hr hb, hn⟩)
  · rintro ⟨hs,ht,hm⟩
    refine ⟨he.mpr ⟨hs.1,ht.1⟩, ?_⟩
    rintro (a|a) ha (b|b) hb hn hab <;> simp at ha hb hn
    · exact hs.2 _ ha _ hb hn ((left_pair h1 a b).mp hab)
    · exact ((mixed_pair K a b).mp hab).2.2 (hm a ha b hb)
    · rw [Finset.pair_comm] at hab
      exact ((mixed_pair K b a).mp hab).2.2 (hm b hb a ha)
    · exact ht.2 _ ha _ hb hn ((right_pair h0 a b).mp hab)

end TopComb.BierIndependence
