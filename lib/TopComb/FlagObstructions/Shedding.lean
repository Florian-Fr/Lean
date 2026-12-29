module

public import TopComb.FlagObstructions.Path

/-!
# Shedding vertices and graph vertex decompositions

Condition 5 of arXiv:0810.0311 gives a graph formulation of the shedding property.
No induced quadrilateral implies that failure of this property at the middle of a
three-vertex path supplies two different ends extending the path.
-/

@[expose] public section

open Finset

namespace TopComb.FlagObstructions

variable {V : Type} {G : SimpleGraph V} {A : Finset V} {a b x y z : V}

/-- Deletion of the closed neighborhood of `x` from the induced graph. -/
noncomputable def remaining (G : SimpleGraph V) (A : Finset V) (x : V) :=
  outside G A {x}

theorem mem_remaining : y ∈ remaining G A x ↔ y ∈ A ∧ Apart G y x := by
  simp [remaining,mem_outside]

/-- A shedding vertex, in the sense of Condition 5 of arXiv:0810.0311. -/
def Sheds (G : SimpleGraph V) (A : Finset V) (y : V) : Prop :=
  ∀ S ⊆ remaining G A y, (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) →
    ∃ x ∈ A, G.Adj y x ∧ ∀ u ∈ S, ¬ G.Adj x u

/-- Closed-neighborhood inclusion gives a shedding vertex (Lemma 6 of arXiv:0810.0311),
including the case of adjacent twins (Proposition 24). -/
theorem sheds_of_neighborhood (hx : x ∈ A) (h : G.Adj y x)
    (hd : ∀ z ∈ A, G.Adj x z → z = y ∨ G.Adj y z) : Sheds G A y := by
  intro S hs _
  refine ⟨x,hx,h,fun z hz e => ?_⟩
  have h' := mem_remaining.mp (hs hz)
  exact (hd z h'.1 e).elim h'.2.1 h'.2.symm.2

private theorem Allowed.no_square (h : Allowed G A)
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (ha : a ∈ A)
    (t : Triple G x y z) (hax : G.Adj a x) (hay : Apart G a y) (haz : G.Adj a z) : False := by
  let f (i : ℕ) := if i = 0 then x else if i = 1 then y else if i = 2 then z else a
  have h1 : ∀ i < 4, f i ∈ A := by
    intro i _
    unfold f
    split_ifs <;> assumption
  refine (by decide : 4 ≠ 5) (h.cycle le_rfl f h1 ?_)
  intro i j hij hj
  have hi : i < 3 := by omega
  interval_cases i <;> interval_cases j <;> first | omega |
    simp [f,t.left,t.right,t.left.ne,t.right.ne,t.far.1,t.far.2,hax.ne',haz.ne',
      hax.symm,haz.symm,hay.symm.1,hay.symm.2]

private theorem blockers (h : ¬ Sheds G A y) :
    ∃ S ⊆ remaining G A y, (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧
      ∀ x ∈ A, G.Adj y x → ∃ a ∈ S, G.Adj x a := by
  unfold Sheds at h
  push Not at h
  exact h

/-- The extension argument for Lemma 16 of arXiv:0810.0311. -/
theorem Allowed.extension (h : Allowed G A) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (t : Triple G x y z) (hs : ¬ Sheds G A y) : ∃ a ∈ A, ∃ b ∈ A, Extends G x y z a b := by
  obtain ⟨S,hs,hi,hb⟩ := blockers hs
  obtain ⟨a,ha,hax⟩ := hb x hx t.left.symm
  obtain ⟨b,hb,hbz⟩ := hb z hz t.right
  obtain ⟨haA,hay⟩ := mem_remaining.mp (hs ha)
  obtain ⟨hbA,hby⟩ := mem_remaining.mp (hs hb)
  have haz := h.no_square hx hy hz haA t hax.symm hay
  have hbx := h.no_square hz hy hx hbA t.rev hbz.symm hby
  exact ⟨a,haA,b,hbA,hax.symm,hay,⟨fun e => t.far.2 (e ▸ hax),haz⟩,hbz.symm,hby,
    ⟨fun e => t.far.symm.2 (e ▸ hbz),hbx⟩,fun e => haz (e.symm ▸ hbz.symm),hi a ha b hb⟩

theorem Allowed.exists_shedding (h : Allowed G A) (hx : x ∈ A) (hy : y ∈ A)
    (he : G.Adj x y) : ∃ v ∈ A, Sheds G A v := by
  by_cases ht : HasTriple G A
  · by_contra! hnone
    exact h.not_extendible ht (fun x hx y hy z hz t => h.extension hx hy hz t (hnone y hy))
  refine ⟨y,hy,sheds_of_neighborhood hx he.symm (fun z hz hxz => ?_)⟩
  by_contra! e
  exact ht ⟨y,hy,x,hx,z,hz,he.symm,hxz,(show Apart G z y from
    ⟨e.1,fun h => e.2 h.symm⟩).symm⟩

variable [DecidableEq V]

/-- Nonpure vertex decomposability of the independence complex, in the graph formulation
of Lemma 4 of arXiv:0810.0311. -/
inductive Decomposable (G : SimpleGraph V) : Finset V → Prop
  | discrete {A : Finset V} (h : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) : Decomposable G A
  | shed {A : Finset V} {v : V} (hv : v ∈ A) (hs : Sheds G A v) (hd : Decomposable G (A.erase v))
      (hl : Decomposable G (remaining G A v)) : Decomposable G A

/-- The vertex decomposability assertion of Theorem 1, arXiv:0810.0311. -/
theorem Allowed.decomposable (h : Allowed G A) : Decomposable G A := by
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases hd : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y
    · exact .discrete hd
    push Not at hd
    obtain ⟨x,hx,y,hy,he⟩ := hd
    obtain ⟨v,hv,hs⟩ := h.exists_shedding hx hy he
    have hsub : remaining G A v ⊂ A := by
      refine ⟨fun _ hu => (mem_remaining.mp hu).1,fun h' => ?_⟩
      exact (mem_remaining.mp (h' hv)).2.1 rfl
    exact .shed hv hs (ih _ (erase_ssubset hv) (h.mono (erase_subset _ _)))
      (ih _ hsub (h.mono hsub.1))

end TopComb.FlagObstructions
