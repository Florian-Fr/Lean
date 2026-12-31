module

public import TopComb.Evasive.EdgeAction
public import TopComb.Simplicial.Homology.SetChains
public import Mathlib.Tactic

@[expose] public section

open TopComb Finset Finsupp
namespace TopComb.Evasive.FiveBlocks

abbrev E := TopComb.PotentialEdge (Fin 5)
abbrev Value := Finset E → Finset (Fin 5) → Bool

def pairOf : Fin 10 → Fin 5 × Fin 5 := ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

theorem pairOf_ne : ∀ i : Fin 10, (pairOf i).1 ≠ (pairOf i).2 := by decide

def edgeOf (i : Fin 10) : E := TopComb.potentialEdge (pairOf_ne i)

theorem edgeOf_inj : Function.Injective edgeOf := by
  change ∀ i j : Fin 10, edgeOf i = edgeOf j → i = j
  decide

noncomputable def edgeEquiv : Fin 10 ≃ E :=
  Equiv.ofBijective edgeOf ((Fintype.bijective_iff_injective_and_card edgeOf).2
    ⟨edgeOf_inj, by rw [Sym2.card_subtype_not_diag]; decide⟩)

@[simp] theorem edgeEquiv_apply (i : Fin 10) : edgeEquiv i = edgeOf i := rfl

def mask (n g : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => g.testBit i.val)

def graph (g : ℕ) : Finset E := (mask 10 g).map ⟨edgeOf, edgeOf_inj⟩

def marks (x : ℕ) : Finset (Fin 5) := mask 5 x

abbrev State := ℕ × ℕ

def stateVal (v : Value) (s : State) : Bool := v (graph s.1) (marks s.2)

def neighbors (H : Finset E) (j : Fin 5) : Finset (Fin 5) :=
  Finset.univ.filter (fun i => if h : j ≠ i then TopComb.potentialEdge h ∈ H else False)

def starTo (X : Finset (Fin 5)) (j : Fin 5) : Finset E :=
  X.biUnion (fun i => if h : j ≠ i then {TopComb.potentialEdge h} else ∅)

def orbitPerm (e : Equiv.Perm (Fin 5)) (O : Finset (Finset E)) : Prop :=
  (∀ A ∈ O, A.Nonempty) ∧
  O.biUnion id = Finset.univ ∧
  (∀ A ∈ O, ∀ B ∈ O, A ≠ B → Disjoint A B) ∧
  (∀ A ∈ O, A.map (TopComb.potentialEdgeEquiv e).toEmbedding = A) ∧
  (∀ A ∈ O, ∀ a ∈ A, ∀ b ∈ A, ∃ k : ℕ, TopComb.potentialEdgeEquiv (e ^ k) a = b)

def orbitPermBdd (e : Equiv.Perm (Fin 5)) (O : Finset (Finset E)) : Prop :=
  (∀ A ∈ O, A.Nonempty) ∧
  O.biUnion id = Finset.univ ∧
  (∀ A ∈ O, ∀ B ∈ O, A ≠ B → Disjoint A B) ∧
  (∀ A ∈ O, A.map (TopComb.potentialEdgeEquiv e).toEmbedding = A) ∧
  (∀ A ∈ O, ∀ a ∈ A, ∀ b ∈ A, ∃ k : Fin 10, TopComb.potentialEdgeEquiv (e ^ k.val) a = b)

theorem orbitPerm_of_bdd {e O} (h : orbitPermBdd e O) : orbitPerm e O :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun A hA a ha b hb => by
    obtain ⟨k, hk⟩ := h.2.2.2.2 A hA a ha b hb
    exact ⟨k.val, hk⟩⟩

def markedEuler (v : Value) : Prop :=
  ∀ X : Finset (Fin 5), X.Nonempty → X ≠ Finset.univ →
    ∀ (e : Equiv.Perm (Fin 5)) (O : Finset (Finset E)),
      X.map e.toEmbedding = X → orbitPerm e O →
      ∑ J ∈ O.powerset, (-1 : ℤ)^J.card * (if v (J.biUnion id) X then 1 else 0) = 0

def markedHZero (v : Value) : Prop :=
  ∀ X : Finset (Fin 5), X.Nonempty → X ≠ Finset.univ → ∀ k : ℕ, 0 < k →
    TopComb.SetChain.HZero ℚ {s : Finset (Fin 10) |
      v (s.map edgeEquiv.toEmbedding) X = false} k

structure MarkedAxioms (v : Value) : Prop where
  invariant : ∀ H X (e : Equiv.Perm (Fin 5)),
    v (H.map (TopComb.potentialEdgeEquiv e).toEmbedding) (X.map e.toEmbedding) = v H X
  mono : ∀ H H' X X', H ⊆ H' → X ⊆ X' → v H X = true → v H' X' = true
  empty : ∀ H, v H ∅ = false
  full : ∀ H, v H Finset.univ = true
  isolated : ∀ H X j, j ∉ X → neighbors H j = ∅ → v H X = false
  universal : ∀ H X j, j ∈ X → neighbors H j = Finset.univ.erase j → v H X = true
  move : ∀ H X j, j ∉ X → v H X = true →
    v (H ∪ starTo X j) (neighbors H j) = true
  euler : markedEuler v
  hzero : markedHZero v

noncomputable def permOf (p : Fin 5 → Fin 5) (hp : Function.Injective p) : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective p ⟨hp, Finite.injective_iff_surjective.1 hp⟩

@[simp] theorem permOf_apply (p : Fin 5 → Fin 5) (hp : Function.Injective p) (i : Fin 5) :
    permOf p hp i = p i := rfl

theorem stateVal_relabel {v : Value} (h : MarkedAxioms v) (s t : State)
    (e : Equiv.Perm (Fin 5))
    (hg : (graph s.1).map (TopComb.potentialEdgeEquiv e).toEmbedding = graph t.1)
    (hx : (marks s.2).map e.toEmbedding = marks t.2) :
    stateVal v s = stateVal v t := by
  simpa [stateVal, hg, hx] using (h.invariant (graph s.1) (marks s.2) e).symm

theorem stateVal_mono {v : Value} (h : MarkedAxioms v) (s t : State)
    (hg : graph s.1 ⊆ graph t.1) (hx : marks s.2 ⊆ marks t.2) :
    stateVal v s = true → stateVal v t = true :=
  h.mono _ _ _ _ hg hx

theorem stateVal_move {v : Value} (h : MarkedAxioms v) (s t : State) (j : Fin 5)
    (hj : j ∉ marks s.2)
    (hg : graph s.1 ∪ starTo (marks s.2) j = graph t.1)
    (hx : neighbors (graph s.1) j = marks t.2) :
    stateVal v s = true → stateVal v t = true := by
  intro hs
  simpa [stateVal, hg, hx] using h.move (graph s.1) (marks s.2) j hj hs

theorem stateVal_zero_empty {v : Value} (h : MarkedAxioms v) (s : State)
    (hx : marks s.2 = ∅) : stateVal v s = false := by
  simpa [stateVal, hx] using h.empty (graph s.1)

theorem stateVal_one_full {v : Value} (h : MarkedAxioms v) (s : State)
    (hx : marks s.2 = Finset.univ) : stateVal v s = true := by
  simpa [stateVal, hx] using h.full (graph s.1)

theorem stateVal_zero_iso {v : Value} (h : MarkedAxioms v) (s : State) (j : Fin 5)
    (hj : j ∉ marks s.2) (hn : neighbors (graph s.1) j = ∅) :
    stateVal v s = false :=
  h.isolated (graph s.1) (marks s.2) j hj hn

theorem stateVal_one_univ {v : Value} (h : MarkedAxioms v) (s : State) (j : Fin 5)
    (hj : j ∈ marks s.2) (hn : neighbors (graph s.1) j = Finset.univ.erase j) :
    stateVal v s = true :=
  h.universal (graph s.1) (marks s.2) j hj hn

end TopComb.Evasive.FiveBlocks
