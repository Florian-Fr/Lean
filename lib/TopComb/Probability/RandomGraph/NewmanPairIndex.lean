module

public import TopComb.Probability.RandomGraph.NewmanDegreeDensity
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Quot

/-! # Indexing opposite pairs of a finite flag complex

A fixed-point-free involution partitions the supported vertices into
two-element orbits. The equivalence used here labels each orbit by a
single index and its two members by a Boolean.
-/

@[expose] public section
noncomputable section
open Finset Set
open scoped Classical

namespace TopComb.RandomGraph

variable {β : Type*}

/-- Two points in the same orbit of an involution. -/
def involutionPairSetoid (f : β → β) (hf : Function.Involutive f) : Setoid β where
  r x y := x = y ∨ f x = y
  iseqv := ⟨fun x => Or.inl rfl, by
    intro x y h
    rcases h with he|he
    · exact Or.inl he.symm
    · exact Or.inr (he ▸ hf x),
    by
      intro x y z hxy hyz
      rcases hxy with h|h
      · exact h ▸ hyz
      · rcases hyz with h'|h'
        · exact Or.inr (h.trans h')
        · exact Or.inl ((hf x).symm.trans (congrArg f h |>.trans h'))⟩

/-- Every orbit consists of the representative and its distinct opposite. -/
def involutionPairEquiv (f : β → β) (hf : Function.Involutive f)
    (hne : ∀ x, f x ≠ x) : Quotient (involutionPairSetoid f hf) × Bool ≃ β := by
  classical
  let Q := Quotient (involutionPairSetoid f hf)
  let cls (x : β) : Q := Quotient.mk _ x
  let rep (q : Q) := q.out
  let g (qb : Q × Bool) := if qb.2 then f (rep qb.1) else rep qb.1
  have hre (q : Q) : cls (rep q) = q := Quotient.out_eq q
  have hcl (q : Q) : cls (f (rep q)) = q := by
    exact (Quotient.sound (Or.inr (hf (rep q)))).trans (hre q)
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro x y he
    have hc (p : Q × Bool) : cls (g p) = p.1 := by
      rcases p with ⟨q,b⟩
      cases b <;> simp [g,hre,hcl]
    have hq : x.1 = y.1 := (hc x).symm.trans ((congrArg cls he).trans (hc y))
    rcases x with ⟨q,b⟩
    rcases y with ⟨q',b'⟩
    change q = q' at hq
    subst q'
    cases b <;> cases b' <;> simp [g] at he ⊢
    · exact (hne _ he.symm).elim
    · exact (hne _ he).elim
  · intro x
    have hh : rep (cls x) = x ∨ f (rep (cls x)) = x := Quotient.exact (hre (cls x))
    rcases hh with h|h
    · exact ⟨(cls x,false),by simpa [g] using h⟩
    · exact ⟨(cls x,true),by simpa [g] using h⟩

@[simp] theorem involutionPairEquiv_apply_false (f : β → β) (hf : Function.Involutive f)
    (hne : ∀ x, f x ≠ x) (q : Quotient (involutionPairSetoid f hf)) :
    involutionPairEquiv f hf hne (q,false) = q.out := by
  simp [involutionPairEquiv]

@[simp] theorem involutionPairEquiv_apply_true (f : β → β) (hf : Function.Involutive f)
    (hne : ∀ x, f x ≠ x) (q : Quotient (involutionPairSetoid f hf)) :
    involutionPairEquiv f hf hne (q,true) = f q.out := by
  simp [involutionPairEquiv]

/-- When there are (2k) vertices, a fixed-point-free involution has precisely
(k) opposite pairs. -/
theorem exists_pair_equiv [Fintype β] (f : β → β) (hf : Function.Involutive f)
    (hne : ∀ x, f x ≠ x) {k : ℕ} (hcard : Fintype.card β = 2*k) :
    ∃ e : Fin k × Bool ≃ β, ∀ i b, f (e (i,b)) = e (i,!b) := by
  classical
  let : Fintype (Quotient (involutionPairSetoid f hf)) := Fintype.ofFinite _
  let e := involutionPairEquiv f hf hne
  have h := Fintype.card_congr e
  rw [Fintype.card_prod,Fintype.card_bool,hcard] at h
  have hk : Fintype.card (Quotient (involutionPairSetoid f hf)) = k := by omega
  let a := (Fintype.equivFinOfCardEq hk).symm
  refine ⟨(Equiv.prodCongr a (Equiv.refl Bool)).trans e,?_⟩
  intro i b
  change f (e (a i,b)) = e (a i,!b)
  cases b
  · simp [e]
  · simpa [e] using hf (a i).out

end TopComb.RandomGraph
