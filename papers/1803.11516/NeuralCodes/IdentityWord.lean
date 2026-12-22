module

public import NeuralCodes.SphericalIdentity
public import NeuralCodes.RuleWords

/-!
# Signed words for identities of relators

A factor records a conjugating word, the index of a relator and its sign.
Concatenating the expanded factors is primitive recursive in the relator
family and the list of factors.
-/

@[expose] public section

namespace NeuralCodes.Rabin

variable {I J X : Type}

/-- The data for one conjugated relator or its inverse. -/
abbrev Factor (I J : Type) := List (I × Bool) × J × Bool

/-- Signed contribution of one factor at index `j`. -/
def signedCount [DecidableEq J] (j : J) (p : Factor I J) : ℤ :=
  if p.2.1 = j then (if p.2.2 then 1 else -1) else 0

/-- Expand a product of conjugates to a single word. -/
def productWord (r : J → List (I × Bool)) (l : List (Factor I J)) : List (I × Bool) :=
  l.flatMap fun p => p.1 ++ (bif p.2.2 then r p.2.1 else FreeGroup.invRev (r p.2.1)) ++
    FreeGroup.invRev p.1

theorem productWord_mk (r : J → List (I × Bool)) (l : List (Factor I J)) :
    FreeGroup.mk (productWord r l) =
      (l.map (fun p => conjugate (FreeGroup.mk ∘ r) (FreeGroup.mk p.1, p.2))).prod := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨w, j, b⟩
    unfold productWord at *
    rw [List.flatMap_cons, ← FreeGroup.mul_mk, ih, List.map_cons, List.prod_cons]
    cases b <;> simp [conjugate, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_assoc]

/-- The identities supplied by centralization admit word representatives. -/
theorem spherical_word [DecidableEq J] (r : J → List (I × Bool)) (j : J)
    (h : PresentedGroup.mk (centralize (Set.range (FreeGroup.mk ∘ r)))
      (FreeGroup.mk (r j)) = 1) :
    ∃ l : List (Factor I J), FreeGroup.mk (productWord r l) = 1 ∧
      ∀ i, (l.map (signedCount i)).sum = if j = i then 1 else 0 := by
  obtain ⟨L, hL, hc⟩ := spherical (FreeGroup.mk ∘ r) j h
  have hr : ∀ g : FreeGroup I, ∃ w, FreeGroup.mk w = g := fun g => Quot.exists_rep g
  choose f hf using hr
  refine ⟨L.map (fun p => (f p.1, p.2)), ?_, ?_⟩
  · rw [productWord_mk, List.map_map]
    simpa only [Function.comp_def, hf] using hL
  · intro i
    rw [List.map_map]
    exact hc i

open Primrec in
theorem product_prim [Primcodable I] [Primcodable J] [Primcodable X]
    {r : X → J → List (I × Bool)} (hr : Primrec₂ r) :
    Primrec₂ (fun x l => productWord (r x) l) := by
  have hw : Primrec (fun p : (X × List (Factor I J)) × Factor I J => p.2.1) :=
    fst.comp snd
  have ht : Primrec (fun p : (X × List (Factor I J)) × Factor I J => r p.1.1 p.2.2.1) :=
    hr.comp (fst.comp fst) (fst.comp (snd.comp snd))
  exact list_flatMap snd (list_append.comp (list_append.comp hw
    (Primrec.cond (snd.comp (snd.comp snd)) ht (Counter.inverse_prim.comp ht)))
    (Counter.inverse_prim.comp hw))

end NeuralCodes.Rabin
