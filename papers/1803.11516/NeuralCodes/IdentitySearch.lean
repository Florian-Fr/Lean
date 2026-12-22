module

public import NeuralCodes.WordReduction
public import NeuralCodes.IdentityWord
public import Mathlib.Computability.RE

/-!
# Searching for spherical identities

A candidate list of conjugated relators passes two tests. Its word must reduce
to the identity, and the positive and negative occurrence counts at each index
must differ by the prescribed amount. The centralization hypothesis guarantees
that a search through codes for such lists terminates.
-/

@[expose] public section

namespace NeuralCodes.Rabin

variable {I J X : Type}

theorem search {Y : Type} [Primcodable X] [Primcodable Y] [Inhabited Y]
    {P : X → Y → Prop} (hp : PrimrecPred (fun p : X × Y => P p.1 p.2))
    (he : ∀ x, ∃ y, P x y) : ∃ f : X → Y, Computable f ∧ ∀ x, P x (f x) := by
  classical
  let decode : ℕ → Y := fun n => (Encodable.decode n).getD default
  have hd : Primrec decode := Primrec.option_getD.comp Primrec.decode (.const _)
  have hc : ComputablePred (fun p : X × ℕ => P p.1 (decode p.2)) :=
    (hp.comp (Primrec.fst.pair (hd.comp Primrec.snd))).computablePred
  have hex (x : X) : ∃ n, P x (decode n) := by
    obtain ⟨y, hy⟩ := he x
    exact ⟨Encodable.encode y, by simpa [decode] using hy⟩
  have hf := Computable.find (P := fun x n => P x (decode n)) hc hex
  exact ⟨_, hd.to_comp.comp hf, fun x => Nat.find_spec (hex x)⟩

private theorem forall_prim [Primcodable X] [Fintype J] {P : X → J → Prop}
    (hp : ∀ j, PrimrecPred (fun x => P x j)) : PrimrecPred (fun x => ∀ j, P x j) := by
  have hl (l : List J) : PrimrecPred (fun x => ∀ j ∈ l, P x j) := by
    induction l with
    | nil => exact (Primrec.eq.comp (Primrec.const 0) (.const 0)).of_eq (by simp)
    | cons a l ih => exact ((hp a).and ih).of_eq (by simp)
  exact (hl (Finset.univ : Finset J).toList).of_eq (by simp)

section

variable [DecidableEq J]

private def occurrences (i : J) (b : Bool) (l : List (Factor I J)) : ℕ :=
  (l.map (fun p => if p.2 = (i, b) then 1 else 0)).sum

private theorem signed_sum (i : J) (l : List (Factor I J)) :
    (l.map (signedCount i)).sum = (occurrences i true l : ℤ) - occurrences i false l := by
  induction l with
  | nil => simp [occurrences]
  | cons p l ih =>
    rcases p with ⟨w, j, b⟩
    cases b <;> by_cases h : j = i <;>
      simp [occurrences, signedCount, h] at ih ⊢ <;> omega

variable [Primcodable I] [Primcodable J]

private theorem occurrences_prim (i : J) (b : Bool) :
    Primrec (occurrences (I := I) i b) := by
  have hp : Primrec (fun p : Factor I J => if p.2 = (i, b) then 1 else 0) :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (.const (i, b))) (.const 1) (.const 0)
  exact Primrec.list_sum (Primrec.list_map .id (hp.comp Primrec.snd).to₂)

private theorem signed_prim (j i : J) :
    PrimrecPred (fun l : List (Factor I J) =>
      (l.map (signedCount i)).sum = if j = i then 1 else 0) := by
  have h := Primrec.eq.comp (occurrences_prim (I := I) i true)
    (Primrec.nat_add.comp (occurrences_prim i false) (.const (if j = i then 1 else 0)))
  apply h.of_eq
  intro l
  rw [signed_sum]
  split <;> omega

end

/-- Compute a spherical identity for a relator trivial after centralization. -/
theorem find_identities [Primcodable I] [DecidableEq I] [Primcodable J] [DecidableEq J]
    [Fintype J] [Primcodable X]
    {r : X → J → List (I × Bool)} (hr : Primrec₂ r) (j : J)
    (h : ∀ x, PresentedGroup.mk (centralize (Set.range (FreeGroup.mk ∘ r x)))
      (FreeGroup.mk (r x j)) = 1) :
    ∃ f : X → List (Factor I J), Computable f ∧
      ∀ x, FreeGroup.mk (productWord (r x) (f x)) = 1 ∧
        ∀ i, ((f x).map (signedCount i)).sum = if j = i then 1 else 0 := by
  refine search (P := fun x l => FreeGroup.mk (productWord (r x) l) = 1 ∧
    ∀ i, (l.map (signedCount i)).sum = if j = i then 1 else 0) ?_
    (fun x => spherical_word (r x) j (h x))
  exact (word_prim.comp ((product_prim hr).comp .fst .snd)).and
    ((forall_prim (signed_prim j)).comp Primrec.snd)

end NeuralCodes.Rabin
