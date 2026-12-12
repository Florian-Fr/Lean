module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Pairwise.Basic

/-!
# Vertex blocks of a matching

A matching partitions a finite vertex set into its two-element edges and the unused
singletons. This partition is used for the chessboard joins in the matching case of
Theorem 3.3 of arXiv:1710.09434.
-/

@[expose] public section

noncomputable section

namespace TopComb

variable {V : Type} {M : Set (Finset V)}

/-- Two vertices lie in the same matching block if they coincide or belong to one edge. -/
def matchingSetoid (M : Set (Finset V)) (hdisj : M.PairwiseDisjoint id) : Setoid V where
  r a b := a = b ∨ ∃ e ∈ M, a ∈ e ∧ b ∈ e
  iseqv := by
    refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
    · rintro a b (h | ⟨e, he, ha, hb⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨e, he, hb, ha⟩
    · rintro a b c (rfl | ⟨e, he, ha, hb⟩) hbc
      · exact hbc
      · rcases hbc with rfl | ⟨f, hf, hb', hc⟩
        · exact Or.inr ⟨e, he, ha, hb⟩
        · have hef : e = f := by
            by_contra hne
            exact Finset.disjoint_left.1 (hdisj he hf hne) hb hb'
          subst f
          exact Or.inr ⟨e, he, ha, hc⟩

theorem matchingSetoid_iff (hdisj : M.PairwiseDisjoint id) (a b : V) :
    matchingSetoid M hdisj a b ↔ a = b ∨ ∃ e ∈ M, a ∈ e ∧ b ∈ e := Iff.rfl

private theorem matching_fiber_card_le [Fintype V]
    (hM : ∀ e ∈ M, e.card = 2) (hdisj : M.PairwiseDisjoint id)
    (a : Quotient (matchingSetoid M hdisj)) :
    Nat.card {v : V // Quotient.mk (matchingSetoid M hdisj) v = a} ≤ 2 := by
  classical
  rw [Nat.card_eq_fintype_card]
  induction a using Quotient.ind with
  | _ a =>
    by_cases ha : ∃ e ∈ M, a ∈ e
    · obtain ⟨e, he, hae⟩ := ha
      have hmem : ∀ v : {v : V // Quotient.mk (matchingSetoid M hdisj) v =
          Quotient.mk (matchingSetoid M hdisj) a}, (v : V) ∈ e := by
        intro v
        rcases Quotient.exact v.property with h | ⟨f, hf, hv, haf⟩
        · exact h.symm ▸ hae
        · have hef : e = f := by
            by_contra hne
            exact Finset.disjoint_left.1 (hdisj he hf hne) hae haf
          exact hef.symm ▸ hv
      let f : {v : V // Quotient.mk (matchingSetoid M hdisj) v =
          Quotient.mk (matchingSetoid M hdisj) a} → e := fun v => ⟨v, hmem v⟩
      have hf : Function.Injective f := fun x y h =>
        Subtype.ext (congrArg (fun z : e => (z : V)) h)
      exact (Fintype.card_le_of_injective f hf).trans (by simpa using (hM e he).le)
    · have huniq : ∀ v : {v : V // Quotient.mk (matchingSetoid M hdisj) v =
          Quotient.mk (matchingSetoid M hdisj) a}, (v : V) = a := by
        intro v
        rcases Quotient.exact v.property with h | ⟨e, he, -, hae⟩
        · exact h
        · exact (ha ⟨e, he, hae⟩).elim
      have : Subsingleton {v : V // Quotient.mk (matchingSetoid M hdisj) v =
          Quotient.mk (matchingSetoid M hdisj) a} :=
        ⟨fun x y => Subtype.ext ((huniq x).trans (huniq y).symm)⟩
      exact (Fintype.card_le_one_iff_subsingleton.2 inferInstance).trans (by omega)

/-- A finite matching has a partition into nonempty blocks of at most two vertices, with
both endpoints of every edge in one block. This is the combinatorial decomposition used
in the matching case of Theorem 3.3 of arXiv:1710.09434. -/
theorem exists_matching_partition [Fintype V] [Nonempty V]
    (hM : ∀ e ∈ M, e.card = 2) (hdisj : M.PairwiseDisjoint id) :
    ∃ k, ∃ b : V → Fin (k + 1), Function.Surjective b ∧
      (∀ i, Fintype.card {v : V // b v = i} ≤ 2) ∧
      ∀ e ∈ M, ∀ v ∈ e, ∀ w ∈ e, b v = b w := by
  classical
  let Q := Quotient (matchingSetoid M hdisj)
  let : Fintype Q := Fintype.ofFinite Q
  have : Nonempty Q := ⟨Quotient.mk _ (Classical.choice ‹Nonempty V›)⟩
  have hpos : 0 < Fintype.card Q := Fintype.card_pos
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card Q = k + 1 := ⟨Fintype.card Q - 1, by omega⟩
  let e : Q ≃ Fin (k + 1) := Fintype.equivOfCardEq (by simpa using hk)
  let b : V → Fin (k + 1) := fun v => e (Quotient.mk (matchingSetoid M hdisj) v)
  refine ⟨k, b, e.surjective.comp Quotient.mk_surjective, ?_, ?_⟩
  · intro i
    let f : {v : V // b v = i} →
        {v : V // Quotient.mk (matchingSetoid M hdisj) v = e.symm i} := fun v =>
      ⟨v, e.injective (by simpa [b] using v.property)⟩
    have hf : Function.Injective f := fun x y h =>
      Subtype.ext (congrArg (fun z : {v : V //
        Quotient.mk (matchingSetoid M hdisj) v = e.symm i} => (z : V)) h)
    exact (Fintype.card_le_of_injective f hf).trans
      (by simpa only [Nat.card_eq_fintype_card] using matching_fiber_card_le hM hdisj (e.symm i))
  · intro f hf v hv w hw
    exact congrArg e (Quotient.sound (Or.inr ⟨f, hf, hv, hw⟩))

end TopComb
