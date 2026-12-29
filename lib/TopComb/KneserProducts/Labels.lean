module

public import TopComb.KneserProducts.Blocks

@[expose] public section

/-!
# Color-label pairs for high faces

A tuple supported on each label would form a matching, so no color can
appear on all labels. Omitting the last color leaves a nonempty face of
the deleted join on the other colors.
-/

noncomputable section

namespace TopComb.KneserProducts

open Finset KneserHypergraph AbstractSimplicialComplex TauCeti.SetLike

variable {ι : Type} {X : ι → Type} {p t : ℕ} [Fact p.Prime]
variable {F : Families X} {A B : Blocks p X} {f : Tuple X → ℕ}

/-- A tuple carried by the parts with label `g`. -/
def Carries (A : Blocks p X) (g : C p) (x : Tuple X) : Prop :=
  ∀ i, x i ⊆ A i g

/-- Color-label pairs witnessed by tuples in a given block configuration. -/
def pairs (F : Families X) (t : ℕ) (f : Tuple X → ℕ) (A : Blocks p X) :
    Finset (Σ _ : Fin t, C p) := by
  classical
  exact univ.filter fun z => ∃ x, Member F x ∧ Carries A z.2 x ∧ f x = z.1

lemma mem_pairs {z : Σ _ : Fin t, C p} :
    z ∈ pairs F t f A ↔ ∃ x, Member F x ∧ Carries A z.2 x ∧ f x = z.1 := by
  classical
  simp [pairs]

lemma pairs_mono (sub : A ≤ B) : pairs F t f A ⊆ pairs F t f B := by
  intro z m
  obtain ⟨x, hx, car, e⟩ := mem_pairs.mp m
  exact mem_pairs.mpr ⟨x, hx, fun i => (car i).trans (sub i z.2), e⟩

lemma pairs_move {g : C p} (m : ∀ i h, B i (g * h) = A i h) :
    pairs F t f B = (pairs F t f A).map ⟨(g • ·), MulAction.injective g⟩ := by
  ext ⟨j, h⟩
  rw [mem_map_smul, mem_pairs, mem_pairs]
  simp [Carries, ← m]

lemma matching_labels (sep : ∀ i, Separate (A i)) (x : C p → Tuple X)
    (h : ∀ g, Carries A g (x g)) (col : Proper p (t + 1) F f)
    (mem : ∀ g, Member F (x g)) : ∃ g h, f (x g) ≠ f (x h) := by
  let e : Fin p ≃ C p := (Fintype.equivFinOfCardEq (by simp [C, ZMod.card])).symm
  obtain ⟨j, k, ne⟩ := col.diff (fun i => x (e i)) (fun i => mem _) fun j k ne i =>
    (sep i _ _ (e.injective.ne ne)).mono (h _ _) (h _ _)
  exact ⟨e j, e k, ne⟩

variable [∀ i, Fintype (X i)] [∀ i, LinearOrder (X i)]

lemma High.matching (high : High F A) :
    ∃ x : C p → Tuple X, (∀ g, Member F (x g)) ∧ ∀ g, Carries A g (x g) := by
  have h (g : C p) (i : ι) : ∃ s ∈ F i, s ⊆ A i g :=
    mem_available.mp ((high i).symm ▸ mem_univ g)
  choose x hx sub using h
  exact ⟨x, hx, sub⟩

lemma High.faces (hp : 2 ≤ p) (high : High F A) (sep : ∀ i, Separate (A i))
    (col : Proper p (t + 1) F f) : pairs F t f A ∈ KneserHypergraph.targetCx (C p) t p hp := by
  refine ⟨?_, fun j => ?_⟩
  · obtain ⟨x, hx, car⟩ := high.matching
    obtain ⟨g, h, ne⟩ := matching_labels sep x car col hx
    have a := col.lt _ (hx g)
    have b := col.lt _ (hx h)
    rcases lt_or_ge (f (x g)) t with lt | le
    · exact ⟨⟨⟨_, lt⟩, g⟩, mem_pairs.mpr ⟨_, hx g, car g, rfl⟩⟩
    · exact ⟨⟨⟨f (x h), by omega⟩, h⟩, mem_pairs.mpr ⟨_, hx h, car h, rfl⟩⟩
  · by_contra! le
    have hc : Fintype.card (C p) = p := by simp [C, ZMod.card]
    have full : copiesOf (pairs F t f A) j = univ :=
      eq_univ_of_card _ (le_antisymm (card_le_univ _) (hc.le.trans le))
    have h (g : C p) : ∃ x, Member F x ∧ Carries A g x ∧ f x = j :=
      mem_pairs.mp (mem_copiesOf.mp (full.symm ▸ mem_univ g))
    choose x mem car eq using h
    obtain ⟨g, h, ne⟩ := matching_labels sep x car col mem
    exact ne ((eq g).trans (eq h).symm)

end TopComb.KneserProducts
