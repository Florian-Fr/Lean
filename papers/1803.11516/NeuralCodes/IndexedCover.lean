module

public import NeuralCodes.CentralWords

/-!
# Indexed relators for the central presentation

A fixed finite set of labels distinguishes the commutators from the gluing words.
Each generator labels exactly one gluing word, even when two words coincide.
-/

@[expose] public section

namespace NeuralCodes.Rabin

/-- Primitive recursion in the first argument is uniform over a finite second argument. -/
theorem primrec_of_finite {I X Y : Type} [Primcodable I] [Finite I] [Primcodable X]
    [Primcodable Y] {f : X → I → Y} (hf : ∀ i, Primrec (fun x => f x i)) : Primrec₂ f := by
  classical
  let := Fintype.ofFinite I
  have aux (s : Finset I) : ∃ g : X × I → ℕ, Primrec g ∧
      ∀ i ∈ s, ∀ x, g (x, i) = Encodable.encode (f x i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, Primrec.const 0, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨g, hg, h⟩ := ih
      refine ⟨_, Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const i))
        (Primrec.encode.comp ((hf i).comp Primrec.fst)) hg, ?_⟩
      intro j hj x
      by_cases e : j = i
      · simp [e]
      · simp [e, h j ((Finset.mem_insert.mp hj).resolve_left e) x]
  obtain ⟨g, hg, h⟩ := aux Finset.univ
  exact Primrec₂.encode_iff.mp (hg.to₂.of_eq fun x i => h i (Finset.mem_univ i) x)

/-- Uniformly index the commutators by a finite interval and the gluing words by generators. -/
theorem indexed_cover {A : Type} [Primcodable A] [Fintype A]
    (S : Set (FreeGroup A)) (hs : S.Finite) (d : L A → ℕ) :
    ∃ (k : ℕ) (r : List (A × Bool) → Fin k ⊕ L A → List (L A × Bool)),
      Primrec₂ r ∧ ∀ w, Set.range (FreeGroup.mk ∘ r w) = cover S d (FreeGroup.mk w) ∧
        (∀ j, FreeGroup.mk (r w (.inl j)) ∈ centralize (old S)) ∧
        ∀ i, FreeGroup.mk (r w (.inr i)) = joinRel d (FreeGroup.mk w) i := by
  obtain ⟨rs, f, hrs, hf, ef, _, _⟩ := present_cover_split S hs d
  refine ⟨rs.length, fun w => Sum.elim rs.get (fun i => f i w), ?_, fun w => ?_⟩
  · apply primrec_of_finite
    rintro (j | i)
    · exact Primrec.const (rs.get j)
    · exact hf i
  have hmem (j : Fin rs.length) : FreeGroup.mk (rs.get j) ∈ centralize (old S) := by
    rw [← hrs]
    exact ⟨_, rs.get_mem j, rfl⟩
  refine ⟨?_, hmem, fun i => ef i w⟩
  ext x
  constructor
  · rintro ⟨j | i, rfl⟩
    · exact Or.inl (hmem j)
    · exact Or.inr ⟨i, (ef i w).symm⟩
  · rintro (hx | ⟨i, rfl⟩)
    · rw [← hrs] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hu
      exact ⟨.inl j, rfl⟩
    · exact ⟨.inr i, ef i w⟩

end NeuralCodes.Rabin
