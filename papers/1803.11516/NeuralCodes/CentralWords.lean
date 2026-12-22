module

public import NeuralCodes.RabinWords
public import NeuralCodes.CentralRel

/-!
# Computing presentations with central relators

Centralizing the old relators replaces a fixed finite prefix of the presentation.
The gluing words form a suffix indexed by the generators.
-/

@[expose] public section

namespace NeuralCodes.Rabin

theorem centralize_finite {I : Type} [Finite I] {U : Set (FreeGroup I)} (h : U.Finite) :
    (centralize U).Finite := by
  simpa [Set.image2, centralize] using h.image2 centralRel Set.finite_univ

variable {A : Type} [Fintype A] [Primcodable A]

/-- Separate the constant commutators from the gluing word at each generator. -/
theorem present_cover_split (S : Set (FreeGroup A)) (hs : S.Finite) (d : L A → ℕ) :
    ∃ (rs : List (List (L A × Bool))) (f : L A → List (A × Bool) → List (L A × Bool)),
      presented rs = centralize (old S) ∧ (∀ l, Primrec (f l)) ∧
      (∀ l w, FreeGroup.mk (f l w) = joinRel d (FreeGroup.mk w) l) ∧
      Primrec (fun w => rs ++ (Finset.univ : Finset (L A)).toList.map (fun l => f l w)) ∧
      ∀ w, presented (rs ++ (Finset.univ : Finset (L A)).toList.map (fun l => f l w)) =
        cover S d (FreeGroup.mk w) :=
  present_join _ (centralize_finite ((hs.image (image false)).union (hs.image (image true)))) d

/-- The presentation with central relators has constant length. -/
theorem present_cover (S : Set (FreeGroup A)) (hs : S.Finite) (d : L A → ℕ) :
    ∃ (f : List (A × Bool) → List (List ((Bool × B A) × Bool))) (n : ℕ), Primrec f ∧
      ∀ w, (f w).length = n ∧ presented (f w) = cover S d (FreeGroup.mk w) := by
  obtain ⟨rs, _, _, _, _, h, e⟩ := present_cover_split S hs d
  exact ⟨_, rs.length + Fintype.card (L A), h, fun w => ⟨by simp, e w⟩⟩

end NeuralCodes.Rabin
