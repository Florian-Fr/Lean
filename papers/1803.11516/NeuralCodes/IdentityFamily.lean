module

public import NeuralCodes.IdentitySearch
public import NeuralCodes.CentralIdentity
public import NeuralCodes.IndexedCover
public import NeuralCodes.GroupTriviality

/-!
# Effective identities for the presentation family

The relators indexed by a finite interval are commutators. Each admits a
computable identity whose signed multiplicity is one for that relator and
zero for every other relator, including the gluing words.
-/

@[expose] public section

namespace NeuralCodes.Rabin

variable {I X : Type} {k : ℕ}

/-- The group given by indexed signed words. -/
abbrev Presented (r : Fin k ⊕ I → List (I × Bool)) :=
  PresentedGroup (Set.range (FreeGroup.mk ∘ r))

/-- An identity singles out the indicated commutator among the indexed relators. -/
def UnitIdentity [DecidableEq I] (r : Fin k ⊕ I → List (I × Bool)) (j : Fin k)
    (l : List (Factor I (Fin k ⊕ I))) : Prop :=
  FreeGroup.mk (productWord r l) = 1 ∧
    ∀ i, (l.map (signedCount i)).sum = if Sum.inl j = i then 1 else 0

/-- Search simultaneously for all the identities of a presentation. -/
theorem identities [Primcodable I] [DecidableEq I] [Fintype I] [Primcodable X]
    {r : X → Fin k ⊕ I → List (I × Bool)} (hr : Primrec₂ r)
    (h : ∀ j x, PresentedGroup.mk (centralize (Set.range (FreeGroup.mk ∘ r x)))
      (FreeGroup.mk (r x (.inl j))) = 1) :
    ∃ s : X → Fin k → List (Factor I (Fin k ⊕ I)), Computable₂ s ∧
      ∀ x j, UnitIdentity (r x) j (s x j) := by
  choose f hf he using fun j => find_identities hr (.inl j) (h j)
  refine ⟨fun x j => f j x, ?_, fun x j => he j x⟩
  exact (Computable.vector_get.comp ((Computable.vector_ofFn hf).comp .fst) .snd).to₂.of_eq
    fun x => List.Vector.get_ofFn (fun i => f i x.1) x.2

/-- Centrality of all the defining relations forces the commutator relators
to hold, so the hypothesis of the identity search is satisfied. -/
theorem old_identity {A : Type} (S : Set (FreeGroup A)) (d : L A → ℕ) (w : FreeGroup A)
    {u : FreeGroup (L A)} (hu : u ∈ centralize (old S)) :
    PresentedGroup.mk (centralize (cover S d w)) u = 1 := by
  have h := PresentedGroup.mk_surjective (centralize (cover S d w))
  exact identity_rel _ h ((central_iff _ h _).mp (fun _ hr => PresentedGroup.one_of_mem hr)) u hu

end NeuralCodes.Rabin
