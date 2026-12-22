module

public import NeuralCodes.CentralSplit
public import NeuralCodes.IdentityFamily
public import NeuralCodes.PresentationCochains
public import NeuralCodes.HaltingComplete
import Mathlib.Data.Fintype.EquivFin

/-!
# A computable family of presentations and identities

For any recursively enumerable predicate, the groups in this family are trivial
precisely on positive instances. One relation per generator accounts for the whole
abelianization of the free group. For each further relation there is an identity
with the corresponding unit vector of signed multiplicities. These are algebraic
data for the construction of acyclic complexes in the contractibility problem.
-/

@[expose] public section

namespace NeuralCodes.Rabin

open Counter

/-- Every surjection onto the group with central kernel has a section. -/
def SplitsCentral (P : Type) [Group P] : Prop :=
  ∀ {G : Type} [Group G] (f : G →* P), Function.Surjective f → f.ker ≤ Subgroup.center G →
    ∃ g : P →* G, f.comp g = MonoidHom.id _

/-- Indexed presentations with effective identities. The finite interval labels the
relators singled out by the identities, and the other labels are the generators. -/
structure Family {X : Type} [Primcodable X] (p : X → Prop)
    (I : Type) [Fintype I] [DecidableEq I] [Primcodable I] (k : ℕ) where
  rel : X → Fin k ⊕ I → List (I × Bool)
  ids : X → Fin k → List (Factor I (Fin k ⊕ I))
  rel_prim : Primrec₂ rel
  ids_comp : Computable₂ ids
  unit : ∀ x j, UnitIdentity (rel x) j (ids x j)
  exactness : ∀ x (G : Type) [CommGroup G], ExactCochains (FreeGroup.mk ∘ rel x) G
  perfect : ∀ x, Group.IsPerfect (Presented (rel x))
  splitting : ∀ x, SplitsCentral (Presented (rel x))
  trivial : ∀ x, Subsingleton (Presented (rel x)) ↔ p x

/-- The sizes of the index sets are independent of both the input and the predicate. -/
theorem presentation_family :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Primcodable I) (k : ℕ),
      ∀ {X : Type} [Primcodable X] {p : X → Prop}, REPred p → Nonempty (Family p I k) := by
  classical
  obtain ⟨A, hA, S, hs, h⟩ := halting_words
  let : Primcodable A := Primcodable.ofEquiv _ (Fintype.equivFin A)
  obtain ⟨f, hf, hw⟩ := h
  let d : L A → ℕ := Encodable.encode
  have hd : Function.Injective d := Encodable.encode_injective
  obtain ⟨k, r, hr, he⟩ := indexed_cover S hs d
  obtain ⟨s, hcomp, hu⟩ := identities hr (fun j w => by
    rw [(he w).1]
    exact old_identity S d (FreeGroup.mk w) ((he w).2.1 j))
  refine ⟨L A, inferInstance, inferInstance, inferInstance, k, ?_⟩
  intro X _ p hp
  obtain ⟨g, hg, -, hgp⟩ := re_primrec_reduction hp
  let t : X → List (A × Bool) := f ∘ g
  have ht : Primrec t := hf.comp hg
  refine ⟨⟨fun x => r (t x), fun x => s (t x),
    (hr.comp (ht.comp .fst) .snd).to₂, (hcomp.comp (ht.to_comp.comp .fst) .snd).to₂,
    fun x => hu (t x), ?_, ?_, ?_, ?_⟩⟩
  · intro x G _
    exact exact_cochains (he (t x)).2.1 (he (t x)).2.2 G
  · intro x
    unfold Presented
    rw [(he _).1]
    exact cover_perfect _ _ _
  · intro x
    unfold Presented
    rw [(he _).1]
    intro G _
    exact splits _ _ _
  intro x
  unfold Presented
  rw [(he _).1, cover_trivial hd]
  exact (hw (g x)).trans (hgp x).symm

end NeuralCodes.Rabin
