module

public import TopologicalFLM.BettiProgram
public import TopologicalFLM.CohomologyUnit

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb

open FieldMatrix TapeMachine.Bound
variable {F : Type} [Field F] [DecidableEq F]

/-- Keep exactly the degrees visible through the requested cutoff. -/
def bettiPacket (F : Type) [Field F] [DecidableEq F] (x : Packet EmptyHeader) :=
  enum (x.2.1+1) (rank F (normalize x.2.2))

def facetBetti (F : Type) [Field F] [DecidableEq F] (c : ℕ) (x : Input EmptyHeader) :=
  bettiPacket F (expansion c x)

theorem facetBetti_quasi [Fintype F] [Wire F] (faith : Faithful F) (c : ℕ) :
    Quasi c (facetBetti F c) :=
  expansion_quasi c _ (poly_enum right.fst.inc (rank_poly faith (normalize_poly.comp left.snd.snd) right))

theorem facetBetti_spec {V : Type} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)
    (c : ℕ) (e : V → Label) (he : Function.Injective e) (fs : Facets V) (hp : Presents K fs) :
    let input := ringInput e fs
    let D := depth c (size input)
    (facetBetti F c input).length = D+1 ∧ ∀ d ≤ D,
      entry 0 (facetBetti F c input) d = Module.finrank F (HF F K.Realization d) := by
  dsimp only
  let D := depth c (size (ringInput e fs))
  change (enum (D+1) (rank F (normalize (words (labeled e fs) D)))).length = D+1 ∧ _
  refine ⟨length_enum ..,fun d hd => ?_⟩
  have output := entry_enum 0 (D+1) (rank F (normalize (words (labeled e fs) D))) ⟨d,Nat.lt_succ_of_le hd⟩
  apply output.trans
  rw [normalized_betti he (lists_words K e fs hp D)]
  exact (LinearEquiv.ofBijective _ (restriction (F := F) K d D hd)).finrank_eq.symm

/-- A bit-stack program computes all singular Betti numbers through `depth c L`
from the facets in quasipolynomial time in the input bit length `L`. -/
theorem facet_betti_verified [Fintype F] (c : ℕ) :
    ∃ p k, ∀ {V : Type} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V},
    2 ≤ Fintype.card V → ∀ (e : V → Label), Function.Injective e → ∀ fs, Presents K fs →
      let input := ringInput e fs
      let D := depth c (size input)
      ∃ z : List ℕ, Executes p c k input z ∧ z.length = D+1 ∧
        ∀ d ≤ D, entry 0 z d = Module.finrank F (HF F K.Realization d) := by
  let : Wire F := finiteWire F
  obtain ⟨p,k,run⟩ := (facetBetti_quasi (finiteWire_faithful F) c).bits.executes
  refine ⟨p,k,fun {V} _ _ {K} hn e he fs hp => ?_⟩
  exact ⟨_,run _ (hn.trans (input_bounds K e fs hp ([] : EmptyHeader)).1),facetBetti_spec K c e he fs hp⟩

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
