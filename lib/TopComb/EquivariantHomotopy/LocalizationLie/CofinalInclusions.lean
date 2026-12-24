module

public import TopComb.EquivariantHomotopy.AdmissibleStable.Cofinal
public import TopComb.EquivariantHomotopy.LocalizationLie.LocalizationIso
public import TopComb.EquivariantHomotopy.StableLocalization.DirectLimits

/-!
# Cofinal sequences of representations of compact Lie groups

Let `G` be a compact Lie group and `S` a class of continuous complex representations of `G` which is
closed under direct sums. There are only countably many isomorphism classes of such
representations, so that the class `S` has a cofinal sequence `V_0 ⊂ V_1 ⊂ …`
(`TopComb.CofinalSequence.nonempty_of_isLieGroup`); see T. tom Dieck, *Transformation Groups*, de
Gruyter, 1987, p. 195.

For a compact group the cofinal sequences of continuous representations may be given by inclusions
`V_i ⊂ V_{i+1}` such that each representation of the class `S` is isomorphic to a subrepresentation
of some `V_i` (`TopComb.CofinalSequence.ofContinuousInjective`), since a subrepresentation of a
continuous representation is a direct summand.
-/

@[expose] public section

noncomputable section

open TauCeti

universe v

namespace TopComb

namespace CofinalSequence

open ComplexRep ComplexRepClass

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {S : AddSubmonoid (ComplexRepClass G)}

/-- **Cofinal sequences exist** for each class of continuous representations of a compact Lie group
which is closed under direct sums (T. tom Dieck, *Transformation Groups*, p. 195). -/
theorem nonempty_of_isLieGroup (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hSc : S ≤ (AdmissibleReps.continuous G).toAddSubmonoid) : Nonempty (CofinalSequence S) :=
  nonempty_of_countable ((AdmissibleReps.countable_continuous_of_isLieGroup hG).mono hSc)

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The representations of a cofinal sequence in a class of continuous representations are
continuous. -/
theorem continuousSMul (c : CofinalSequence S)
    (hSc : S ≤ (AdmissibleReps.continuous G).toAddSubmonoid) (i : ℕ) : ContinuousSMul G (c.V i) :=
  AdmissibleReps.mem_continuous_iff.1 (hSc (c.mem i))

/-- **Cofinal sequences given by inclusions.** Let `V_0 → V_1 → …` be injective homomorphisms of
representations of the class `S` of continuous representations of a compact group, such that each
representation of `S` is isomorphic to a subrepresentation of some `V_i`. Then the `V_i` are the
representations of a cofinal sequence whose inclusions are the given homomorphisms
(`TopComb.CofinalSequence.ofContinuousInjective_iso`). -/
def ofContinuousInjective (hSc : S ≤ (AdmissibleReps.continuous G).toAddSubmonoid)
    (V : ℕ → ComplexRep G) (f : ∀ i, V i →ₗ[ℂ] V (i + 1)) (hf : ∀ i, Function.Injective (f i))
    (hfG : ∀ i (g : G) v, f i (g • v) = g • f i v) (hV : ∀ i, ComplexRepClass.mk (V i) ∈ S)
    (hS : ∀ U : ComplexRep G, ComplexRepClass.mk U ∈ S →
      ∃ i, ∃ k : U →ₗ[ℂ] V i, Function.Injective k ∧ ∀ (g : G) u, k (g • u) = g • k u) :
    CofinalSequence S :=
  have hc : ∀ i, ContinuousSMul G (V i) := fun i ↦ AdmissibleReps.mem_continuous_iff.1 (hSc (hV i))
  { V := V
    W := fun i ↦ (exists_isIsomorphic_prod_of_continuous (f i) (hf i) (hfG i)).choose
    iso := fun i ↦ (exists_isIsomorphic_prod_of_continuous (f i) (hf i) (hfG i)).choose_spec.choose
    iso_smul := fun i ↦
      (exists_isIsomorphic_prod_of_continuous (f i) (hf i) (hfG i)).choose_spec.choose_spec.1
    mem := hV
    cofinal := fun U hU ↦ by
      obtain ⟨i, k, hk, hkG⟩ := hS U hU
      obtain ⟨Q, e', he', -⟩ := exists_isIsomorphic_prod_of_continuous k hk hkG
      exact ⟨i, Q, IsIsomorphic.symm ⟨e', he'⟩⟩ }

/-- The inclusions of the cofinal sequence are the given homomorphisms. -/
theorem ofContinuousInjective_iso (hSc : S ≤ (AdmissibleReps.continuous G).toAddSubmonoid)
    (V : ℕ → ComplexRep G) (f : ∀ i, V i →ₗ[ℂ] V (i + 1)) (hf hfG)
    (hV : ∀ i, ComplexRepClass.mk (V i) ∈ S) (hS) (i : ℕ) (v : V i) :
    (ofContinuousInjective hSc V f hf hfG hV hS).iso i
      ((v, 0) : V i × (ofContinuousInjective hSc V f hf hfG hV hS).W i) = f i v :=
  have _hc : ∀ i, ContinuousSMul G (V i) := fun i ↦ AdmissibleReps.mem_continuous_iff.1 (hSc (hV i))
  (exists_isIsomorphic_prod_of_continuous (f i) (hf i) (hfG i)).choose_spec.choose_spec.2 v

end CofinalSequence

end TopComb
