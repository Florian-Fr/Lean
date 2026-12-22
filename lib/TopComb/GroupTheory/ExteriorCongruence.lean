module

public import TopComb.GroupTheory.ExteriorCyclic
public import TopComb.GroupTheory.RepresentationDimensions
public import TopComb.EquivariantHomotopy.CyclicSubgroupSums

/-!
# The algebra of the degree congruence

For finite groups, the moving exterior characters enter tom Dieck's
degree congruence. Starting with the character equation before division,
we derive the sum over cyclic subgroups, including its exact value as a
multiple of the group order. This step is independent of the construction
of the Bott class or of the degree of a map of representation spheres.
-/

@[expose] public section

noncomputable section

open TauCeti
open scoped Classical Pointwise

namespace TopComb.ExteriorCharacters

variable {k G : Type*} [Field k] [CharZero k] [Group G] [Fintype G]

/-- The sum of a virtual character is `|G|` times the virtual fixed dimension. -/
theorem virtual_sum (x : repRing k G) :
    ∑ g, repRingCharacter k G x g = (Nat.card G : k) * BorelSmith.dim k G x ⊤ := by
  rw [← Subgroup.card_top (G := G), ← BorelSmith.sum_character]
  exact Fintype.sum_equiv Subgroup.topEquiv.symm.toEquiv _ _ (fun _ => rfl)

/-- Orthogonality regrouped over conjugacy classes of cyclic subgroups. -/
theorem virtual_sum_classes (x : repRing k G) :
    (∑ᶠ ω : MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G),
      ((Subgroup.normalizer (ω.out : Set G)).index : k) *
        genSum (repRingCharacter k G x) ω.out) =
      (Nat.card G : k) * BorelSmith.dim k G x ⊤ := by
  rw [← virtual_sum,
    sum_eq_sum_conjClasses_index_smul_genSum (repRingCharacter k G x) (repRingCharacter_conj x)]
  simp only [nsmul_eq_mul]

section Moving

variable {F : Type*} [RCLike F] [TopologicalSpace G] [DiscreteTopology G]
  (V W : ContFDRep F G)

/-- The number `n(V-W,C)`, summed over generators of `C`. -/
def number (C : Subgroup G) : F := genSum (ratio W V) C

theorem number_noncyclic {C : Subgroup G} (hc : ¬IsCyclic C) : number V W C = 0 :=
  genSum_eq_zero_of_not_isCyclic _ hc

/-- The restriction identity of II (5.3) after substituting exterior classes as in II (5.6).
Here `d C` is the degree on the fixed set of `C`. -/
def DegreeEquation (a : repRing F G) (d : Subgroup G → ℤ) : Prop :=
  ∀ g, value W g * d (Subgroup.zpowers g) = repRingCharacter F G a g * value V g

variable {V W} {a : repRing F G} {d : Subgroup G → ℤ}

/-- Division by the nonzero moving character, as in II (5.7). -/
theorem DegreeEquation.formula (h : DegreeEquation V W a d) (g : G) :
    repRingCharacter F G a g = ratio W V g * d (Subgroup.zpowers g) :=
  (cancel_value _ _ _ _ _).mp (h g)

/-- Each generator in one cyclic subgroup uses the same fixed-set degree. -/
theorem DegreeEquation.subgroup (h : DegreeEquation V W a d) (C : Subgroup G) :
    genSum (repRingCharacter F G a) C = number V W C * d C := by
  rw [number, genSum, genSum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun g hg => by
    rw [h.formula g, (Finset.mem_filter.mp hg).2]

/-- Tom Dieck II (5.9) and (5.11), given the restriction equation.
The right-hand side gives the precise integral multiple of the group order. -/
theorem DegreeEquation.sum (h : DegreeEquation V W a d) :
    (∑ᶠ ω : MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G),
      ((Subgroup.normalizer (ω.out : Set G)).index : F) *
        number V W ω.out * d ω.out) =
      (Nat.card G : F) * BorelSmith.dim F G a ⊤ := by
  rw [← virtual_sum_classes]
  exact finsum_congr fun _ => by rw [h.subgroup, mul_assoc]

/-- Integral form of the degree congruence for any integral choice of the coefficients. -/
theorem DegreeEquation.dvd (h : DegreeEquation V W a d) (m : Subgroup G → ℤ)
    (hm : ∀ C, (m C : F) = number V W C) :
    (Nat.card G : ℤ) ∣ ∑ᶠ ω : MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G),
      ((Subgroup.normalizer (ω.out : Set G)).index : ℤ) * m ω.out * d ω.out := by
  refine ⟨BorelSmith.dim F G a ⊤, ?_⟩
  have := finite_subgroup (G := G)
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G))
  apply Int.cast_injective (α := F)
  simpa only [finsum_eq_sum_of_fintype, Int.cast_sum, Int.cast_mul, Int.cast_natCast, hm]
    using h.sum

end Moving

end TopComb.ExteriorCharacters
