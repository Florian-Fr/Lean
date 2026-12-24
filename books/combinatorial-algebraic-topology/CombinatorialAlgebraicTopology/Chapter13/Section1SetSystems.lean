module

public import TopComb.Evasive.TransitiveFamily
public import TopComb.Evasive.Illies

/-!
# Chapter 13, Section 1: evasiveness of set systems

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 13.1.2, pp. 230–233: the algorithmic form
of Definition 13.6, evasive set systems, the generalized Aanderaa–Rosenberg conjecture in the case
of prime powers, and Illies' system.

The unknown object is a finite subset `S` of a set `ι`, given by `askFinset S`, and the questions
are "is `v ∈ S`?". `IsEvasiveFamily Σ` means that each strategy that decides whether `S ∈ Σ` needs,
in the worst case, at least as many questions as `ι` has elements.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb
open scoped Pointwise

namespace CombinatorialAlgebraicTopology

/-! ### The algorithmic form of Definition 13.6 -/

section Complexes

variable {ι : Type*} [Finite ι] {X : PreAbstractSimplicialComplex ι}

/-- **Definition 13.6 (1), algorithmically** (p. 230). Let `X` be a nonempty complex with vertices
in a finite set `ι`. Then `X` is evasive if and only if for each strategy that decides whether a set
`S ⊆ ι` is a simplex of `X` or empty, there is a set `S` for which it asks about all elements of
`ι`. -/
theorem definition_13_6_1_algorithm (hX : X ≠ ⊥) : IsEvasive X ↔
    ∀ T : DecisionTree ι Bool, (∀ S : Finset ι, T.run (askFinset S) = true ↔ S = ∅ ∨ S ∈ X) →
      ∃ S : Finset ι, Nat.card ι ≤ T.queries (askFinset S) := by
  classical
  exact isEvasive_iff_isEvasiveFamily hX

/-- **Definition 13.6 (1), algorithmically** (p. 230): `X` is nonevasive if and only if some
strategy decides whether a set is a simplex of `X` or empty with at most `|ι| - 1` questions. -/
theorem definition_13_6_1_algorithm_nonevasive [Nonempty ι] : IsNonevasive X ↔
    ∃ T : DecisionTree ι Bool, (∀ S : Finset ι, T.run (askFinset S) = true ↔ S = ∅ ∨ S ∈ X) ∧
      ∀ S : Finset ι, T.queries (askFinset S) ≤ Nat.card ι - 1 := by
  classical
  exact isNonevasive_iff_decidedWithin

omit [Finite ι] in
/-- The first example on p. 230: for a simplex no questions are needed. -/
theorem definition_13_6_1_simplex :
    DecidedWithin askFinset (Set.univ : Set (Finset ι)) 0 :=
  decidedWithin_zero.2 (Or.inr rfl)

/-- The second example on p. 230: the boundary of a simplex is evasive. -/
theorem definition_13_6_1_boundary {ι : Type*} [Fintype ι] [Nonempty ι] :
    IsEvasiveFamily {S : Finset ι | S ≠ Finset.univ} := by
  classical
  have e : {S : Finset ι | S ≠ Finset.univ} =
      ((Finset.univ.erase Finset.univ : Finset (Finset ι)) : Set (Finset ι)) :=
    Set.ext fun S => by simp
  rw [e]
  by_contra h
  have h₁ := sum_neg_one_pow_card_eq_zero_of_not_isEvasiveFamily h
  have h₂ := Finset.sum_powerset_neg_one_pow_card (x := (Finset.univ : Finset ι))
  rw [Finset.powerset_univ, ← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ), h₁,
    add_zero, ite_eq_right Finset.univ_nonempty.ne_empty] at h₂
  exact pow_ne_zero _ (by decide) h₂

end Complexes

/-! ### The generalized Aanderaa–Rosenberg conjecture -/

section SetSystems

variable {n : ℕ} {𝒮 : Finset (Finset (Fin n))}

/-- **Evasive set systems** (p. 231): a system `𝒮` of subsets of a set with `n` elements is evasive
if each strategy that decides whether a set belongs to `𝒮` asks, for some set, about all `n`
elements. -/
theorem section_13_1_2_evasive : IsEvasiveFamily (𝒮 : Set (Finset (Fin n))) ↔
    ∀ T : DecisionTree (Fin n) Bool, (∀ S, T.run (askFinset S) = true ↔ S ∈ 𝒮) →
      ∃ S : Finset (Fin n), n ≤ T.queries (askFinset S) := by
  change (∀ T : DecisionTree (Fin n) Bool, _ → ∃ S : Finset (Fin n), Nat.card (Fin n) ≤ _) ↔ _
  simp only [Nat.card_fin]
  rfl

/-- The text before the proof for prime powers (p. 231): the reduced Euler characteristic of a
nonevasive set system is `0`, that is, the sum of `(-1) ^ |S|` over its members vanishes. -/
theorem section_13_1_2_euler (hn : n ≠ 0) (h : ¬ IsEvasiveFamily (𝒮 : Set (Finset (Fin n)))) :
    ∑ S ∈ 𝒮, (-1 : ℤ) ^ S.card = 0 :=
  have := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hn)
  sum_neg_one_pow_card_eq_zero_of_not_isEvasiveFamily h

/-- **Conjecture 13.10 in the case when `n` is a prime power** (p. 231). Let `Γ` be a subgroup of
the symmetric group that acts transitively on the `n = p ^ t` elements, and let `𝒮` be a system of
subsets that is invariant under `Γ` and contains the empty set but not the whole set. Then `𝒮` is
evasive. -/
theorem conjecture_13_10_prime_power {p t : ℕ} (hp : p.Prime) (hn : n = p ^ t)
    (Γ : Subgroup (Equiv.Perm (Fin n))) (hΓ : MulAction.IsPretransitive Γ (Fin n))
    (h𝒮 : ∀ g : Γ, ∀ S ∈ 𝒮, g • S ∈ 𝒮) (hempty : ∅ ∈ 𝒮) (huniv : Finset.univ ∉ 𝒮) :
    IsEvasiveFamily (𝒮 : Set (Finset (Fin n))) :=
  isEvasiveFamily_of_isPretransitive h𝒮 hp ((Fintype.card_fin n).trans hn) hempty huniv

/-- The role of the invariance in **Conjecture 13.10** (p. 231): the system `{∅, {0}}` of subsets of
`{0, 1}` is not evasive, since it is sufficient to ask about the element `1`. The symmetric group is
transitive, but the system is not invariant. -/
theorem conjecture_13_10_invariance :
    ¬ IsEvasiveFamily (({∅, {0}} : Finset (Finset (Fin 2))) : Set (Finset (Fin 2))) :=
  not_isEvasiveFamily_of_isPairing (T := .query 1 (.answer 0) (.answer 0)) (by decide +kernel)

/-- **Illies' system** (p. 231): `𝒜` consists of all subsets of the sets in the orbit of
`{1, 4, 7, 10}` under the cyclic group of order 12, `ℬ` belongs to `{1, 7}` in the same way, and `𝒞`
to `{1, 5, 9}`; the system is `(𝒜 ∖ ℬ) ∪ 𝒞`. The elements `1, …, 12` are written `0, …, 11` here. -/
theorem section_13_1_2_illies {S : Finset (Fin 12)} : S ∈ illiesSystem ↔
    (∃ g : Subgroup.zpowers (finRotate 12), S ⊆ g • ({0, 3, 6, 9} : Finset (Fin 12))) ∧
        (¬ ∃ g : Subgroup.zpowers (finRotate 12), S ⊆ g • ({0, 6} : Finset (Fin 12))) ∨
      ∃ g : Subgroup.zpowers (finRotate 12), S ⊆ g • ({0, 4, 8} : Finset (Fin 12)) :=
  mem_illiesSystem_iff

/-- **Illies' system** (p. 231) has 56 members. -/
theorem section_13_1_2_illies_card : illiesSystem.card = 56 :=
  card_illiesSystem

/-- **Illies' system** (p. 231) satisfies the hypotheses of Conjecture 13.10: the cyclic group is
transitive, the system is invariant, and it contains the empty set but not the whole set. -/
theorem section_13_1_2_illies_hypotheses :
    MulAction.IsPretransitive (Subgroup.zpowers (finRotate 12)) (Fin 12) ∧
      (∀ g : Subgroup.zpowers (finRotate 12), ∀ S ∈ illiesSystem, g • S ∈ illiesSystem) ∧
        ∅ ∈ illiesSystem ∧ Finset.univ ∉ illiesSystem :=
  ⟨isPretransitive_illiesGroup, fun g _ hS => smul_mem_illiesSystem g hS, empty_mem_illiesSystem,
    univ_notMem_illiesSystem⟩

/-- **Illies' system is nonevasive** (pp. 231–233), by the strategy of Figure 13.3. -/
theorem section_13_1_2_illies_nonevasive :
    ¬ IsEvasiveFamily (illiesSystem : Set (Finset (Fin 12))) :=
  not_isEvasiveFamily_illiesSystem

/-- **Conjecture 13.10 for general `n`** (p. 231). Illies' example shows that the statement does not
hold for `n = 12`. -/
theorem conjecture_13_10_twelve :
    ¬ ∀ (Γ : Subgroup (Equiv.Perm (Fin 12))) (𝒮 : Finset (Finset (Fin 12))),
      MulAction.IsPretransitive Γ (Fin 12) → (∀ g : Γ, ∀ S ∈ 𝒮, g • S ∈ 𝒮) → ∅ ∈ 𝒮 →
        Finset.univ ∉ 𝒮 → IsEvasiveFamily (𝒮 : Set (Finset (Fin 12))) := fun h =>
  let ⟨Γ, 𝒮, h₁, h₂, h₃, h₄, h₅⟩ := exists_invariant_not_isEvasiveFamily
  h₅ (h Γ 𝒮 h₁ h₂ h₃ h₄)

end SetSystems

end CombinatorialAlgebraicTopology
