module

public import TopComb.SubgroupComplexes.Brown
public import TopComb.SubgroupComplexes.CosetPoset
public import TopComb.SubgroupComplexes.GeneralLinear
public import TopComb.SubgroupComplexes.NormalChains
public import TopComb.SubgroupComplexes.Products
public import TopComb.SubgroupComplexes.SolvableCohenMacaulay

/-!
# Subgroup complexes

This module collects the results on order complexes of posets of subgroups. Let `p` be a prime and
`G` a group. The poset `S_p(G)` of the nontrivial finite `p`-subgroups is
`TopComb.PSubgroupPoset p G`, and the poset `A_p(G)` of the nontrivial elementary abelian
`p`-subgroups is `TopComb.ElementaryPSubgroupPoset p G`. The group `G` acts on both by conjugation
(open the namespace `TopComb.SubgroupComplexes` for the action).

## Equivariant homotopy types

* `TopComb.exists_equivariantHomotopyEquiv_of_fixed_fiber_le` is the equivariant form of Quillen's fiber
  lemma for finite group actions on posets.
* `exists_equivariantHomotopyEquiv_elementaryPSubgroupPoset`: the inclusion of `A_p(G)` in `S_p(G)`
  is a `G`-homotopy equivalence.
* `exists_equivariantHomotopyEquiv_radicalPSubgroupPoset`: the same for the poset of the subgroups
  `P ≠ 1` with `P = O_p(N_G(P))`.
* `nonempty_equivariantHomotopyEquiv_normalChainComplex`: the complex of the chains all of whose
  members are normal in the greatest one.
* `isEquivariantlyContractible_pSubgroupPoset_iff`: `S_p(G)` is `G`-contractible if and only if `G`
  has a nontrivial normal finite `p`-subgroup.
* `nonempty_homotopyEquiv_pSubgroupPoset_prod`: `S_p(G × H)` is the join of `S_p(G)` and `S_p(H)`.

## Euler characteristics

* `dvd_eulerChar_pSubgroupPoset_sub_one`: `χ(S_p(G)) ≡ 1` modulo the greatest power of `p` that
  divides `|G|`.
* `mu_bot_top_subgroup`: the Möbius number of the subgroup lattice of a finite solvable group.
* `reducedEulerChar_properCosets`: the coset poset and the probabilistic zeta function.

## Wedges of spheres

* `nonempty_homotopyEquiv_sphereBouquet_matrix`: `S_p(GL_n(K))` for `n ≥ 2` and a field `K` with
  `q` elements of characteristic `p` is a wedge of `q ^ (n choose 2)` spheres of dimension `n - 2`,
  as the Tits building. The general statement for a group that acts on a poset is
  `nonempty_equivariantHomotopyEquiv_of_stabilizers`.
* `isHomotopyCohenMacaulay_elementaryPSubgroupPoset`: `A_p(G)` is homotopy Cohen–Macaulay if `G` is
  a finite solvable group with a normal subgroup `N` of order prime to `p` such that `G/N` is an
  elementary abelian `p`-group.
* `nonempty_homotopyEquiv_sphereBouquet_subgroupLattice`: the subgroup lattice of a finite solvable
  group.
* `nonempty_homotopyEquiv_sphereBouquet_properCosets`: the coset poset of a finite solvable group.

In the theorems on wedges and on `A_p(G)` in this section, and in those on the Möbius number and on
the coset poset above, the groups and fields are in `Type`.

## Examples

For the field with two elements the group `GL₂` is the symmetric group on three letters. It has
three subgroups of order two, so `S_2(GL₂)` consists of three points, a wedge of two spheres of
dimension `0`. For `GL₃` the building is the incidence graph of the Fano plane, a wedge of eight
circles. In a group of prime order `p` the coset poset consists of the `p` elements, a wedge of
`p - 1` spheres of dimension `0`: there is one chief factor, it has one complement, and
`1 · p - 1 = p - 1`.
-/

@[expose] public section

open TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.SubgroupComplexes

/-- `S_2(GL₂)` over the field with two elements is a wedge of two spheres of dimension `0`. -/
example : Nonempty ((orderComplex (PSubgroupPoset 2 (GL (Fin 2) (ZMod 2)))).Realization ≃ₕ
    TopCat.sphereBouquet 2 0) := by
  have h := nonempty_homotopyEquiv_sphereBouquet_matrix 2 (ZMod 2) (n := 2) le_rfl
  rwa [Nat.card_zmod, show 2 ^ Nat.choose 2 2 = 2 from rfl] at h

/-- `S_2(GL₃)` over the field with two elements is a wedge of eight circles. -/
example : Nonempty ((orderComplex (PSubgroupPoset 2 (GL (Fin 3) (ZMod 2)))).Realization ≃ₕ
    TopCat.sphereBouquet 8 1) := by
  have h := nonempty_homotopyEquiv_sphereBouquet_matrix 2 (ZMod 2) (n := 3) (by norm_num)
  rwa [Nat.card_zmod, show 2 ^ Nat.choose 3 2 = 8 from rfl] at h

/-- The chief series of a group of prime order. -/
theorem isChiefSeries_of_prime_card {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p) : IsChiefSeries (fun i => if i = 0 then (⊥ : Subgroup G) else ⊤) 1 where
  normal i _ := by
    split_ifs <;> infer_instance
  zero := ite_eq_left rfl
  last := ite_eq_right one_ne_zero
  lt i hi := by
    obtain rfl : i = 0 := by omega
    have hp : p.Prime := Fact.out
    have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ hp.ne_zero)
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (hG ▸ hp.one_lt)
    simp [bot_lt_top]
  eq_or_eq i hi M _ _ _ := by
    obtain rfl : i = 0 := by omega
    have : Fact (Nat.card G).Prime := hG ▸ inferInstance
    simpa using M.eq_bot_or_eq_top_of_prime_card

/-- **The coset poset of a group of prime order `p`** is a wedge of `p - 1` spheres of dimension
`0`. -/
theorem nonempty_homotopyEquiv_sphereBouquet_properCosets_of_prime_card {G : Type} [Group G]
    {p : ℕ} [hp : Fact p.Prime] (hG : Nat.card G = p) :
    Nonempty ((orderComplex (properCosets (⊥ : Subgroup G))).Realization ≃ₕ
      TopCat.sphereBouquet (p - 1) 0) := by
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ hp.out.ne_zero)
  have hc : complementCount (⊥ : Subgroup G) ⊤ = 1 := by
    rw [complementCount, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun K L => Subtype.ext (by simpa using K.2.2.2.trans L.2.2.2.symm)⟩,
      ⟨⊥, le_rfl, by simp, by simp⟩⟩
  have h := hasSpherePosetMatching_properCosets_of_ne_zero (A := (⊥ : Subgroup G)) (B := ⊤)
    ((isChiefSeries_of_prime_card hG).lt 0 one_pos)
    (fun H _ _ hH => by
      have : Fact (Nat.card G).Prime := hG ▸ hp
      simpa using H.eq_bot_or_eq_top_of_prime_card.resolve_right hH)
    (hc ▸ one_ne_zero) (n := 0) (β := 1) (by rw [properCosets_top]; exact .empty)
  rw [hc, one_mul, mul_one, Subgroup.relIndex_bot_left, Subgroup.card_top, hG] at h
  exact h.nonempty_homotopyEquiv_sphereBouquet (Set.toFinite _)

end TopComb.SubgroupComplexes
