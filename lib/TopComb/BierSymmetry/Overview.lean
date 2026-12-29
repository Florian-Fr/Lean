module

public import TopComb.BierSpheres.Nonpolytopal
public import TopComb.BierSymmetry.BokowskiEwaldKleinschmidt
public import TopComb.BierSymmetry.Obstruction
public import TopComb.BierSymmetry.ParityComplex
public import TopComb.BierSymmetry.RealizationSpaces
public import TopComb.BierSymmetry.Suspension

/-!
# Polytopal Bier spheres with central symmetries that are not realizable

The main theorems of T. Holleben and Y. Yang, *Polytopal Bier spheres and nonrealizable central
symmetries*, arXiv:2608.07233.

For even `n ≥ 6` the complex `TopComb.BierSymmetry.parityComplex a b c` on `n` elements is an
explicit complex that satisfies the assumptions of Proposition 3.4. Its Bier sphere has dimension
`n - 2` and `2n` vertices, it is cs `k`-neighborly for all `k ≤ (n - 2) / 2`, it is the boundary of
a simplicial polytope, and it is not the boundary of a centrally symmetric polytope.

## Main results

* `TopComb.BierSymmetry.exists_bier_not_isCsPolytopal`: **Theorem 1.1**, for `2 ≤ k ≤ (d - 2) / 2`,
  with polytopal spheres.
* `TopComb.BierSymmetry.not_exists_bier_isCsNeighborly_half`: for `k = d / 2` there is no cs
  `k`-neighborly Bier sphere with `2d` vertices.
* `TopComb.BierSymmetry.exists_bier_noncontractible`: **Theorem 1.2**, Bier spheres in all even
  dimensions `d - 1 ≥ 4`.
* `TopComb.BierSymmetry.exists_sphere_noncontractible`: **Theorem 1.2** in all dimensions
  `d - 1 ≥ 4`, for cs `⌊(d - 1) / 2⌋`-neighborly spheres.
* `TopComb.BierSymmetry.not_contractibleSpace_of_exchange`: **Theorem 3.15**.

## Contents

* `TopComb.BierSymmetry.PolarSupport`: polytopal and cs-polytopal complexes by linear inequalities.
* `TopComb.BierSymmetry.CentralSymmetry`: central symmetries, neighborliness, Bier spheres of
  self-dual complexes (Propositions 3.1 and 3.2).
* `TopComb.BierSymmetry.Obstruction`: Bier spheres that are not cs-polytopal (Proposition 3.4).
* `TopComb.BierSymmetry.ParityComplex`: a family of polytopal Bier spheres.
* `TopComb.BierSymmetry.Suspension`: suspensions (Proposition 3.7).
* `TopComb.BierSymmetry.BokowskiEwaldKleinschmidt`: a sphere of dimension three with the same
  properties (Proposition 3.8).
* `TopComb.BierSymmetry.RealizationSpaces`: realization spaces (Section 3.4).

## References

* T. Holleben, Y. Yang, *Polytopal Bier spheres and nonrealizable central symmetries*,
  arXiv:2608.07233.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.SetLike TauCeti.PreAbstractSimplicialComplex

namespace TopComb.BierSymmetry

open Bier

section Parity

variable {α : Type*} [Fintype α] [DecidableEq α] {a b c : α}

/-- **The Bier sphere of the parity complex is not cs-polytopal**, for sets with an even number
`n ≥ 6` of elements. With a further element `l`, the four faces in Proposition 3.4 are sets with
`n / 2` elements: `C ∪ {c}` for a set `C` that contains `a` and `b`, the complement of `C ∪ {l}`,
`D ∪ {l}` for a set `D` that contains `a` and does not contain `b`, and the complement of
`D ∪ {c}`. -/
theorem not_isCsPolytopal_parityComplex (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (heven : Even (Fintype.card α)) (hα : 6 ≤ Fintype.card α) :
    ¬ IsCsPolytopal (bierPre (parityComplex a b c) isLowerSet_parityComplex) := by
  obtain ⟨m, hm⟩ := heven
  have hthree : ({a, b, c} : Finset α).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  obtain ⟨l, -, hl⟩ : ∃ l ∈ (univ : Finset α), l ∉ ({a, b, c} : Finset α) :=
    exists_mem_notMem_of_card_lt_card (by rw [hthree, card_univ]; omega)
  simp only [mem_insert, mem_singleton, not_or] at hl
  obtain ⟨hla, hlb, hlc⟩ := hl
  have hmem : ∀ A : Finset α, A.card = m → sgn A a * sgn A b * sgn A c = 1 →
      A ∈ parityComplex a b c := fun A hA hs =>
    .inr ⟨by omega, (odd_card_inter_iff hab hac hbc A).mpr hs⟩
  obtain ⟨C, hC₁, hC₂, hC⟩ := exists_subsuperset_card_eq
    (s := {a, b}) (t := ({c, l} : Finset α)ᶜ) (n := m - 1)
    (by intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [hac, hbc, Ne.symm hla, Ne.symm hlb])
    (by rw [card_pair hab]; omega)
    (by rw [card_compl, card_pair (Ne.symm hlc)]; omega)
  obtain ⟨D, hD₁, hD₂, hD⟩ := exists_subsuperset_card_eq
    (s := {a}) (t := ({b, c, l} : Finset α)ᶜ) (n := m - 1)
    (by simp [hab, hac, Ne.symm hla])
    (by rw [card_singleton]; omega)
    (by rw [card_compl]; have := card_le_three (a := b) (b := c) (c := l); omega)
  have haC : a ∈ C := hC₁ (by simp)
  have hbC : b ∈ C := hC₁ (by simp)
  have haD : a ∈ D := hD₁ (by simp)
  have hcC : c ∉ C := fun h => by simpa using hC₂ h
  have hlC : l ∉ C := fun h => by simpa using hC₂ h
  have hbD : b ∉ D := fun h => by simpa using hD₂ h
  have hcD : c ∉ D := fun h => by simpa using hD₂ h
  have hlD : l ∉ D := fun h => by simpa using hD₂ h
  refine not_isCsPolytopal_of_exchange (parityComplex_selfDual hab hac hbc)
    (fun i j => .inl (by have := card_le_two (a := i) (b := j); omega)) hcC hlC hcD hlD
    (hmem _ ?_ ?_) (hmem _ ?_ ?_) (hmem _ ?_ ?_) (hmem _ ?_ ?_)
  · rw [card_insert_of_notMem hcC]; omega
  · simp [sgn, haC, hbC]
  · rw [card_compl, card_insert_of_notMem hlC]; omega
  · simp [sgn, haC, hbC, hcC, Ne.symm hlc]
  · rw [card_insert_of_notMem hlD]; omega
  · simp [sgn, haD, hbD, hcD, Ne.symm hlb, Ne.symm hlc]
  · rw [card_compl, card_insert_of_notMem hcD]; omega
  · simp [sgn, haD, hbD, hbc]

end Parity

/-- The complex on `d` elements that is given by the parity of the first three elements. -/
theorem exists_parity_family {d : ℕ} (hd : Even d) (h6 : 6 ≤ d) :
    ∃ (Δ : Set (Finset (Fin d))) (hΔ : IsLowerSet Δ), (∀ A, A ∈ Δ ↔ Aᶜ ∉ Δ) ∧
      (∀ A : Finset (Fin d), 2 * A.card < d → A ∈ Δ) ∧ IsPolytopal (bierPre Δ hΔ) ∧
        ¬ IsCsPolytopal (bierPre Δ hΔ) := by
  have h₁ : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
  have h₂ : (⟨0, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by simp
  have h₃ : (⟨1, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by simp
  exact ⟨_, isLowerSet_parityComplex, parityComplex_selfDual h₁ h₂ h₃,
    fun A hA => .inl (by rwa [Fintype.card_fin]), isPolytopal_parityComplex h₁ h₂ h₃,
    not_isCsPolytopal_parityComplex h₁ h₂ h₃ (by rwa [Fintype.card_fin])
      (by rwa [Fintype.card_fin])⟩

/-- **Theorem 1.1 of arXiv:2608.07233** (T. Holleben and Y. Yang), with polytopal spheres. For every
even `d ≥ 6` and `2 ≤ k ≤ (d - 2) / 2` there is a complex `Δ = Δ*` on `d` elements whose Bier sphere
is a combinatorial sphere of dimension `d - 2` with `2d` vertices, is centrally symmetric and cs
`k`-neighborly, is the boundary of a simplicial polytope, and is not the boundary of a centrally
symmetric polytope.

The range of `k` here is `2 ≤ k ≤ (d - 2) / 2`, as in Proposition 3.4 of the paper. For `k = d / 2`
there is no cs `k`-neighborly Bier sphere with `2d` vertices, by
`TopComb.BierSymmetry.not_exists_bier_isCsNeighborly_half`. -/
theorem exists_bier_not_isCsPolytopal {d k : ℕ} (hd : Even d) (h6 : 6 ≤ d) (hk : 2 ≤ k)
    (hkd : k ≤ (d - 2) / 2) :
    ∃ (Δ : Set (Finset (Fin d))) (hΔ : IsLowerSet Δ), alexanderDual Δ = Δ ∧
      (bierPre Δ hΔ).IsCombinatorialSphere (d - 2) ∧ (bierPre Δ hΔ).vertices.ncard = 2 * d ∧
      IsCsNeighborly (bierPre Δ hΔ) Sum.swap k ∧ IsPolytopal (bierPre Δ hΔ) ∧
      ¬ IsCsPolytopal (bierPre Δ hΔ) := by
  obtain ⟨Δ, hΔ, hsd, hsmall, hpoly, hncs⟩ := exists_parity_family hd h6
  obtain ⟨hv, hcs⟩ := (isCsNeighborly_bierPre_iff (hΔ := hΔ) (k := k) (by omega)
    (by rw [Fintype.card_fin]; omega)).mpr ⟨hsd, fun B hB => hsmall B (by omega)⟩
  obtain ⟨hemp, huniv⟩ := empty_mem_of_selfDual hΔ hsd
  refine ⟨Δ, hΔ, Set.ext fun A => (hsd A).symm, ?_, ?_, hcs, hpoly, hncs⟩
  · simpa using isCombinatorialSphere_bierPre (by rw [Fintype.card_fin]; omega) Δ hΔ hemp
      fun hu => huniv (hu ▸ Set.mem_univ _)
  · rw [ncard_vertices_eq hv, Fintype.card_fin]

/-- **The endpoint of the range.** For even `d ≥ 4` no Bier sphere with `2d` vertices of a complex
on `d` elements is cs `d / 2`-neighborly, for any central symmetry. -/
theorem not_exists_bier_isCsNeighborly_half {d : ℕ} (hd : Even d) (h4 : 4 ≤ d) :
    ¬ ∃ (Δ : Set (Finset (Fin d))) (hΔ : IsLowerSet Δ) (ι : Fin d ⊕ Fin d → Fin d ⊕ Fin d),
      (bierPre Δ hΔ).vertices.ncard = 2 * d ∧ IsCsNeighborly (bierPre Δ hΔ) ι (d / 2) := by
  rintro ⟨Δ, hΔ, ι, hv, h⟩
  obtain ⟨m, hm⟩ := hd
  refine not_isCsNeighborly_bierPre_half (by omega) (by rw [Fintype.card_fin]; omega) ?_ ι h
  rw [Set.eq_univ_iff_ncard, hv, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_fin, two_mul]

/-- **Theorem 3.15 of arXiv:2608.07233.** Let `Δ` be a complex that satisfies the assumptions of
Proposition 3.4. If its Bier sphere is polytopal, then the realization space is not empty and not
contractible. -/
theorem not_contractibleSpace_of_exchange {α : Type*} [Fintype α] [DecidableEq α]
    {Δ : Set (Finset α)} {hΔ : IsLowerSet Δ} (hsd : ∀ A, A ∈ Δ ↔ Aᶜ ∉ Δ)
    (hpair : ∀ i j, ({i, j} : Finset α) ∈ Δ) {r l : α} {C D : Finset α} (hrC : r ∉ C) (hlC : l ∉ C)
    (hrD : r ∉ D) (hlD : l ∉ D) (h₁ : insert r C ∈ Δ) (h₂ : (insert l C)ᶜ ∈ Δ)
    (h₃ : insert l D ∈ Δ) (h₄ : (insert r D)ᶜ ∈ Δ) (hpoly : IsPolytopal (bierPre Δ hΔ)) :
    Nonempty (RealizationSpace (bierPre Δ hΔ) (Fintype.card α - 1)) ∧
      ¬ ContractibleSpace (RealizationSpace (bierPre Δ hΔ) (Fintype.card α - 1)) := by
  have hrl : r ≠ l := fun he => (hsd _).mp h₁ (he ▸ h₂)
  have hα : 2 ≤ Fintype.card α := by
    rw [← card_pair hrl]
    exact card_le_univ _
  obtain ⟨hemp, huniv⟩ := empty_mem_of_selfDual hΔ hsd
  have hsph := isCombinatorialSphere_bierPre hα Δ hΔ hemp fun hu => huniv (hu ▸ Set.mem_univ _)
  have hv := vertices_bierPre_eq_univ (hΔ := hΔ) hsd fun i => by simpa using hpair i i
  rw [show Fintype.card α - 1 = Fintype.card α - 2 + 1 by omega]
  exact ⟨nonempty_realizationSpace hsph hv hpoly, not_contractibleSpace_realizationSpace hsph hv
    (isCentralSymmetry_bierPre hsd)
    (not_isCsPolytopal_of_exchange hsd hpair hrC hlC hrD hlD h₁ h₂ h₃ h₄)⟩

/-- **Theorem 1.2 of arXiv:2608.07233**, Bier spheres. For every odd `d ≥ 5` there is a Bier sphere
of dimension `d - 1` with `2(d + 1)` vertices that is cs-neighborly, that is, cs
`⌊d / 2⌋`-neighborly, that is polytopal and not cs-polytopal. The space of its realizations as
the boundary of a polytope is not empty and not contractible. -/
theorem exists_bier_noncontractible {d : ℕ} (hd : Odd d) (h5 : 5 ≤ d) :
    ∃ (Δ : Set (Finset (Fin (d + 1)))) (hΔ : IsLowerSet Δ), alexanderDual Δ = Δ ∧
      (bierPre Δ hΔ).IsCombinatorialSphere (d - 1) ∧
      (bierPre Δ hΔ).vertices.ncard = 2 * (d + 1) ∧
      IsCsNeighborly (bierPre Δ hΔ) Sum.swap (d / 2) ∧ IsPolytopal (bierPre Δ hΔ) ∧
      ¬ IsCsPolytopal (bierPre Δ hΔ) ∧ Nonempty (RealizationSpace (bierPre Δ hΔ) d) ∧
      ¬ ContractibleSpace (RealizationSpace (bierPre Δ hΔ) d) := by
  obtain ⟨m, rfl⟩ := hd
  obtain ⟨Δ, hΔ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_bier_not_isCsPolytopal
    (d := 2 * m + 1 + 1) (k := (2 * m + 1) / 2) ⟨m + 1, by omega⟩ (by omega) (by omega) (by omega)
  have hv : (bierPre Δ hΔ).vertices = Set.univ := by
    rw [Set.eq_univ_iff_ncard, h₃, Nat.card_eq_fintype_card, Fintype.card_sum,
      Fintype.card_fin, two_mul]
  have h₇ := nonempty_realizationSpace h₂ hv h₅
  have h₈ := not_contractibleSpace_realizationSpace h₂ hv h₄.isCentralSymmetry h₆
  rw [show 2 * m + 1 + 1 - 2 + 1 = 2 * m + 1 by omega] at h₇ h₈
  exact ⟨Δ, hΔ, h₁, by simpa using h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

/-- **Theorem 1.2 of arXiv:2608.07233** in all dimensions. For every `d ≥ 5` there is a
combinatorial sphere of dimension `d - 1` with `2(d + 1)` vertices and a central symmetry that is cs
`⌊(d - 1) / 2⌋`-neighborly, that is polytopal and not cs-polytopal. The space of its realizations as
the boundary of a polytope is not empty and not contractible.

For odd `d` the sphere is a Bier sphere and `⌊(d - 1) / 2⌋ = ⌊d / 2⌋`. For even `d` it is the
suspension of the Bier sphere in dimension `d - 2`, and the neighborliness here is one less than
`⌊d / 2⌋`. -/
theorem exists_sphere_noncontractible {d : ℕ} (h5 : 5 ≤ d) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (K : PreAbstractSimplicialComplex V)
      (ι : V → V), K.IsCombinatorialSphere (d - 1) ∧ K.vertices.ncard = 2 * (d + 1) ∧
      IsCsNeighborly K ι ((d - 1) / 2) ∧ IsPolytopal K ∧ ¬ IsCsPolytopal K ∧
      Nonempty (RealizationSpace K d) ∧ ¬ ContractibleSpace (RealizationSpace K d) := by
  rcases Nat.even_or_odd d with hd | hd
  · obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    have hm : Odd m := by
      rcases Nat.even_or_odd m with h | h
      · exact (Nat.not_even_iff_odd.mpr h.add_one hd).elim
      · exact h
    have hm5 : 5 ≤ m := by
      rcases h5.lt_or_eq with h | h
      · omega
      · exact absurd hd (by rw [← h]; decide)
    obtain ⟨Δ, hΔ, -, h₂, h₃, h₄, h₅, h₆, -⟩ := exists_bier_noncontractible hm hm5
    have hv : (bierPre Δ hΔ).vertices = Set.univ := by
      rw [Set.eq_univ_iff_ncard, h₃, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin,
        two_mul]
    have hv' := vertices_suspension_eq_univ hv
    have hs : (bierPre Δ hΔ).suspension.IsCombinatorialSphere (m - 1 + 1) := h₂.suspension
    have hc := h₄.suspension (by omega) (by rw [h₃]; omega)
    have hp := isPolytopal_suspension h₅
    have hn := fun h => h₆ (isCsPolytopal_of_suspension h)
    have h₇ := nonempty_realizationSpace hs hv' hp
    have h₈ := not_contractibleSpace_realizationSpace hs hv' hc.isCentralSymmetry hn
    rw [show m - 1 + 1 + 1 = m + 1 by omega] at h₇ h₈
    refine ⟨_, inferInstance, inferInstance, (bierPre Δ hΔ).suspension, _,
      by rwa [show m + 1 - 1 = m - 1 + 1 by omega], ?_, by simpa using hc, hp, hn, h₇, h₈⟩
    rw [hv', Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_bool, Fintype.card_fin]
    omega
  · obtain ⟨Δ, hΔ, -, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := exists_bier_noncontractible hd h5
    obtain ⟨m, rfl⟩ := hd
    exact ⟨_, inferInstance, inferInstance, bierPre Δ hΔ, _, h₂, h₃,
      by rwa [show (2 * m + 1 - 1) / 2 = (2 * m + 1) / 2 by omega], h₅, h₆, h₇, h₈⟩

end TopComb.BierSymmetry
