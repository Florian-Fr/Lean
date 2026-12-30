module

public import Mathlib.Analysis.Convex.KreinMilman
public import TopComb.PolytopeSections.SectionTypes
public import TopComb.PolytopeSections.SignCount

/-!
# The number of combinatorial types of hyperplane sections

Let `P` be a nonempty polytope with `n` vertices in a real normed space of dimension `d`. The face
lattice of the section of `P` by the hyperplane `{x | l x = c}`, `l ≠ 0`, depends up to isomorphism
only on the signs of the vertices with respect to the hyperplane, up to a common change of sign. The
count of these sign vectors in `TopComb.PolytopeSections.SignCount` gives the following upper bounds
for the number of combinatorial types of sections. The empty section is counted as a type.

* `2 ∑_{i ≤ d} 2 ^ i C(n - 1, i)`,
* `2 (2 n - 1) ^ d`, which is `O(n ^ d)` for fixed `d`,
* `n ^ (2 d + 1) 2 ^ d`, the form of the bound in Theorem 1.2 of arXiv:2304.14239, with the constant
  one. It follows from the second bound.

## Main definitions

* `TopComb.PolytopeSections.SectionType P`: the combinatorial types of the sections of `P` by affine
  hyperplanes, that is, the pairs `(l, c)` with `l ≠ 0` up to isomorphism of the face lattices of
  the sections.

## Main results

* `TopComb.PolytopeSections.exists_section_representatives`: representatives of all face lattices of
  sections, with the three bounds for their number.
* `TopComb.PolytopeSections.card_sectionType_le`,
  `TopComb.PolytopeSections.card_sectionType_le_pow`,
  `TopComb.PolytopeSections.card_sectionType_le_pow_mul`: the three bounds for the number of types.
* `TopComb.PolytopeSections.card_le_of_pairwise_isEmpty_orderIso`: the bounds for families of
  hyperplanes whose sections have pairwise non-isomorphic face lattices.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239.
-/

@[expose] public section

open Module Set Convex TopComb.Polytopes

namespace TopComb.PolytopeSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

/-- Two hyperplanes `{x | l x = c}`, `l ≠ 0`, are equivalent if the face lattices of the sections of
`P` are isomorphic. -/
def sectionSetoid (P : Set E) : Setoid {p : (E →ₗ[ℝ] ℝ) × ℝ // p.1 ≠ 0} where
  r p q := Nonempty (FaceLattice {x ∈ P | p.1.1 x = p.1.2} ≃o FaceLattice {x ∈ P | q.1.1 x = q.1.2})
  iseqv := ⟨fun _ => ⟨.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩

/-- **The combinatorial types of the sections** of `P` by affine hyperplanes: the pairs `(l, c)`
with `l ≠ 0`, where two pairs are identified if the face lattices of the sections of `P` by the
hyperplanes `{x | l x = c}` are isomorphic. -/
abbrev SectionType (P : Set E) : Type _ := Quotient (sectionSetoid P)

variable [FiniteDimensional ℝ E]

/-- **Representatives of all hyperplane sections.** Let `P` be a nonempty polytope with `n` vertices
in a space of dimension `d`. There is a finite set `S` of hyperplanes such that the face lattice of
every section of `P` by an affine hyperplane is isomorphic to that of the section by an element of
`S`, and the number of elements of `S` is at most `2 ∑_{i ≤ d} 2 ^ i C(n - 1, i)`, at most
`2 (2 n - 1) ^ d` and at most `n ^ (2 d + 1) 2 ^ d`. The last bound is the one of Theorem 1.2 of
arXiv:2304.14239 with an explicit constant; the second one is `O(n ^ d)` for fixed `d`. -/
theorem exists_section_representatives (hP : IsPolytope P) (h0 : P.Nonempty) :
    ∃ S : Set ((E →ₗ[ℝ] ℝ) × ℝ), S.Finite ∧
      S.ncard ≤ 2 * ∑ i ∈ Finset.range (finrank ℝ E + 1),
        2 ^ i * ((P.extremePoints ℝ).ncard - 1).choose i ∧
      S.ncard ≤ 2 * (2 * (P.extremePoints ℝ).ncard - 1) ^ finrank ℝ E ∧
      S.ncard ≤ (P.extremePoints ℝ).ncard ^ (2 * finrank ℝ E + 1) * 2 ^ finrank ℝ E ∧
      (∀ p ∈ S, p.1 ≠ 0) ∧ ∀ l : E →ₗ[ℝ] ℝ, l ≠ 0 → ∀ c, ∃ p ∈ S,
        Nonempty (FaceLattice {x ∈ P | l x = c} ≃o FaceLattice {x ∈ P | p.1 x = p.2}) := by
  have h1 := hP.isCompact.extremePoints_nonempty h0
  have hn : 1 ≤ (P.extremePoints ℝ).ncard := (ncard_pos hP.extremePoints_finite).2 h1
  obtain ⟨S, hS, hc, hS0, h⟩ := exists_vertexSigns_representatives hP.extremePoints_finite h1
  have hc' := hc.trans (two_mul_sum_choose_le hn _)
  refine ⟨S, hS, hc, hc', ?_, hS0, fun l hl c => ?_⟩
  · rcases Nat.eq_zero_or_pos (finrank ℝ E) with hd | hd
    · have := finrank_zero_iff.1 hd
      have h2 : S = ∅ := eq_empty_of_forall_notMem fun p hp => hS0 p hp (Subsingleton.elim _ _)
      simp [h2]
    · exact hc'.trans (two_mul_two_mul_sub_one_pow_le hn hd)
  · obtain ⟨p, hp, h2⟩ := h l hl c
    exact ⟨p, hp, h2.nonempty_orderIso hP⟩

/-- There are finitely many combinatorial types of sections of a polytope by hyperplanes, and their
number is at most each of the three bounds. -/
private theorem finite_and_card_sectionType_le (hP : IsPolytope P) (h0 : P.Nonempty) :
    Finite (SectionType P) ∧
      Nat.card (SectionType P) ≤ 2 * ∑ i ∈ Finset.range (finrank ℝ E + 1),
        2 ^ i * ((P.extremePoints ℝ).ncard - 1).choose i ∧
      Nat.card (SectionType P) ≤ 2 * (2 * (P.extremePoints ℝ).ncard - 1) ^ finrank ℝ E ∧
      Nat.card (SectionType P) ≤
        (P.extremePoints ℝ).ncard ^ (2 * finrank ℝ E + 1) * 2 ^ finrank ℝ E := by
  obtain ⟨S, hS, h1, h2, h3, hS0, h⟩ := exists_section_representatives hP h0
  have := hS.to_subtype
  let f : S → SectionType P := fun p => Quotient.mk (sectionSetoid P) ⟨p, hS0 p p.2⟩
  have hf : Function.Surjective f := by
    rintro ⟨⟨⟨l, c⟩, hl⟩⟩
    obtain ⟨p, hp, ⟨e⟩⟩ := h l hl c
    exact ⟨⟨p, hp⟩, Quotient.sound ⟨e.symm⟩⟩
  have hc : Nat.card (SectionType P) ≤ S.ncard := Nat.card_le_card_of_surjective f hf
  exact ⟨.of_surjective f hf, hc.trans h1, hc.trans h2, hc.trans h3⟩

/-- A nonempty polytope has finitely many combinatorial types of sections by hyperplanes. -/
theorem finite_sectionType (hP : IsPolytope P) (h0 : P.Nonempty) : Finite (SectionType P) :=
  (finite_and_card_sectionType_le hP h0).1

/-- A polytope with `n ≥ 1` vertices in dimension `d` has at most `2 ∑_{i ≤ d} 2 ^ i C(n - 1, i)`
combinatorial types of sections by hyperplanes. -/
theorem card_sectionType_le (hP : IsPolytope P) (h0 : P.Nonempty) :
    Nat.card (SectionType P) ≤ 2 * ∑ i ∈ Finset.range (finrank ℝ E + 1),
      2 ^ i * ((P.extremePoints ℝ).ncard - 1).choose i :=
  (finite_and_card_sectionType_le hP h0).2.1

/-- **The number of combinatorial types of hyperplane sections is `O(n ^ d)`** for fixed `d`: a
polytope with `n ≥ 1` vertices in dimension `d` has at most `2 (2 n - 1) ^ d` combinatorial types of
sections by hyperplanes. -/
theorem card_sectionType_le_pow (hP : IsPolytope P) (h0 : P.Nonempty) :
    Nat.card (SectionType P) ≤ 2 * (2 * (P.extremePoints ℝ).ncard - 1) ^ finrank ℝ E :=
  (finite_and_card_sectionType_le hP h0).2.2.1

/-- **The bound of Theorem 1.2 of arXiv:2304.14239 with an explicit constant**: a polytope with
`n ≥ 1` vertices in dimension `d` has at most `n ^ (2 d + 1) 2 ^ d` combinatorial types of sections
by hyperplanes. -/
theorem card_sectionType_le_pow_mul (hP : IsPolytope P) (h0 : P.Nonempty) :
    Nat.card (SectionType P) ≤
      (P.extremePoints ℝ).ncard ^ (2 * finrank ℝ E + 1) * 2 ^ finrank ℝ E :=
  (finite_and_card_sectionType_le hP h0).2.2.2

/-- **Families of hyperplanes with pairwise different types of sections.** If the sections of a
polytope with `n ≥ 1` vertices in dimension `d` by the hyperplanes `{x | l i x = c i}`, `l i ≠ 0`,
have pairwise non-isomorphic face lattices, then the family is finite and has at most
`2 (2 n - 1) ^ d` members, and at most `n ^ (2 d + 1) 2 ^ d` members. -/
theorem card_le_of_pairwise_isEmpty_orderIso (hP : IsPolytope P) (h0 : P.Nonempty) {ι : Type*}
    {l : ι → E →ₗ[ℝ] ℝ} {c : ι → ℝ} (hl : ∀ i, l i ≠ 0)
    (h : Pairwise fun i j =>
      IsEmpty (FaceLattice {x ∈ P | l i x = c i} ≃o FaceLattice {x ∈ P | l j x = c j})) :
    Finite ι ∧ Nat.card ι ≤ 2 * (2 * (P.extremePoints ℝ).ncard - 1) ^ finrank ℝ E ∧
      Nat.card ι ≤ (P.extremePoints ℝ).ncard ^ (2 * finrank ℝ E + 1) * 2 ^ finrank ℝ E := by
  have := finite_sectionType hP h0
  let f : ι → SectionType P := fun i => Quotient.mk (sectionSetoid P) ⟨(l i, c i), hl i⟩
  have hf : Function.Injective f := fun i j hij => by
    by_contra hne
    exact not_nonempty_iff.2 (h hne) (Quotient.exact hij)
  have hc := Nat.card_le_card_of_injective f hf
  exact ⟨.of_injective f hf, hc.trans (card_sectionType_le_pow hP h0),
    hc.trans (card_sectionType_le_pow_mul hP h0)⟩

end TopComb.PolytopeSections
