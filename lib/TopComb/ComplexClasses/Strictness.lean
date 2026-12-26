module

public import TopComb.Evasive.DecomposableExamples
public import TopComb.ConstructibleComplexes.ProjectiveSpaces
public import TopComb.Nerve.FiniteSubcomplexes

/-!
# Examples that separate classes of complexes

Three small complexes for the implications in 11.1, 11.2 and 11.5 of A. Björner, *Topological
methods*, Handbook of Combinatorics (1995).

* `TopComb.ComplexClasses.pathFour`: the path with four vertices is nonevasive, but not a cone.
* `TopComb.twoTriangles`: two triangles with a common vertex form a pure contractible complex of
  dimension two, which is not constructible and not Cohen–Macaulay.
* `TopComb.MonomialIdeals.projectivePlaneSix`: the projective plane with six vertices has no reduced
  homology with rational coefficients, and it is Cohen–Macaulay over `ℚ`; both properties fail over
  `ℤ` and over the field with two elements.

Further examples are in `TopComb.Evasive.DecomposableExamples`.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti

namespace TopComb.ComplexClasses

/-! ### Nonevasive complexes that are not cones -/

/-- The path with the vertices `0, 1, 2, 3`. -/
def pathFour : PreAbstractSimplicialComplex (Fin 4) := ofFacets ![{0, 1}, {1, 2}, {2, 3}]

theorem mem_pathFour {σ : Finset (Fin 4)} :
    σ ∈ pathFour ↔ σ.Nonempty ∧ ∃ i, σ ⊆ ![{0, 1}, {1, 2}, {2, 3}] i := mem_ofFacets_iff

/-- The path with four vertices is not a cone. -/
theorem not_isCone_pathFour (v : Fin 4) : ¬ IsCone pathFour v := by
  intro h
  have key : ∀ w, insert v ({w} : Finset (Fin 4)) ∈ pathFour := fun w =>
    h.insert_mem (mem_pathFour.2 ⟨Finset.singleton_nonempty w, by revert w; decide⟩)
  have hno : ∀ v : Fin 4,
      ¬ ∀ w, ∃ i, insert v ({w} : Finset (Fin 4)) ⊆ ![{0, 1}, {1, 2}, {2, 3}] i := by decide
  exact hno v fun w => (mem_pathFour.1 (key w)).2

/-- **The path with four vertices is nonevasive.** The link of the end `3` is the point `2`, and
without the vertex `3` the path is a cone with apex `1`. -/
theorem isNonevasive_pathFour : IsNonevasive pathFour := by
  have hlink : link pathFour {3} = point 2 := SetLike.ext fun σ => by
    rw [mem_link_nonempty, mem_point, mem_pathFour]
    revert σ
    decide
  refine .of_deletion_link (v := 3) ?_ (hlink ▸ .point 2)
  refine .of_isCone (c := 1) ⟨?_, fun σ hσ => ?_⟩ (Set.toFinite _)
  · rw [mem_deletion, mem_pathFour]
    decide
  · rw [mem_deletion, mem_pathFour] at hσ ⊢
    revert σ
    decide

/-! ### Contractible complexes that are not constructible -/

/-- Two triangles with a common vertex form a contractible complex. -/
theorem contractibleSpace_twoTriangles : ContractibleSpace (Nerve.Poly twoTriangles) :=
  Nerve.contractibleSpace_poly_of_collapsible isNonevasive_twoTriangles.collapsible

/-- **Two triangles with a common vertex do not form a Cohen–Macaulay complex**, over any nontrivial
ring: they are not joined by a sequence of triangles with common edges. -/
theorem not_isCohenMacaulay_twoTriangles {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ IsCohenMacaulay R twoTriangles := by
  intro h
  have h₁ : ({0, 1, 2} : Finset (Fin 5)) ∈ twoTriangles :=
    mem_twoTriangles.2 ⟨by decide, 0, by decide⟩
  have h₂ : ({0, 3, 4} : Finset (Fin 5)) ∈ twoTriangles :=
    mem_twoTriangles.2 ⟨by decide, 1, by decide⟩
  have hr := h.facet_reachable isPure_twoTriangles h₁ h₂ (by decide) (by decide)
  have key : ∀ σ, Relation.ReflTransGen (FacetAdjacent twoTriangles 2) {0, 1, 2} σ →
      σ = {0, 1, 2} := by
    intro σ hσ
    induction hσ with
    | refl => rfl
    | @tail a b _ hab ih =>
      subst ih
      obtain ⟨-, hb, -, hbd, hint⟩ := hab
      have hb' := (mem_twoTriangles.1 hb).2
      clear * - hb' hbd hint
      revert b
      decide
  exact absurd (key _ hr) (by decide)

/-- **A contractible complex need not be constructible**, even if it is pure: two triangles with a
common vertex. -/
theorem not_isConstructible_twoTriangles (n : ℕ) : ¬ IsConstructible twoTriangles n := fun h =>
  not_isCohenMacaulay_twoTriangles (h.isCohenMacaulay (R := ℤ))

/-! ### The projective plane -/

open MonomialIdeals Coefficients

/-- **The projective plane with six vertices and the coefficients.** The reduced homology of this
complex with coefficients in `R` vanishes in all degrees if and only if `2` is a unit of `R`; for a
field `R` this means that the characteristic is not `2`. -/
theorem forall_isAcyclicBelow_projectivePlaneSix_iff {R : Type} [CommRing R] :
    (∀ m, IsAcyclicBelow R projectivePlaneSix m) ↔ IsUnit (2 : R) := by
  obtain ⟨e⟩ := nonempty_projectivePlaneSix_homeomorph_realProjectiveSpace
  have key : ∀ m, 3 ≤ m → (IsAcyclicBelow R projectivePlaneSix m ↔ IsUnit (2 : R)) := fun m hm =>
    isAcyclicBelow_iff_of_homeomorph_realProjectiveSpace_of_even le_rfl even_two hm e
  exact ⟨fun h => (key 3 le_rfl).1 (h 3), fun h m =>
    ((key (max m 3) (le_max_right _ _)).2 h).mono (le_max_left _ _)⟩

/-- The projective plane with six vertices is Cohen–Macaulay over `R` if and only if `2` is a unit
of `R`. -/
theorem isCohenMacaulay_projectivePlaneSix_iff {R : Type} [CommRing R] :
    IsCohenMacaulay R projectivePlaneSix ↔ IsUnit (2 : R) := by
  obtain ⟨e⟩ := nonempty_projectivePlaneSix_homeomorph_realProjectiveSpace
  exact isCohenMacaulay_iff_of_homeomorph_realProjectiveSpace le_rfl e

end TopComb.ComplexClasses
