module

public import ReayThrackles.Thrackle.LinearCounting
public import ReayThrackles.Thrackle.LinearSeparation

@[expose] public section

/-!
# The facet-ridge bound for linear thrackles

A linear `(d - 1)`-thrackle with `m` facets and `n` ridges satisfies `d * m ≤ 2 * n`.
The proof uses incidence counting when every ridge has degree at most two and otherwise
deletes a facet with at least `d - 1` private ridges.
-/

noncomputable section

namespace ReayThrackles.LinThrackle

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- The facet-ridge inequality for finite linear thrackles, Theorem 5.1 of arXiv:1608.04279. -/
theorem facets_mul_le_two_mul_ridges (K : LinThrackle V d) (hd : 2 ≤ d) :
    d * K.facets.card ≤ 2 * (facetRidges d K.facets).card := by
  apply facet_card_mul_le_two_mul_ridges_of_deletion hd K.card_facet
  intro G hG τ hτ hdegree
  have hτcard : τ.card = d - 1 := (mem_facetRidges.mp hτ).choose_spec.2.2
  let L := K.restrict G hG
  obtain ⟨J, hJ, hτJ, hunique⟩ := L.exists_facet_unique_other_ridges hd hτcard hdegree
  exact ⟨J, hJ, private_ridges_card_lower (by omega) hJ (L.card_facet J hJ)
    hτJ hτcard hunique⟩

end ReayThrackles.LinThrackle
