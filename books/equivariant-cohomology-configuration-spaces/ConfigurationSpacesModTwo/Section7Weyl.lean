module

public import TopComb.WreathSquare.WeylGroupRestriction

/-!
# Section 7.4: conjugation and the Weyl group

Lemma 7.22 (ii) for maps of classifying spaces, and Lemma 7.23 for trivial coefficient modules over
any commutative ring. The forms in mod-2 cohomology are in `Section7Detection.lean`.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.GroupRestriction TauCeti

namespace ConfigurationSpacesModTwo

/-- **Lemma 7.22 (ii)**: conjugation induces a map `BG → BG` homotopic to the identity. -/
theorem lemma_7_22_2_homotopy {G : Type} [Group G] (a : G) :
    (MulAut.conj a : G →* G).classifyingSpaceMap.Homotopic (.id _) :=
  homotopic_classifyingSpaceMap_conj a

/-- **Lemma 7.23** for the coefficients in an `R`-module `M`. -/
theorem lemma_7_23_coefficients {G : Type} [Group G] {R : Type} [CommRing R] (M : ModuleCat.{0} R)
    (S : Subgroup G) (n : ℕ) :
    LinearMap.range (coeffRes M S.subtype n) ≤ weylInvariants M S n :=
  range_coeffRes_subtype_le M S n

end ConfigurationSpacesModTwo
