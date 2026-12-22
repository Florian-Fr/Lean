module

public import TopComb.Algebra.CategoryModules.EIPermutationModules
public import TopComb.Algebra.CategoryModules.EIPermutationCount
public import TopComb.Algebra.CategoryModules.EIPermutationLift

/-!
# Fixed-ring detection of admissibility

T. tom Dieck, *Transformation Groups*, Proposition I.(11.39)(i).
An equivariant change of basis from a free action to a permutation action
with finitely many orbits forces all stabilizers to be trivial. The key
comparison is an integer trace identity. We use the weighted trace formula
over a polynomial ring and lift the inverse identities to arbitrarily
high powers of the evaluation ideal. This works over a single nonzero
commutative ring, including rings of positive characteristic.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace TopComb

namespace PermutationLift

variable {R G X Y I J : Type u} [CommRing R] [Nontrivial R]
  [Group G] [MulAction G X] [MulAction G Y] [Fintype I] [Fintype J]

/-- If one permutation basis has a free action and the other has at most
as many orbits, the action on the second basis is free as well. -/
theorem free_of_equal_rank (x : I → X) (y : J → Y)
    (hx : Function.Bijective (fun p : I × G => p.2 • x p.1))
    (hy : ∀ b, ∃ j, ∃ g : G, g • y j = b)
    (hy' : ∀ j k (g : G), g • y j = y k → j = k)
    (U : X → Y →₀ R) (V : Y → X →₀ R)
    (hu : Equivariant G U) (hv : Equivariant G V)
    (huv : ∀ a, Finsupp.linearCombination R V (U a) = Finsupp.single a 1)
    (hvu : ∀ b, Finsupp.linearCombination R U (V b) = Finsupp.single b 1)
    (hcount : Fintype.card J ≤ Fintype.card I) (b : Y) (g : G) (hg : g • b = b) : g = 1 := by
  have hf (j : J) : Finite (MulAction.stabilizer G (y j)) :=
    finite_stabilizer_of_inverse x hx U V hv hvu (y j)
  let s (j : J) := Nat.card (MulAction.stabilizer G (y j))
  have hs (j : J) : 0 < s j := Nat.card_pos
  obtain ⟨d, n, hd, hn⟩ := common_weights s hs
  have hx' (a : X) : ∃ i, ∃ k : G, k • x i = a := by
    obtain ⟨⟨i, k⟩, he⟩ := hx.2 a
    exact ⟨i, k, he⟩
  have he : (∑ _ : I, d) = ∑ j, n j :=
    trace x y hx' hy U V hu hv huv hvu (fun _ => d) n
      (weighted_trace x y hx hy hy' hf d n hn)
  exact free_of_orders y hy (unit_orders_of_equal_weight s hs hcount d n hd hn he) b g hg

end PermutationLift

variable {R : Type u} [CommRing R] [Nontrivial R]
  {Γ Λ : Type u} [SmallCategory Γ] [SmallCategory Λ] [IsEICategory Γ]
  {F : Γ ⥤ Λ} {x : Γ} {y : Λ}

namespace IrrRank

attribute [local instance] actionArrows actionIrr

/-- A free linearization with finitely many irreducible orbits implies a
free action on the underlying set of irreducible arrows. -/
theorem stabilizer_of_free [Finite (Quotient (irreducibleOrbit F x y))]
    (h : IsFreeCategoryModule (irreducibleModule R F x y))
    (u : irreducibleArrows F x y) (g : x ⟶ x)
    (hg : F.map g ≫ u.val = u.val) : g = 𝟙 _ := by
  obtain ⟨ι, ⟨e⟩⟩ := point_free_family h
  obtain ⟨j⟩ := (Cardinal.le_def _ _).mp (family_le e)
  have := Finite.of_injective _ j.injective
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite (Quotient (irreducibleOrbit F x y))
  have := IsEICategory.isIso_of_endo g
  let a := Aut.of (asIso g).symm
  have he : a • u = u := Subtype.ext hg
  obtain ⟨k⟩ := (Cardinal.le_def _ _).mp (orbit_le e)
  have h1 := PermutationLift.free_of_equal_rank (generator x) Quotient.out
    (generator_bijective x ι) orbit_surjective orbit_unique (toIrr e) (fromIrr e)
    (equivariant_toIrr e) (equivariant_fromIrr e) (fromIrr_toIrr e) (toIrr_fromIrr e)
    (Fintype.card_le_of_embedding k) u a he
  exact congrArg (fun b => b.asIso.inv) h1

end IrrRank

/-- **(11.39)(i)** Restriction preserves finitely generated free modules
exactly for admissible functors, over any one nonzero commutative ring. -/
theorem kAdmissible_iff_fixed_ring (R : Type u) [CommRing R] [Nontrivial R] :
    KAdmissible F ↔ PreservesFiniteFreeRestriction R F := by
  refine ⟨KAdmissible.preservesFiniteFreeRestriction, fun h =>
    kAdmissible_of_projective_restriction h.representable ?_⟩
  intro x y u g hg
  obtain ⟨D⟩ := RestrictionCover.exists_cover (h.representable y).1
  have := D.finite_orbits x
  have hM := h (freeYoneda R y) (freeYoneda_free_finitelyGenerated R y).2
    (freeYoneda_free_finitelyGenerated R y).1
  have hI : IsFreeCategoryModule (irreducibleModule R F x y) := by
    obtain ⟨ι, A, hA, ⟨e⟩⟩ := (splitting_preservesFreeGenerators R x).free hM.2
    exact ⟨ι, A, hA, ⟨irreducibleModuleIso R F x y ≪≫ e⟩⟩
  exact IrrRank.stabilizer_of_free hI u g hg

end TopComb
