module

public import TomDieck.ChapterIII.Section3Localization
public import TopComb.LocalizationFamilies.InvariantCoverings
public import TopComb.LocalizationFamilies.CoefficientFamily

/-!
# Chapter III, Section 3: Exercises (3.15)

T. tom Dieck, *Transformation Groups*, III.(3.15), pp. 196-197.

* Exercise 1: compact `G`-spaces, and paracompact Hausdorff spaces of finite covering dimension
  with an action of a finite group, are `G`-finitistic; a `G`-space is `G`-finitistic if and only
  if its orbit space is finitistic.
* Exercise 2, for finite groups: the localization theorem (3.6) for `G`-finitistic spaces. The
  statement `exercise_III_3_15_2` in `TomDieck.ChapterIII.Section3Localization` has a condition on
  the coverings of `X` by arbitrary open sets.
* Exercise 4, for discrete groups, `k*_G = H*_G(-; k)` and `h*_G = H*_G(-; M)`: the family of the
  subgroups `H` such that multiplication by some `s ∈ S` annihilates `h*_G(G/H) = H*(BH; M)`. For
  `M = k`, and for every nonzero module `M` over a field `k`, it is the family of (3.2), and
  Theorems (3.6) and (3.8) hold with it.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti TopComb MulAction Set

namespace TomDieck

section Finitistic

universe u

variable {G : Type*} {X : Type u} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- **Exercise (3.15), 1** (p. 196), the definition: a `G`-space is `G`-finitistic if every
covering by open `G`-sets has a finite-dimensional refinement by open `G`-sets. This says that
the orbit space is finitistic. -/
theorem exercise_III_3_15_1_orbits :
    IsEquivariantlyFinitistic G X ↔ Cech.Finitistic (orbitRel.Quotient G X) :=
  isEquivariantlyFinitistic_iff

/-- **Exercise (3.15), 1 (i)** (p. 196): a compact `G`-space is `G`-finitistic. -/
theorem exercise_III_3_15_1_compact [CompactSpace X] : IsEquivariantlyFinitistic G X :=
  isEquivariantlyFinitistic_of_compactSpace

/-- **Exercise (3.15), 1 (ii)** (p. 196): if `X` has finite covering dimension and `G` is finite,
then `X` is `G`-finitistic. Here `X` is a paracompact Hausdorff space. -/
theorem exercise_III_3_15_1_finite [Finite G] [ParacompactSpace X] [T2Space X] {n : ℕ}
    (hdim : CoveringDimLE X n) : IsEquivariantlyFinitistic G X :=
  isEquivariantlyFinitistic_of_coveringDimLE hdim

end Finitistic

section Localization

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X] {k : Type} [CommRing k]

/-- **Exercise (3.15), 2** (p. 197), for a finite group `G`: if `X` is a `G`-finitistic
paracompact Hausdorff space, `A` is closed and taut in `X`, and the isotropy groups of `X ∖ A`
lie in `𝔉(S)`, then the conclusion of the localization theorem (3.6) holds. -/
theorem exercise_III_3_15_2_finitistic [Finite G] [ContinuousConstSMul G X] [T2Space X]
    [ParacompactSpace X] {S : Set (BorelClass G k)} (hX : IsEquivariantlyFinitistic G X)
    (hS : IsMultiplicative S) (M : ModuleCat.{0} k) {A : SubMulAction G X}
    (hA : IsClosed (A : Set X)) (htaut : IsBorelTaut M A)
    (hout : ∀ x : X, x ∉ A → stabilizer G x ∈ borelFamily k S) :
    IsBorelLocalIso M S (Volovikov.subMulActionIncl A) :=
  borelLocalization_of_isEquivariantlyFinitistic hX hS M hA htaut hout

/-- **Exercise (3.15), 4** (p. 197), `h*_G = k*_G = H*_G(-; k)`: the subgroups `H` such that
multiplication by some `s ∈ S` annihilates `H*_G(G/H; k)` form the family `𝔉(S)` of (3.2). For
every coefficient module `M` the family `𝔉(S)` is contained in the one defined by
`H*_G(-; M)`. -/
theorem exercise_III_3_15_4 (S : Set (BorelClass G k)) :
    annihilatorFamily (ModuleCat.of k k) S = borelFamily k S ∧
      ∀ M : ModuleCat.{0} k, borelFamily k S ⊆ annihilatorFamily M S :=
  ⟨annihilatorFamily_eq_borelFamily_of_retract (𝟙 _) (𝟙 _) (Category.comp_id _) S,
    fun M ↦ borelFamily_subset_annihilatorFamily M S⟩

variable {F : Type} [Field F]

/-- **Exercise (3.15), 4** (p. 197), `k*_G = H*_G(-; F)` for a field `F` and `h*_G = H*_G(-; M)`
for a nonzero `F`-module `M`: the family defined by `h*_G` is again the family of (3.2). -/
theorem exercise_III_3_15_4_field (M : ModuleCat.{0} F) [Nontrivial M]
    (S : Set (BorelClass G F)) : annihilatorFamily M S = borelFamily F S :=
  annihilatorFamily_eq_borelFamily_of_field M S

/-- **Exercise (3.15), 4** (p. 197), Theorem (3.6) for the family defined by `h*_G = H*_G(-; M)`:
`A` is closed and taut, and `X ∖ A` has a finite covering by open `G`-sets `U j` with `G`-maps
`U j → G/H j` such that multiplication by some element of `S` annihilates `h*_G(G/H j)`. -/
theorem exercise_III_3_15_4_theorem_3_6 [ContinuousConstSMul G X] {S : Set (BorelClass G F)}
    (hS : IsMultiplicative S) (M : ModuleCat.{0} F) [Nontrivial M] {A : SubMulAction G X}
    (hA : IsClosed (A : Set X)) (htaut : IsBorelTaut M A) {r : ℕ}
    (U : Fin r → SubMulAction G (subMulActionCompl A)) (H : Fin r → Subgroup G)
    (hU : ∀ j, IsOpen (U j : Set (subMulActionCompl A))) (hcov : ∀ x, ∃ j, x ∈ U j)
    (hH : ∀ j, H j ∈ annihilatorFamily M S)
    (hf : ∀ j, Nonempty (EquivariantMap G (U j) (DiscreteOrbit (H j)))) :
    IsBorelLocalIso M S (Volovikov.subMulActionIncl A) :=
  borelLocalization M hS hA htaut
    ⟨r, U, H, hU, hcov, fun j ↦ exercise_III_3_15_4_field M S ▸ hH j, hf⟩

/-- **Exercise (3.15), 4** (p. 197), Theorem (3.8) for the family defined by `h*_G = H*_G(-; M)`:
`(X, A)` is a relative `G`-complex of finite dimension and finite orbit type whose cells have
isotropy groups `H` such that multiplication by some element of `S` annihilates `h*_G(G/H)`. -/
theorem exercise_III_3_15_4_theorem_3_8 [TopologicalSpace G] [IsTopologicalGroup G]
    [DiscreteTopology G] [ContinuousSMul G X] {A : SubMulAction G X}
    (K : RelGCWComplex G univ (A : Set X)) {S : Set (BorelClass G F)} (hS : IsMultiplicative S)
    (M : ModuleCat.{0} F) [Nontrivial M] {d : ℕ} (hd : K.skeletonLT d = univ)
    (hfin : {H | ∃ n, ∃ j : K.cell n, K.isotropy n j = H}.Finite)
    (h : ∀ n (j : K.cell n), K.isotropy n j ∈ annihilatorFamily M S) :
    IsBorelLocalIso M S (Volovikov.subMulActionIncl A) :=
  theorem_III_3_8 K hS M hd hfin fun n j ↦ exercise_III_3_15_4_field M S ▸ h n j

end Localization

end TomDieck
