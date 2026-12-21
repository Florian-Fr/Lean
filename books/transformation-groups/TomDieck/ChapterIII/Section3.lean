module

public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import TopComb.Cohomology.LocalizationColimit
public import TopComb.Volovikov.Borel

/-!
# Chapter III, Section 3: localization

tom Dieck, *Transformation Groups*, III.3 (pp. 190–191): the algebra of localization
(Proposition (3.1): exactness, the kernel, and direct limits) and Lemma (3.4) on products of classes
vanishing on the members of an open cover.

**Setting.** The book localizes `H*(BG)`-modules at a central multiplicative set
`S ⊆ H*(BG)`. In (3.1) the ring is a commutative ring `R`, `S` a submonoid and `S⁻¹M` is
Mathlib's `LocalizedModule S M`. In (3.4), `G` is a discrete group, `X_G` the Borel construction
of the vendored PaperLib, and cohomology is singular cohomology with coefficients in a
commutative ring `F`; the classes are of one common degree `n`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology TauCeti TopComb

namespace TomDieck

section Algebra

variable {R : Type*} [CommRing R] (S : Submonoid R) {M N P : Type*} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- **Proposition (3.1)**, exactness (p. 190): localization `M ↦ S⁻¹M` is exact. -/
theorem proposition_III_3_1_exact (f : M →ₗ[R] N) (g : N →ₗ[R] P) (h : Function.Exact f g) :
    Function.Exact (LocalizedModule.map S f) (LocalizedModule.map S g) :=
  LocalizedModule.map_exact S f g h

/-- **Proposition (3.1)**, the kernel (p. 190): the kernel of `M → S⁻¹M` is the `S`-torsion of
`M`, the elements annihilated by some `s ∈ S`. -/
theorem proposition_III_3_1_ker (m : M) :
    LocalizedModule.mkLinearMap S M m = 0 ↔ ∃ s : S, s • m = 0 :=
  IsLocalizedModule.eq_zero_iff S (LocalizedModule.mkLinearMap S M)

/-- **Proposition (3.1)(iii)**, colimits (p. 190): localization commutes with direct limits: for
a directed system of `R`-modules `Gᵢ`, the map `lim S⁻¹Gᵢ → S⁻¹(lim Gᵢ)`,
`[m/s] ↦ [m]/s`, is bijective. -/
theorem proposition_III_3_1_iii {ι : Type*} [Preorder ι] [DecidableEq ι] [IsDirectedOrder ι]
    [Nonempty ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    (f : ∀ i j, i ≤ j → G i →ₗ[R] G j) [DirectedSystem G (f · · ·)] :
    (∀ i (g : G i) (s : S), localizedModuleDirectLimitMap S f
        (Module.DirectLimit.of R ι (fun i => LocalizedModule S (G i)) (localizedTransition S f) i
          (LocalizedModule.mk g s)) =
        LocalizedModule.mk (Module.DirectLimit.of R ι G f i g) s) ∧
      Function.Bijective (localizedModuleDirectLimitMap S f) :=
  ⟨localizedModuleDirectLimitMap_of_mk S f, bijective_localizedModuleDirectLimitMap S f⟩

end Algebra

section Cover

variable {G Y : Type} [Group G] [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  {F : Type} [CommRing F]

/-- **Lemma (3.4)** (p. 191): let `U₁, …, U_m` be an open `G`-invariant cover of `Y` and
`x_j ∈ Hⁿ_G(Y)` classes which restrict to zero in `Hⁿ_G(U_j)`. Then
`x₁ ⌣ ⋯ ⌣ x_m = 0` (the iterated product `TopComb.Volovikov.cupProd`). Stated for classes of
one common degree `n`. -/
theorem lemma_III_3_4 {n m : ℕ}
    (x : Fin m → (TopCat.of (borelSpace G Y)).singularCohomology (𝟙_ (ModuleCat.{0} F)) F
      (𝟙_ (ModuleCat.{0} F)) n)
    (U : Fin m → SubMulAction G Y) (hUo : ∀ j, IsOpen (U j : Set Y))
    (hcover : ∀ y : Y, ∃ j, y ∈ U j)
    (hx : ∀ j, TopCat.singularCohomologyMap
      (TopCat.ofHom (borelMap (Volovikov.subMulActionIncl (U j)))) n (x j) = 0) :
    Volovikov.cupProd (TopCat.of (borelSpace G Y)) n m x = 0 := by
  refine Volovikov.cupProd_eq_zero_of_iUnion_eq_univ x
    (fun j => Set.range (borelMap (Volovikov.subMulActionIncl (U j))))
    (fun j => (Volovikov.isOpenEmbedding_borelMap_subMulActionIncl (U j) (hUo j)).isOpen_range)
    ?_ (fun j => Volovikov.singularCohomologyMap_subtypeVal_range_borelMap_eq_zero (U j) (hUo j)
      _ (hx j))
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨⟨e, y⟩, rfl⟩ := borelMk_surjective z
  obtain ⟨j, hj⟩ := hcover y
  exact Set.mem_iUnion.mpr ⟨j, ⟨borelMk G e ⟨y, hj⟩, by simp [Volovikov.subMulActionIncl]⟩⟩

end Cover

end TomDieck
