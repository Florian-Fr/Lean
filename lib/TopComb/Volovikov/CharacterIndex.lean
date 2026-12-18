module

public import TopComb.Index.FadellHusseini.VolovikovIndex

@[expose] public section

/-! # Volovikov's character-family obstruction from Borel homology -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology TauCeti

namespace TopComb.Volovikov

/-- Surjectivity of the Borel projection on homology over a field implies injectivity
of pullback on cohomology in the same degree. -/
theorem injective_borelBaseProj_singularCohomologyMap_of_epi {G X : Type} [Group G]
    [TopologicalSpace X] [MulAction G X] (F : Type) [Field F] (n : ℕ)
    (hepi : Epi (((singularHomologyFunctor (ModuleCat.{0} F) n).obj
      (ModuleCat.of F F)).map (TopCat.ofHom (borelBaseProj G X)))) :
    Function.Injective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} F)) (k := F)
      (M := 𝟙_ (ModuleCat.{0} F)) (TopCat.ofHom (borelBaseProj G X)) n) := by
  have hsurj := (ModuleCat.epi_iff_surjective _).mp hepi
  intro a b hab
  apply ((TopCat.of (classifyingSpace G)).singularCohomologyDualEquiv (k := F) n).injective
  have hdual := congrArg ((TopCat.of (borelSpace G X)).singularCohomologyDualEquiv (k := F) n) hab
  rw [TopCat.singularCohomologyDualEquiv_singularCohomologyMap,
    TopCat.singularCohomologyDualEquiv_singularCohomologyMap] at hdual
  ext z
  obtain ⟨w, rfl⟩ := hsurj z
  exact congrArg (fun f : Module.Dual F _ => f w) hdual

section

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
  {ι : Type} [Fintype ι]
  {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- A Borel projection that is surjective on mod-`p` homology in every degree forces
a common zero for any finite family of functions transforming by nontrivial characters. -/
theorem exists_common_zero_of_borelBaseProj_epi_all
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (χ : ι → (G →* Multiplicative (ZMod p))) (hχ : ∀ j, χ j ≠ 1)
    (hepi : ∀ n, Epi (((singularHomologyFunctor (ModuleCat.{0} (ZMod p)) n).obj
      (ModuleCat.of (ZMod p) (ZMod p))).map (TopCat.ofHom (borelBaseProj G X))))
    (φ : ι → X → ℂ) (hφ : ∀ j, Continuous (φ j))
    (heq : ∀ j (g : G) x, φ j (g • x) = ζ p ^ (Multiplicative.toAdd (χ j g)).val * φ j x)
    (hreal : p = 2 → ∀ j x, (φ j x).im = 0) :
    ∃ x, ∀ j, φ j x = 0 := by
  by_contra! hno
  let d := Fintype.card ι * periodicityDegree p
  have hupper : volovikovIndex p G X ≤ (d : ℕ∞) :=
    volovikovIndex_le_of_characters hcomm hexp χ hχ φ hφ heq hreal hno
  have hlower : ((d + 1 : ℕ) : ℕ∞) ≤ volovikovIndex p G X :=
    le_volovikovIndex_iff.mpr fun n _ =>
      injective_borelBaseProj_singularCohomologyMap_of_epi (ZMod p) n (hepi n)
  exact (Nat.not_succ_le_self d) (Nat.cast_le.mp (hlower.trans hupper))

end

end TopComb.Volovikov
