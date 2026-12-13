module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The mod-2 fundamental class of a closed manifold

Let `M` be a compact connected Hausdorff space modelled on a real normed space `E` of dimension
`n`, a connected closed topological `n`-manifold. Then `Hₙ(M; ℤ/2) ≅ ℤ/2`, with no orientability
assumption (arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi, N. McBride), equation (2) of
Section 2, the compact case). The nonzero class is the mod-2 fundamental class `[M]`.

The proof uses TauCeti's description of the top homology of a compact manifold
(`TauCeti.mem_range_localHomologySystemCone_π_app_iff`): a local class at `x` is the restriction of
a global class exactly when it is fixed by the transport of local homology along every loop at
`x`. With coefficients `ℤ/2` the local homology `Hₙ(M, M ∖ {x}; ℤ/2)` is a copy of `ℤ/2`, whose only
automorphism is the identity, so every local class is fixed and the generator lifts to a nonzero
class of `Hₙ(M; ℤ/2)`. Restriction to a point is injective for connected `M`
(`TauCeti.singularHomologyToLocalHomology_injective`) and then surjective
(`TauCeti.singularHomologyToLocalHomology_surjective_of_ne_zero`).

## Main results

* `TopComb.exists_ne_zero_singularHomology_zmod_two`: `Hₙ(M; ℤ/2)` has a nonzero class.
* `TopComb.singularHomologyZModTwoEquiv`: `Hₙ(M; ℤ/2) ≃ ℤ/2`, linearly.
* `TopComb.not_isZero_singularHomology_zmod_two`: `Hₙ(M; ℤ/2) ≠ 0`, for the homology functor.
* `TopComb.chartedSpaceOfBoundaryless`: a manifold modelled on `H` through a boundaryless model
  with corners `I : ModelWithCorners ℝ E H` is modelled on `E`, the setting of the results above.
-/

@[expose] public section

open CategoryTheory Limits Module Set AlgebraicTopology

namespace TopComb

/-- A manifold modelled on `H` through a boundaryless model with corners `I` is modelled on the
vector space `E`, through the homeomorphism `I : H ≃ₜ E`. -/
@[instance_reducible]
noncomputable def chartedSpaceOfBoundaryless {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] (M : Type*) [TopologicalSpace M] [ChartedSpace H M] : ChartedSpace E M :=
  letI : ChartedSpace E H := I.toHomeomorph.symm.chartedSpace
  ChartedSpace.comp E H M

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ}

/-- The coefficient module `ℤ/2`. -/
noncomputable abbrev zmodTwo : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)

variable (M) in
/-- `Hₙ(M; ℤ/2)`, as the homology of the singular simplicial set. -/
noncomputable abbrev topHomologyZModTwo (n : ℕ) : ModuleCat.{0} (ZMod 2) :=
  (TopCat.toSSet.obj (TopCat.of M)).homology zmodTwo n

/-- In a module with a linear equivalence to `ℤ/2`, a linear endomorphism that does not kill `z`
fixes the nonzero element `z`. -/
lemma eq_of_ne_zero_of_linearEquiv_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (e : V ≃ₗ[ZMod 2] ZMod 2) {z w : V} (hz : z ≠ 0) (hw : w ≠ 0) : w = z := by
  apply e.injective
  have hz' : e z ≠ 0 := (LinearEquiv.map_ne_zero_iff e).mpr hz
  have hw' : e w ≠ 0 := (LinearEquiv.map_ne_zero_iff e).mpr hw
  generalize e z = a at hz'
  generalize e w = b at hw'
  revert a b
  decide

variable (E) in
/-- **The mod-2 fundamental class exists.** For a compact connected Hausdorff space `M` modelled
on a real normed space of dimension `n`, there is a nonzero class in `Hₙ(M; ℤ/2)`. -/
theorem exists_ne_zero_singularHomology_zmod_two (hn : finrank ℝ E = n) :
    ∃ μ : topHomologyZModTwo M n, μ ≠ 0 := by
  obtain ⟨x⟩ : Nonempty M := inferInstance
  let e := TauCeti.localHomologySingletonLinearEquiv zmodTwo hn (LinearEquiv.refl _ _) x
  set z := e.symm 1 with hzdef
  have hz : z ≠ 0 := by
    rw [hzdef, ne_eq, LinearEquiv.map_eq_zero_iff]
    exact one_ne_zero
  -- Transport along a loop is invertible, hence does not kill `z`, hence fixes it.
  have hfix (g : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x) :
      TauCeti.localHomologyTransport zmodTwo M E n g z = z := by
    have hinv : TauCeti.localHomologyTransport zmodTwo M E n (inv g)
        (TauCeti.localHomologyTransport zmodTwo M E n g z) = z := by
      rw [← ConcreteCategory.comp_apply, ← TauCeti.localHomologyTransport_comp, IsIso.hom_inv_id,
        TauCeti.localHomologyTransport_id]
      rfl
    refine eq_of_ne_zero_of_linearEquiv_zmod_two e hz fun h ↦ hz ?_
    rw [← hinv, h, map_zero]
  obtain ⟨γ, hγ⟩ := (TauCeti.mem_range_localHomologySystemCone_π_app_iff zmodTwo hn
    (FundamentalGroupoid.mk x) z).2 hfix
  have hγ0 : γ ≠ 0 := fun h ↦ hz (by rw [← hγ, h]; exact map_zero _)
  obtain ⟨μ, rfl⟩ := (TauCeti.singularHomologyπ_compl_univ_bijective M zmodTwo n).2 γ
  refine ⟨μ, fun h ↦ hγ0 ?_⟩
  rw [h]
  exact map_zero _

variable (M E) in
/-- **`Hₙ(M; ℤ/2) ≅ ℤ/2`** for a compact connected Hausdorff space `M` modelled on a real normed
space of dimension `n` (arXiv:2309.16648, Section 2, equation (2), the compact case): restriction
to the local homology at any point `x`, followed by the chart computation of local homology. -/
noncomputable def singularHomologyZModTwoEquiv (hn : finrank ℝ E = n) (x : M) :
    topHomologyZModTwo M n ≃ₗ[ZMod 2] ZMod 2 :=
  (LinearEquiv.ofBijective (TauCeti.singularHomologyToLocalHomology zmodTwo x n)
    ⟨TauCeti.singularHomologyToLocalHomology_injective (E := E) zmodTwo hn x,
      TauCeti.singularHomologyToLocalHomology_surjective_of_ne_zero (E := E) zmodTwo
        (LinearEquiv.refl _ _) hn x
        (exists_ne_zero_singularHomology_zmod_two E hn).choose_spec⟩).trans
    (TauCeti.localHomologySingletonLinearEquiv zmodTwo hn (LinearEquiv.refl _ _) x)

variable (E) in
/-- **`Hₙ(M; ℤ/2) ≠ 0`** for a compact connected Hausdorff space `M` modelled on a real normed
space of dimension `n`, stated for the singular homology functor. -/
theorem not_isZero_singularHomology_zmod_two (hn : finrank ℝ E = n) :
    ¬ IsZero (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj zmodTwo).obj
      (TopCat.of M)) := by
  intro h
  obtain ⟨μ, hμ⟩ := exists_ne_zero_singularHomology_zmod_two (M := M) E hn
  have h' : IsZero (topHomologyZModTwo M n) := h
  exact hμ (ModuleCat.subsingleton_of_isZero h' |>.elim μ 0)

end TopComb
