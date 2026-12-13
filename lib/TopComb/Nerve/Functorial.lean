module

public import TopComb.Nerve.HomotopyNerveMap
public import TopComb.Nerve.TwoOutOfThree

/-!
# The functorial nerve lemma

Let `U` and `U'` be good open covers of a paracompact normal space `X`, indexed by the same type
`ι`, with `U i ⊆ U' i` for every `i`. Then the nerve `N(U)` is a subcomplex of `N(U')`, and the
inclusion of realizations `|N(U)| → |N(U')|` is a homotopy equivalence
(`TopComb.Nerve.exists_homotopyEquiv_realizationMap_nerve`). This is the functorial part of the
nerve lemma, Lemma 2.3 of arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi, N. McBride, *Hausdorff
vs Gromov–Hausdorff distances*); see also Bauer, Kerber, Roll and Rolle, *A unified view on the
functorial nerve theorem and its variations* (Expo. Math. 2023).

The proof goes through Hatcher's homotopy colimit `ΔX = NerveHomotopyColimit U hU`. The inclusion
`U i ⊆ U' i` gives a map `ΔU → ΔU'` commuting with the projections to `X` and to the realizations
of the nerves. The projections are homotopy equivalences (`TopComb.Nerve.HomotopyNerveMap`), so by
two-out-of-three (`TopComb.Nerve.TwoOutOfThree`) the map `ΔU → ΔU'` is one, and then so is the
inclusion `|N(U)| → |N(U')|`.

## Main results

* `TopComb.Nerve.nerveHomotopyColimitMap`: the map `ΔU → ΔU'` induced by `U i ⊆ U' i`.
* `TopComb.Nerve.exists_homotopyEquiv_realizationMap_nerve`: the functorial nerve lemma.
-/

@[expose] public section

noncomputable section

open Set AbstractSimplicialComplex TauCeti.SetLike
open scoped ContinuousMap

universe u

namespace TopComb.Nerve

section Functorial

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {U U' : ι → Set X}
  (hU : ∀ i, (U i).Nonempty) (hU' : ∀ i, (U' i).Nonempty) (hUU' : ∀ i, U i ⊆ U' i)

/-- The map of homotopy colimits `ΔU → ΔU'` induced by `U i ⊆ U' i`: it keeps the point of `X`
and includes the barycentric coordinates of `|N(U)|` into `|N(U')|`. -/
def nerveHomotopyColimitMap :
    C(NerveHomotopyColimit U hU, NerveHomotopyColimit U' hU') where
  toFun z := ⟨z.point, realizationMap (nerve_mono hU hU' hUU') z.coord, fun i hi ↦
    hUU' i (z.mem_of_mem_support i (by simpa only [realizationMap_val] using hi))⟩
  continuous_toFun := by
    refine (NerveHomotopyColimit.continuous_iff_faceMap U hU).2 fun σ ↦ ?_
    let σ' : Face (nerve U' hU') := ⟨σ.1, nerve_mono hU hU' hUU' σ.2⟩
    let g : ↥(⋂ i ∈ σ.1, U i) × StandardSimplex σ.1 →
        ↥(⋂ i ∈ σ'.1, U' i) × StandardSimplex σ'.1 := fun p ↦
      (⟨p.1.1, Set.mem_iInter₂.mpr fun i hi ↦ hUU' i (Set.mem_iInter₂.mp p.1.2 i hi)⟩, p.2)
    have hg : Continuous g :=
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
    exact ((NerveHomotopyColimit.continuous_faceMap U' hU' σ').comp hg).congr fun p ↦
      NerveHomotopyColimit.ext rfl (Subtype.ext (by
        simp only [Function.comp_apply, NerveHomotopyColimit.faceMap_coord, realizationMap_val,
          faceInclusion_val, g]))

@[simp]
theorem nerveHomotopyColimitMap_point (z : NerveHomotopyColimit U hU) :
    (nerveHomotopyColimitMap hU hU' hUU' z).point = z.point := rfl

@[simp]
theorem nerveHomotopyColimitMap_coord (z : NerveHomotopyColimit U hU) :
    (nerveHomotopyColimitMap hU hU' hUU' z).coord =
      realizationMap (nerve_mono hU hU' hUU') z.coord := rfl

/-- The inclusion of realizations `|N(U)| → |N(U')|` as a bundled continuous map. -/
def nerveRealizationMap : C((nerve U hU).Realization, (nerve U' hU').Realization) :=
  ⟨realizationMap (nerve_mono hU hU' hUU'), continuous_realizationMap _⟩

omit [TopologicalSpace X] in
@[simp]
theorem coe_nerveRealizationMap :
    ⇑(nerveRealizationMap hU hU' hUU') = realizationMap (nerve_mono hU hU' hUU') := rfl

theorem projSpace_comp_nerveHomotopyColimitMap :
    (NerveHomotopyColimit.projSpace U' hU').comp (nerveHomotopyColimitMap hU hU' hUU') =
      NerveHomotopyColimit.projSpace U hU := rfl

theorem projRealization_comp_nerveHomotopyColimitMap :
    (NerveHomotopyColimit.projRealization U' hU').comp (nerveHomotopyColimitMap hU hU' hUU') =
      (nerveRealizationMap hU hU' hUU').comp (NerveHomotopyColimit.projRealization U hU) := rfl

end Functorial

/-- **The functorial nerve lemma** (Lemma 2.3 of arXiv:2309.16648, second part). Let `U` and `U'`
be good open covers of a paracompact normal space `X` by nonempty sets, indexed by the same type
`ι` (in the universe of `X`), with `U i ⊆ U' i` for all `i`. Then the inclusion of realizations
`|N(U)| → |N(U')|` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_realizationMap_nerve
    {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [NormalSpace X] {ι : Type u}
    {U U' : ι → Set X} (hopen : ∀ i, IsOpen (U i)) (hopen' : ∀ i, IsOpen (U' i))
    (hU : ∀ i, (U i).Nonempty) (hU' : ∀ i, (U' i).Nonempty) (hcover : ⋃ i, U i = Set.univ)
    (hgood : ∀ σ : Finset ι, σ.Nonempty → (⋂ i ∈ σ, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, U i))
    (hgood' : ∀ σ : Finset ι, σ.Nonempty → (⋂ i ∈ σ, U' i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, U' i))
    (hUU' : ∀ i, U i ⊆ U' i) :
    ∃ e : (nerve U hU).Realization ≃ₕ (nerve U' hU').Realization,
      ⇑e = realizationMap (nerve_mono hU hU' hUU') := by
  have hcover' : ⋃ i, U' i = Set.univ :=
    Set.eq_univ_of_univ_subset (hcover ▸ Set.iUnion_mono hUU')
  -- `ΔU → ΔU'` is a homotopy equivalence, by two-out-of-three over `X`.
  have hΔ := exists_homotopyEquiv_of_comp_left
    (exists_homotopyEquiv_projSpace U' hopen' hU' hcover')
    ((projSpace_comp_nerveHomotopyColimitMap hU hU' hUU').symm ▸
      exists_homotopyEquiv_projSpace U hopen hU hcover)
  -- The composite `ΔU → ΔU' → |N(U')|` is a homotopy equivalence.
  obtain ⟨eΔ, heΔ⟩ := hΔ
  obtain ⟨eR', heR'⟩ := exists_homotopyEquiv_projRealization U' hU' hgood'
  have hcomp : ∃ e : NerveHomotopyColimit U hU ≃ₕ (nerve U' hU').Realization,
      e.toFun = (nerveRealizationMap hU hU' hUU').comp
        (NerveHomotopyColimit.projRealization U hU) := by
    refine ⟨eΔ.trans eR', ?_⟩
    rw [← projRealization_comp_nerveHomotopyColimitMap, ← heΔ, ← heR']
    rfl
  -- Hence the inclusion of realizations is one, by two-out-of-three over `ΔU`.
  obtain ⟨e, he⟩ := exists_homotopyEquiv_of_comp_right
    (exists_homotopyEquiv_projRealization U hU hgood) hcomp
  exact ⟨e, congrArg DFunLike.coe he⟩

end TopComb.Nerve
