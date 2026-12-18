module

public import TopComb.Volovikov.CharacterRefinement
public import TopComb.Volovikov.CohomologySphere

@[expose] public section

/-!
# Fixed points and cohomology spheres for finitistic actions

An elementary abelian group acting on a paracompact Hausdorff finitistic
space has a global fixed point precisely when its Volovikov index is
infinite. A finite-dimensional refinement of each open cover suffices.
The dimension bound may depend on the cover.
-/

noncomputable section

open AlgebraicTopology CategoryTheory TauCeti

namespace TopComb.Volovikov

variable {p : ℕ} {G X Y : Type} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y] {n : ℕ}

/-- A fixed point splits the Borel projection and hence gives infinite index. -/
theorem volovikovIndex_eq_top_of_fixedPoint (p : ℕ) {y : Y} (hy : ∀ g : G, g • y = y) :
    volovikovIndex p G Y = ⊤ := by
  have hy' : y ∈ MulAction.fixedPoints G Y := hy
  refine eq_top_iff.mpr (le_iInf₂ fun j hj => (hj ?_).elim)
  intro a b hab
  have left (z : _) := singularCohomologyMap_ofHom_comp_apply
    (F := ZMod p) (borelFixedSection hy') (borelBaseProj G Y) j z
  have ha := left a
  have hb := left b
  rw [borelBaseProj_comp_borelFixedSection, TopCat.ofHom_id, TopCat.singularCohomologyMap_id,
    ModuleCat.id_apply] at ha hb
  exact ha.trans ((congrArg _ hab).trans hb.symm)

variable [Fact p.Prime] [ContinuousConstSMul G X] [ContinuousConstSMul G Y]

/-- A finite character cover is sufficient for finite index. -/
theorem volovikovIndex_lt_top_of_character_cover
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (hc : HasFiniteCharacterCover G p Y) : volovikovIndex p G Y < ⊤ := by
  obtain ⟨m, χ, φ, hχ, hφ, heq, hreal, hcov⟩ := hc
  exact (volovikovIndex_le_of_characters hcomm hexp χ hχ φ hφ heq hreal hcov).trans_lt
    (ENat.natCast_lt_top _)

variable [Finite G] [T2Space Y] [ParacompactSpace Y]

/-- Detection of global fixed points by the Borel pullback. -/
theorem volovikovIndex_eq_top_iff_of_finitistic
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (hfin : Cech.Finitistic Y) :
    volovikovIndex p G Y = ⊤ ↔ ∃ y : Y, ∀ g : G, g • y = y := by
  refine ⟨fun ht => ?_, fun ⟨_, hy⟩ => volovikovIndex_eq_top_of_fixedPoint p hy⟩
  by_contra! hno
  exact (volovikovIndex_lt_top_of_character_cover hcomm hexp
    (exists_character_cover_of_finitistic hcomm hexp hno hfin)).ne ht

/-- Complementary vanishing ranges force a global fixed point in the target. -/
theorem fixedPoint_of_cohomology_vanishing
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (hfin : Cech.Finitistic Y) (hX : AcyclicThrough (ZMod p) X n)
    (hY : ∀ j, n < j → Subsingleton (fieldCohomology (ZMod p) Y j))
    (f : EquivariantMap G X Y) : ∃ y : Y, ∀ g : G, g • y = y :=
  (volovikovIndex_eq_top_iff_of_finitistic hcomm hexp hfin).mp
    (volovikovIndex_eq_top_of_equivariant hX hY f)

/-- Volovikov's lemma for finitistic paracompact Hausdorff mod-`p`
cohomology spheres, with no hypothesis on stabilizers in the source. -/
theorem not_equivariant_of_finitistic_cohomologySphere
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (hfin : Cech.Finitistic Y) (hfree : ∀ y : Y, ∃ g : G, g • y ≠ y)
    (hX : AcyclicThrough (ZMod p) X n) (hY : IsCohomologySphere (ZMod p) Y n) :
    ¬ Nonempty (EquivariantMap G X Y) := by
  rintro ⟨f⟩
  obtain ⟨y, hy⟩ := fixedPoint_of_cohomology_vanishing hcomm hexp hfin hX
    (fun j hj => hY.2.2 j (by omega) (by omega)) f
  obtain ⟨g, hg⟩ := hfree y
  exact hg (hy g)

/-- The finite covering dimension of the space need not equal the degree
of its top cohomology. -/
theorem not_equivariant_of_coveringDimLE_cohomologySphere
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    {d : ℕ} (hdim : CoveringDimLE Y d) (hfree : ∀ y : Y, ∃ g : G, g • y ≠ y)
    (hX : AcyclicThrough (ZMod p) X n) (hY : IsCohomologySphere (ZMod p) Y n) :
    ¬ Nonempty (EquivariantMap G X Y) :=
  not_equivariant_of_finitistic_cohomologySphere hcomm hexp
    (Cech.finitistic_of_coveringDimLE hdim) hfree hX hY

end TopComb.Volovikov
