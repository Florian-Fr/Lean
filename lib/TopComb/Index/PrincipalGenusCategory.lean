module

public import TopComb.Index.PrincipalGenus
public import TopComb.TransformationGroups.FreeActionBundle
public import PaperLib.Topology.Homotopy.RelativeTopologicalComplexity
public import TauCeti.Topology.Homotopy.HurewiczFibration.LocallyTrivial

/-!
# The genus of a free action, sectional category and Lusternik–Schnirelmann category

Let a compact group `G` act freely on a Hausdorff space `X`, and suppose that the orbit map
`p : X → X / G` is a principal bundle (`TopComb.HasEquivariantCharts`), which holds for compact Lie
groups by a theorem of Gleason (`TopComb.hasEquivariantCharts_of_lieGroup`). The genus of `X`
(`TopComb.PrincipalGenus.genus`) is the least number of open sets covering `X / G` with sections
of `p`. If `X / G` is paracompact and normal, then `p` is a Hurewicz fibration, and the genus is
the sectional category of `p` and at most the Lusternik–Schnirelmann category of `X / G`. Categories
count open sets here: a point has category one.

* `TopComb.PrincipalGenus.isHurewiczFibration_orbitMap`;
* `TopComb.PrincipalGenus.genus_eq_strictSectionalCategoryCount`,
  `TopComb.PrincipalGenus.genus_eq_sectionalCategoryCount`;
* `TopComb.PrincipalGenus.genus_le_lsCategoryCount`: `genus X ≤ cat (X / G)`;
* `TopComb.PrincipalGenus.genus_lt_top`: the genus is finite if `X / G` is compact.

The inequality `genus ≤ cat` is due to A. S. Schwarz, *The genus of a fiber space*, Amer. Math. Soc.
Transl. (2) 55 (1966). It is used for Corollary 5.1 of A. Kushkuley and Z. Balanov, *Geometric
Methods in Degree Theory for Equivariant Maps* (1996).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti

universe w

namespace TopComb.PrincipalGenus

variable {G : Type*} [Group G] [TopologicalSpace G] {X : Type*} [TopologicalSpace X]
  [MulAction G X]

variable (G X) in
/-- The orbit map `X → X / G` as a continuous map. -/
def orbitMap : C(X, orbitRel.Quotient G X) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

/-- An equivariant chart is a trivialization. -/
theorem isTrivialOver_base (φ : BundleChart G (Quotient.mk (orbitRel G X))) :
    IsTrivialOver G φ.base :=
  ⟨φ.toHomeomorph.symm.trans (Homeomorph.prodComm _ _), fun x => Subtype.ext (by
    have := φ.proj_toHomeomorph (φ.toHomeomorph.symm x)
    rw [φ.toHomeomorph.apply_symm_apply] at this
    exact this.symm)⟩

/-- Over a set on which it is trivial, the orbit map is a Hurewicz fibration. -/
theorem IsTrivialOver.isHurewiczFibration_restrictPreimage {U : Set (orbitRel.Quotient G X)}
    (h : IsTrivialOver G U) :
    IsHurewiczFibration.{w} (U.restrictPreimage (Quotient.mk (orbitRel G X))) := by
  obtain ⟨e, he⟩ := h
  have h1 : (Prod.fst : U × G → U) ∘ e = U.restrictPreimage (Quotient.mk (orbitRel G X)) :=
    funext he
  exact h1 ▸ (isHurewiczFibration_fst G).comp_homeomorph e

/-- **The orbit map of a principal bundle over a paracompact normal orbit space is a Hurewicz
fibration.** -/
theorem isHurewiczFibration_orbitMap [NormalSpace (orbitRel.Quotient G X)]
    [ParacompactSpace (orbitRel.Quotient G X)]
    (h : HasEquivariantCharts G (Quotient.mk (orbitRel G X))) :
    IsHurewiczFibration.{w} (orbitMap G X) := by
  choose φ hφ hb using h.exists_chart
  exact isHurewiczFibration_of_isOpenCover (orbitMap G X).continuous
    (fun b => (φ b).isOpen_base) (fun b => ⟨b, hb b⟩)
    fun b => (isTrivialOver_base (φ b)).isHurewiczFibration_restrictPreimage

section Category

variable [CompactSpace G] [T2Space X] [ContinuousSMul G X]

/-- The genus is at most `n` if and only if `X / G` is covered by `n` open sets with sections of the
orbit map. -/
theorem genusLE_iff_nonempty_strictSectionalCover (hfree : IsFreeAction G X) {n : ℕ} :
    GenusLE G X n ↔ Nonempty (StrictSectionalCover (orbitMap G X) univ n) := by
  constructor
  · rintro ⟨U, hU, hT, hc⟩
    exact ⟨⟨fun i => ⟨U i, hU i⟩, hc.ge, fun i =>
      let ⟨s, hs⟩ := (hT i).exists_section
      ⟨s, ContinuousMap.ext hs⟩⟩⟩
  · rintro ⟨c⟩
    exact ⟨fun i => c.opens i, fun i => (c.opens i).2, fun i =>
      (isTrivialOver_iff_exists_section hfree).2 <|
        let ⟨s, hs⟩ := c.hasStrictSection i
        ⟨s, fun u => ContinuousMap.congr_fun hs u⟩, univ_subset_iff.1 c.subset_iUnion⟩

/-- The genus is the number of open sets with sections needed to cover the orbit space. -/
theorem genus_eq_strictSectionalCategoryCount (hfree : IsFreeAction G X) :
    genus G X = strictSectionalCategoryCount (orbitMap G X) univ := by
  simp only [genus, strictSectionalCategoryCount, genusLE_iff_nonempty_strictSectionalCover hfree]

variable [NormalSpace (orbitRel.Quotient G X)] [ParacompactSpace (orbitRel.Quotient G X)]
  (h : HasEquivariantCharts G (Quotient.mk (orbitRel G X)))
include h

/-- **The genus is the sectional category** (counting open sets) of the orbit map. -/
theorem genus_eq_sectionalCategoryCount :
    genus G X = sectionalCategoryCount (orbitMap G X) univ := by
  rw [genus_eq_strictSectionalCategoryCount fun _ _ hx => h.eq_one_of_smul_eq hx,
    (isHurewiczFibration_orbitMap h).strictSectionalCategoryCount_eq]

/-- **The genus is at most the Lusternik–Schnirelmann category of the orbit space**, where the
category counts open sets. -/
theorem genus_le_lsCategoryCount :
    genus G X ≤ lsCategoryCount (orbitRel.Quotient G X) univ := by
  rw [genus_eq_sectionalCategoryCount h]
  refine sectionalCategoryCount_le_lsCategoryCount _ fun b _ => ?_
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective b
  exact ⟨x, .refl _⟩

end Category

/-- The genus of a principal bundle with compact orbit space is finite. -/
theorem genus_lt_top [CompactSpace (orbitRel.Quotient G X)]
    (h : HasEquivariantCharts G (Quotient.mk (orbitRel G X))) : genus G X < ⊤ := by
  choose φ hφ hb using h.exists_chart
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun b => (φ b).base)
    (fun b => (φ b).isOpen_base) fun b _ => mem_iUnion.2 ⟨b, hb b⟩
  let e := t.equivFin
  refine ((genus_le_iff (n := t.card)).2 ⟨fun i => (φ (e.symm i)).base,
    fun i => (φ _).isOpen_base, fun i => isTrivialOver_base _,
    eq_univ_of_forall fun q => ?_⟩).trans_lt (ENat.natCast_lt_top _)
  obtain ⟨b, hbt, hq⟩ := mem_iUnion₂.1 (ht (mem_univ q))
  exact mem_iUnion.2 ⟨e ⟨b, hbt⟩, by simpa using hq⟩

end TopComb.PrincipalGenus
