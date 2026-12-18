module

public import TopComb.Volovikov.AcyclicRepresentation
public import TopComb.Volovikov.FinitisticSphere
public import TopComb.Volovikov.Orientation
public import TopComb.Volovikov.ZeroSphere
import TopComb.Volovikov.BorelEpi
import TopComb.Volovikov.CochainDescent
import TopComb.Volovikov.PrimaryComparison

@[expose] public section

/-!
# The index of a mod-`p` cohomology sphere

For a sphere of positive cohomological dimension `n`, injectivity of the
Borel pullback in degree `n+1` implies injectivity in every degree. The
argument realizes the single obstruction on the projective resolution of
the trivial representation. The Serre edge bound excludes earlier failures
of injectivity. Hence the index is exactly `n+1` for finitistic targets
without global fixed points.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Limits TauCeti

namespace TopComb.Volovikov

variable {p n : ℕ} [Fact p.Prime] {G Y : Type} [Group G]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

/-- If the critical degree survives, all base classes survive. The action
on the orientation module is trivial because every element has order
dividing `p`. There is no finiteness condition on the target. -/
theorem volovikovIndex_eq_top_of_injective_sphere
    (hexp : ∀ g : G, g ^ p = 1) (hn : 0 < n) (hY : IsCohomologySphere (ZMod p) Y n)
    (hinj : Function.Injective (borelPull p G Y (n+1))) :
    volovikovIndex p G Y = ⊤ := by
  let k := ZMod p
  let E := universalGSpace G
  let D := TopCat.of (E × Y)
  let : PathConnectedSpace Y :=
    pathConnectedSpace_of_finrank_singularCohomology_zero_eq_one k (TopCat.of Y)
      (hY.1.trans (by simp only [hn.ne', ↓reduceIte]))
  let : IsCancelSMul G (E × Y) :=
    isCancelSMul_iff_eq_one_of_smul_eq.mpr fun _ x h =>
      IsCancelSMul.eq_one_of_smul (x := x.1) (congrArg Prod.fst h)
  have : QuasiIsoAt (singularChainsRepAugmentation k D G) 0 :=
    quasiIsoAt_zero_augmentation k G D
  obtain ⟨e⟩ := nonempty_iso_trivial_homology_singularChainsRep_of_isCohomologySphere hexp hn hY
  obtain ⟨r, hr, hepi⟩ := exists_augmented_chainMap_epi_of_injective_borelBaseProj k G Y (n+1) hinj
  obtain ⟨s, hs⟩ := exists_chainLift_of_reflects_coboundaries
    (singularChainsRepAugmentation k (TopCat.of E) G) (singularChainsRepAugmentation k D G) hn
    (fun i hi hin => exactAt_product_of_isZero k G E Y i
      (isZero_singularHomology_of_subsingleton_singularCohomology k (TopCat.of Y) i
        (hY.2.2 i hi hin))) e r hr (exists_coboundary_of_pullback_coboundary k G r n hepi)
  exact eq_top_iff.mpr (le_iInf₂ fun i h =>
    (h (injective_borelBaseProj_singularCohomologyMap_of_epi k i
      (epi_borelBaseProj_singularHomologyMap_of_augmented_chainMap k G Y s hs i))).elim)

/-- A positive-dimensional cohomology sphere has index `n+1` or infinity. -/
theorem volovikovIndex_cohomologySphere_dichotomy
    (hexp : ∀ g : G, g ^ p = 1) (hn : 0 < n) (hY : IsCohomologySphere (ZMod p) Y n) :
    volovikovIndex p G Y = ((n+1 : ℕ) : ℕ∞) ∨ volovikovIndex p G Y = ⊤ := by
  by_cases h : Function.Injective (borelPull p G Y (n+1))
  · exact Or.inr (volovikovIndex_eq_top_of_injective_sphere hexp hn hY h)
  refine Or.inl (le_antisymm (volovikovIndex_le h) ?_)
  have ha : AcyclicThrough (ZMod p) Y (n-1) :=
    ⟨hY.1.trans (by simp only [hn.ne', ↓reduceIte]), fun j hj hjn => hY.2.2 j hj (by omega)⟩
  rw [show n+1 = n-1+2 by omega]
  exact le_volovikovIndex_of_acyclicThrough ha

/-- The sharp Volovikov index of a finitistic cohomology sphere without
global fixed points, including dimension zero. -/
theorem volovikovIndex_cohomologySphere [Finite G] [T2Space Y] [ParacompactSpace Y]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (hfin : Cech.Finitistic Y) (hfree : ∀ y : Y, ∃ g : G, g • y ≠ y)
    (hY : IsCohomologySphere (ZMod p) Y n) :
    volovikovIndex p G Y = ((n+1 : ℕ) : ℕ∞) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa only [zero_add, Nat.cast_one] using volovikovIndex_zeroSphere hcomm hexp hfin hfree hY
  refine (volovikovIndex_cohomologySphere_dichotomy hexp hn hY).resolve_right fun h => ?_
  obtain ⟨y, hy⟩ := (volovikovIndex_eq_top_iff_of_finitistic hcomm hexp hfin).mp h
  obtain ⟨g, hg⟩ := hfree y
  exact hg (hy g)

/-- A nonzero class in degree `n+1` on `BG` vanishes under Borel pullback. -/
theorem exists_borelPull_eq_zero_of_cohomologySphere
    [Finite G] [T2Space Y] [ParacompactSpace Y]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (hfin : Cech.Finitistic Y) (hfree : ∀ y : Y, ∃ g : G, g • y ≠ y)
    (hY : IsCohomologySphere (ZMod p) Y n) :
    ∃ a : fieldCohomology (ZMod p) (classifyingSpace G) (n + 1),
      a ≠ 0 ∧ borelPull p G Y (n + 1) a = 0 := by
  have h : ¬ Function.Injective (borelPull p G Y (n+1)) := by
    intro hi
    have he := volovikovIndex_cohomologySphere hcomm hexp hfin hfree hY
    have ht : ((n+2 : ℕ) : ℕ∞) ≤ volovikovIndex p G Y := by
      refine le_volovikovIndex_iff.mpr fun j hj => ?_
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · exact le_volovikovIndex_iff.mp he.ge j hj'
      · exact hi
    exact Nat.not_succ_le_self (n+1) (Nat.cast_le.mp (ht.trans he.le))
  unfold Function.Injective at h
  push Not at h
  obtain ⟨x, y, he, hne⟩ := h
  exact ⟨x - y, sub_ne_zero.mpr hne, by rw [map_sub, he, sub_self]⟩

omit [ContinuousConstSMul G Y] in
/-- Comparison with the Serre edge bound rules out every target whose
index is at most `n+1`, independently of any dimension or separation hypotheses. -/
theorem not_equivariant_of_index_le_of_acyclicThrough {X : Type} [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (hX : AcyclicThrough (ZMod p) X n)
    (hY : volovikovIndex p G Y ≤ ((n+1 : ℕ) : ℕ∞)) :
    ¬ Nonempty (EquivariantMap G X Y) := by
  rintro ⟨f⟩
  have h := (le_volovikovIndex_of_acyclicThrough hX).trans ((volovikovIndex_anti f).trans hY)
  exact Nat.not_succ_le_self (n+1) (Nat.cast_le.mp h)

end TopComb.Volovikov
