module

public import TopComb.Cohomology.RelativeExcisionChains
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass

@[expose] public section

/-! # The overlap chain of a split relative representative

On restricting from a union of supports to their intersection, each chain
in an individual complement dies. The remaining chain already represents
the restricted class in the overlap by degreewise relative excision.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex Simplicial TauCeti Topology

universe w v u

namespace TopComb

private theorem exists_cycle_of_eq_image_cycle {k : Type u} [Ring k] {ι : Type*}
    {c : ComplexShape ι} {C D E : HomologicalComplex (ModuleCat.{v} k) c}
    (f : C ⟶ E) (g : D ⟶ E) (n : ι) (w : C.X n) (z : D.cycles n)
    (hf : Function.Injective (f.f (c.next n))) (h : f.f n w = g.f n (D.iCycles n z)) :
    ∃ w' : C.cycles n, C.iCycles n w' = w ∧
      homologyMap f n (C.homologyπ n w') = homologyMap g n (D.homologyπ n z) := by
  have hw : C.d n (c.next n) w = 0 := hf (by
    rw [← Hom.comm_apply, h, Hom.comm_apply, D.moduleCat_d_iCycles_apply, map_zero, map_zero])
  let w' := C.moduleCatCyclesMk w _ rfl hw
  have hi : C.iCycles n w' = w := C.iCycles_moduleCatCyclesMk n w _ rfl hw
  have he : cyclesMap f n w' = cyclesMap g n z := E.moduleCat_iCycles_injective n (by
    rw [C.moduleCat_iCycles_cyclesMap_apply, D.moduleCat_iCycles_cyclesMap_apply, hi, h])
  exact ⟨w', hi, by
    rw [← ModuleCat.comp_apply, homologyπ_naturality, ModuleCat.comp_apply, he,
      ← ModuleCat.comp_apply, ← homologyπ_naturality, ModuleCat.comp_apply]⟩

/-- Quotient a chain through the support inclusion with a larger subspace.
The image of the chain of a subspace contained in the enlarged subspace is
zero in the target relative chain group. -/
private theorem chainComplexMap_subtypeVal_singularChainComplexπ_eq_zero
    {k : Type u} [Ring k] {X : TopCat.{w}} {A B : Set X} (h : A ⊆ B)
    (R : ModuleCat.{max w v} k) (n : ℕ) :
    (SSet.chainComplexMap (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.subtypeVal A))) R).f n ≫
      ((TopPair.ofSubset B).singularChainComplexπ R).f n = 0 := by
  have hcomp : TopCat.ofHom (ContinuousMap.inclusion h) ≫ TopCat.ofHom (ContinuousMap.subtypeVal B) =
      TopCat.ofHom (ContinuousMap.subtypeVal A) := rfl
  rw [← hcomp, Functor.map_comp, ← SSet.chainComplexMap_f_comp]
  have hzero := (TopPair.toSSetPair.obj (TopPair.ofSubset B)).chainComplex_condition_f R n
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hzero).trans comp_zero)

/-- Given a relative cycle with a three-part chain representative, restricting
from the union of two supports to their intersection leaves the chain in the
overlap. Its local relative cycle maps under excision to the restricted class. -/
theorem exists_overlap_relative_cycle_of_split {k : Type u} [Ring k] {X : TopCat.{w}}
    (R : ModuleCat.{max w v} k) (K L W : Set X) (n : ℕ)
    (x : ((TopCat.toSSet.obj (TopCat.of ↥(Kᶜ))).chainComplex R).X n)
    (y : ((TopCat.toSSet.obj (TopCat.of ↥(Lᶜ))).chainComplex R).X n)
    (s : ((TopCat.toSSet.obj (TopCat.of W)).chainComplex R).X n)
    (z : ((TopPair.ofSubset (K ∪ L)ᶜ).singularChainComplex R).cycles n)
    (hz : ((TopPair.ofSubset (K ∪ L)ᶜ).singularChainComplexπ R).f n
      ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal Kᶜ))) R).f n x +
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal Lᶜ))) R).f n y +
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal W))) R).f n s) =
      ((TopPair.ofSubset (K ∪ L)ᶜ).singularChainComplex R).iCycles n z) :
    ∃ s' : ((TopPair.interPair W (K ∩ L)ᶜ).singularChainComplex R).cycles n,
      ((TopPair.interPair W (K ∩ L)ᶜ).singularChainComplex R).iCycles n s' =
        ((TopPair.interPair W (K ∩ L)ᶜ).singularChainComplexπ R).f n s ∧
      TopPair.singularHomologyMap (TopPair.excisionMap W (K ∩ L)ᶜ) R n
          (((TopPair.interPair W (K ∩ L)ᶜ).singularChainComplex R).homologyπ n s') =
        localHomologyRestriction R (show K ∩ L ⊆ K ∪ L from Set.inter_subset_left.trans Set.subset_union_left) n
          (((TopPair.ofSubset (K ∪ L)ᶜ).singularChainComplex R).homologyπ n z) := by
  let P := TopPair.ofSubset ((K ∪ L)ᶜ)
  let Q := TopPair.ofSubset ((K ∩ L)ᶜ)
  let W' := TopPair.interPair W (K ∩ L)ᶜ
  let restr : P ⟶ Q := TopPair.ofSubsetMap (𝟙 X)
    (Set.compl_subset_compl.2 (Set.inter_subset_left.trans Set.subset_union_left))
  let exc := TopPair.excisionMap W (K ∩ L)ᶜ
  let f := TopPair.singularChainComplexMap exc R
  let g := TopPair.singularChainComplexMap restr R
  have hex := isSplitMono_singularChainComplexMap_excisionMap_f W (K ∩ L)ᶜ R
    ((ComplexShape.down ℕ).next n)
  have hπg : (P.singularChainComplexπ R).f n ≫ g.f n = (Q.singularChainComplexπ R).f n := by
    have hmap : SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst restr)) R =
        𝟙 ((TopCat.toSSet.obj X).chainComplex R) := by
      have hfst : TopPair.Hom.fst restr = 𝟙 X := TopPair.ofSubsetMap_fst _ _
      exact (congrArg (fun e : X ⟶ X => SSet.chainComplexMap (TopCat.toSSet.map e) R) hfst).trans
        (CategoryTheory.Functor.map_id (TopCat.toSSet ⋙ (SSet.chainComplexFunctor _).obj R) X)
    exact (congrArg (fun m => m.f n) (TopPair.singularChainComplexπ_pair_naturality restr R)).symm.trans
      ((congrArg (fun m => (m ≫ Q.singularChainComplexπ R).f n) hmap).trans
        (congrArg (fun m : ((TopCat.toSSet.obj X).chainComplex R) ⟶ Q.singularChainComplex R => m.f n)
          (Category.id_comp _)))
  have hπf : (W'.singularChainComplexπ R).f n ≫ f.f n =
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal W))) R).f n ≫
        (Q.singularChainComplexπ R).f n := by
    have hfst : TopPair.Hom.fst exc = TopCat.ofHom (ContinuousMap.subtypeVal W) :=
      TopCat.ext fun t => TopPair.excisionMap_fst_apply W (K ∩ L)ᶜ t
    exact (congrArg (fun m => m.f n) (TopPair.singularChainComplexπ_pair_naturality exc R)).symm.trans
      (congrArg (fun e : TopCat.of W ⟶ X =>
        (SSet.chainComplexMap (TopCat.toSSet.map e) R).f n ≫ (Q.singularChainComplexπ R).f n) hfst)
  have hx := chainComplexMap_subtypeVal_singularChainComplexπ_eq_zero
    (Set.compl_subset_compl.2 (Set.inter_subset_left : K ∩ L ⊆ K)) R n
  have hy := chainComplexMap_subtypeVal_singularChainComplexπ_eq_zero
    (Set.compl_subset_compl.2 (Set.inter_subset_right : K ∩ L ⊆ L)) R n
  let q : ((TopCat.toSSet.obj X).chainComplex R).X n ⟶ _ := (Q.singularChainComplexπ R).f n
  let a := (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal Kᶜ))) R).f n
  let b := (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal Lᶜ))) R).f n
  let c := (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal W))) R).f n
  have hqa : q (a x) = 0 := by
    exact (ConcreteCategory.congr_hom hx x).trans (by simp)
  have hqb : q (b y) = 0 := by
    exact (ConcreteCategory.congr_hom hy y).trans (by simp)
  have hq : q (a x + b y + c s) = g.f n ((P.singularChainComplex R).iCycles n z) :=
    (ConcreteCategory.congr_hom hπg (a x + b y + c s)).symm.trans (congrArg (fun a => g.f n a) hz)
  have hgz : q (c s) = g.f n ((P.singularChainComplex R).iCycles n z) := by
    simpa only [map_add, hqa, hqb, zero_add] using hq
  rw [localHomologyRestriction_def]
  exact exists_cycle_of_eq_image_cycle f g n ((W'.singularChainComplexπ R).f n s) z
    ((ModuleCat.mono_iff_injective _).1 hex.mono)
    ((ConcreteCategory.congr_hom hπf s).trans hgz)

section FundamentalClass

open Module

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)

set_option quotPrecheck false in
local notation "ℤ₀" => ModuleCat.of ℤ (ULift.{0} ℤ)

omit [T2Space M] in
/-- A compact support contained in an open subspace pulls back to a compact
subset of that subspace. -/
theorem isCompact_preimage_subtypeVal_of_subset {W D : Set M} (hD : IsCompact D) (hDW : D ⊆ W) :
    IsCompact (Subtype.val ⁻¹' D : Set W) := by
  rw [IsEmbedding.subtypeVal.isCompact_iff, Set.image_preimage_eq_inter_range, Subtype.range_coe,
    Set.inter_eq_left.mpr hDW]
  exact hD

set_option maxHeartbeats 600000 in
/-- The excision map for an open subspace sends its fundamental class along
the preimage of a compact support to the ambient fundamental class there. -/
theorem singularHomologyMap_excisionMap_fundamentalClassOn_comap
    {W D : Set M} [ChartedSpace E W] (hW : IsOpen W) (hD : IsCompact D) (hDW : D ⊆ W) :
    TopPair.singularHomologyMap (TopPair.excisionMap (X := TopCat.of M) W Dᶜ) ℤ₀ n
      ((o.comap (j := ContinuousMap.subtypeVal W) hW.isOpenEmbedding_subtypeVal).fundamentalClassOn
        (A := (Subtype.val ⁻¹' D : Set W)) hn
        (isCompact_preimage_subtypeVal_of_subset hD hDW)) =
      o.fundamentalClassOn hn hD := by
  let j : C(W, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj : IsOpenEmbedding j := hW.isOpenEmbedding_subtypeVal
  have himage : D ⊆ Set.range j := fun x hx => ⟨⟨x, hDW hx⟩, rfl⟩
  have hμ := (o.comap hj).eq_localHomologyMap_fundamentalClassOn hn hj
    (isCompact_preimage_subtypeVal_of_subset hD hDW) rfl hD.isClosed himage
    (γ := o.fundamentalClassOn hn hD) (by
      intro x hx
      rw [o.localHomologyRestriction_fundamentalClassOn hn hD hx,
        ← HomologicalOrientation.localOrientationEquiv_comap_apply o hj x,
        IsOpenEmbedding.coe_localOrientationEquiv])
  have hmap : TopPair.ofSubsetMap (TopCat.ofHom j)
      ((Set.mapsTo_preimage j Dᶜ).mono_left
        (Set.compl_subset_compl.2 (Set.Subset.rfl : j ⁻¹' D ⊆ j ⁻¹' D))) =
      TopPair.excisionMap (X := TopCat.of M) W Dᶜ := by
    apply TopPair.hom_ext_of_fst
    exact (TopPair.ofSubsetMap_fst _ _).trans
      (TopCat.ext fun t => (TopPair.excisionMap_fst_apply (X := TopCat.of M) W Dᶜ t).symm)
  rw [localHomologyMap_def] at hμ
  exact (hμ.trans (congrArg (fun f => TopPair.singularHomologyMap f ℤ₀ n
    ((o.comap hj).fundamentalClassOn hn (isCompact_preimage_subtypeVal_of_subset hD hDW))) hmap)).symm

/-- A split representative of the fundamental class on the union of two
supports gives, in an open neighbourhood of their intersection, a relative
cycle representing the fundamental class of the pulled-back orientation. -/
theorem exists_overlap_fundamental_cycle_of_split
    (K L W : Set (TopCat.of M)) [ChartedSpace E W] (hW : IsOpen W)
    (hK : IsCompact K) (hL : IsCompact L) (hWKL : K ∩ L ⊆ W)
    (x : ((TopCat.toSSet.obj (TopCat.of ↥(Kᶜ))).chainComplex ℤ₀).X n)
    (y : ((TopCat.toSSet.obj (TopCat.of ↥(Lᶜ))).chainComplex ℤ₀).X n)
    (s : ((TopCat.toSSet.obj (TopCat.of W)).chainComplex ℤ₀).X n)
    (z : ((TopPair.ofSubset (K ∪ L)ᶜ).singularChainComplex ℤ₀).cycles n)
    (hz : ((TopPair.ofSubset (K ∪ L)ᶜ).singularChainComplexπ ℤ₀).f n
      ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal Kᶜ))) ℤ₀).f n x +
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal Lᶜ))) ℤ₀).f n y +
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal W))) ℤ₀).f n s) =
      ((TopPair.ofSubset (K ∪ L)ᶜ).singularChainComplex ℤ₀).iCycles n z)
    (hfund : ((TopPair.ofSubset (K ∪ L)ᶜ).singularChainComplex ℤ₀).homologyπ n z =
      o.fundamentalClassOn hn (hK.union hL)) :
    ∃ s' : ((TopPair.interPair W (K ∩ L)ᶜ).singularChainComplex ℤ₀).cycles n,
      ((TopPair.interPair W (K ∩ L)ᶜ).singularChainComplex ℤ₀).iCycles n s' =
        ((TopPair.interPair W (K ∩ L)ᶜ).singularChainComplexπ ℤ₀).f n s ∧
      ((TopPair.interPair W (K ∩ L)ᶜ).singularChainComplex ℤ₀).homologyπ n s' =
        (o.comap (j := ContinuousMap.subtypeVal W) hW.isOpenEmbedding_subtypeVal).fundamentalClassOn hn
          (isCompact_preimage_subtypeVal_of_subset (hK.inter hL) hWKL) := by
  obtain ⟨s', hs', hclass⟩ := exists_overlap_relative_cycle_of_split ℤ₀ K L W n x y s z hz
  have hKL : IsCompact (K ∩ L) := hK.inter hL
  have hiso := TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset ℤ₀ hW hKL.isClosed hWKL n
  refine ⟨s', hs', (ModuleCat.mono_iff_injective
    (TopPair.singularHomologyMap (TopPair.excisionMap W (K ∩ L)ᶜ) ℤ₀ n)).1 inferInstance ?_⟩
  rw [hclass, hfund, o.localHomologyRestriction_fundamentalClassOn_of_subset hn (hK.union hL) hKL,
    singularHomologyMap_excisionMap_fundamentalClassOn_comap o hn hW hKL hWKL]

end FundamentalClass

end TopComb
