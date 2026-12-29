module

public import TopComb.AlgebraicHelly.ShatterSingularBicomplex
public import TopComb.AlgebraicHelly.ShatterSupportHomology

/-! # Duality for the singular-chain coefficient complexes

The cohomology of a support in the integer-extended coefficient complex is
the linear dual of the quotient-of-cycles homology of that support. -/

@[expose] public section
noncomputable section

open CategoryTheory HomologicalComplex

namespace TopComb.AlgebraicHelly.SubchainDiagram

universe u v w

variable {ι : Type u} [DecidableEq ι] {K : Type v} [Field K]
variable {C : ℕ → Type w} [∀ q, AddCommGroup (C q)] [∀ q, Module K (C q)]
variable {bd : ∀ q, C (q+1) →ₗ[K] C q}
variable (D : SubchainDiagram (ι := Finset ι) bd)
variable (hdd : ∀ q, (bd q).comp (bd (q+1)) = 0)
variable (S : Finset ι) (hs : S ≠ ∅)

/-- The dual cochain complex of the chains supported on `S`. -/
abbrev supportDualComplex :=
  (D.dualNatCochains hdd).toInteger.supportComplex S

/-- The ordinary chain subspace, with the irrelevant empty support
removed, is identified with the original at any nonempty support. -/
def supportChainInclusion (q : ℕ) :
    D.V S q →ₗ[K] D.effectiveSpace S q :=
  Submodule.inclusion (by simp [effectiveSpace,hs])

/-- For a nonempty support the effective chain space is the given one. -/
def supportChainEquiv (q : ℕ) :
    D.effectiveSpace S q ≃ₗ[K] D.V S q :=
  LinearEquiv.ofBijective (Submodule.inclusion (by simp [effectiveSpace,hs]))
      ⟨Submodule.inclusion_injective _,fun z =>
        ⟨D.supportChainInclusion S hs q z,rfl⟩⟩

/-- Evaluation of a degree-q cochain as a functional on the original
degree-q subspace. -/
def supportDualEval (q : ℕ) :
    (D.supportDualComplex hdd S).X (q:ℤ) ≃ₗ[K] Module.Dual K (D.V S q) :=
  ((D.dualNatCochains hdd).integerDegreeEquiv q S).trans
    (LinearEquiv.congrLeft K K (D.supportChainEquiv S hs q))

theorem supportDualEval_apply (q : ℕ)
    (x : (D.supportDualComplex hdd S).X (q:ℤ)) (z : D.V S q) :
    D.supportDualEval hdd S hs q x z =
      (show Module.Dual K (D.effectiveSpace S q) from x.val q) (D.supportChainInclusion S hs q z) := by
  change (show Module.Dual K (D.effectiveSpace S q) from x.val q)
    ((D.supportChainEquiv S hs q).symm z) = _
  congr 1
  apply (D.supportChainEquiv S hs q).injective
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Restricted boundary in the original chain diagram. -/
def originalBoundary (q : ℕ) : D.V S (q+1) →ₗ[K] D.V S q :=
  ((bd q).comp (D.V S (q+1)).subtype).codRestrict _ (by
    intro x
    exact D.boundary S q ⟨x.val,x.property,rfl⟩)

/-- Integer extension has the expected differential on its coordinate
functions. -/
theorem supportDualCoordinate_d (n m : ℤ) (h : n=m-1)
    (x : (D.supportDualComplex hdd S).X n) (k : ℕ) :
    (show Module.Dual K (D.effectiveSpace S (k+1)) from
      ((D.supportDualComplex hdd S).d n m x).val (k+1)) =
        (D.effectiveBoundary S k).dualMap
          (show Module.Dual K (D.effectiveSpace S k) from x.val k) := by
  subst n
  rw [ShatterRestrictionCochains.supportComplex_d_prev]
  rfl

/-- The differential under evaluation is the dual restricted boundary. -/
theorem supportDualEval_d (q : ℕ)
    (x : (D.supportDualComplex hdd S).X (q:ℤ)) (z : D.V S (q+1)) :
    D.supportDualEval hdd S hs (q+1)
      ((D.supportDualComplex hdd S).d (q:ℤ) ((q+1:ℕ):ℤ) x) z =
        D.supportDualEval hdd S hs q x (D.originalBoundary S q z) := by
  rw [supportDualEval_apply,supportDualEval_apply]
  change (show Module.Dual K (D.effectiveSpace S (q+1)) from
        (((D.dualNatCochains hdd).toInteger.supportComplex S).d (q:ℤ)
          ((q+1:ℕ):ℤ) x).val (q+1))
      (D.supportChainInclusion S hs (q+1) z) =
    (show Module.Dual K (D.effectiveSpace S q) from x.val q)
      (D.supportChainInclusion S hs q (D.originalBoundary S q z))
  rw [D.supportDualCoordinate_d hdd S _ _ (by omega)]
  rfl

/-- Chain cycles inject into the original chain space. -/
def cycleToOriginal (q : ℕ) : D.cycleSpace S q →ₗ[K] D.V S q :=
  Submodule.inclusion inf_le_left

/-- Evaluation of a cochain cycle vanishes on all chain boundaries. -/
theorem supportDualCycle_kills_boundary (q : ℕ)
    (x : (D.supportDualComplex hdd S).cycles (q:ℤ))
    (z : D.cycleSpace S q) (hz : z ∈ D.cycleBoundaries S q) :
    D.supportDualEval hdd S hs q
      ((D.supportDualComplex hdd S).iCycles (q:ℤ) x) (D.cycleToOriginal S q z) = 0 := by
  obtain ⟨y,hy,he⟩ := (show ∃ y ∈ D.V S (q+1), bd q y = z.val from hz)
  let yy : D.V S (q+1) := ⟨y,hy⟩
  have he' : D.originalBoundary S q yy = D.cycleToOriginal S q z := Subtype.ext he
  rw [← he', ← D.supportDualEval_d hdd S hs]
  have hzero : (D.supportDualComplex hdd S).d (q:ℤ) ((q+1:ℕ):ℤ)
      ((D.supportDualComplex hdd S).iCycles (q:ℤ) x) = 0 := by
    exact ConcreteCategory.congr_hom (iCycles_d _ _ _) x
  rw [hzero,map_zero,LinearMap.zero_apply]

/-- The cochain cycles evaluate on the quotient of chain cycles
by boundaries. -/
def supportDualCycleMap (q : ℕ) :
    (D.supportDualComplex hdd S).cycles (q:ℤ) →ₗ[K] Module.Dual K (D.homologySpace S q) where
  toFun x := (D.cycleBoundaries S q).liftQ
    ((D.supportDualEval hdd S hs q
      ((D.supportDualComplex hdd S).iCycles (q:ℤ) x)).comp (D.cycleToOriginal S q))
    (fun z hz => D.supportDualCycle_kills_boundary hdd S hs q x z hz)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    obtain ⟨z,rfl⟩ := (D.cycleBoundaries S q).mkQ_surjective z
    change D.supportDualEval hdd S hs q
      ((D.supportDualComplex hdd S).iCycles (q:ℤ) (x+y)) _ = _ 
    rw [map_add,map_add,LinearMap.add_apply]
    rfl
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    obtain ⟨z,rfl⟩ := (D.cycleBoundaries S q).mkQ_surjective z
    change D.supportDualEval hdd S hs q
      ((D.supportDualComplex hdd S).iCycles (q:ℤ) (a • x)) _ = _
    rw [map_smul,map_smul,LinearMap.smul_apply]
    rfl

@[simp]
theorem supportDualCycleMap_mk (q : ℕ)
    (x : (D.supportDualComplex hdd S).cycles (q:ℤ)) (z : D.cycleSpace S q) :
    D.supportDualCycleMap hdd S hs q x (Submodule.Quotient.mk z) =
      D.supportDualEval hdd S hs q
      ((D.supportDualComplex hdd S).iCycles (q:ℤ) x) (D.cycleToOriginal S q z) := rfl

/-- Every linear functional on the chain homology extends to a cohomological cocycle. -/
theorem supportDualCycleMap_surjective (q : ℕ) :
    Function.Surjective (D.supportDualCycleMap hdd S hs q) := by
  intro y
  let g := y.comp (D.cycleBoundaries S q).mkQ
  obtain ⟨a,ha⟩ := LinearMap.exists_extend g
  let f : Module.Dual K (D.V S q) := a.comp (D.V S q).subtype
  let z := (D.supportDualEval hdd S hs q).symm f
  have hz : (D.supportDualComplex hdd S).d (q:ℤ) ((q+1:ℕ):ℤ) z = 0 := by
    apply (D.supportDualEval hdd S hs (q+1)).injective
    apply LinearMap.ext
    intro x
    rw [D.supportDualEval_d hdd S hs, LinearEquiv.apply_symm_apply,map_zero,LinearMap.zero_apply]
    have hmem : bd q x.val ∈ D.cycleSpace S q :=
      D.boundarySpace_le_cycleSpace hdd S q ⟨x.val,x.property,rfl⟩
    let cy : D.cycleSpace S q := ⟨bd q x.val,hmem⟩
    have hc : cy ∈ D.cycleBoundaries S q := ⟨x.val,x.property,rfl⟩
    change a cy.val = 0
    change a ((D.cycleSpace S q).subtype cy) = 0
    rw [← LinearMap.comp_apply,ha]
    change y (Submodule.Quotient.mk cy) = 0
    have hz0 : (Submodule.Quotient.mk cy : D.homologySpace S q) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hc
    rw [hz0,map_zero]
  let zz := (D.supportDualComplex hdd S).moduleCatCyclesMk z _ (by simp) hz
  refine ⟨zz,?_⟩
  apply LinearMap.ext
  intro cy
  obtain ⟨v,rfl⟩ := (D.cycleBoundaries S q).mkQ_surjective cy
  change D.supportDualCycleMap hdd S hs q zz (Submodule.Quotient.mk v) = y (Submodule.Quotient.mk v)
  rw [supportDualCycleMap_mk, iCycles_moduleCatCyclesMk, LinearEquiv.apply_symm_apply]
  change a v.val = y (Submodule.Quotient.mk v)
  exact DFunLike.congr_fun ha v

/-- A functional zero on the kernel of a map is pulled back from its
codomain, by first defining it on the image and then extending linearly. -/
theorem shatter_dual_factors {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (f : V →ₗ[F] W) (g : Module.Dual F V) (h : f.ker ≤ g.ker) :
    ∃ a : Module.Dual F W, a.comp f = g := by
  let l := f.ker.liftQ g h
  let m := l.comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨a,ha⟩ := LinearMap.exists_extend m
  refine ⟨a,LinearMap.ext fun x => ?_⟩
  change a (f x) = g x
  change a (f.range.subtype (f.rangeRestrict x)) = g x
  rw [← LinearMap.comp_apply, ha]
  change l (f.quotKerEquivRange.symm (f.rangeRestrict x)) = g x
  have hh : f.quotKerEquivRange (Submodule.Quotient.mk x) = f.rangeRestrict x := rfl
  rw [← hh,LinearEquiv.symm_apply_apply]
  rfl

/-- The quotient map to cohomology and the evaluation map
have the same kernel. -/
theorem supportDualCycleMap_ker (q : ℕ) :
    (D.supportDualCycleMap hdd S hs q).ker =
      ((D.supportDualComplex hdd S).homologyπ (q:ℤ)).hom.ker := by
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx
    let g := D.supportDualEval hdd S hs q ((D.supportDualComplex hdd S).iCycles (q:ℤ) x)
    have hz (z : D.cycleSpace S q) : g (D.cycleToOriginal S q z) = 0 := by
      have he := DFunLike.congr_fun hx (Submodule.Quotient.mk z)
      exact he
    cases q with
    | zero =>
      have hg : g = 0 := by
        apply LinearMap.ext
        intro z
        exact hz ⟨z.val,⟨z.property,Submodule.mem_top⟩⟩
      have hx0 : x = 0 := by
        apply (D.supportDualComplex hdd S).moduleCat_iCycles_injective
        apply (D.supportDualEval hdd S hs 0).injective
        simpa only [map_zero] using hg
      rw [hx0,map_zero]
    | succ q =>
      have hker : (D.originalBoundary S q).ker ≤ g.ker := by
        intro z hz'
        exact hz ⟨z.val,⟨z.property,congrArg Subtype.val hz'⟩⟩
      obtain ⟨a,ha⟩ := shatter_dual_factors (D.originalBoundary S q) g hker
      let w := (D.supportDualEval hdd S hs q).symm a
      apply ((D.supportDualComplex hdd S).moduleCat_homologyπ_eq_zero_iff
        (m := (q:ℤ)) (by simp) x).mpr
      refine ⟨w,?_⟩
      apply (D.supportDualComplex hdd S).moduleCat_iCycles_injective
      rw [moduleCat_iCycles_toCycles_apply]
      apply (D.supportDualEval hdd S hs (q+1)).injective
      apply LinearMap.ext
      intro z
      rw [D.supportDualEval_d hdd S hs, LinearEquiv.apply_symm_apply]
      exact DFunLike.congr_fun ha z
  · intro hx
    obtain ⟨w,hw⟩ := ((D.supportDualComplex hdd S).moduleCat_homologyπ_eq_zero_iff
      (m := (q:ℤ)-1) (by simp) x).mp hx
    apply LinearMap.ext
    intro z
    obtain ⟨z,rfl⟩ := (D.cycleBoundaries S q).mkQ_surjective z
    change D.supportDualCycleMap hdd S hs q x (Submodule.Quotient.mk z) = 0
    rw [supportDualCycleMap_mk, ← hw,moduleCat_iCycles_toCycles_apply]
    cases q with
    | zero =>
      have hsub : Subsingleton ((D.supportDualComplex hdd S).X ((0:ℤ)-1)) :=
        (D.dualNatCochains hdd).integerDegree_negative _ (by omega) S
      rw [hsub.elim w 0,map_zero,map_zero,LinearMap.zero_apply]
    | succ q =>
      have h := z.property.2
      have hbd : D.originalBoundary S q (D.cycleToOriginal S (q+1) z) = 0 :=
        Subtype.ext h
      -- The preceding integer degree is the original natural degree.
      rw [supportDualEval_apply]
      rw [D.supportDualCoordinate_d hdd S _ _ (by omega)]
      change (show Module.Dual K (D.effectiveSpace S q) from w.val q)
        (D.effectiveBoundary S q (D.supportChainInclusion S hs (q+1)
          (D.cycleToOriginal S (q+1) z))) = 0
      have h0 : D.effectiveBoundary S q (D.supportChainInclusion S hs (q+1)
          (D.cycleToOriginal S (q+1) z)) = 0 := Subtype.ext h
      rw [h0,map_zero]

section SameKernel

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

/-- Two surjective linear maps of the same kernel yield an equivalence of their targets. -/
def shatterEquivOfSameKernel (f : V →ₗ[F] W) (g : V →ₗ[F] Z)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (hker : f.ker = g.ker) :
    W ≃ₗ[F] Z :=
  (LinearMap.quotKerEquivOfSurjective f hf).symm.trans
    ((Submodule.Quotient.equiv _ _ (LinearEquiv.refl F V) (by simp [hker])).trans
      (LinearMap.quotKerEquivOfSurjective g hg))

@[simp]
theorem shatterEquivOfSameKernel_apply (f : V →ₗ[F] W) (g : V →ₗ[F] Z)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (hker : f.ker = g.ker)
    (x : V) :
    shatterEquivOfSameKernel f g hf hg hker (f x) = g x := by
  have h : (LinearMap.quotKerEquivOfSurjective f hf) (Submodule.Quotient.mk x) = f x := rfl
  rw [← h]
  simp [shatterEquivOfSameKernel]

end SameKernel

/-- Exact ordinary cohomology-dual homology equivalence for the
support complex, without any finite-dimensionality assumption. -/
def supportDualHomologyEquiv (q : ℕ) :
    (D.supportDualComplex hdd S).homology (q:ℤ) ≃ₗ[K] Module.Dual K (D.homologySpace S q) :=
  shatterEquivOfSameKernel
    ((D.supportDualComplex hdd S).homologyπ (q:ℤ)).hom
    (D.supportDualCycleMap hdd S hs q)
    ((D.supportDualComplex hdd S).moduleCat_homologyπ_surjective _)
    (D.supportDualCycleMap_surjective hdd S hs q)
    (D.supportDualCycleMap_ker hdd S hs q).symm

@[simp]
theorem supportDualHomologyEquiv_pi (q : ℕ)
    (x : (D.supportDualComplex hdd S).cycles (q:ℤ)) :
    D.supportDualHomologyEquiv hdd S hs q ((D.supportDualComplex hdd S).homologyπ (q:ℤ) x) =
      D.supportDualCycleMap hdd S hs q x :=
  shatterEquivOfSameKernel_apply _ _ _ _ _ _

section Naturality

variable {D E : SubchainDiagram (ι := Finset ι) bd}
variable (hDE : ∀ S q, D.V S q ≤ E.V S q)

/-- The coefficient-complex map associated with stage inclusion. -/
abbrev supportDualMap :=
  (dualNatCochainsMap hdd hDE).toInteger.supportMap S

/-- The evaluation comparison is natural on support cohomology. -/
theorem supportDualHomologyEquiv_natural (q : ℕ)
    (y : (E.supportDualComplex hdd S).homology (q:ℤ)) :
    D.supportDualHomologyEquiv hdd S hs q
      (HomologicalComplex.homologyMap (supportDualMap hdd S hDE) (q:ℤ) y) =
    (SubchainDiagram.homologyMap hDE S q).dualMap
      (E.supportDualHomologyEquiv hdd S hs q y) := by
  obtain ⟨x,rfl⟩ := (E.supportDualComplex hdd S).moduleCat_homologyπ_surjective _ y
  rw [← ModuleCat.comp_apply,homologyπ_naturality,ModuleCat.comp_apply,
    supportDualHomologyEquiv_pi,supportDualHomologyEquiv_pi]
  apply LinearMap.ext
  intro z
  obtain ⟨z,rfl⟩ := (D.cycleBoundaries S q).mkQ_surjective z
  change D.supportDualCycleMap hdd S hs q (cyclesMap (supportDualMap hdd S hDE) (q:ℤ) x)
      (Submodule.Quotient.mk z) =
    E.supportDualCycleMap hdd S hs q x (Submodule.Quotient.mk
      (Submodule.inclusion (cycleSpace_mono hDE S q) z))
  rw [supportDualCycleMap_mk,supportDualCycleMap_mk,
    moduleCat_iCycles_cyclesMap_apply,supportDualEval_apply,supportDualEval_apply]
  rfl

/-- Isomorphisms of source and target identify the ranges of a commuting square. -/
def shatterRangeEquivOfConj {F V W V' W' : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup V'] [Module F V'] [AddCommGroup W'] [Module F W']
    (f : V →ₗ[F] W) (g : V' →ₗ[F] W')
    (a : V ≃ₗ[F] V') (b : W ≃ₗ[F] W') (h : ∀ x, b (f x) = g (a x)) :
    f.range ≃ₗ[F] g.range := by
  let l := (b.toLinearMap.comp f.range.subtype).codRestrict g.range (by
    rintro ⟨y,x,rfl⟩
    exact ⟨a x,(h x).symm⟩)
  apply LinearEquiv.ofBijective l
  constructor
  · intro x y he
    exact Subtype.ext (b.injective (congrArg Subtype.val he))
  · rintro ⟨y,x,rfl⟩
    refine ⟨⟨f (a.symm x),⟨_,rfl⟩⟩,?_⟩
    apply Subtype.ext
    exact (h (a.symm x)).trans (by rw [a.apply_symm_apply])

/-- The support-cohomology map has exactly the rank of the
dual chain-homology map. -/
theorem finrank_supportDualMap (hs : S ≠ ∅) (q : ℕ) :
    Module.finrank K (LinearMap.range
      (HomologicalComplex.homologyMap (supportDualMap hdd S hDE) (q:ℤ)).hom) =
    Module.finrank K (LinearMap.range (SubchainDiagram.homologyMap hDE S q).dualMap) :=
  (shatterRangeEquivOfConj _ _
    (E.supportDualHomologyEquiv hdd S hs q) (D.supportDualHomologyEquiv hdd S hs q)
      (supportDualHomologyEquiv_natural hdd S hs hDE q)).finrank_eq

end Naturality

/-- Finitely generated chain subspaces have finite-dimensional
support cohomology. -/
theorem finite_supportDualHomology (hs : S ≠ ∅) (q : ℕ) (hD : (D.V S q).FG) :
    Module.Finite K ((D.supportDualComplex hdd S).homology (q:ℤ)) := by
  let _ : Module.Finite K (D.V S q) := Module.Finite.iff_fg.mpr hD
  let _ : Module.Finite K (D.cycleSpace S q) :=
    Module.Finite.of_injective (D.cycleToOriginal S q) (Submodule.inclusion_injective inf_le_left)
  let _ : Module.Finite K (D.homologySpace S q) := Module.Finite.quotient K _
  exact (D.supportDualHomologyEquiv hdd S hs q).symm.finiteDimensional

/-- The empty-support cochains are zero and so is their cohomology. -/
theorem subsingleton_supportDualHomology_empty (q : ℤ) :
    Subsingleton ((D.supportDualComplex hdd ∅).homology q) := by
  have h : Subsingleton ((D.supportDualComplex hdd ∅).X q) := by
    refine ⟨fun x y => Subtype.ext (funext fun k => ?_)⟩
    exact (D.dualRestrictionDiagram_empty k).elim (x.val k) (y.val k)
  have hzero := ShortComplex.isZero_homology_of_isZero_X₂
    ((D.supportDualComplex hdd ∅).sc q) (@ModuleCat.isZero_of_subsingleton _ _ _ h)
  exact ModuleCat.subsingleton_of_isZero hzero

/-- The integer extension has no negative cohomology. -/
theorem subsingleton_supportDualHomology_negative (q : ℤ) (hq : q < 0) :
    Subsingleton ((D.supportDualComplex hdd S).homology q) := by
  have h : Subsingleton ((D.supportDualComplex hdd S).X q) :=
    (D.dualNatCochains hdd).integerDegree_negative q hq S
  have hzero := ShortComplex.isZero_homology_of_isZero_X₂
    ((D.supportDualComplex hdd S).sc q) (@ModuleCat.isZero_of_subsingleton _ _ _ h)
  exact ModuleCat.subsingleton_of_isZero hzero

end TopComb.AlgebraicHelly.SubchainDiagram
