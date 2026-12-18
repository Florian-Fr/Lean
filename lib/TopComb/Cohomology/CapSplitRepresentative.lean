module

public import TopComb.Cohomology.CapMayerVietorisChains
public import TopComb.Cohomology.CapOnChainLift

@[expose] public section

/-! # Mayer–Vietoris on a split cap representative -/

noncomputable section

open CategoryTheory Limits HomologicalComplex MonoidalCategory TopCat

universe w v

namespace TopComb

section Split

variable {k : Type (max w v)} [CommRing k]
  {R S T M N Z : ModuleCat.{max w v} k}

/-- If each of two cochains vanishes on the chains supported in the other
part, capping their sum is the sum of the two caps, each on its own part
and the overlap. -/
theorem simplicialCapChain_split_sum_of_vanishing
    {X A B : SSet.{w}} (a : A ⟶ X) (b : B ⟶ X)
    (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) (p q n : ℕ) (h : p + q = n)
    (α β : (X.chainComplex R).X p ⟶ M)
    (hα : (SSet.chainComplexMap a R).f p ≫ α = 0)
    (hβ : (SSet.chainComplexMap b R).f p ≫ β = 0)
    (x : Z ⟶ (B.chainComplex T).X n) (y : Z ⟶ (A.chainComplex T).X n)
    (w : Z ⟶ (X.chainComplex T).X n) :
    (x ≫ (SSet.chainComplexMap b T).f n + y ≫ (SSet.chainComplexMap a T).f n + w) ≫
      simplicialCapChain (k := k) X u μ p q n h (α + β) =
    (x ≫ (SSet.chainComplexMap b T).f n + w) ≫ simplicialCapChain (k := k) X u μ p q n h α +
      (y ≫ (SSet.chainComplexMap a T).f n + w) ≫ simplicialCapChain (k := k) X u μ p q n h β := by
  simp only [map_add, Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  rw [simplicialCapChain_vanishes_on a u μ p q n h α hα,
    simplicialCapChain_vanishes_on b u μ p q n h β hβ, comp_zero, comp_zero]
  abel

end Split

/-- A chain mapping to the underlying chain of a cycle is a cycle whenever
the degreewise chain map is monomorphic. -/
theorem exists_cycle_lift_of_injective_chainMap {k : Type*} [Ring k] {ι : Type*}
    {c : ComplexShape ι} {C D : HomologicalComplex (ModuleCat.{v} k) c}
    (f : C ⟶ D) (n : ι) (x : C.X n) (z : D.cycles n)
    (hf : Function.Injective (f.f (c.next n))) (hx : f.f n x = D.iCycles n z) :
    ∃ x' : C.cycles n, C.iCycles n x' = x ∧ cyclesMap f n x' = z := by
  have hz : C.d n (c.next n) x = 0 := hf (by
    rw [← Hom.comm_apply, hx, D.moduleCat_d_iCycles_apply, map_zero])
  let x' := C.moduleCatCyclesMk x _ rfl hz
  have hx' : C.iCycles n x' = x := C.iCycles_moduleCatCyclesMk n x _ rfl hz
  exact ⟨x', hx', D.moduleCat_iCycles_injective n
    ((C.moduleCat_iCycles_cyclesMap_apply n f x').trans ((congrArg (f.f n ·) hx').trans hx))⟩

/-- Capping an absolute lift of a relative cycle gives an absolute cycle
representing the relative cap class. -/
theorem exists_cap_cycle_of_chain_lift {k : Type (max w v)} [CommRing k]
    (P : SSetPair.{w}) {R S T M N : ModuleCat.{max w v} k}
    (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) (p q n : ℕ) (h : p + q = n)
    (φ : ((P.chainComplex R).linearYonedaObj k M).cycles p)
    (c : (P.right.chainComplex T).X n) (z : (P.chainComplex T).cycles n)
    (hc : (P.chainComplexπ T).f n c = (P.chainComplex T).iCycles n z) :
    ∃ w : (P.right.chainComplex N).cycles q,
      simplicialCapChain (k := k) P.right u μ p q n h
          ((P.chainComplexπ R).f p ≫ ((P.chainComplex R).linearYonedaObj k M).iCycles p φ) c =
        (P.right.chainComplex N).iCycles q w ∧
      simplicialRelativeCap P k u μ p q n h (((P.chainComplex R).linearYonedaObj k M).homologyπ p φ)
          ((P.chainComplex T).homologyπ n z) =
        (P.right.chainComplex N).homologyπ q w := by
  let D := simplicialRelativeAlexanderWhitneyDiagonal P u
  let a := P.right.chainComplexPairing μ
  let w := TauCeti.ChainComplex.capCycles k D a p q n h φ z
  have h₁ := ConcreteCategory.congr_hom (TauCeti.ChainComplex.capCycles_i (k := k) D a p q n h φ) z
  have h₂ := ConcreteCategory.congr_hom
    (chainComplexπ_simplicialRelativeCapChain P k u μ p q n h
      (((P.chainComplex R).linearYonedaObj k M).iCycles p φ)) c
  have hw := h₂.symm.trans ((congrArg (fun t => TauCeti.ChainComplex.capChain k D a p q n h
    (((P.chainComplex R).linearYonedaObj k M).iCycles p φ) t) hc).trans h₁.symm)
  exact ⟨w, hw, ConcreteCategory.congr_hom (simplicialRelativeCap_homologyπ P k u μ p q n h φ) z⟩

/-- A split absolute singular cycle determines a small cycle for its open
cover. Its Mayer–Vietoris boundary is the class obtained by taking the
boundary of the chain in the left member of the cover. -/
theorem singular_mayerVietorisδ_homologyπ_of_left_boundary
    {k : Type*} [Ring k] {X : TopCat.{w}} (R : ModuleCat.{max w v} k)
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (q : ℕ) (z : ((toSSet.obj X).chainComplex R).cycles (q + 1))
    (x : ((toSSet.obj (of ↥U)).chainComplex R).X (q + 1))
    (y : ((toSSet.obj (of ↥V)).chainComplex R).X (q + 1))
    (a : ((toSSet.obj (of ↥(U ∩ V))).chainComplex R).X q)
    (hz : (SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal U))) R).f (q + 1) x +
        (SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal V))) R).f (q + 1) y =
      ((toSSet.obj X).chainComplex R).iCycles (q + 1) z)
    (hx : ((toSSet.obj (of ↥U)).chainComplex R).d (q + 1) q x =
      (SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.inclusion
        (Set.inter_subset_left : U ∩ V ⊆ U)))) R).f q a) :
    ∃ zi : ((toSSet.obj (of ↥(U ∩ V))).chainComplex R).cycles q,
      ((toSSet.obj (of ↥(U ∩ V))).chainComplex R).iCycles q zi = a ∧
      TopCat.mayerVietorisδ R hU hV hUV (q + 1) q rfl
          (((toSSet.obj X).chainComplex R).homologyπ (q + 1) z) =
        ((toSSet.obj (of ↥(U ∩ V))).chainComplex R).homologyπ q zi := by
  let Y := X.smallSingularSubcomplex ![U, V]
  let h₀ := (Matrix.cons_val_zero U ![V]).superset
  let h₁ := ((Matrix.cons_val_one U ![V]).trans (Matrix.cons_val_zero V ![])).superset
  let l := toSmallSingularSubcomplex ![U, V] (i := 0) h₀
  let r := toSmallSingularSubcomplex ![U, V] (i := 1) h₁
  let t := toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left : U ∩ V ⊆ U)))
  let b := toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_right : U ∩ V ⊆ V)))
  let f := SSet.chainComplexMap Y.ι R
  let z₀ := (SSet.chainComplexMap l R).f (q + 1) x + (SSet.chainComplexMap r R).f (q + 1) y
  have hlf : l ≫ Y.ι = toSSet.map (ofHom (ContinuousMap.subtypeVal U)) :=
    toSmallSingularSubcomplex_ι _ h₀
  have hrf : r ≫ Y.ι = toSSet.map (ofHom (ContinuousMap.subtypeVal V)) :=
    toSmallSingularSubcomplex_ι _ h₁
  have ht : Mono t := CategoryTheory.Functor.map_mono _ _
  have hmonoR : Mono r := mono_of_mono_fac hrf
  have hmonoF : Mono (f.f ((ComplexShape.down ℕ).next (q + 1))) :=
    inferInstanceAs (Mono ((SSet.chainComplexMap (SSetPair.of Y.ι).hom R).f _))
  have hz₀ : f.f (q + 1) z₀ = ((toSSet.obj X).chainComplex R).iCycles (q + 1) z := by
    change f.f (q + 1) ((SSet.chainComplexMap l R).f (q + 1) x + (SSet.chainComplexMap r R).f (q + 1) y) = _
    rw [map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, SSet.chainComplexMap_f_comp, hlf,
      SSet.chainComplexMap_f_comp, hrf]
    exact hz
  obtain ⟨zY, hsz, hzY⟩ := exists_cycle_lift_of_injective_chainMap f (q + 1) z₀ z
    ((ModuleCat.mono_iff_injective _).1 hmonoF) hz₀
  have sq : IsPushout t b l r := isPushout_toSSet_inter_smallSingularSubcomplex U V
  obtain ⟨zi, hzi, hδ⟩ := simplicial_mayerVietorisδ_homologyπ_of_left_boundary R sq q zY x y a hsz.symm hx
  have hmap : SSet.homologyMap Y.ι R (q + 1) ((Y.toSSet.chainComplex R).homologyπ (q + 1) zY) =
      ((toSSet.obj X).chainComplex R).homologyπ (q + 1) z :=
    (ConcreteCategory.congr_hom (homologyπ_naturality f (q + 1)) zY).trans
      (congrArg (fun t => ((toSSet.obj X).chainComplex R).homologyπ (q + 1) t) hzY)
  refine ⟨zi, hzi, ?_⟩
  rw [← hmap, ← ModuleCat.comp_apply, TopCat.homologyMap_ι_comp_mayerVietorisδ R hU hV hUV (q + 1) q rfl]
  exact hδ

end TopComb
