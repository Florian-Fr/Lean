module

public import TopComb.AlgebraicHelly.ShatterLinearBicomplexNatural
public import TopComb.AlgebraicHelly.ShatterColumnEvaluation

/-! # Support cohomology and products

A cochain restriction diagram determines a cochain complex on
each support. Cohomology of a product of complexes is identified by
coordinate evaluation when the termwise evaluations are bijective.
-/

@[expose] public section
noncomputable section
open CategoryTheory Module HomologicalComplex
open TopComb.Leray.ShatterKoszul

universe u v w z

namespace TopComb.AlgebraicHelly

variable {F : Type v} [Field F]

section ProductHomology

variable {I : Type u} {K : CochainComplex (ModuleCat.{w} F) ℤ}
    {L : I → CochainComplex (ModuleCat.{w} F) ℤ} (α : ∀ i, K ⟶ L i)

/-- Joint coordinate evaluation on cohomology classes. -/
def shatterHomologyProductMap (q : ℤ) :
    K.homology q →ₗ[F] (∀ i, (L i).homology q) where
  toFun x i := homologyMap (α i) q x
  map_add' x y := by funext i; exact map_add (homologyMap (α i) q).hom x y
  map_smul' a x := by funext i; exact map_smul (homologyMap (α i) q).hom a x

/-- If the joint evaluations are bijective on all cochain groups,
they are bijective on cohomology. The proof lifts individual cycles
and individual boundary witnesses. -/
theorem shatterHomologyProductMap_bijective
    (he : ∀ q, Function.Bijective (fun x : K.X q => fun i => (α i).f q x)) (q : ℤ) :
    Function.Bijective (shatterHomologyProductMap α q) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply le_bot_iff.mp
    intro x hx
    obtain ⟨z,rfl⟩ := K.moduleCat_homologyπ_surjective q x
    have hz (i : I) : (L i).homologyπ q (cyclesMap (α i) q z) = 0 := by
      have hh := congrFun (show shatterHomologyProductMap α q (K.homologyπ q z) = 0 from hx) i
      exact (ConcreteCategory.congr_hom (homologyπ_naturality (α i) q) z).symm.trans hh
    have hp : (ComplexShape.up ℤ).prev q = q-1 := by simp
    have hb (i : I) : ∃ y : (L i).X (q-1), (L i).d (q-1) q y =
        (α i).f q (K.iCycles q z) := by
      obtain ⟨y,hy⟩ := ((L i).moduleCat_homologyπ_eq_zero_iff hp _).mp (hz i)
      have hh := congrArg ((L i).iCycles q) hy
      rw [moduleCat_iCycles_toCycles_apply,moduleCat_iCycles_cyclesMap_apply] at hh
      exact ⟨y,hh⟩
    choose y hy using hb
    obtain ⟨a,ha⟩ := (he (q-1)).2 y
    have hbound : K.d (q-1) q a = K.iCycles q z := by
      apply (he q).1
      funext i
      change (α i).f q (K.d (q-1) q a) = (α i).f q (K.iCycles q z)
      have ha' : (α i).f (q-1) a = y i := congrFun ha i
      rw [← Hom.comm_apply,ha',hy i]
    exact (K.moduleCat_homologyπ_eq_zero_iff hp z).mpr
      ⟨a,K.moduleCat_iCycles_injective q (by rw [moduleCat_iCycles_toCycles_apply,hbound])⟩
  · intro h
    have hn : (ComplexShape.up ℤ).next q = q+1 := by simp
    choose x hx hclass using fun i => (L i).exists_homologyπ_moduleCatCyclesMk_eq (q+1) hn (h i)
    obtain ⟨z,hz⟩ := (he q).2 x
    have hcycle : K.d q (q+1) z = 0 := by
      apply (he (q+1)).1
      funext i
      change (α i).f (q+1) (K.d q (q+1) z) = (α i).f (q+1) 0
      have hz' : (α i).f q z = x i := congrFun hz i
      rw [← Hom.comm_apply,hz',hx i,map_zero]
    refine ⟨K.homologyπ q (K.moduleCatCyclesMk z (q+1) hn hcycle),?_⟩
    funext i
    change homologyMap (α i) q (K.homologyπ q (K.moduleCatCyclesMk z (q+1) hn hcycle)) = h i
    rw [← hclass i]
    rw [← ModuleCat.comp_apply,homologyπ_naturality,ModuleCat.comp_apply]
    congr 1
    apply (L i).moduleCat_iCycles_injective q
    rw [moduleCat_iCycles_cyclesMap_apply,iCycles_moduleCatCyclesMk,iCycles_moduleCatCyclesMk]
    exact congrFun hz i

/-- Exact cohomology-product equivalence, with the evaluation maps. -/
def shatterHomologyProductEquiv
    (he : ∀ q, Function.Bijective (fun x : K.X q => fun i => (α i).f q x)) (q : ℤ) :
    K.homology q ≃ₗ[F] (∀ i, (L i).homology q) :=
  LinearEquiv.ofBijective (shatterHomologyProductMap α q) (shatterHomologyProductMap_bijective α he q)

end ProductHomology

namespace ShatterRestrictionCochains

variable {ι : Type u} (C : ShatterRestrictionCochains.{u,v,w} ι F)

/-- The cochain complex of the restriction diagram on a fixed support. -/
def supportComplex (S : Finset ι) : CochainComplex (ModuleCat.{w} F) ℤ where
  X q := (C.D q).V S
  d n m := if hn : n=m-1 then (by subst n; exact ModuleCat.ofHom ((C.d m).app S)) else 0
  shape n m hn := by
    have h : ¬ n=m-1 := fun he => hn (by change n+1=m; omega)
    simp [h]
  d_comp_d' n m k hn hm := by
    have hm' : m=k-1 := by change m+1=k at hm; omega
    have hn' : n=k-1-1 := by change n+1=m at hn; omega
    clear hn hm
    subst m
    subst n
    simp only
    apply ModuleCat.hom_ext
    change ((C.d k).app S).comp ((C.d (k-1)).app S) = 0
    exact congrArg (fun z : RestrictionDiagram.Hom (C.D (k-1-1)) (C.D k) => z.app S) (C.dsq k)

@[simp] theorem supportComplex_d_prev (S : Finset ι) (q : ℤ) :
    (C.supportComplex S).d (q-1) q = ModuleCat.ofHom ((C.d q).app S) := by
  simp [supportComplex]

/-- Restriction maps are cochain maps on the support complexes. -/
def supportRestriction {S T : Finset ι} (h : S ⊆ T) : C.supportComplex S ⟶ C.supportComplex T where
  f q := ModuleCat.ofHom ((C.D q).res h)
  comm' n m hn := by
    have he : n=m-1 := by change n+1=m at hn; omega
    subst n
    rw [supportComplex_d_prev,supportComplex_d_prev]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (C.d m).naturality h x

variable {C}

/-- Stage maps are cochain maps of support complexes. -/
def Hom.supportMap {C' : ShatterRestrictionCochains.{u,v,w} ι F} (f : Hom C C')
    (S : Finset ι) : C.supportComplex S ⟶ C'.supportComplex S where
  f q := ModuleCat.ofHom ((f.app q).app S)
  comm' n m hn := by
    have he : n=m-1 := by change n+1=m at hn; omega
    subst n
    rw [supportComplex_d_prev,supportComplex_d_prev]
    apply ModuleCat.hom_ext
    exact (congrArg (fun g : RestrictionDiagram.Hom _ _ => g.app S) (f.comm m)).symm

end ShatterRestrictionCochains

end TopComb.AlgebraicHelly
