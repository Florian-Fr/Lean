module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.Algebra.Homology.Split

/-!
# Coboundary descent for trivial coefficients

A chain map surjective on homology after taking coinvariants reflects coboundaries of
cocycles with trivial field coefficients.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

namespace TopComb.Volovikov

private theorem exists_coboundary_of_pullback_coboundary_module (k : Type) [Field k]
    {P C : ChainComplex (ModuleCat.{0} k) ℕ} (r : C ⟶ P) (n : ℕ)
    (hr : Epi (homologyMap r (n + 1))) (a : P.X (n + 1) ⟶ ModuleCat.of k k)
    (ha : P.d (n + 2) (n + 1) ≫ a = 0)
    (hb : ∃ b : C.X n ⟶ ModuleCat.of k k, r.f (n + 1) ≫ a = C.d (n + 1) n ≫ b) :
    ∃ b : P.X n ⟶ ModuleCat.of k k, a = P.d (n + 1) n ≫ b := by
  let S := P.sc (n + 1)
  have hs : S.toCycles ≫ S.iCycles ≫ a = 0 := by
    rw [← Category.assoc, ShortComplex.toCycles_i]
    change P.d ((ComplexShape.down ℕ).prev (n + 1)) (n + 1) ≫ a = 0
    rw [ChainComplex.prev]
    exact ha
  let v := S.descHomology (S.iCycles ≫ a) hs
  have hv : P.homologyπ (n + 1) ≫ v = P.iCycles (n + 1) ≫ a :=
    S.π_descHomology _ _
  obtain ⟨b, hb⟩ := hb
  have hrv : homologyMap r (n + 1) ≫ v = 0 := by
    rw [← cancel_epi (C.homologyπ (n + 1)), homologyπ_naturality_assoc, hv,
      cyclesMap_i_assoc, hb, ← Category.assoc, iCycles_d, zero_comp, comp_zero]
  have hv0 : v = 0 := (cancel_epi (homologyMap r (n + 1))).mp (by simpa using hrv)
  have hi : P.iCycles (n + 1) ≫ a = 0 := by rw [← hv, hv0, comp_zero]
  let a' := cokernel.desc (P.iCycles (n + 1)) a hi
  let d := cokernel.desc (P.iCycles (n + 1)) (P.d (n + 1) n) (P.iCycles_d _ _)
  have : Mono d :=
    (ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk (P.iCycles (n + 1)) (P.d (n + 1) n) (P.iCycles_d _ _))
      (P.cyclesIsKernel (n + 1) n (ChainComplex.next_nat_succ n))).mono_cokernelDesc
  let : Module.Injective k k := Module.injective_of_isSemisimpleRing k k
  let : Injective (ModuleCat.of k k) := Module.injective_object_of_injective_module k k
  refine ⟨Injective.factorThru a' d, ?_⟩
  calc
    a = cokernel.π (P.iCycles (n + 1)) ≫ a' := (cokernel.π_desc _ _ _).symm
    _ = cokernel.π (P.iCycles (n + 1)) ≫ d ≫ Injective.factorThru a' d := by
      rw [Injective.comp_factorThru]
    _ = P.d (n + 1) n ≫ Injective.factorThru a' d := by
      simp only [d, ← Category.assoc, cokernel.π_desc]

private abbrev trivialCoinvariants (k G : Type) [CommRing k] [Group G] :=
  (Rep.coinvariantsTensor k G).obj (Rep.trivial k G k)

private def trivialCoinvariantsAdjunction (k G : Type) [CommRing k] [Group G] :
    trivialCoinvariants k G ⊣ Rep.trivialFunctor k G :=
  (Rep.coinvariantsAdjunction k G).ofNatIsoLeft
    ((Functor.isoWhiskerRight (leftUnitorNatIso (Rep.{0} k G)) (Rep.coinvariantsFunctor k G)) ≪≫
      Functor.leftUnitor (Rep.coinvariantsFunctor k G)).symm

/-- A cocycle with trivial field coefficients is a coboundary if its pullback is a coboundary
along a map inducing an epimorphism on homology of the coinvariant complexes in that degree. -/
theorem exists_coboundary_of_pullback_coboundary (k G : Type) [Field k] [Group G]
    {P C : ChainComplex (Rep.{0} k G) ℕ} (r : C ⟶ P) (n : ℕ)
    (hr : Epi (homologyMap ((Functor.mapHomologicalComplex
      ((Rep.coinvariantsTensor k G).obj (Rep.trivial k G k)) (ComplexShape.down ℕ)).map r)
      (n + 1)))
    (a : P.X (n + 1) ⟶ Rep.trivial k G k) (ha : P.d (n + 2) (n + 1) ≫ a = 0)
    (hb : ∃ b : C.X n ⟶ Rep.trivial k G k, r.f (n + 1) ≫ a = C.d (n + 1) n ≫ b) :
    ∃ b : P.X n ⟶ Rep.trivial k G k, a = P.d (n + 1) n ≫ b := by
  let T := trivialCoinvariants k G
  let F := T.mapHomologicalComplex (ComplexShape.down ℕ)
  let A := trivialCoinvariantsAdjunction k G
  let desc {V : Rep.{0} k G} (f : V ⟶ Rep.trivial k G k) :=
    (A.homEquiv V (ModuleCat.of k k)).symm f
  have hcomp {V W : Rep.{0} k G} (f : V ⟶ W) (g : W ⟶ Rep.trivial k G k) :
      desc (f ≫ g) = T.map f ≫ desc g :=
    A.homEquiv_naturality_left_symm (Y := ModuleCat.of k k) f g
  have hzero {V : Rep.{0} k G} : desc (0 : V ⟶ Rep.trivial k G k) = 0 :=
    A.homAddEquiv_symm_zero V (ModuleCat.of k k)
  have ha' : (F.obj P).d (n + 2) (n + 1) ≫ desc a = 0 := by
    change T.map (P.d (n + 2) (n + 1)) ≫ desc a = 0
    rw [← hcomp, ha, hzero]
  obtain ⟨b, hb⟩ := hb
  have hb' : (F.map r).f (n + 1) ≫ desc a = (F.obj C).d (n + 1) n ≫ desc b := by
    change T.map (r.f (n + 1)) ≫ desc a = T.map (C.d (n + 1) n) ≫ desc b
    rw [← hcomp, ← hcomp, hb]
  obtain ⟨b', hb'⟩ := exists_coboundary_of_pullback_coboundary_module k (F.map r) n hr
    (desc a) ha' ⟨desc b, hb'⟩
  change desc a = T.map (P.d (n + 1) n) ≫ b' at hb'
  refine ⟨(A.homEquiv _ (ModuleCat.of k k)) b', ?_⟩
  apply (A.homEquiv _ (ModuleCat.of k k)).symm.injective
  change desc a = desc (P.d (n + 1) n ≫ (A.homEquiv _ (ModuleCat.of k k)) b')
  rw [hcomp]
  simpa only [desc, Equiv.symm_apply_apply] using hb'

end TopComb.Volovikov
