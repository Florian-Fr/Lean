module

public import TopComb.DavisComplex.EquivariantHomology
public import TopComb.Smith.Cochains
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible

/-!
# Cochains with finite support and cohomology with coefficients in the group ring

Let a group `G` act on a set `X` with finite stabilizers and finitely many orbits. A linear
equivariant map from the permutation module of `X` to the group ring is the same as a function on
`X` with finite support: to `F` belongs the function that sends `x` to the coefficient of `1` in
`F x`. So the cochains with coefficients in the group ring of a complex with a cofinite action are
the cochains with finite support.

* `TopComb.DavisComplex.finsuppEquivHom`: this bijection.
* `TopComb.DavisComplex.nonempty_homologyIso_directSum`: the homology of a direct sum of complexes
  of modules is the direct sum of the homologies.
* `TopComb.DavisComplex.nonempty_groupCohomologyIso_directSum`: **a decomposition of the cochains
  with finite support as a direct sum gives a decomposition of the cohomology of `G` with
  coefficients in the group ring.**

## References

* K. S. Brown, *Cohomology of groups*, Springer, 1982.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti AbstractSimplicialComplex TopComb.Smith
open Finsupp Representation DirectSum

universe u

namespace TopComb.DavisComplex

/-! ### Homology of direct sums -/

/-- **The homology of a direct sum.** If a family of maps of complexes of modules presents a complex
as the direct sum in every degree, then its homology is the direct sum of the homologies. -/
theorem nonempty_homologyIso_directSum {R : Type u} [Ring R] {κ : Type*} {c : ComplexShape κ}
    {I : Type u} [DecidableEq I] (C : I → HomologicalComplex (ModuleCat.{u} R) c)
    (X : HomologicalComplex (ModuleCat.{u} R) c) (φ : ∀ i, C i ⟶ X)
    (h : ∀ n, Function.Bijective
      (DirectSum.toModule R I (X.X n) fun i => ((φ i).f n).hom)) (n : κ) :
    Nonempty (X.homology n ≅ ModuleCat.of R (⨁ i, (C i).homology n)) := by
  have hc : IsColimit (Cofan.mk X φ) := by
    refine HomologicalComplex.isColimitOfEval _ _ fun m => ?_
    refine (isColimitMapCoconeCofanMkEquiv (HomologicalComplex.eval _ c m) C φ).symm ?_
    refine (ModuleCat.coproductCoconeIsColimit fun i => (C i).X m).ofIsoColimit
      (Cofan.ext (LinearEquiv.ofBijective _ (h m)).toModuleIso fun i => ?_)
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact DirectSum.toModule_lof
      (R := R) (M := fun i => (C i).X m) (φ := fun i => ((φ i).f m).hom) i x
  have h₁ : PreservesColimitsOfShape (Discrete I)
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) c n) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete I)
      (HomologicalComplex.shortComplexFunctor _ c n ⋙ ShortComplex.homologyFunctor _))
  have h₂ := isColimitMapCoconeCofanMkEquiv
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) c n) C φ (isColimitOfPreserves _ hc)
  exact ⟨h₂.coconePointUniqueUpToIso
    (ModuleCat.coproductCoconeIsColimit fun i => (C i).homology n)⟩

theorem bijective_toModule_comp {R : Type*} [Ring R] {I : Type*} [DecidableEq I] {C : I → Type*}
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] {N N' : Type*} [AddCommGroup N]
    [AddCommGroup N'] [Module R N] [Module R N'] (f : ∀ i, C i →ₗ[R] N) (E : N ≃ₗ[R] N')
    (h : Function.Bijective (DirectSum.toModule R I N f)) :
    Function.Bijective (DirectSum.toModule R I N' fun i => E.toLinearMap ∘ₗ f i) := by
  have h₁ : DirectSum.toModule R I N' (fun i => E.toLinearMap ∘ₗ f i) =
      E.toLinearMap ∘ₗ DirectSum.toModule R I N f :=
    DirectSum.linearMap_ext R fun i => LinearMap.ext fun x => by simp [DirectSum.toModule_lof]
  rw [h₁]
  exact E.bijective.comp h

/-! ### Functions with finite support -/

section Permutation

variable {k G X : Type u} [CommRing k] [Group G] [MulAction G X]

variable (k X) in
/-- The element of the group ring that belongs to a point `x` and a function `φ` with finite
support: the coefficient of `g` is `φ (g⁻¹ x)`. -/
def translates (hX : ∀ x : X, Finite (MulAction.stabilizer G x)) (x : X) :
    (X →₀ k) →ₗ[k] MonoidAlgebra k G where
  toFun φ := (MonoidAlgebra.coeffLinearEquiv k).symm <| Finsupp.ofSupportFinite
    (fun g : G => φ (g⁻¹ • x)) <| by
      have h : ∀ y : X, {g : G | g⁻¹ • x = y}.Finite := fun y => by
        rcases Set.eq_empty_or_nonempty {g : G | g⁻¹ • x = y} with h | ⟨g₀, h₀⟩
        · rw [h]
          exact Set.finite_empty
        · have := hX x
          refine ((Set.toFinite (MulAction.stabilizer G x : Set G)).image (· * g₀)).subset
            fun g hg => ⟨g * g₀⁻¹, ?_, by simp⟩
          have h₁ : g₀⁻¹ • x = g⁻¹ • x := h₀.trans hg.symm
          change (g * g₀⁻¹) • x = x
          rw [mul_smul, h₁, smul_inv_smul]
      refine (φ.support.finite_toSet.biUnion fun y _ => h y).subset fun g hg => ?_
      exact Set.mem_biUnion (Finsupp.mem_support_iff.mpr hg) rfl
  map_add' φ ψ := by
    rw [← map_add]
    exact congrArg _ (Finsupp.ext fun _ => rfl)
  map_smul' r φ := by
    rw [RingHom.id_apply, ← map_smul]
    exact congrArg _ (Finsupp.ext fun _ => rfl)

@[simp]
theorem coeff_translates (hX : ∀ x : X, Finite (MulAction.stabilizer G x)) (x : X) (φ : X →₀ k)
    (g : G) : (translates k X hX x φ).coeff g = φ (g⁻¹ • x) := rfl

variable (k G) in
/-- The coefficient of `1`. -/
def coeffOne : MonoidAlgebra k G →ₗ[k] k :=
  Finsupp.lapply 1 ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

/-- An equivariant map to the group ring is determined by the coefficients of `1`. -/
theorem hom_ext_coeff_one {A : Rep.{u} k G} {F F' : A ⟶ Rep.leftRegular k G}
    (h : ∀ x : A, (F.hom x).coeff 1 = (F'.hom x).coeff 1) : F = F' := by
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun x => ?_
  have key (F : A ⟶ Rep.leftRegular k G) (g : G) :
      (F.hom x).coeff g = (F.hom (A.ρ g⁻¹ x)).coeff 1 := by
    rw [Rep.hom_comm_apply]
    exact ((coeff_ofMulAction ..).trans (by simp)).symm
  refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  exact (key F g).trans ((h _).trans (key F' g).symm)

variable (ρ : Representation k G (X →₀ k)) (hρ : ∀ g x r, ρ g (single x r) = single (g • x) r)
  (hX : ∀ x : X, Finite (MulAction.stabilizer G x))

/-- The equivariant map to the group ring that belongs to a function with finite support. -/
def homOfFinsupp (φ : X →₀ k) : Rep.of ρ ⟶ Rep.leftRegular k G :=
  Rep.ofHom ⟨Finsupp.linearCombination k fun x => translates k X hX x φ, fun g =>
    lhom_ext fun x r => by
      simp only [LinearMap.comp_apply, hρ, linearCombination_single, map_smul]
      congr 1
      refine MonoidAlgebra.ext (Finsupp.ext fun h => ?_)
      rw [coeff_ofMulAction, coeff_translates, coeff_translates]
      simp [mul_smul]⟩

theorem homOfFinsupp_single (φ : X →₀ k) (x : X) :
    (homOfFinsupp ρ hρ hX φ).hom (single x 1) = translates k X hX x φ := by
  change linearCombination k (fun x => translates k X hX x φ) (single x 1) = _
  rw [linearCombination_single, one_smul]

/-- Two linear functionals on a free module that agree on the basis agree. -/
theorem functional_ext {f g : (X →₀ k) →ₗ[k] k} (h : ∀ x, f (single x 1) = g (single x 1)) :
    f = g := lhom_ext fun x r => by
  have h₁ : single x r = r • single x (1 : k) := by simp
  rw [h₁, map_smul, map_smul, h]

/-- The coefficients of `1` of the map that belongs to a function. -/
theorem coeffOne_homOfFinsupp (φ : X →₀ k) (x : X →₀ k) :
    ((homOfFinsupp ρ hρ hX φ).hom x).coeff 1 = Finsupp.linearCombination k φ x := by
  refine LinearMap.congr_fun (f := coeffOne k G ∘ₗ (homOfFinsupp ρ hρ hX φ).hom.toLinearMap)
    (functional_ext fun x => ?_) x
  change ((homOfFinsupp ρ hρ hX φ).hom (single x 1)).coeff 1 = _
  rw [homOfFinsupp_single, coeff_translates, inv_one, one_smul, linearCombination_single, one_smul]

/-- **Equivariant maps to the group ring are functions with finite support**, for the permutation
module of a set with finite stabilizers and finitely many orbits. -/
def finsuppEquivHom [Finite (MulAction.orbitRel.Quotient G X)] :
    (X →₀ k) ≃ₗ[k] (Rep.of ρ ⟶ Rep.leftRegular k G) where
  toFun := homOfFinsupp ρ hρ hX
  map_add' φ ψ := hom_ext_coeff_one fun x => by
    refine (coeffOne_homOfFinsupp ..).trans (Eq.trans ?_ (congrArg₂ (· + ·)
      (coeffOne_homOfFinsupp ρ hρ hX φ x) (coeffOne_homOfFinsupp ρ hρ hX ψ x)).symm)
    simp [linearCombination_apply, Finsupp.sum, mul_add, Finset.sum_add_distrib]
  map_smul' a φ := hom_ext_coeff_one fun x => by
    refine (coeffOne_homOfFinsupp ..).trans (Eq.trans ?_ (congrArg (a * ·)
      (coeffOne_homOfFinsupp ρ hρ hX φ x)).symm)
    simp [linearCombination_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
  invFun F := Finsupp.ofSupportFinite (fun x => (F.hom (single x 1)).coeff 1) <| by
    have key (g : G) (x : X) :
        (F.hom (single (g • x) 1)).coeff 1 = (F.hom (single x 1)).coeff g⁻¹ := by
      have h : F.hom ((Rep.of ρ).ρ g (single x 1)) = (Rep.leftRegular k G).ρ g
        (F.hom (single x 1)) := Rep.hom_comm_apply ..
      rw [show (Rep.of ρ).ρ g (single x 1) = single (g • x) 1 from hρ g x 1] at h
      rw [h]
      exact (coeff_ofMulAction ..).trans (by simp)
    let q (a : MulAction.orbitRel.Quotient G X) : X := a.out
    refine (Set.finite_iUnion fun a => ((F.hom (single (q a) 1)).coeff.support.finite_toSet.image
      fun g => g⁻¹ • q a)).subset fun x hx => ?_
    obtain ⟨g, hg⟩ : ∃ g : G, g • q (Quotient.mk _ x) = x :=
      (MulAction.orbitRel G X).symm (Quotient.mk_out (s := MulAction.orbitRel G X) x)
    refine Set.mem_iUnion.mpr ⟨Quotient.mk _ x, g⁻¹, ?_, (congrArg (· • _) (inv_inv g)).trans hg⟩
    rw [Finset.mem_coe, Finsupp.mem_support_iff, ← key, hg]
    exact hx
  left_inv φ := Finsupp.ext fun x => by
    change ((homOfFinsupp ρ hρ hX φ).hom (single x 1)).coeff 1 = φ x
    rw [homOfFinsupp_single, coeff_translates, inv_one, one_smul]
  right_inv F := hom_ext_coeff_one fun x => by
    refine (coeffOne_homOfFinsupp ..).trans ?_
    refine LinearMap.congr_fun (g := coeffOne k G ∘ₗ F.hom.toLinearMap)
      (functional_ext fun x => ?_) x
    rw [linearCombination_single, one_smul]
    rfl

end Permutation

/-! ### Cochains -/

section Cochains

variable {k X M : Type u} [CommRing k] [AddCommGroup M] [Module k M]

/-- The composition of a linear functional with a linear map that vanishes on almost all elements of
the basis, as a function with finite support. -/
def pullbackFinsupp (e : (X →₀ k) →ₗ[k] M) (he : {x | e (single x 1) ≠ 0}.Finite) :
    (M →ₗ[k] k) →ₗ[k] (X →₀ k) where
  toFun f := Finsupp.ofSupportFinite (fun x => f (e (single x 1))) <| he.subset fun x hx h =>
    hx (by change f (e (single x 1)) = 0; rw [h, map_zero])
  map_add' _ _ := Finsupp.ext fun _ => rfl
  map_smul' _ _ := Finsupp.ext fun _ => rfl

@[simp]
theorem pullbackFinsupp_apply (e : (X →₀ k) →ₗ[k] M) (he : {x | e (single x 1) ≠ 0}.Finite)
    (f : M →ₗ[k] k) (x : X) : pullbackFinsupp e he f x = f (e (single x 1)) := rfl

theorem linearCombination_pullbackFinsupp (e : (X →₀ k) →ₗ[k] M)
    (he : {x | e (single x 1) ≠ 0}.Finite) (f : M →ₗ[k] k) :
    Finsupp.linearCombination k (pullbackFinsupp e he f) = f ∘ₗ e := lhom_ext fun x r => by
  have h₁ : single x r = r • single x (1 : k) := by simp
  rw [linearCombination_single, pullbackFinsupp_apply, LinearMap.comp_apply, h₁, map_smul,
    map_smul]

variable {V : Type u} [LinearOrder V] {K : AbstractSimplicialComplex V} {G : Type u} [Group G]
  [MulAction G V] [IsRegularAction K G] [LinearOrder (MulAction.orbitRel.Quotient G V)]
  [IsOrbitOrder G V]

/-- A map from the chains of `K` that vanishes on almost all simplices in every degree sends
functionals to equivariant cochains with coefficients in the group ring. -/
def groupRingCochainMap (hst : ∀ (n : ℕ) (c : RelCell K ⊥ n), Finite (MulAction.stabilizer G c))
    [∀ n, Finite (MulAction.orbitRel.Quotient G (RelCell K ⊥ n))]
    {Y : ChainComplex (ModuleCat.{u} k) ℕ} (e : relChainComplex K ⊥ k ⟶ Y)
    (he : ∀ n, {c : RelCell K ⊥ n | (e.f n).hom (single c 1) ≠ 0}.Finite) :
    Y.linearYonedaObj k (ModuleCat.of k k) ⟶
      (chainComplexRep K G k).linearYonedaObj k (Rep.leftRegular k G) where
  f n := ModuleCat.ofHom <| (finsuppEquivHom (chainRep (K := K) (L := ⊥) (G := G) k n)
    (fun g c r => chainRep_single k IsRegularAction.conditionA' g c r) (hst n)).toLinearMap ∘ₗ
      pullbackFinsupp (e.f n).hom (he n) ∘ₗ (ModuleCat.homLinearEquiv (S := k)).toLinearMap
  comm' := by
    rintro n _ rfl
    refine ModuleCat.hom_ext (LinearMap.ext fun f => hom_ext_coeff_one fun x => ?_)
    have h₁ (m : ℕ) (f : Y.X m ⟶ ModuleCat.of k k) (x : RelChain K ⊥ k m) :
        ((homOfFinsupp (chainRep (K := K) (L := ⊥) (G := G) k m)
          (fun g c r => chainRep_single k IsRegularAction.conditionA' g c r) (hst m)
            (pullbackFinsupp (e.f m).hom (he m) f.hom)).hom x).coeff 1 = f.hom ((e.f m).hom x) :=
      (coeffOne_homOfFinsupp ..).trans
        (LinearMap.congr_fun (linearCombination_pullbackFinsupp _ _ _) x)
    have h₂ := congr(($(chainComplexRep_d K G k n)).hom x)
    have h₃ := congr(($(e.comm (n + 1) n)).hom x)
    rw [relChainComplex_d] at h₃
    refine Eq.trans ?_ ((h₁ n f (RelChain.boundary k n x)).trans
      ((congrArg f.hom h₃.symm).trans (h₁ (n + 1) (Y.d (n + 1) n ≫ f) x).symm))
    exact congrArg (fun y => MonoidAlgebra.coeff (Rep.Hom.hom (homOfFinsupp _ _ _ _) y) 1) h₂

/-- **Cohomology with coefficients in the group ring.** Let `G` act regularly on an acyclic complex
`K` with finitely many orbits of simplices, and let the orders of the stabilizers be finite and
invertible in `k`. If a family of maps from the chains of `K` to complexes `Y i`, which vanish on
almost all simplices in every degree, presents the functions with finite support on the simplices as
the direct sum of the duals of the `Y i`, then the cohomology of `G` with coefficients in the group
ring is the direct sum of the cohomologies of the `Y i`. -/
theorem nonempty_groupCohomologyIso_directSum (h : IsAcyclic K k)
    (hst : ∀ v : V, Finite (MulAction.stabilizer G v) ∧
      IsUnit (Nat.card (MulAction.stabilizer G v) : k))
    [∀ n, Finite (MulAction.orbitRel.Quotient G (RelCell K ⊥ n))]
    {I : Type u} [DecidableEq I] (Y : I → ChainComplex (ModuleCat.{u} k) ℕ)
    (e : ∀ i, relChainComplex K ⊥ k ⟶ Y i)
    (he : ∀ i n, {c : RelCell K ⊥ n | ((e i).f n).hom (single c 1) ≠ 0}.Finite)
    (hbij : ∀ n, Function.Bijective (DirectSum.toModule k I (RelCell K ⊥ n →₀ k) fun i =>
      pullbackFinsupp ((e i).f n).hom (he i n) ∘ₗ
        (ModuleCat.homLinearEquiv (S := k) (N := ModuleCat.of k k)).toLinearMap)) (n : ℕ) :
    Nonempty (groupCohomology (Rep.leftRegular k G) n ≅
      ModuleCat.of k (⨁ i, ((Y i).linearYonedaObj k (ModuleCat.of k k)).homology n)) := by
  have hst' (n : ℕ) (c : RelCell K ⊥ n) := (finite_stabilizer_cell hst c).1
  obtain ⟨e'⟩ := nonempty_homologyIso_directSum _ _
    (fun i => groupRingCochainMap hst' (e i) (he i)) (fun m => by
      let E := finsuppEquivHom (chainRep (K := K) (L := ⊥) (G := G) k m)
        (fun g c r => chainRep_single k IsRegularAction.conditionA' g c r) (hst' m)
      exact bijective_toModule_comp _ E (hbij m)) n
  exact ⟨groupCohomologyIso _ n (chainResolution G k h hst) ≪≫ e'⟩

end Cochains

end TopComb.DavisComplex
