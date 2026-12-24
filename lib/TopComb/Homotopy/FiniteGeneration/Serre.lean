module

public import TopComb.Homotopy.FiniteGeneration.WhiteheadTower
public import TopComb.Homotopy.FiniteGeneration.FiberResolution
public import Mathlib.GroupTheory.PGroup
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Flat.Basic
import TopComb.Homotopy.FiniteGeneration.EilenbergMacLane
import TopComb.Homotopy.RationalHurewicz
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients

/-!
# Homotopy groups of simply connected spaces are finitely generated

**Theorem** (Serre). Let `Y` be a simply connected space whose integral homology groups `H_i(Y)`
are finitely generated for `i ≤ N`. Then the homotopy groups `π_i(Y)`, `i ≤ N`, are finitely
generated (`TopComb.fg_homotopyGroup_of_forall_finite_homology`).

If moreover every element of `H_i(Y)`, `0 < i ≤ N`, is killed by a power of the prime number `p`,
then the groups `π_i(Y)`, `i ≤ N`, are finite `p`-groups
(`TopComb.finite_homotopyGroup_of_forall_isPrimary_homology`).
-/

@[expose] public section

open CategoryTheory Limits AlgebraicTopology HomologicalComplex TauCeti MonoidalCategory
open scoped Topology.Homotopy Topology

namespace TopComb

/-- For an abelian group with two structures of a `ℤ`-module, which are equal, finite generation
does not depend on the structure. -/
theorem moduleFinite_int_iff_fg {A : Type*} [AddCommGroup A] (m : Module ℤ A) :
    @Module.Finite ℤ A _ _ m ↔ AddGroup.FG A := by
  rw [Subsingleton.elim m (AddCommGroup.toIntModule A)]
  exact Module.Finite.iff_addGroup_fg

/-- The integral homology of `X` is finitely generated in degrees at most `N`. -/
def FiniteHomology (N : ℕ) (X : TopCat.{0}) : Prop :=
  ∀ i ≤ N, Module.Finite ℤ (((singularChains ℤ).obj X).homology i)

theorem fg_homotopyGroup_of_connected {N : ℕ} (Z : TopCat.{0}) [PathConnectedSpace Z] (z : Z)
    (n : ℕ) (hn : n + 2 ≤ N) (hZ : ∀ k, k ≠ 0 → k < n + 2 → Subsingleton (π_ k Z z))
    (h : FiniteHomology N Z) : Group.FG (π_ (n + 2) Z z) := by
  have hZ' (k : ℕ) (hk : k < n + 2) : Subsingleton (HomotopyGroup (Fin k) Z z) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero z).1 inferInstance
    · exact hZ k hk0 hk
  have h₁ : AddGroup.FG (((singularChains ℤ).obj Z).homology (n + 2)) :=
    (moduleFinite_int_iff_fg _).1 (h _ hn)
  let e := HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv hZ'
  have h₂ : AddGroup.FG (Additive (π_ (n + 2) Z z)) :=
    AddGroup.fg_of_surjective (f := e.symm.toAddMonoidHom) e.symm.surjective
  exact GroupFG.iff_add_fg.2 h₂

theorem finiteHomology_cover {N : ℕ} (X : TopCat.{0}) [T2Space X] [PathConnectedSpace X] (x : X)
    (n : ℕ) (hX : ∀ k, k ≠ 0 → k < n + 2 → Subsingleton (π_ k X x))
    (h : FiniteHomology N X) (hπ : Group.FG (π_ (n + 2) X x)) :
    FiniteHomology N (nConnectedCover (n + 2) X x) := by
  have hK := (isEilenbergMacLaneSpace_killHomotopyGroups (n + 2) X x hX).of_mulEquiv
    (MulEquiv.multiplicativeAdditive _).symm
  have hL := hK.loopSpace
  have := hK.pathConnectedSpace
  have := hL.pathConnectedSpace
  have : AddGroup.FG (Additive (π_ (n + 2) X x)) := GroupFG.iff_add_fg.1 hπ
  intro i hi
  have : PathConnectedSpace (MappingPathFiber (killHomotopyGroupsIncl (n + 2 + 1) X x).hom
    (killHomotopyGroupsIncl (n + 2 + 1) X x x)) := pathConnectedSpace_nConnectedCover (n + 2) X x
  exact finite_homology_pathFiber_of_base (killHomotopyGroupsIncl (n + 2 + 1) X x).hom
    (killHomotopyGroupsIncl (n + 2 + 1) X x x) ℤ (fun j hj ↦ h j (hj.trans hi))
      fun j _ ↦ IsEilenbergMacLaneSpace.finite_homology_of_fg ℤ n hL j

theorem finiteHomology_whiteheadInduction (N : ℕ) :
    WhiteheadInduction (FiniteHomology N) (fun G _ ↦ Group.FG G) N where
  congr e h := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  of_weakEquiv f hf h i hi := by
    have : IsIso (homologyMap ((singularChains ℤ).map f) i) :=
      hf.isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) i
    exact @Module.Finite.equiv _ _ _ _ _ _ _ _ (h i hi) (asIso (homologyMap
      ((singularChains ℤ).map f) i)).toLinearEquiv.symm
  first := fg_homotopyGroup_of_connected
  cover X _ _ x n _ hX h hπ := finiteHomology_cover X x n hX h hπ

/-- **Serre's theorem on finitely generated homotopy groups.** Let `Y` be a simply connected space
whose integral homology groups `H_i(Y)` are finitely generated for `i ≤ N`. Then the homotopy groups
`π_i(Y)`, `1 ≤ i ≤ N`, are finitely generated. -/
theorem fg_homotopyGroup_of_forall_finite_homology {Y : Type} [TopologicalSpace Y]
    [SimplyConnectedSpace Y] {N : ℕ}
    (hY : ∀ i ≤ N, Module.Finite ℤ (((singularChains ℤ).obj (TopCat.of Y)).homology i))
    (y : Y) (n : ℕ) (hn : n + 1 ≤ N) : Group.FG (π_ (n + 1) Y y) := by
  rcases n with _ | n
  · have : Subsingleton (π_ 1 Y y) :=
      HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton
    infer_instance
  · exact (finiteHomology_whiteheadInduction N).homotopyGroup Y y hY n hn

/-! ### Primary homology -/

/-- For a flat commutative ring `k`, `H_n(X; k) = 0` if and only if `k ⊗ H_n(X; ℤ) = 0`. -/
theorem subsingleton_homology_iff_tensorProduct (k : Type) [CommRing k] [Module.Flat ℤ k]
    (X : TopCat.{0}) (n : ℕ) : Subsingleton (((singularChains k).obj X).homology n) ↔
      Subsingleton (TensorProduct ℤ k (((singularChains ℤ).obj X).homology n)) := by
  let e₁ := (Functor.singularHomologyFunctorObjCompIso (tensorLeft (ModuleCat.of ℤ k))
    (ModuleCat.of ℤ ℤ) n).app X
  let e₂ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
    (TensorProduct.rid ℤ k).toModuleIso).app X
  let e₃ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
      (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := k) k).symm).app X ≪≫
    ((Functor.singularHomologyFunctorObjCompIso
      (ModuleCat.restrictScalars.{0} (algebraMap ℤ k)) (ModuleCat.of k k) n).app X).symm
  exact ((e₁ ≪≫ e₂ ≪≫ e₃).toLinearEquiv.toEquiv.subsingleton_congr).symm

variable (p : ℕ)

/-- There is a ring `k = ℤ[1/p]`. -/
theorem exists_isLocalization_away_int :
    ∃ (k : Type) (_ : CommRing k), IsLocalization.Away (p : ℤ) k := by
  refine ⟨Localization.Away (p : ℤ), inferInstance, ?_⟩
  have h : IsLocalization.Away (p : ℤ) (Localization.Away (p : ℤ)) := inferInstance
  convert h
  exact Subsingleton.elim _ _

/-- For `k = ℤ[1/p]`, the group `H_n(X; k)` is zero if and only if every element of `H_n(X; ℤ)` is
killed by a power of `p`. -/
theorem subsingleton_homology_away_iff (k : Type) [CommRing k] [IsLocalization.Away (p : ℤ) k]
    (X : TopCat.{0}) (n : ℕ) :
    Subsingleton (((singularChains k).obj X).homology n) ↔
      ∀ x : ((singularChains ℤ).obj X).homology n, ∃ m : ℕ, p ^ m • x = 0 := by
  have : Module.Flat ℤ k := IsLocalization.flat _ (Submonoid.powers (p : ℤ))
  rw [subsingleton_homology_iff_tensorProduct,
    ← (Submonoid.powers (p : ℤ)).isTorsion'_iff_subsingleton_tensorProduct k]
  constructor
  · intro h x
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := @h x
    refine ⟨m, ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℤ]
    push_cast
    exact hm
  · intro h x
    obtain ⟨m, hm⟩ := h x
    refine ⟨⟨_, m, rfl⟩, ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℤ] at hm
    push_cast at hm
    exact hm

/-- The integral homology of `X` consists of finitely generated groups in degrees at most `N`, and
of `p`-primary groups in the positive degrees at most `N`. -/
def PrimaryHomology (N : ℕ) (X : TopCat.{0}) : Prop :=
  FiniteHomology N X ∧ ∀ i, i + 1 ≤ N → ∀ x : ((singularChains ℤ).obj X).homology (i + 1),
    ∃ m : ℕ, p ^ m • x = 0

variable {p}

theorem primaryHomology_cover [Fact p.Prime] {N : ℕ} (X : TopCat.{0}) [T2Space X]
    [PathConnectedSpace X] (x : X) (n : ℕ)
    (hX : ∀ k, k ≠ 0 → k < n + 2 → Subsingleton (π_ k X x)) (h : PrimaryHomology p N X)
    (hπ : Finite (π_ (n + 2) X x) ∧ IsPGroup p (π_ (n + 2) X x)) :
    PrimaryHomology p N (nConnectedCover (n + 2) X x) := by
  have := hπ.1
  refine ⟨finiteHomology_cover X x n hX h.1 inferInstance, fun i hi ↦ ?_⟩
  obtain ⟨k, _, _⟩ := exists_isLocalization_away_int p
  rw [← subsingleton_homology_away_iff p k]
  have h₁ := (subsingleton_homology_away_iff p k X (i + 1)).2 (h.2 i hi)
  have hu (a : Additive (π_ (n + 2) X x)) :
      IsUnit (addOrderOf a : k) := by
    obtain ⟨m, hm⟩ := (IsPGroup.iff_orderOf.1 hπ.2) a.toMul
    rw [show addOrderOf a = p ^ m from hm, Nat.cast_pow]
    have := IsLocalization.Away.algebraMap_isUnit (S := k) (p : ℤ)
    rw [map_natCast] at this
    exact this.pow m
  have h₂ := IsEilenbergMacLaneSpace.isIso_singularHomologyMap_of_fiber
    k (n := n + 1) (serreFibrations_nConnectedCoverProj (n + 2) X x)
      (fun b ↦ (isEilenbergMacLaneSpace_fiber_nConnectedCoverProj X x n hX b).imp fun _ h ↦
        h.of_mulEquiv (MulEquiv.multiplicativeAdditive _).symm)
          (IsEilenbergMacLaneSpace.subsingleton_singularHomology_of_forall_isUnit_addOrderOf _ hu)
            (i + 1)
  exact (subsingleton_singularChains_homology_iff_of_isIso _ (nConnectedCoverProj (n + 2) X x)
    _).2 h₁

theorem primaryHomology_whiteheadInduction [Fact p.Prime] (N : ℕ) :
    WhiteheadInduction (PrimaryHomology p N) (fun G _ ↦ Finite G ∧ IsPGroup p G) N where
  congr e h := ⟨@Finite.of_equiv _ _ h.1 e.toEquiv, h.2.of_equiv e⟩
  of_weakEquiv f hf h := by
    refine ⟨(finiteHomology_whiteheadInduction N).of_weakEquiv f hf h.1, fun i hi ↦ ?_⟩
    obtain ⟨k, _, _⟩ := exists_isLocalization_away_int p
    have := hf.isIso_singularHomologyMap (ModuleCat.of k k) (i + 1)
    rw [← subsingleton_homology_away_iff p k]
    exact (subsingleton_singularChains_homology_iff_of_isIso _ f _).2
      ((subsingleton_homology_away_iff p k _ (i + 1)).2 (h.2 i hi))
  first Z _ z n hn hZ h := by
    have hZ' (k : ℕ) (hk : k < n + 2) : Subsingleton (HomotopyGroup (Fin k) Z z) := by
      rcases eq_or_ne k 0 with rfl | hk0
      · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero z).1 inferInstance
      · exact hZ k hk0 hk
    let e := HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv hZ'
    have hf := h.1 (n + 2) hn
    have ht := h.2 (n + 1) hn
    have : Finite (((singularChains ℤ).obj Z).homology (n + 2)) := by
      refine Module.finite_of_fg_torsion _ fun x ↦ ?_
      obtain ⟨m, hm⟩ := ht x
      refine ⟨⟨(p ^ m : ℕ), mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2
        (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))⟩, ?_⟩
      exact (Nat.cast_smul_eq_nsmul ℤ _ _).trans hm
    refine ⟨Finite.of_equiv _ (e.symm.toEquiv.trans Additive.toMul), fun g ↦ ?_⟩
    obtain ⟨m, hm⟩ := ht (e (Additive.ofMul g))
    refine ⟨m, ?_⟩
    rw [← map_nsmul, map_eq_zero_iff e e.injective] at hm
    exact congrArg Additive.toMul hm
  cover X _ _ x n _ hX h hπ := primaryHomology_cover X x n hX h hπ

/-- **Finite homotopy groups** (Serre). Let `p` be a prime number and `Y` a simply connected space
whose integral homology groups `H_i(Y)` are finitely generated for `i ≤ N` and `p`-primary for
`0 < i ≤ N`. Then the homotopy groups `π_i(Y)`, `1 ≤ i ≤ N`, are finite `p`-groups. -/
theorem finite_homotopyGroup_of_forall_isPrimary_homology [Fact p.Prime] {Y : Type}
    [TopologicalSpace Y] [SimplyConnectedSpace Y] {N : ℕ}
    (hY : ∀ i ≤ N, Module.Finite ℤ (((singularChains ℤ).obj (TopCat.of Y)).homology i))
    (hp : ∀ i, i + 1 ≤ N → ∀ x : ((singularChains ℤ).obj (TopCat.of Y)).homology (i + 1),
      ∃ m : ℕ, p ^ m • x = 0)
    (y : Y) (n : ℕ) (hn : n + 1 ≤ N) : Finite (π_ (n + 1) Y y) ∧ IsPGroup p (π_ (n + 1) Y y) := by
  rcases n with _ | n
  · have : Subsingleton (π_ 1 Y y) :=
      HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton
    exact ⟨inferInstance, fun g ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · exact (primaryHomology_whiteheadInduction N).homotopyGroup Y y ⟨hY, hp⟩ n hn

end TopComb
