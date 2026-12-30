module

public import TopComb.Homotopy.FiniteGeneration.Serre
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ModTwo
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
import TopComb.Homotopy.RationalHurewicz
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Nakayama
import TauCeti.Algebra.Module.Torsion.Localization

/-!
# Finite homotopy groups with orders in a multiplicative set, and vanishing modulo two in a range

Let `S` be a submonoid of the nonzero integers and `Y` a simply connected space whose integral
homology groups `H_i(Y)` are finitely generated for `i ≤ N` and, for `0 < i ≤ N`, consist of
elements killed by elements of `S`. Then the homotopy groups `π_i(Y)`, `1 ≤ i ≤ N`, are finite and
their elements are killed by elements of `S`
(`TopComb.finite_homotopyGroup_of_forall_submonoid_torsion`). This is a theorem of J.-P. Serre; the
case of the powers of a prime is `TopComb.finite_homotopyGroup_of_forall_isPrimary_homology`.

For the odd integers it gives **vanishing modulo two in a range**: if the groups `H_i(Y; ℤ)` are
finitely generated for `i ≤ N` and `H_i(Y; 𝔽₂) = 0` for `0 < i ≤ N`, then the groups `π_i(Y)`,
`1 ≤ i ≤ N`, are finite of odd order (`TopComb.finite_odd_homotopyGroup_of_modTwo_homology`). Tau
Ceti's `isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology` has no assumption of
finite generation, but assumes that the homology modulo two vanishes in all positive degrees.

## References

* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. 58 (1953),
  258–294.
* The case of the odd integers is Lemma 4.1 of arXiv:2612.10355, proved there with the Hurewicz
  theorem modulo a class.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicTopology HomologicalComplex TauCeti
open scoped Topology.Homotopy Topology

namespace TopComb

/-! ### Torsion for a submonoid of the integers -/

variable {S : Submonoid ℤ}

/-- For `S` in the nonzero integers there is a ring `k = S⁻¹ℤ`. -/
theorem exists_isLocalization_int (S : Submonoid ℤ) :
    ∃ (k : Type) (_ : CommRing k), IsLocalization S k := by
  refine ⟨Localization S, inferInstance, ?_⟩
  have h : IsLocalization S (Localization S) := inferInstance
  convert h
  exact Subsingleton.elim _ _

/-- For `k = S⁻¹ℤ`, the group `H_n(X; k)` is zero if and only if every element of `H_n(X; ℤ)` is
killed by an element of `S`. -/
theorem subsingleton_homology_localization_iff (S : Submonoid ℤ) (k : Type) [CommRing k]
    [IsLocalization S k] (X : TopCat.{0}) (n : ℕ) :
    Subsingleton (((singularChains k).obj X).homology n) ↔
      ∀ x : ((singularChains ℤ).obj X).homology n, ∃ s ∈ S, s • x = 0 := by
  have : Module.Flat ℤ k := IsLocalization.flat _ S
  rw [subsingleton_homology_iff_tensorProduct, ← S.isTorsion'_iff_subsingleton_tensorProduct k]
  constructor
  · intro h x
    obtain ⟨⟨s, hs⟩, hx⟩ := @h x
    exact ⟨s, hs, (int_smul_eq_zsmul _ s x).symm.trans hx⟩
  · intro h x
    obtain ⟨s, hs, hx⟩ := h x
    exact ⟨⟨s, hs⟩, (int_smul_eq_zsmul _ s x).trans hx⟩

/-- The integral homology of `X` consists of finitely generated groups in degrees at most `N`, and
of groups of `S`-torsion in the positive degrees at most `N`. -/
def SubmonoidTorsionHomology (S : Submonoid ℤ) (N : ℕ) (X : TopCat.{0}) : Prop :=
  FiniteHomology N X ∧ ∀ i, i + 1 ≤ N → ∀ x : ((singularChains ℤ).obj X).homology (i + 1),
    ∃ s ∈ S, s • x = 0

theorem submonoidTorsionHomology_cover {N : ℕ} (X : TopCat.{0}) [T2Space X]
    [PathConnectedSpace X] (x : X) (n : ℕ)
    (hX : ∀ k, k ≠ 0 → k < n + 2 → Subsingleton (π_ k X x)) (h : SubmonoidTorsionHomology S N X)
    (hπ : Finite (π_ (n + 2) X x) ∧ ∀ g : π_ (n + 2) X x, ∃ s ∈ S, g ^ s = 1) :
    SubmonoidTorsionHomology S N (nConnectedCover (n + 2) X x) := by
  have := hπ.1
  refine ⟨finiteHomology_cover X x n hX h.1 inferInstance, fun i hi ↦ ?_⟩
  obtain ⟨k, _, _⟩ := exists_isLocalization_int S
  rw [← subsingleton_homology_localization_iff S k]
  have h₁ := (subsingleton_homology_localization_iff S k X (i + 1)).2 (h.2 i hi)
  have hu (a : Additive (π_ (n + 2) X x)) : IsUnit (addOrderOf a : k) := by
    obtain ⟨s, hs, hg⟩ := hπ.2 a.toMul
    have hd : (addOrderOf a : ℤ) ∣ s := addOrderOf_dvd_iff_zsmul_eq_zero.2 hg
    have h₃ := (map_dvd (algebraMap ℤ k) hd)
    rw [map_natCast] at h₃
    exact isUnit_of_dvd_unit h₃ (IsLocalization.map_units k ⟨s, hs⟩)
  have h₂ := IsEilenbergMacLaneSpace.isIso_singularHomologyMap_of_fiber
    k (n := n + 1) (serreFibrations_nConnectedCoverProj (n + 2) X x)
      (fun b ↦ (isEilenbergMacLaneSpace_fiber_nConnectedCoverProj X x n hX b).imp fun _ h ↦
        h.of_mulEquiv (MulEquiv.multiplicativeAdditive _).symm)
          (IsEilenbergMacLaneSpace.subsingleton_singularHomology_of_forall_isUnit_addOrderOf _ hu)
            (i + 1)
  exact (subsingleton_singularChains_homology_iff_of_isIso _ (nConnectedCoverProj (n + 2) X x)
    _).2 h₁

theorem submonoidTorsionHomology_whiteheadInduction (hS : S ≤ nonZeroDivisors ℤ) (N : ℕ) :
    WhiteheadInduction (SubmonoidTorsionHomology S N)
      (fun G _ ↦ Finite G ∧ ∀ g : G, ∃ s ∈ S, g ^ s = 1) N where
  congr e h := ⟨@Finite.of_equiv _ _ h.1 e.toEquiv, fun g ↦ by
    obtain ⟨s, hs, hg⟩ := h.2 (e.symm g)
    exact ⟨s, hs, by rwa [← map_zpow, map_eq_one_iff _ e.symm.injective] at hg⟩⟩
  of_weakEquiv f hf h := by
    refine ⟨(finiteHomology_whiteheadInduction N).of_weakEquiv f hf h.1, fun i hi ↦ ?_⟩
    obtain ⟨k, _, _⟩ := exists_isLocalization_int S
    have := hf.isIso_singularHomologyMap (ModuleCat.of k k) (i + 1)
    rw [← subsingleton_homology_localization_iff S k]
    exact (subsingleton_singularChains_homology_iff_of_isIso _ f _).2
      ((subsingleton_homology_localization_iff S k _ (i + 1)).2 (h.2 i hi))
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
      obtain ⟨s, hs, hx⟩ := ht x
      exact ⟨⟨s, hS hs⟩, (int_smul_eq_zsmul _ s x).trans hx⟩
    refine ⟨Finite.of_equiv _ (e.symm.toEquiv.trans Additive.toMul), fun g ↦ ?_⟩
    obtain ⟨s, hs, hx⟩ := ht (e (Additive.ofMul g))
    refine ⟨s, hs, ?_⟩
    have hx' : s • Additive.ofMul g = 0 := by
      rwa [← map_eq_zero_iff e e.injective, map_zsmul]
    exact congrArg Additive.toMul hx'
  cover X _ _ x n _ hX h hπ := submonoidTorsionHomology_cover X x n hX h hπ

/-- **Finite homotopy groups with torsion in a multiplicative set** (Serre). Let `S` be a submonoid
of the nonzero integers and `Y` a simply connected space whose integral homology groups `H_i(Y)` are
finitely generated for `i ≤ N` and consist of elements killed by elements of `S` for `0 < i ≤ N`.
Then the homotopy groups `π_i(Y)`, `1 ≤ i ≤ N`, are finite, and their elements are killed by
elements of `S`. -/
theorem finite_homotopyGroup_of_forall_submonoid_torsion (hS : S ≤ nonZeroDivisors ℤ) {Y : Type}
    [TopologicalSpace Y] [SimplyConnectedSpace Y] {N : ℕ}
    (hY : ∀ i ≤ N, Module.Finite ℤ (((singularChains ℤ).obj (TopCat.of Y)).homology i))
    (ht : ∀ i, i + 1 ≤ N → ∀ x : ((singularChains ℤ).obj (TopCat.of Y)).homology (i + 1),
      ∃ s ∈ S, s • x = 0)
    (y : Y) (n : ℕ) (hn : n + 1 ≤ N) :
    Finite (π_ (n + 1) Y y) ∧ ∀ g : π_ (n + 1) Y y, ∃ s ∈ S, g ^ s = 1 := by
  rcases n with _ | n
  · have : Subsingleton (π_ 1 Y y) :=
      HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton
    exact ⟨inferInstance, fun g ↦ ⟨1, S.one_mem, Subsingleton.elim _ _⟩⟩
  · exact (submonoidTorsionHomology_whiteheadInduction hS N).homotopyGroup Y y ⟨hY, ht⟩ n hn

/-! ### Vanishing modulo two -/

/-- The submonoid of the odd integers. -/
def oddIntegers : Submonoid ℤ where
  carrier := {s | Odd s}
  one_mem' := odd_one
  mul_mem' := Odd.mul

theorem mem_oddIntegers {s : ℤ} : s ∈ oddIntegers ↔ Odd s := Iff.rfl

theorem oddIntegers_le_nonZeroDivisors : oddIntegers ≤ nonZeroDivisors ℤ := fun s hs ↦
  mem_nonZeroDivisors_of_ne_zero fun h ↦ by
    rw [h, mem_oddIntegers] at hs
    exact absurd hs (by decide)

/-- If `H_n(X; 𝔽₂) = 0`, then every element of `H_n(X; ℤ)` is twice an element. -/
theorem exists_two_smul_eq_of_modTwo_homology (X : TopCat.{0}) (n : ℕ)
    (h : Subsingleton (((singularChains (ZMod 2)).obj X).homology n))
    (x : ((singularChains ℤ).obj X).homology n) : ∃ y, (2 : ℤ) • y = x := by
  rw [← singularHomologyFunctor_obj_obj] at h
  have h₁ := (X.isZero_singularHomology_modTwo_iff' n).2 (ModuleCat.isZero_iff_subsingleton.2 h)
  have h₂ : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} (ZMod 2)))).obj X) :=
    h₁.of_iso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
      (ULift.moduleEquiv : ULift.{0} (ZMod 2) ≃ₗ[ℤ] ZMod 2).toModuleIso).app X)
  let e : (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) ≃ₗ[ℤ] ((singularChains ℤ).obj X).homology n :=
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
      (ULift.moduleEquiv : ULift ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app X).toLinearEquiv
  have hk : e.symm x ∈ LinearMap.ker (X.singularHomologyReductionModTwo n).hom :=
    LinearMap.mem_ker.2 ((ModuleCat.isZero_iff_subsingleton.1 h₂).elim _ _)
  rw [X.ker_singularHomologyReductionModTwo n] at hk
  obtain ⟨y, hy⟩ := hk
  refine ⟨e y, ?_⟩
  refine (map_zsmul e.toAddMonoidHom 2 y).symm.trans ?_
  refine (congrArg e ?_).trans (e.apply_symm_apply x)
  exact (int_smul_eq_zsmul _ 2 y).symm.trans hy

/-- **Odd torsion.** If `H_n(X; ℤ)` is finitely generated and `H_n(X; 𝔽₂) = 0`, there is an odd
integer that kills `H_n(X; ℤ)`. -/
theorem exists_odd_smul_eq_zero_of_modTwo_homology (X : TopCat.{0}) (n : ℕ)
    (hf : Module.Finite ℤ (((singularChains ℤ).obj X).homology n))
    (h : Subsingleton (((singularChains (ZMod 2)).obj X).homology n)) :
    ∃ s : ℤ, Odd s ∧ ∀ x : ((singularChains ℤ).obj X).homology n, s • x = 0 := by
  obtain ⟨r, hr, hx⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {(2 : ℤ)}) (⊤ : Submodule ℤ (((singularChains ℤ).obj X).homology n)) hf.1
      fun x _ ↦ by
        obtain ⟨y, rfl⟩ := exists_two_smul_eq_of_modTwo_homology X n h x
        convert Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (2 : ℤ))
          (Submodule.mem_top (x := y)) using 1
        exact (int_smul_eq_zsmul _ 2 y).symm
  refine ⟨r, ?_, fun x ↦ (int_smul_eq_zsmul _ r x).symm.trans (hx x trivial)⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hr
  exact ⟨c, by omega⟩

/-- **Vanishing modulo two in a range.** Let `Y` be a simply connected space whose integral homology
groups are finitely generated in degrees at most `N`, and let `H_i(Y; 𝔽₂) = 0` for `0 < i ≤ N`. Then
the homotopy groups `π_i(Y)`, `1 ≤ i ≤ N`, are finite of odd order. This is Lemma 4.1 of
arXiv:2612.10355, where the range is `0 < i < N + 1`. -/
theorem finite_odd_homotopyGroup_of_modTwo_homology {Y : Type} [TopologicalSpace Y]
    [SimplyConnectedSpace Y] {N : ℕ}
    (hY : ∀ i ≤ N, Module.Finite ℤ (((singularChains ℤ).obj (TopCat.of Y)).homology i))
    (h : ∀ i, i + 1 ≤ N →
      Subsingleton (((singularChains (ZMod 2)).obj (TopCat.of Y)).homology (i + 1)))
    (y : Y) (n : ℕ) (hn : n + 1 ≤ N) :
    Finite (π_ (n + 1) Y y) ∧ Odd (Nat.card (π_ (n + 1) Y y)) := by
  obtain ⟨h₁, h₂⟩ := finite_homotopyGroup_of_forall_submonoid_torsion
    oddIntegers_le_nonZeroDivisors hY (fun i hi x ↦ by
      obtain ⟨s, hs, hx⟩ := exists_odd_smul_eq_zero_of_modTwo_homology _ _ (hY _ hi) (h i hi)
      exact ⟨s, hs, hx x⟩) y n hn
  refine ⟨h₁, Nat.not_even_iff_odd.1 fun he ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 2 he.two_dvd
  obtain ⟨s, hs, hgs⟩ := h₂ g
  have h₃ : (2 : ℤ) ∣ s := by
    rw [← orderOf_dvd_iff_zpow_eq_one, hg] at hgs
    exact hgs
  exact Int.not_even_iff_odd.2 hs (even_iff_two_dvd.2 h₃)

/-- The integral homology groups of a space of finite CW type are finitely generated. -/
theorem finite_integral_homology_of_finiteCWType (X : Type) [TopologicalSpace X] [FiniteCWType X]
    (i : ℕ) : Module.Finite ℤ (((singularChains ℤ).obj (TopCat.of X)).homology i) := by
  rw [← singularHomologyFunctor_obj_obj]
  exact finite_singularHomology_of_finiteCWType _ (ModuleCat.of ℤ ℤ) _

end TopComb
