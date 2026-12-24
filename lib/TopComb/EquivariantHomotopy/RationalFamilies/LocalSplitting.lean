module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Localization.Module

/-!
# Idempotents and localizations

Let `D₀ ⊆ D` be multiplicative subsets of a commutative ring `R`. An idempotent `e` of `D₀⁻¹R` is a
**local block** for `D` (`TopComb.IsLocalBlock`) if the elements of `D` become invertible on the
ideal of `e` and some `a ∈ D` satisfies `a e = a`. Then the localization at `D` of a
`D₀⁻¹R`-module `X` is the summand `e X`:

* `IsLocalBlock.apply_eq_zero_iff`, `IsLocalBlock.exists_smul_eq`: for a localization `f : X → Y` at
  `D` the kernel of `f` is the kernel of `e`, and `f` maps `e X` onto `Y`;
* `IsLocalBlock.section`, `IsLocalBlock.summandEquiv`: the resulting section of `f` and the
  isomorphism `e X ≅ Y`;
* `IsLocalBlock.isLocalizedModule_mkLinearMap`: if `e` acts as the identity on `D₀⁻¹N`, then `D₀⁻¹N`
  is the localization of `N` at `D`;
* `localBlockProductEquiv`: `X` is the product of its localizations for a finite complete family of
  orthogonal local blocks;
* `smul_eq_self_of_torsion`: the idempotent of one block acts as the identity on the modules which
  are torsion for the other blocks.

For the Burnside ring and its prime ideals `q(H, p)` compare T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, IV.(10.3), (10.14) and (10.17), pp. 286–290.
-/

@[expose] public section

noncomputable section

namespace TopComb

variable {R : Type*} [CommRing R] {D₀ D : Submonoid R} {e : Localization D₀}

local notation "ι" => algebraMap R (Localization D₀)

variable (D₀ D e) in
/-- The idempotent `e ∈ D₀⁻¹R` is a local block for the multiplicative set `D ⊇ D₀`: the elements of
`D` are invertible on the ideal of `e`, and `a e = a` for some `a ∈ D`. -/
structure IsLocalBlock : Prop where
  le : D₀ ≤ D
  isIdempotentElem : IsIdempotentElem e
  exists_inv : ∀ a ∈ D, ∃ w, ι a * w * e = e
  exists_mul_eq : ∃ a ∈ D, ι a * e = ι a

namespace IsLocalBlock

variable (h : IsLocalBlock D₀ D e) {X Y : Type*} [AddCommGroup X] [Module (Localization D₀) X]
  [Module R X] [IsScalarTower R (Localization D₀) X] [AddCommGroup Y] [Module (Localization D₀) Y]
  [Module R Y] [IsScalarTower R (Localization D₀) Y]

include h

/-- If `e` acts as the identity, then the elements of `D` act bijectively. -/
theorem bijective_smul (he : ∀ y : Y, e • y = y) {a : R} (ha : a ∈ D) :
    Function.Bijective fun y : Y ↦ a • y := by
  obtain ⟨w, hw⟩ := h.exists_inv a ha
  have h1 (y : Y) : a • w • y = y := by
    rw [← IsScalarTower.algebraMap_smul (Localization D₀) a, ← mul_smul]
    conv_lhs => rw [← he y, ← mul_smul, hw, he]
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨w • y, h1 y⟩⟩
  have hxy : a • x = a • y := hxy
  have h2 (y : Y) : w • a • y = y := by
    rw [← IsScalarTower.algebraMap_smul (Localization D₀) a, smul_comm w,
      IsScalarTower.algebraMap_smul]
    exact h1 y
  rw [← h2 x, ← h2 y, hxy]

omit [Module R Y] [IsScalarTower R (Localization D₀) Y] [AddCommGroup Y]
  [Module (Localization D₀) Y] in
/-- The idempotent `e` annihilates the elements which are annihilated by some `a ∈ D`. -/
theorem smul_eq_zero_of_smul {a : R} (ha : a ∈ D) {x : X} (hx : a • x = 0) : e • x = 0 := by
  obtain ⟨w, hw⟩ := h.exists_inv a ha
  rw [← hw, mul_right_comm, mul_comm, mul_smul, mul_comm, mul_smul,
    IsScalarTower.algebraMap_smul, hx, smul_zero, smul_zero]

/-- If `e` acts as the identity on `D₀⁻¹N`, then `D₀⁻¹N` is the localization of `N` at `D`. -/
theorem isLocalizedModule_mkLinearMap {N : Type*} [AddCommGroup N] [Module R N]
    (he : ∀ y : LocalizedModule D₀ N, e • y = y) :
    IsLocalizedModule D (LocalizedModule.mkLinearMap D₀ N) where
  map_units a := (Module.End.isUnit_iff _).2 (h.bijective_smul he a.2)
  surj y := by
    induction y using LocalizedModule.induction_on with
    | h y d =>
      refine ⟨⟨y, ⟨d, h.le d.2⟩⟩, ?_⟩
      change (d : R) • LocalizedModule.mk y d = LocalizedModule.mk y 1
      rw [LocalizedModule.smul'_mk]
      exact LocalizedModule.mk_cancel d y
  exists_of_eq {x y} hxy := by
    obtain ⟨c, hc⟩ := LocalizedModule.mk_eq.1 hxy
    rw [one_smul, one_smul] at hc
    exact ⟨⟨c, h.le c.2⟩, hc⟩

section Localization

variable (f : X →ₗ[Localization D₀] Y) (hf : IsLocalizedModule D (f.restrictScalars R))

include hf

/-- The kernel of the localization at `D` is the kernel of `e`. -/
theorem apply_eq_zero_iff {x : X} : f x = 0 ↔ e • x = 0 := by
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := (IsLocalizedModule.eq_zero_iff D (f.restrictScalars R)).1 hx
    exact h.smul_eq_zero_of_smul a.2 ha
  · intro hx
    obtain ⟨a, ha, h1⟩ := h.exists_mul_eq
    refine (IsLocalizedModule.eq_zero_iff D (f.restrictScalars R)).2 ⟨⟨a, ha⟩, ?_⟩
    change a • x = 0
    rw [← IsScalarTower.algebraMap_smul (Localization D₀) a, ← h1, mul_smul, hx, smul_zero]

/-- The localization at `D` takes the same value on `x` and on `e x`. -/
theorem apply_smul (x : X) : f (e • x) = f x := by
  rw [← sub_eq_zero, ← map_sub, h.apply_eq_zero_iff f hf, smul_sub, ← mul_smul,
    h.isIdempotentElem.eq, sub_self]

/-- Each element of the localization at `D` comes from the summand `e X`. -/
theorem exists_smul_eq (y : Y) : ∃ x, e • x = x ∧ f x = y := by
  obtain ⟨⟨x, a⟩, hx⟩ := IsLocalizedModule.surj D (f.restrictScalars R) y
  obtain ⟨w, hw⟩ := h.exists_inv a a.2
  have hx : (a : R) • y = f x := hx
  have he (y : Y) : e • y = y := by
    obtain ⟨⟨x, a⟩, hx⟩ := IsLocalizedModule.surj D (f.restrictScalars R) y
    have hx : (a : R) • y = f x := hx
    refine ((Module.End.isUnit_iff _).1
      (IsLocalizedModule.map_units (f.restrictScalars R) a)).1 ?_
    change (a : R) • e • y = (a : R) • y
    rw [← IsScalarTower.algebraMap_smul (Localization D₀) (a : R), smul_comm,
      IsScalarTower.algebraMap_smul, hx, ← map_smul, h.apply_smul f hf]
  refine ⟨(e * w) • x, by rw [← mul_smul, ← mul_assoc, h.isIdempotentElem.eq], ?_⟩
  rw [map_smul, ← hx, ← IsScalarTower.algebraMap_smul (Localization D₀) (a : R), ← mul_smul,
    show e * w * ι a = ι a * w * e by ring, hw, he]

/-- The isomorphism of the summand `e X` with the localization of `X` at `D`. -/
def summandEquiv : LinearMap.range (e • (LinearMap.id : X →ₗ[Localization D₀] X)) ≃ₗ[
    Localization D₀] Y :=
  LinearEquiv.ofBijective (f.domRestrict _) (by
    constructor
    · refine (injective_iff_map_eq_zero _).2 ?_
      rintro ⟨_, x, rfl⟩ hx
      have h1 := (h.apply_eq_zero_iff f hf (x := e • x)).1 hx
      rw [← mul_smul, h.isIdempotentElem.eq] at h1
      exact Subtype.ext h1
    · intro y
      obtain ⟨x, h1, h2⟩ := h.exists_smul_eq f hf y
      exact ⟨⟨x, x, h1⟩, h2⟩)

theorem summandEquiv_apply (x) : h.summandEquiv f hf x = f x.val := rfl

/-- The section of the localization at `D` with values in `e X`. -/
def «section» : Y →ₗ[Localization D₀] X :=
  (Submodule.subtype _) ∘ₗ (h.summandEquiv f hf).symm.toLinearMap

theorem apply_section (y : Y) : f (h.section f hf y) = y :=
  (h.summandEquiv f hf).apply_symm_apply y

theorem section_apply (x : X) : h.section f hf (f x) = e • x := by
  have h1 : (h.summandEquiv f hf).symm (f x) = ⟨e • x, x, rfl⟩ := by
    rw [LinearEquiv.symm_apply_eq, summandEquiv_apply, h.apply_smul f hf]
  exact congrArg Subtype.val h1

end Localization

end IsLocalBlock

section Product

variable {J : Type*} [Fintype J] {D : J → Submonoid R} {e : J → Localization D₀}
  (h : ∀ i, IsLocalBlock D₀ (D i) (e i)) (hsum : ∑ i, e i = 1)

include h hsum

/-- If `N` is torsion for the blocks `j ≠ i`, then the idempotent of the block `i` acts as the
identity on `D₀⁻¹N`. -/
theorem smul_eq_self_of_torsion {N : Type*} [AddCommGroup N] [Module R N] (i : J)
    (hN : ∀ j ≠ i, ∀ y : N, ∃ a ∈ D j, a • y = 0) (y : LocalizedModule D₀ N) : e i • y = y := by
  classical
  have h1 : ∑ j, e j • y = y := by rw [← Finset.sum_smul, hsum, one_smul]
  rwa [Finset.sum_eq_single i (fun j _ hj ↦ ?_) fun h' ↦ (h' (Finset.mem_univ i)).elim] at h1
  induction y using LocalizedModule.induction_on with
  | h y d =>
    obtain ⟨a, ha, h2⟩ := hN j hj y
    refine (h j).smul_eq_zero_of_smul ha ?_
    rw [LocalizedModule.smul'_mk, h2, LocalizedModule.zero_mk]

/-- **The product decomposition.** For a finite complete family of orthogonal local blocks `e_i` a
`D₀⁻¹R`-module is the product of its localizations at the sets `D_i`. -/
def localBlockProductEquiv (horth : ∀ i j, i ≠ j → e i * e j = 0) {X : Type*} [AddCommGroup X]
    [Module (Localization D₀) X] [Module R X] [IsScalarTower R (Localization D₀) X] {Y : J → Type*}
    [∀ i, AddCommGroup (Y i)] [∀ i, Module (Localization D₀) (Y i)] [∀ i, Module R (Y i)]
    [∀ i, IsScalarTower R (Localization D₀) (Y i)] (f : ∀ i, X →ₗ[Localization D₀] Y i)
    (hf : ∀ i, IsLocalizedModule (D i) ((f i).restrictScalars R)) :
    X ≃ₗ[Localization D₀] ∀ i, Y i :=
  LinearEquiv.ofBijective (LinearMap.pi f) (by
    classical
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
      rw [← one_smul (Localization D₀) x, ← hsum, Finset.sum_smul]
      exact Finset.sum_eq_zero fun i _ ↦ ((h i).apply_eq_zero_iff (f i) (hf i)).1 (congrFun hx i)
    · intro y
      choose x hx hy using fun i ↦ (h i).exists_smul_eq (f i) (hf i) (y i)
      refine ⟨∑ i, x i, funext fun i ↦ ?_⟩
      change f i (∑ j, x j) = y i
      rw [map_sum, Finset.sum_eq_single i (fun j _ hj ↦ ?_)
        fun h' ↦ (h' (Finset.mem_univ i)).elim, hy]
      rw [(h i).apply_eq_zero_iff (f i) (hf i), ← hx j, ← mul_smul, horth i j hj.symm, zero_smul])

end Product

end TopComb
