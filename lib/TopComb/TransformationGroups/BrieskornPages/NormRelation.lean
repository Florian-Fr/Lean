module

public import TopComb.TransformationGroups.BrieskornPages.ConeCohomology
public import TopComb.Cech.Transfer
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# The norm relation for the roots of unity on `P(f + z^a)`

The group of the `a`-th roots of unity acts on the set `P(f + z^a)` of the points of nonnegative
value by `ω (u, z) = (u, ω z)`. The orbit space is the set `P(f + ζ)` for the function
`(u, ζ) ↦ f(u) + ζ`, by `(u, z) ↦ (u, z^a)` (`TopComb.WeightedCone.powQuotientHomeomorph`), and
`P(f + ζ)` is contractible (`TopComb.WeightedCone.contractibleSpace_addPow_one`). The sum of the
maps `ω^*` factors through the cohomology of the orbit space, by the transfer, hence it vanishes
in positive degrees: for a primitive root of unity `ζ` and `s = ζ^*`

`1 + s + ⋯ + s^{a-1} = 0` on `Ȟʲ(P(f + z^a); M)`, `j > 0`

(`TopComb.WeightedCone.sum_rootMap_pow_eq_zero`).
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace CategoryTheory Module MulAction
open scoped unitInterval Pointwise

namespace TopComb.WeightedCone

variable {U : Type} [TopologicalSpace U] {C : WeightedCone U} {a : ℕ} {ha : 1 ≤ a}

/-- **`P(f + ζ)` is contractible**, by `(u, ζ) ↦ (c · u, (1 - c) + c ζ)`. -/
theorem contractibleSpace_addPow_one : ContractibleSpace ↥(C.addPow 1 le_rfl).posSet := by
  have hmem : ∀ p : I × ↥(C.addPow 1 le_rfl).posSet, (C.scale (1 - (p.1 : ℝ)) p.2.1.1,
      ((1 - (1 - (p.1 : ℝ)) : ℝ) : ℂ) + ((1 - (p.1 : ℝ) : ℝ) : ℂ) * p.2.1.2) ∈
        (C.addPow 1 le_rfl).posSet := fun p => by
    obtain ⟨h₁, h₂, h₃⟩ := mem_posSet_addPow.1 p.2.2
    rw [pow_one] at h₂ h₃
    exact scale_mem_posSet (sub_nonneg.2 p.1.2.2) (by linarith [p.1.2.1]) h₁ h₂ h₃ (pow_one _)
  let x₁ : ↥(C.addPow 1 le_rfl).posSet := ⟨(C.o, 1), mem_posSet_addPow.2 (by
    rw [f_o, zero_add, pow_one]
    exact ⟨fun h => one_ne_zero h.2, Complex.one_im, zero_le_one⟩)⟩
  refine (contractible_iff_id_nullhomotopic _).2 ⟨x₁, ⟨?_⟩⟩
  exact
    { toFun := fun p => ⟨_, hmem p⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
        exact C.continuous_scale.comp ((continuous_const.sub (continuous_subtype_val.comp
          continuous_fst)).prodMk (by fun_prop))
      map_zero_left := fun x => Subtype.ext (Prod.ext (by
        change C.scale (1 - ((0 : I) : ℝ)) x.1.1 = x.1.1
        rw [Set.Icc.coe_zero, sub_zero, C.scale_one]) (by
        change ((1 - (1 - ((0 : I) : ℝ)) : ℝ) : ℂ) + ((1 - ((0 : I) : ℝ) : ℝ) : ℂ) * x.1.2 = x.1.2
        rw [Set.Icc.coe_zero, sub_zero, sub_self, Complex.ofReal_zero, zero_add,
          Complex.ofReal_one, one_mul]))
      map_one_left := fun x => Subtype.ext (Prod.ext (by
        change C.scale (1 - ((1 : I) : ℝ)) x.1.1 = C.o
        rw [Set.Icc.coe_one, sub_self, C.scale_zero]) (by
        change ((1 - (1 - ((1 : I) : ℝ)) : ℝ) : ℂ) + ((1 - ((1 : I) : ℝ) : ℝ) : ℂ) * x.1.2 = 1
        rw [Set.Icc.coe_one, sub_self, sub_zero, Complex.ofReal_zero, zero_mul, add_zero,
          Complex.ofReal_one])) }

theorem mul_mem_posSet {ω : ℂ} (hω : ω ^ a = 1) {x : U × ℂ} (hx : x ∈ (C.addPow a ha).posSet) :
    (x.1, ω * x.2) ∈ (C.addPow a ha).posSet := by
  have hω0 : ω ≠ 0 := fun h => by
    rw [h, zero_pow (by omega)] at hω
    exact zero_ne_one hω
  obtain ⟨h₁, h₂⟩ := mem_posSet_addPow.1 hx
  refine mem_posSet_addPow.2 ⟨fun h => h₁ ⟨h.1, (mul_eq_zero.1 h.2).resolve_left hω0⟩, ?_⟩
  rwa [mul_pow, hω, one_mul]

/-- **The map `(u, z) ↦ (u, ω z)`** of `P(f + z^a)`, `ω^a = 1`. -/
def rootMap (ω : ℂ) (hω : ω ^ a = 1) : C(↥(C.addPow a ha).posSet, ↥(C.addPow a ha).posSet) where
  toFun x := ⟨(x.1.1, ω * x.1.2), mul_mem_posSet hω x.2⟩
  continuous_toFun := by fun_prop

/-- The number of an `a`-th root of unity. -/
theorem coe_pow_eq_one (ω : ↥(rootsOfUnity a ℂ)) : ((ω : ℂˣ) : ℂ) ^ a = 1 := by
  rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ω.2, Units.val_one]

/-- **The action of the `a`-th roots of unity** on `P(f + z^a)`. -/
@[instance_reducible] def rootAction : MulAction ↥(rootsOfUnity a ℂ) ↥(C.addPow a ha).posSet where
  smul ω x := rootMap ((ω : ℂˣ) : ℂ) (coe_pow_eq_one ω) x
  one_smul x := Subtype.ext (Prod.ext rfl (one_mul x.1.2))
  mul_smul ω ω' x := Subtype.ext (Prod.ext rfl (mul_assoc ((ω : ℂˣ) : ℂ) ((ω' : ℂˣ) : ℂ) x.1.2))

attribute [local instance] rootAction

theorem rootAction_continuousConstSMul :
    ContinuousConstSMul ↥(rootsOfUnity a ℂ) ↥(C.addPow a ha).posSet :=
  ⟨fun ω => (rootMap ((ω : ℂˣ) : ℂ) (coe_pow_eq_one ω)).continuous⟩

attribute [local instance] rootAction_continuousConstSMul

/-- The map `(u, z) ↦ (u, z^a)`. -/
def powMap (p : U × ℂ) : U × ℂ := (p.1, p.2 ^ a)

theorem powMap_mem_iff (x : U × ℂ) :
    powMap (a := a) x ∈ (C.addPow 1 le_rfl).posSet ↔ x ∈ (C.addPow a ha).posSet := by
  obtain ⟨u, z⟩ := x
  change (u, z ^ a) ∈ (C.addPow 1 le_rfl).posSet ↔ _
  rw [mem_posSet_addPow, mem_posSet_addPow, pow_one, pow_eq_zero_iff (by omega : a ≠ 0)]

theorem isProperMap_powMap (ha : 1 ≤ a) : IsProperMap (powMap (U := U) (a := a)) := by
  have h : IsProperMap fun z : ℂ => z ^ a := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨continuous_pow a, ?_⟩
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
    simp only [dist_zero_right, norm_pow]
    exact (Filter.tendsto_pow_atTop (by omega)).comp tendsto_norm_cocompact_atTop
  exact isProperMap_id.prodMap h

/-- The map `(u, z) ↦ (u, z^a)` from `P(f + z^a)` to `P(f + ζ)`. -/
def powPosSet (x : ↥(C.addPow a ha).posSet) : ↥(C.addPow 1 le_rfl).posSet :=
  ⟨powMap (a := a) x.1, (powMap_mem_iff x.1).2 x.2⟩

theorem isQuotientMap_powPosSet : IsQuotientMap (powPosSet (C := C) (ha := ha)) := by
  have h : IsProperMap (powPosSet (C := C) (ha := ha)) :=
    ((isProperMap_powMap ha).restrictPreimage (C.addPow 1 le_rfl).posSet).comp
      (Homeomorph.setCongr (Set.ext fun x =>
        (powMap_mem_iff (C := C) (ha := ha) x).symm)).isProperMap
  refine h.isClosedMap.isQuotientMap h.continuous fun y => ?_
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y.1.2 (by omega : 0 < a)
  have e : powMap (a := a) (y.1.1, z) = y.1 := Prod.ext rfl hz
  exact ⟨⟨(y.1.1, z), (powMap_mem_iff _).1 (e ▸ y.2)⟩, Subtype.ext e⟩

/-- **The orbit space of the roots of unity** on `P(f + z^a)` is `P(f + ζ)`. -/
def powQuotientHomeomorph : orbitRel.Quotient ↥(rootsOfUnity a ℂ) ↥(C.addPow a ha).posSet ≃ₜ
    ↥(C.addPow 1 le_rfl).posSet := by
  let f : orbitRel.Quotient ↥(rootsOfUnity a ℂ) ↥(C.addPow a ha).posSet →
      ↥(C.addPow 1 le_rfl).posSet :=
    Quotient.lift powPosSet fun x y hxy => by
      obtain ⟨ω, rfl⟩ := hxy
      refine Subtype.ext (Prod.ext rfl ?_)
      change (((ω : ℂˣ) : ℂ) * y.1.2) ^ a = y.1.2 ^ a
      rw [mul_pow, coe_pow_eq_one, one_mul]
  have hf : IsQuotientMap f := by
    refine IsQuotientMap.of_comp (f := Quotient.mk _) continuous_quotient_mk'
      (continuous_quot_lift _ isQuotientMap_powPosSet.continuous) ?_
    exact isQuotientMap_powPosSet
  have hinj : Function.Injective f := fun p q hpq => by
    induction p using Quotient.inductionOn with | h x => ?_
    induction q using Quotient.inductionOn with | h y => ?_
    have h : (x.1.1, x.1.2 ^ a) = (y.1.1, y.1.2 ^ a) := congrArg Subtype.val hpq
    have h₁ : x.1.1 = y.1.1 := (Prod.mk.inj h).1
    have h₂ : x.1.2 ^ a = y.1.2 ^ a := (Prod.mk.inj h).2
    refine Quotient.sound ?_
    rcases eq_or_ne y.1.2 0 with h0 | h0
    · have : x = y := Subtype.ext (Prod.ext h₁ (by
        rw [h0, zero_pow (by omega)] at h₂
        rw [h0, (pow_eq_zero_iff (by omega)).1 h₂]))
      rw [this]
    · have hω : (x.1.2 / y.1.2) ^ a = 1 := by
        rw [div_pow, h₂, div_self (pow_ne_zero a h0)]
      have : NeZero a := ⟨by omega⟩
      refine ⟨rootsOfUnity.mkOfPowEq _ hω, Subtype.ext (Prod.ext h₁.symm ?_)⟩
      change ((rootsOfUnity.mkOfPowEq _ hω : ℂˣ) : ℂ) * y.1.2 = x.1.2
      rw [rootsOfUnity.coe_mkOfPowEq, div_mul_cancel₀ _ h0]
  exact (isHomeomorph_iff_isQuotientMap_injective.2 ⟨hf, hinj⟩).homeomorph

variable [MetrizableSpace U] {R : Type} [CommRing R] (M : ModuleCat.{0} R) (j : ℕ)

/-- The endomorphism `ω^*` of `Ȟʲ(P(f + z^a); M)`. -/
def rootEnd (ω : ℂ) (hω : ω ^ a = 1) :
    End R (Cech.cohomology PUnit.{1} ↥(C.addPow a ha).posSet ∅ M j) :=
  (Cech.cohomologyMap .rel M j (rootMap (C := C) (ha := ha) ω hω).continuous (fun _ _ => rfl)
    (empty_subset _)).hom

omit [MetrizableSpace U] in
theorem rootEnd_pow {ω : ℂ} (hω : ω ^ a = 1) (n : ℕ) :
    rootEnd (C := C) (ha := ha) M j ω hω ^ n =
      rootEnd M j (ω ^ n) (by rw [← pow_mul, mul_comm, pow_mul, hω, one_pow]) := by
  induction n with
  | zero =>
    have e : ⇑(rootMap (C := C) (ha := ha) (ω ^ 0) (by rw [pow_zero, one_pow])) = id :=
      funext fun x => Subtype.ext (Prod.ext rfl (by
        change ω ^ 0 * x.1.2 = x.1.2
        rw [pow_zero, one_mul]))
    have h := Cech.cohomologyMap_eq_id .rel M j (rootMap (C := C) (ha := ha) (ω ^ 0)
      (by rw [pow_zero, one_pow])).continuous (fun _ _ => rfl) e (A := ∅) (empty_subset _)
    rw [pow_zero]
    exact (congrArg ModuleCat.Hom.hom h).symm
  | succ n ih =>
    refine LinearMap.ext fun x => ?_
    rw [pow_succ', ih, mul_apply_eq_comp]
    have hn : ∀ n : ℕ, (ω ^ n) ^ a = 1 := fun n => by
      rw [← pow_mul, mul_comm, pow_mul, hω, one_pow]
    exact Cech.cohomologyMap_apply_comp (B := ∅) (B₁ := ∅) (B' := ∅)
      (rootMap (C := C) (ha := ha) ω hω).continuous
      (rootMap (C := C) (ha := ha) (ω ^ n) (hn n)).continuous
      (rootMap (C := C) (ha := ha) (ω ^ (n + 1)) (hn (n + 1))).continuous
      (fun x => Subtype.ext (Prod.ext rfl (by
        change ω ^ n * (ω * x.1.2) = ω ^ (n + 1) * x.1.2
        rw [pow_succ, mul_assoc]))) (empty_subset _) (empty_subset _) (empty_subset _) x

/-- **The norm relation**: for a primitive `a`-th root of unity `ζ` and the endomorphism `s = ζ^*`
of `Ȟʲ⁺¹(P(f + z^a); M)`, `1 + s + ⋯ + s^{a-1} = 0`. -/
theorem sum_rootMap_pow_eq_zero {ζ : ℂ} (hζ : IsPrimitiveRoot ζ a) :
    ∑ i ∈ Finset.range a, rootEnd (C := C) (ha := ha) M (j + 1) ζ hζ.pow_eq_one ^ i = 0 := by
  let _ := metrizableSpaceMetric U
  have : NeZero a := ⟨by omega⟩
  have : Fintype ↥(rootsOfUnity a ℂ) := Fintype.ofFinite _
  have hQ : Subsingleton (Cech.cohomology PUnit.{1}
      (orbitRel.Quotient ↥(rootsOfUnity a ℂ) ↥(C.addPow a ha).posSet)
      (Quotient.mk (orbitRel ↥(rootsOfUnity a ℂ) ↥(C.addPow a ha).posSet) '' ∅) M (j + 1)) := by
    rw [image_empty]
    have := contractibleSpace_addPow_one (C := C)
    have := Cech.subsingleton_cohomology_of_contractibleSpace
      (X := ↥(C.addPow 1 le_rfl).posSet) M j
    exact (Cech.cohomologyIsoOfHomeomorph .rel M (j + 1) (powQuotientHomeomorph (C := C)
      (ha := ha)) (B := ∅) rfl).toLinearEquiv.symm.toEquiv.subsingleton
  have hA : ∀ g : ↥(rootsOfUnity a ℂ), g • (∅ : Set ↥(C.addPow a ha).posSet) ⊆ ∅ := by simp
  have key := Cech.transferCohomology_comp_quotientProjCohomologyMap M (j + 1) hA
  refine LinearMap.ext fun x => ?_
  have h₁ := congrArg (fun f => f.hom x) key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply]
    at h₁
  rw [Subsingleton.elim ((Cech.transferCohomology M (j + 1) hA).hom x) 0, map_zero] at h₁
  rw [LinearMap.sum_apply, LinearMap.zero_apply, h₁]
  -- the powers of `ζ` are the roots of unity
  let e : Fin a → ↥(rootsOfUnity a ℂ) := fun i => hζ.toRootsOfUnity ^ (i : ℕ)
  have he : ∀ i, (((e i : ↥(rootsOfUnity a ℂ)) : ℂˣ) : ℂ) = ζ ^ (i : ℕ) := fun i => rfl
  have hbij : Function.Bijective e := by
    refine (Fintype.bijective_iff_injective_and_card e).2 ⟨fun i i' h => ?_, ?_⟩
    · refine Fin.ext (hζ.pow_inj i.2 i'.2 ?_)
      rw [← he, ← he, h]
    · rw [Fintype.card_fin, Fintype.card_eq_nat_card, Complex.card_rootsOfUnity]
  rw [← hbij.sum_comp, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rootEnd_pow]
  rfl

end TopComb.WeightedCone
