module

public import TopComb.Cohomology.BorelFormulaTorus
public import TopComb.ClassifyingSpaces.CircleActions.CharacterClasses
import TopComb.Cech.TorusDimensionConnected
import TopComb.TransformationGroups.StiefelBundle
import TopComb.TransformationGroups.ToralSubgroups

/-!
# Classes of characters and linear forms

Let `T = (S¹)ᵏ`. Under the isomorphism `ℚ[t₁, …, t_k] ≅ H^*(BT; ℚ)` the class of the character
`t ↦ ∏ tⱼ^{aⱼ}` corresponds to the linear form `∑ aⱼ tⱼ`. The codimension-one subtori `H` of `T`
correspond to pairwise nonassociate linear forms `s_H`, and the class of a character with weight
`a ≠ 0` is a multiple of `s_H` by a unit if and only if `H` lies in its kernel.

* `TopComb.TorusWeights.exists_character_ne_one`: characters separate points from closed subgroups;
* `TopComb.TorusWeights.classes`: the products of the classes of the characters of a given kind;
* `TopComb.TorusWeights.exists_associated_pow`, `TopComb.TorusWeights.not_dvd`,
  `TopComb.TorusWeights.mem_global`: the divisors of these products.
-/

@[expose] public section

noncomputable section

open Set MulAction MvPolynomial TauCeti

namespace TopComb.TorusWeights

open BorelFormula Cech TopologicalGroup

variable {k : ℕ}

local notation "T" => Fin k → Circle

/-! ### Separation -/

/-- **Characters separate the points of a torus from closed subgroups.** -/
theorem exists_character_ne_one {H : Subgroup T} (hH : IsClosed (H : Set T)) {t : T} (ht : t ∉ H) :
    ∃ χ : T →ₜ* Circle, χ t ≠ 1 ∧ ∀ h ∈ H, χ h = 1 := by
  obtain ⟨r, σ, hσ⟩ := exists_normalizerQuotient_orthogonalHom (TorusDimension.torus_lie k) hH
  have hn (t : T) : t ∈ Subgroup.normalizer (H : Set T) := by
    rw [Subgroup.normalizer_eq_top]
    exact Subgroup.mem_top t
  let i : T →* Subgroup.normalizer (H : Set T) :=
    { toFun t := ⟨t, hn t⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hi : Continuous i := continuous_id.subtype_mk _
  let τ := σ.toMonoidHom.comp ((QuotientGroup.mk' _).comp i)
  have hτ (t : T) : τ t = 1 ↔ t ∈ H := by
    refine (map_eq_one_iff σ hσ).trans ((QuotientGroup.eq_one_iff _).trans ?_)
    exact Subgroup.mem_subgroupOf
  have hc : Continuous τ := σ.continuous_toFun.comp (QuotientGroup.continuous_mk.comp hi)
  let I := τ.range
  have hIc : IsClosed (I : Set (Matrix.orthogonalGroup (Fin r) ℝ)) := by
    rw [MonoidHom.coe_range]
    exact (isCompact_range hc).isClosed
  have hI := isFiniteDimRealLieGroup_of_isClosed hIc
  have : CompactSpace I := isCompact_iff_compactSpace.mp hIc.isCompact
  have : ConnectedSpace I := isConnected_iff_connectedSpace.mp (by
    rw [MonoidHom.coe_range]
    exact isConnected_range hc)
  have : IsMulCommutative I := ⟨⟨by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    exact Subtype.ext (by simp only [Subgroup.coe_mul, ← map_mul, mul_comm a b])⟩⟩
  obtain ⟨d, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hI
  have h0 : τ.rangeRestrict t ≠ 1 := fun h ↦ ht ((hτ t).1 (congrArg Subtype.val h))
  obtain ⟨j, hj⟩ : ∃ j, e (τ.rangeRestrict t) j ≠ 1 := by
    by_contra! h
    exact h0 (e.injective ((funext h).trans (map_one e).symm))
  refine ⟨⟨(Pi.evalMonoidHom (fun _ ↦ Circle) j).comp (e.toMulEquiv.toMonoidHom.comp
    τ.rangeRestrict), (continuous_apply j).comp (e.continuous.comp (hc.subtype_mk _))⟩, hj,
    fun h hh ↦ ?_⟩
  have h1 : τ.rangeRestrict h = 1 := Subtype.ext ((hτ h).2 hh)
  change e (τ.rangeRestrict h) j = 1
  rw [h1, map_one]
  rfl

/-! ### Weights -/

/-- The continuous character with the weight `a`. -/
def char (a : Fin k → ℤ) : T →ₜ* Circle := ⟨torusChar a, continuous_torusChar a⟩

theorem exists_weight (χ : T →ₜ* Circle) : ∃ a : Fin k → ℤ, χ = char a := by
  have h (i : Fin k) := (χ.comp (torusIncl i)).existsUnique_circle_eq_zpow
  choose a ha _ using h
  refine ⟨a, DFunLike.ext _ _ fun t ↦ ?_⟩
  have ht : t = ∏ i, torusIncl i (t i) := (Finset.univ_prod_mulSingle t).symm
  refine Eq.trans ?_ (torusChar_apply a t).symm
  conv_lhs => rw [ht, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ ha i (t i)

theorem char_zero : char (0 : Fin k → ℤ) = 1 :=
  DFunLike.ext _ _ fun t ↦ (torusChar_apply 0 t).trans (Finset.prod_eq_one fun _ _ ↦ zpow_zero _)

section Class

variable (K : Type) [Field K]

theorem characterChern_inv {G : Type} [Group G] [TopologicalSpace G] (χ : G →ₜ* Circle) :
    characterChern K χ⁻¹ = -characterChern K χ := by
  have h := characterChern_mul K χ⁻¹ χ
  rw [inv_mul_cancel, characterChern_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem characterChern_zpow {G : Type} [Group G] [TopologicalSpace G] (χ : G →ₜ* Circle) (m : ℤ) :
    characterChern K (χ ^ m) = m • characterChern K χ := by
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [zpow_natCast, characterChern_pow, natCast_zsmul]
  · rw [zpow_neg, zpow_natCast, characterChern_inv, characterChern_pow, neg_smul, natCast_zsmul]

/-- The class of the character with the weight `a` is `∑ aᵢ tᵢ`. -/
theorem characterChern_char (a : Fin k → ℤ) :
    characterChern K (char a) = ∑ i, a i • torusChern K i := by
  have h : char a = ∏ i, torusProj i ^ a i := DFunLike.ext _ _ fun t ↦ by
    refine (torusChar_apply a t).trans ?_
    let e : (T →ₜ* Circle) →* Circle :=
      { toFun := fun χ ↦ χ t, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    refine Eq.trans ?_ (map_prod e _ _).symm
    exact Finset.prod_congr rfl fun i _ ↦ (map_zpow e (torusProj i) (a i)).symm
  rw [h]
  have h1 (s : Finset (Fin k)) : characterChern K (∏ i ∈ s, torusProj i ^ a i) =
      ∑ i ∈ s, a i • torusChern K i := by
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, characterChern_one]
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, characterChern_mul, ih, characterChern_zpow]
      rfl
  exact h1 _

end Class

/-- The form `∑ aᵢ tᵢ` corresponds to the class of the character with the weight `a`. -/
theorem torusRingEquiv_weightForm (a : Fin k → ℤ) : torusRingEquiv ℚ k (weightForm a) =
    cohomologyOf 2 (characterChern ℚ (char a)) := by
  rw [weightForm, map_sum, characterChern_char, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, torusRingEquiv_X, ← algebraMap_eq, AlgEquiv.commutes, ← Algebra.smul_def,
    ← map_smul, Int.cast_smul_eq_zsmul]

/-! ### Products of classes of characters -/

/-- The products of the classes `c(χ)` of the characters `χ` with the property `P`. -/
def classes (K : Type) [CommRing K] (P : (T →ₜ* Circle) → Prop) :
    Submonoid (CohomologyRing K (TopCat.of (MilnorJoin.Base T))) :=
  Submonoid.closure {s | ∃ χ, P χ ∧ cohomologyOf 2 (characterChern K χ) = s}

theorem classes_mono {K : Type} [CommRing K] {P Q : (T →ₜ* Circle) → Prop} (h : ∀ χ, P χ → Q χ) :
    classes K P ≤ classes K Q :=
  Submonoid.closure_mono fun _ ⟨χ, hχ, hs⟩ ↦ ⟨χ, h χ hχ, hs⟩

/-- The class of a family of characters. -/
theorem cupProd_mem_classes {K : Type} [CommRing K] {P : (T →ₜ* Circle) → Prop} {r : ℕ}
    (χ : Fin r → (T →ₜ* Circle)) (hχ : ∀ j, P (χ j)) :
    cohomologyOf (2 * r) (Volovikov.cupProd (TopCat.of (MilnorJoin.Base T)) 2 r
      fun j ↦ characterChern K (χ j)) ∈ classes K P := by
  induction r with
  | zero => exact cohomologyOf_one (K := K) ▸ Submonoid.one_mem _
  | succ r ih =>
    have h₀ : cohomologyOf 2 (characterChern K (χ 0)) ∈ classes K P :=
      Submonoid.subset_closure ⟨χ 0, hχ 0, rfl⟩
    have h := Submonoid.mul_mem _ h₀ (ih (fun j ↦ χ j.succ) fun j ↦ hχ _)
    rw [cohomologyOf_mul (show 2 + 2 * r = 2 * (r + 1) by ring)] at h
    exact h

/-- Induction over the products of classes: the corresponding polynomials. -/
theorem symm_mem {P : (T →ₜ* Circle) → Prop} (M : Submonoid (MvPolynomial (Fin k) ℚ))
    (hM : ∀ a : Fin k → ℤ, P (char a) → weightForm a ∈ M)
    {s : CohomologyRing ℚ (TopCat.of (MilnorJoin.Base T))} (hs : s ∈ classes ℚ P) :
    (torusRingEquiv ℚ k).symm s ∈ M := by
  induction hs using Submonoid.closure_induction with
  | mem s hs =>
    obtain ⟨χ, hχ, rfl⟩ := hs
    obtain ⟨a, rfl⟩ := exists_weight χ
    rw [← torusRingEquiv_weightForm, AlgEquiv.symm_apply_apply]
    exact hM a hχ
  | one => rw [map_one]; exact M.one_mem
  | mul x y _ _ hx hy => rw [map_mul]; exact M.mul_mem hx hy

theorem weightForm_mem_global {a : Fin k → ℤ} (ha : char a ≠ 1) :
    weightForm a ∈ (torusForms k).global := by
  have h0 : a ≠ 0 := by
    rintro rfl
    exact ha char_zero
  obtain ⟨d, b, hd, hb, rfl⟩ := exists_primitive_smul h0
  let H : Subtorus k := ⟨_, b, hb, rfl⟩
  have h1 : Associated (weightForm b) ((torusForms k).s H) := by
    refine associated_of_dvd_dvd ((weightForm_dvd_iff hb _).2 ?_)
      ((weightForm_dvd_iff (weight_primitive H) _).2 ?_)
    · exact (weight_ker H).ge
    · exact (weight_ker H).le
  refine Submonoid.subset_closure (Or.inr ⟨H, Associated.trans ?_ h1⟩)
  rw [weightForm_smul]
  have hu : IsUnit (C (d : ℚ) : MvPolynomial (Fin k) ℚ) :=
    (isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hd)).map C
  exact (associated_isUnit_mul_left_iff hu).2 (Associated.refl _)

/-- The products of the classes of nontrivial characters correspond to the products of the forms
`s_H`, up to units. -/
theorem mem_global {s : CohomologyRing ℚ (TopCat.of (MilnorJoin.Base T))}
    (hs : s ∈ classes ℚ fun χ : T →ₜ* Circle ↦ χ ≠ 1) :
    (torusRingEquiv ℚ k).symm s ∈ (torusForms k).global :=
  symm_mem _ (fun _ ↦ weightForm_mem_global) hs

/-- `s_H` divides the form of a character if and only if `H` lies in the kernel. -/
theorem dvd_weightForm_iff (H : Subtorus k) (a : Fin k → ℤ) :
    (torusForms k).s H ∣ weightForm a ↔ ∀ h ∈ H.1, char a h = 1 := by
  refine (weightForm_dvd_iff (weight_primitive H) a).trans ?_
  rw [weight_ker]
  rfl

/-- `s_H` does not divide products of classes of characters that are nontrivial on `H`. -/
theorem not_dvd (H : Subtorus k) {s : CohomologyRing ℚ (TopCat.of (MilnorJoin.Base T))}
    (hs : s ∈ classes ℚ fun χ : T →ₜ* Circle ↦ ∃ h ∈ H.1, χ h ≠ 1) :
    ¬ (torusForms k).s H ∣ (torusRingEquiv ℚ k).symm s := by
  let M : Submonoid (MvPolynomial (Fin k) ℚ) :=
    { carrier := {f | ¬ (torusForms k).s H ∣ f}
      one_mem' := ((torusForms k).prime H).not_dvd_one
      mul_mem' := fun ha hb h ↦ (((torusForms k).prime H).dvd_or_dvd h).elim ha hb }
  refine symm_mem M (fun a ⟨h, hh, hne⟩ hd ↦ ?_) hs
  exact hne ((dvd_weightForm_iff H a).1 hd h hh)

/-- A product of classes of nontrivial characters that are trivial on `H` is a power of `s_H`, up to
a unit. -/
theorem exists_associated_pow (H : Subtorus k)
    {s : CohomologyRing ℚ (TopCat.of (MilnorJoin.Base T))}
    (hs : s ∈ classes ℚ fun χ : T →ₜ* Circle ↦ χ ≠ 1 ∧ ∀ h ∈ H.1, χ h = 1) :
    ∃ N, Associated ((torusRingEquiv ℚ k).symm s) ((torusForms k).s H ^ N) := by
  let M : Submonoid (MvPolynomial (Fin k) ℚ) :=
    { carrier := {f | ∃ N, Associated f ((torusForms k).s H ^ N)}
      one_mem' := ⟨0, by rw [pow_zero]⟩
      mul_mem' := fun ⟨N, hN⟩ ⟨N', hN'⟩ ↦ ⟨N + N', by rw [pow_add]; exact hN.mul_mul hN'⟩ }
  refine symm_mem M (fun a ⟨h1, h2⟩ ↦ ⟨1, ?_⟩) hs
  rw [pow_one]
  have h3 := (dvd_weightForm_iff H a).2 h2
  obtain ⟨m, hm⟩ := ((torusForms k).mem_global_iff _).1 (weightForm_mem_global h1)
  have h0 : a ≠ 0 := by
    rintro rfl
    exact h1 char_zero
  obtain ⟨d, b, hd, hb, rfl⟩ := exists_primitive_smul h0
  have hu : IsUnit (C (d : ℚ) : MvPolynomial (Fin k) ℚ) :=
    (isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hd)).map C
  let J : Subtorus k := ⟨_, b, hb, rfl⟩
  have h4 : Associated (weightForm b) ((torusForms k).s J) := by
    refine associated_of_dvd_dvd ((weightForm_dvd_iff hb _).2 ?_)
      ((weightForm_dvd_iff (weight_primitive J) _).2 ?_)
    · exact (weight_ker J).ge
    · exact (weight_ker J).le
  rw [weightForm_smul] at h3 ⊢
  have h5 := (((torusForms k).prime H).associated_of_dvd ((torusForms k).prime J)
    ((hu.dvd_mul_left.1 h3).trans h4.dvd))
  exact ((associated_isUnit_mul_left_iff hu).2 (Associated.refl _)).trans (h4.trans h5.symm)

end TopComb.TorusWeights
