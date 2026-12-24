module

public import TopComb.BurnsideRingLie.CokernelExponent
public import TopComb.BurnsideRingLie.RationalSpectrum
public import TopComb.LieGroups.BoundedWeylGroups.WeylGroupComponents

/-!
# The least integral denominator of the Burnside ring

T. tom Dieck, *A finiteness theorem for the Burnside ring of a compact Lie
group*, Theorems 1 and 2, p. 92. In the total quotient ring the rational
mark map identifies the integral closure with the integral locally constant
functions. This gives the exact denominator, including its minimality.
-/

@[expose] public section

open TensorProduct

namespace TopComb.LieBurnsideRing

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

omit [T2Space G] in
/-- Theorem 1. A strict uniform bound on the number of components of every
Weyl group. Nonvanishing rules out infinite index. -/
theorem weyl_component_bound :
    ∃ b : ℕ, 0 < b ∧ ∀ H : Subgroup G, IsClosed (H : Set G) →
      0 < (Subgroup.connectedComponentOfOne (NormalizerQuotient H)).index ∧
      (Subgroup.connectedComponentOfOne (NormalizerQuotient H)).index < b := by
  obtain ⟨b, hb⟩ := exists_forall_index_weylGroup_le hG.out
  exact ⟨b + 1, Nat.succ_pos b, fun H hH =>
    ⟨Nat.pos_of_ne_zero (hb H hH).1, Nat.lt_succ_of_le (hb H hH).2⟩⟩

/-- Multiplication by m takes the integral closure into the image of A(G).
The total quotient ring is given by its tensor model. -/
def ClearsIntegralClosure (m : ℕ) : Prop :=
  ∀ t ∈ integralClosure (LieBurnsideRing G) (ℚ ⊗[ℤ] LieBurnsideRing G),
    ∃ a : LieBurnsideRing G, (1 : ℚ) ⊗ₜ[ℤ] a = m • t

/-- Clearing denominators on the integral closure is equivalent to clearing
the cokernel of the integral mark map. -/
theorem clearsIntegralClosure_iff_marks (m : ℕ) :
    ClearsIntegralClosure G m ↔ ∀ z, (m : ℤ) • z ∈ (ghost G).range := by
  constructor
  · intro h z
    obtain ⟨t, ht⟩ := (bijective_rationalGhost G).surjective (z.map (Int.castRingHom ℚ))
    have he (c) : rationalGhost G t c = (z c : ℚ) := by rw [ht]; rfl
    obtain ⟨a, ha⟩ := h t ((isIntegral_iff t).mpr ⟨z, he⟩)
    refine ⟨a, ?_⟩
    have hh := congrArg (rationalGhost G) ha
    rw [rationalGhost_tmul, one_smul, map_nsmul] at hh
    ext c
    have hv := DFunLike.congr_fun hh c
    rw [ghostRat_apply, LocallyConstant.smul_apply, he, nsmul_eq_mul] at hv
    rw [LocallyConstant.smul_apply, zsmul_eq_mul]
    exact_mod_cast hv
  · intro h t ht
    obtain ⟨z, hz⟩ := (isIntegral_iff t).mp ht
    obtain ⟨a, ha⟩ := h z
    refine ⟨a, injective_rationalGhost G ?_⟩
    rw [rationalGhost_tmul, one_smul, map_nsmul]
    ext c
    rw [ghostRat_apply, ha, LocallyConstant.smul_apply, LocallyConstant.smul_apply, hz,
      zsmul_eq_mul, nsmul_eq_mul]
    simp

/-- A natural number clears the integral closure precisely when all finite
Weyl group orders divide it. -/
theorem clearsIntegralClosure_iff (m : ℕ) :
    ClearsIntegralClosure G m ↔ weylExponent G ∣ m := by
  rw [clearsIntegralClosure_iff_marks, forall_smul_mem_range_ghost_iff]
  exact Int.natCast_dvd_natCast

/-- Theorem 2. The least positive denominator of the integral closure in
the total quotient ring exists and is the lcm of the finite Weyl orders. -/
theorem least_integral_denominator :
    IsFractionRing (LieBurnsideRing G) (ℚ ⊗[ℤ] LieBurnsideRing G) ∧
    ∃ n : ℕ, IsLeast {m : ℕ | 0 < m ∧ ClearsIntegralClosure G m} n ∧
      ∀ m : ℕ, n ∣ m ↔ ∀ H : SubgroupSpace G, Finite (NormalizerQuotient H.toSubgroup) →
        Nat.card (NormalizerQuotient H.toSubgroup) ∣ m := by
  refine ⟨isFractionRing G, weylExponent G, ⟨⟨Nat.pos_of_ne_zero (weylExponent_ne_zero G),
    (clearsIntegralClosure_iff G _).mpr dvd_rfl⟩, ?_⟩, fun _ => weylExponent_dvd_iff_subgroup⟩
  exact fun _ hm => Nat.le_of_dvd hm.1 ((clearsIntegralClosure_iff G _).mp hm.2)

/-- For finite groups the trivial subgroup already realizes the least denominator. -/
theorem weylExponent_eq_card [Finite G] : weylExponent G = Nat.card G := by
  apply Nat.dvd_antisymm
  · refine weylExponent_dvd_iff_subgroup.mpr fun H _ => ?_
    let N := Subgroup.normalizer (H.toSubgroup : Set G)
    exact (H.toSubgroup.subgroupOf N).index_dvd_card.trans N.card_subgroup_dvd_card
  · have h := weylExponent_dvd_iff_subgroup.mp (dvd_refl (weylExponent G))
      (SubgroupSpace.trivialSubgroup G) inferInstance
    change (⊥ : Subgroup G).relIndex (Subgroup.normalizer ((⊥ : Subgroup G) : Set G)) ∣ _ at h
    rwa [Subgroup.normalizer_eq_top, Subgroup.relIndex_bot_left,
      Nat.card_congr Subgroup.topEquiv.toEquiv] at h

/-- For a torus the only subgroup with finite Weyl group is the whole group. -/
theorem weylExponent_eq_one_of_torus [ConnectedSpace G] [IsMulCommutative G] :
    weylExponent G = 1 := by
  apply Nat.eq_one_of_dvd_one
  refine weylExponent_dvd_iff_subgroup.mpr fun H hH => ?_
  have hn := Nat.card_pos (α := NormalizerQuotient H.toSubgroup)
  change 0 < H.toSubgroup.relIndex (Subgroup.normalizer (H.toSubgroup : Set G)) at hn
  change H.toSubgroup.relIndex (Subgroup.normalizer (H.toSubgroup : Set G)) ∣ 1
  rw [Subgroup.normalizer_eq_top, Subgroup.relIndex_top_right] at hn ⊢
  have : H.toSubgroup.FiniteIndex := ⟨hn.ne'⟩
  have hc : IsClopen (H.toSubgroup : Set G) :=
    ⟨H.isClosed, H.toSubgroup.isOpen_of_isClosed_of_finiteIndex H.isClosed⟩
  have he : H.toSubgroup = ⊤ := SetLike.coe_injective (hc.eq_univ ⟨1, H.toSubgroup.one_mem⟩)
  rw [Subgroup.index_eq_one.mpr he]

end TopComb.LieBurnsideRing
