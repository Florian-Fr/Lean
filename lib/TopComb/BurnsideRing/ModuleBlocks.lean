module

public import TopComb.BurnsideRing.StableElements

/-!
# Localizing a module over the p-local Burnside ring

The summand cut out by e(H) realizes localization at q(H,p) on any p-local module.
The argument applies to any pair of linear maps splitting this idempotent, including
the projection onto the stable elements in a Mackey functor.
-/

@[expose] public section

noncomputable section

namespace TopComb.BurnsideRing

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
  {H : Subgroup G} (hH : ¬ p ∣ Nat.card H.WeylGroup)

/-- A denominator outside q(H,p) has an inverse on the summand e(H). -/
theorem exists_mul_blockIdempotent {a : BurnsideRing G} (ha : a ∉ primeIdeal H p) :
    ∃ w : PLocal G p,
      algebraMap (BurnsideRing G) (PLocal G p) a * w * blockIdempotent hH =
        blockIdempotent hH := by
  obtain ⟨t, n, hn, ht⟩ := exists_mul_sub_mem ha
  let d : pSubmonoid G p := ⟨n, n, hn, rfl⟩
  let b := orbitClass (OrbitType.mk H)
  have hb : b ∈ familyIdeal (subconjFamily H) :=
    orbitClass_mem_familyIdeal (show H ∈ subconjFamily H from le_refl (OrbitType.mk H))
  let w := IsLocalization.mk' (PLocal G p) t d
  refine ⟨w, ext_pMark fun K => ?_⟩
  rw [map_mul]
  by_cases h : primeIdeal K p = primeIdeal H p
  · have hbn : mark K b ≠ 0 := by
      intro he
      have h' : b ∈ primeIdeal H p := by
        rw [← h, mem_primeIdeal, he]
        exact dvd_zero _
      rw [mem_primeIdeal, mark_orbitClass_mk_self] at h'
      exact not_dvd_int hH h'
    have hm := mark_eq_zero_of_mem_offBlock hH h (ht b hb)
    rw [map_sub, map_mul, map_mul (mark K) (n : BurnsideRing G), map_intCast,
      Int.cast_id, sub_eq_zero] at hm
    have he := mul_right_cancel₀ hbn hm
    have hw := congrArg (pMark p K) (IsLocalization.mk'_spec (PLocal G p) t d)
    rw [map_mul, pMark_algebraMap, pMark_algebraMap] at hw
    change pMark p K w * (mark K (n : BurnsideRing G) : ℚ) = _ at hw
    rw [map_intCast, Int.cast_id] at hw
    have hd : (n : ℚ) ≠ 0 := by
      exact_mod_cast (show n ≠ 0 from fun h => hn (h.symm ▸ dvd_zero _))
    apply mul_right_cancel₀ hd
    rw [pMark_blockIdempotent_eq_one hH h, mul_one, one_mul, map_mul, pMark_algebraMap,
      mul_assoc, hw, ← Int.cast_mul, ← map_mul, he]
  · rw [pMark_blockIdempotent_eq_zero hH h, mul_zero]

/-- A scalar outside q(H,p) annihilates the complementary summand. -/
theorem exists_mul_blockIdempotent_eq_self :
    ∃ a ∉ primeIdeal H p, algebraMap (BurnsideRing G) (PLocal G p) a * blockIdempotent hH =
      algebraMap (BurnsideRing G) (PLocal G p) a := by
  obtain ⟨a, ha, hz⟩ := exists_block_multiplier (p := p) H
  refine ⟨a, ha, ext_pMark fun K => ?_⟩
  rw [map_mul, pMark_algebraMap]
  by_cases h : primeIdeal K p = primeIdeal H p
  · rw [pMark_blockIdempotent_eq_one hH h, mul_one]
  · rw [hz K h, Int.cast_zero, zero_mul]

section

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  [Module (PLocal G p) X] [Module (PLocal G p) Y]
  [Module (BurnsideRing G) X] [Module (BurnsideRing G) Y]
  [IsScalarTower (BurnsideRing G) (PLocal G p) X]
  [IsScalarTower (BurnsideRing G) (PLocal G p) Y]

/-- IV (10.3) for a module supported on the idempotent e(H). -/
theorem bijective_smul_of_block (he : ∀ y : Y, blockIdempotent hH • y = y)
    {a : BurnsideRing G} (ha : a ∉ primeIdeal H p) :
    Function.Bijective fun y : Y => a • y := by
  obtain ⟨w, hw⟩ := exists_mul_blockIdempotent hH ha
  have h (y : Y) : a • w • y = y := by
    rw [← IsScalarTower.algebraMap_smul (PLocal G p) a, ← mul_smul]
    conv_lhs => arg 2; rw [← he y]
    rw [← mul_smul, hw, he]
  exact ⟨fun x y hxy => by
    change a • x = a • y at hxy
    rw [← h x, ← h y, smul_comm a, smul_comm a, hxy],
    fun y => ⟨w • y, h y⟩⟩

/-- Splitting e(H) gives the localization map at q(H,p), with no finiteness
or torsion hypothesis on the modules. -/
theorem isLocalizedModule_of_block (f : X →ₗ[PLocal G p] Y) (g : Y →ₗ[PLocal G p] X)
    (hf : ∀ y, f (g y) = y) (hg : ∀ x, g (f x) = blockIdempotent hH • x) :
    IsLocalizedModule (primeIdeal H p).primeCompl (f.restrictScalars (BurnsideRing G)) where
  map_units a := by
    rw [Module.End.isUnit_iff]
    apply bijective_smul_of_block hH _ a.2
    intro y
    calc
      _ = blockIdempotent hH • f (g y) := by rw [hf]
      _ = y := by rw [← map_smul, ← hg, hf, hf]
  surj y := by
    refine ⟨⟨g y, 1⟩, ?_⟩
    change (1 : BurnsideRing G) • y = f (g y)
    rw [one_smul, hf]
  exists_of_eq {x y} hxy := by
    obtain ⟨a, ha, he⟩ := exists_mul_blockIdempotent_eq_self hH
    have h := congrArg g (show f x = f y from hxy)
    rw [hg, hg] at h
    refine ⟨⟨a, ha⟩, ?_⟩
    change a • x = a • y
    rw [← IsScalarTower.algebraMap_smul (PLocal G p) a,
      ← IsScalarTower.algebraMap_smul (PLocal G p) a, ← he, mul_smul, mul_smul, h]

end

/-- A collection of splittings of the block idempotents assembles to a product
isomorphism. The inverse is the sum of the chosen sections. -/
def splitBlockProductEquiv {X : Type*} [AddCommMonoid X] [Module (PLocal G p) X]
    {Y : DefiningClass G p → Type*} [∀ i, AddCommMonoid (Y i)] [∀ i, Module (PLocal G p) (Y i)]
    (f : ∀ i, X →ₗ[PLocal G p] Y i) (g : ∀ i, Y i →ₗ[PLocal G p] X)
    (hf : ∀ i y, f i (g i y) = y) (hg : ∀ i x, g i (f i x) = blockIdempotent i.2 • x) :
    X ≃ₗ[PLocal G p] ∀ i, Y i := by
  classical
  let := Fintype.ofFinite (DefiningClass G p)
  refine LinearEquiv.ofLinearMap (LinearMap.pi f)
    (∑ i, (g i).comp (LinearMap.proj i)) ?_ ?_
  · apply LinearMap.ext
    intro y
    funext i
    have he (j : DefiningClass G p) : blockIdempotent j.2 • g j (y j) = g j (y j) := by
      rw [← hg, hf]
    change f i ((∑ j, (g j).comp (LinearMap.proj j)) y) = y i
    rw [LinearMap.sum_apply, map_sum, Finset.sum_eq_single i]
    · exact hf i _
    · intro j _ hji
      change f i (g j (y j)) = 0
      have hi : Function.Injective (g i) := Function.LeftInverse.injective (hf i)
      apply hi
      rw [hg, map_zero, ← he j, ← mul_smul, blockIdempotent_mul_eq_zero hji.symm, zero_smul]
    · simp
  · apply LinearMap.ext
    intro x
    change (∑ j, (g j).comp (LinearMap.proj j)) (LinearMap.pi f x) = x
    rw [LinearMap.sum_apply]
    change (∑ j, g j (f j x)) = x
    simp_rw [hg]
    rw [← Finset.sum_smul, sum_blockIdempotent, one_smul]

end TopComb.BurnsideRing
