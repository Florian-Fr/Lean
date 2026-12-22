module

public import TopComb.BurnsideRing.FamilyIdeals

/-!
# The p-local Burnside idempotents and the family quotients

T. tom Dieck, *Transformation Groups* (1987), IV (10.14), p. 290, for finite groups.

The marks of `blockIdempotent hH` are the characteristic function of the block of `H`,
i.e. the subgroups `K` with `q(K,p) = q(H,p)`. We construct it as a multiple of `[G/H]`.
This also gives the weight used to recover a stable element by induction in (10.15).
The principal ideal it generates is the localization of the family quotient, via
`[x] ↦ e(H) · x`.
-/

@[expose] public section

noncomputable section

open MulAction

namespace TopComb.BurnsideRing

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- The Burnside ring with the integers prime to `p` inverted. -/
abbrev PLocal (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :=
  Localization (pSubmonoid G p)

/-- The mark at `K`, extended to the p-local ring, with values in the rationals. -/
def pMark (p : ℕ) [Fact p.Prime] (K : Subgroup G) : PLocal G p →+* ℚ :=
  IsLocalization.lift (M := pSubmonoid G p) (g := (Int.castRingHom ℚ).comp (mark K)) (by
    rintro ⟨_, n, hn, rfl⟩
    have hn' : n ≠ 0 := fun h => hn (h.symm ▸ dvd_zero _)
    simpa using (isUnit_iff_ne_zero.mpr (show (n : ℚ) ≠ 0 by exact_mod_cast hn')))

@[simp]
lemma pMark_algebraMap (K : Subgroup G) (x : BurnsideRing G) :
    pMark p K (algebraMap (BurnsideRing G) (PLocal G p) x) = mark K x :=
  IsLocalization.lift_eq _ _

lemma pMark_of_isConjugate {K L : Subgroup G} (h : Subgroup.IsConjugate K L) :
    pMark p K = pMark p L := by
  apply IsLocalization.ringHom_ext (pSubmonoid G p)
  ext x
  simp [mark_eq_of_isConjugate h]

/-- Localized marks still separate points. -/
theorem ext_pMark {x y : PLocal G p} (h : ∀ K : Subgroup G, pMark p K x = pMark p K y) :
    x = y := by
  obtain ⟨a, b, d, ha, hb⟩ := IsLocalization.surj₂ (pSubmonoid G p) _ x y
  apply (IsLocalization.map_units (PLocal G p) d).mul_right_cancel
  rw [ha, hb]
  suffices a = b by rw [this]
  refine ext_mark fun K => Int.cast_injective (α := ℚ) ?_
  rw [← pMark_algebraMap (p := p), ← pMark_algebraMap (p := p), ← ha, ← hb, map_mul,
    map_mul, h K]

/-- A multiplier supported on the `q(H,p)`-block, outside `q(H,p)` itself. -/
lemma exists_block_multiplier (H : Subgroup G) :
    ∃ s ∉ primeIdeal H p, ∀ K : Subgroup G, primeIdeal K p ≠ primeIdeal H p → mark K s = 0 := by
  classical
  have := Fintype.ofFinite (OrbitType G)
  obtain ⟨s, hs, h⟩ := exists_notMem_mark_eq_zero H
    (Finset.univ.filter fun o : OrbitType G => primeIdeal o.out p ≠ primeIdeal H p)
    fun _ ho => (Finset.mem_filter.mp ho).2
  refine ⟨s, hs, fun K hK => ?_⟩
  have hc := OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk K))
  rw [← mark_eq_of_isConjugate hc]
  exact h _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rwa [primeIdeal_eq_of_isConjugate hc]⟩)

/-- Marks in the block vanish on the omitted family. -/
lemma mark_eq_zero_of_mem_offBlock {H K : Subgroup G} (hH : ¬ p ∣ Nat.card H.WeylGroup)
    (hK : primeIdeal K p = primeIdeal H p) {x : BurnsideRing G}
    (hx : x ∈ familyIdeal (subconjFamily H \ primeFamily H p)) : mark K x = 0 := by
  obtain ⟨s, hs, h⟩ := exists_notMem_mul_eq_zero hH hx
  have hne : mark K s ≠ 0 := fun he => hs (by rw [← hK, mem_primeIdeal, he]; exact dvd_zero _)
  apply_fun mark K at h
  rw [map_mul, map_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hne

/-- Invert the class of the orbit on the chosen block and vanish on all other blocks. -/
theorem exists_blockWeight {H : Subgroup G} (hH : ¬ p ∣ Nat.card H.WeylGroup) :
    ∃ w : PLocal G p, ∀ K : Subgroup G,
      (primeIdeal K p = primeIdeal H p →
        pMark p K w * (mark K (orbitClass (OrbitType.mk H)) : ℚ) = 1) ∧
      (primeIdeal K p ≠ primeIdeal H p → pMark p K w = 0) := by
  obtain ⟨s, hs, hs0⟩ := exists_block_multiplier (p := p) H
  let b := orbitClass (OrbitType.mk H)
  have hb : b ∉ primeIdeal H p := by
    rw [mem_primeIdeal, mark_orbitClass_mk_self]
    exact not_dvd_int hH
  have hsb : s * b ∉ primeIdeal H p := fun h =>
    hb ((Ideal.IsPrime.mem_or_mem inferInstance h).resolve_left hs)
  obtain ⟨t, n, hn, ht⟩ := exists_mul_sub_mem hsb
  let d : pSubmonoid G p := ⟨n, n, hn, rfl⟩
  let w := IsLocalization.mk' (PLocal G p) (s * t) d
  refine ⟨w, fun K => ?_⟩
  have hd : (n : ℚ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 from fun h => hn (h.symm ▸ dvd_zero _))
  have hw := congrArg (pMark p K) (IsLocalization.mk'_spec (PLocal G p) (s * t) d)
  rw [map_mul, pMark_algebraMap, pMark_algebraMap, map_mul] at hw
  change pMark p K w * (mark K (n : BurnsideRing G) : ℚ) = _ at hw
  rw [map_intCast, Int.cast_id] at hw
  constructor
  · intro hK
    have hbn : mark K b ≠ 0 := fun he => hb (by rw [← hK, mem_primeIdeal, he]; exact dvd_zero _)
    have hmem : b ∈ familyIdeal (subconjFamily H) :=
      orbitClass_mem_familyIdeal (show H ∈ subconjFamily H from le_refl (OrbitType.mk H))
    have he := mark_eq_zero_of_mem_offBlock hH hK (ht b hmem)
    rw [map_sub, map_mul, map_mul (mark K) (n : BurnsideRing G), map_intCast, Int.cast_id,
      sub_eq_zero] at he
    have he' := mul_right_cancel₀ hbn he
    rw [map_mul, map_mul] at he'
    apply mul_right_cancel₀ hd
    change pMark p K w * (mark K b : ℚ) * n = _
    rw [mul_right_comm, hw, one_mul, Int.cast_mul, mul_right_comm, ← Int.cast_mul,
      ← Int.cast_mul, he']
  · intro hK
    rw [hs0 K hK, zero_mul, Int.cast_zero] at hw
    exact (mul_eq_zero.mp hw).resolve_right hd

variable {H : Subgroup G} (hH : ¬ p ∣ Nat.card H.WeylGroup)

/-- The inverse of `[G/H]` on the block of `H`, zero elsewhere. -/
def blockWeight : PLocal G p := (exists_blockWeight hH).choose

/-- The idempotent `e(H)` of tom Dieck IV (10.14). -/
def blockIdempotent : PLocal G p :=
  blockWeight hH * algebraMap (BurnsideRing G) (PLocal G p) (orbitClass (OrbitType.mk H))

lemma pMark_blockIdempotent_eq_one {K : Subgroup G} (hK : primeIdeal K p = primeIdeal H p) :
    pMark p K (blockIdempotent hH) = 1 := by
  rw [blockIdempotent, map_mul, pMark_algebraMap]
  exact ((exists_blockWeight hH).choose_spec K).1 hK

lemma pMark_blockIdempotent_eq_zero {K : Subgroup G} (hK : primeIdeal K p ≠ primeIdeal H p) :
    pMark p K (blockIdempotent hH) = 0 := by
  have hw : pMark p K (blockWeight hH) = 0 := ((exists_blockWeight hH).choose_spec K).2 hK
  rw [blockIdempotent, map_mul, hw, zero_mul]

theorem isIdempotentElem_blockIdempotent : IsIdempotentElem (blockIdempotent hH) := by
  refine ext_pMark fun K => ?_
  rw [map_mul]
  by_cases h : primeIdeal K p = primeIdeal H p
  · rw [pMark_blockIdempotent_eq_one hH h, one_mul]
  · rw [pMark_blockIdempotent_eq_zero hH h, zero_mul]

/-- The principal ideal `e(H) A(G)_(p)`. -/
def blockIdeal : Ideal (PLocal G p) :=
  Ideal.span {blockIdempotent hH}

/-- **tom Dieck IV (10.14)**, first equality. Multiplying by `e(H)` gives the same
ideal on the full ring as on the localized family ideal. -/
theorem blockIdeal_mul_map_familyIdeal :
    blockIdeal hH * Ideal.map (algebraMap (BurnsideRing G) (PLocal G p))
      (familyIdeal (subconjFamily H)) = blockIdeal hH := by
  refine le_antisymm Ideal.mul_le_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  have he : blockIdempotent hH ∈ Ideal.map (algebraMap (BurnsideRing G) (PLocal G p))
      (familyIdeal (subconjFamily H)) :=
    Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _
      (orbitClass_mem_familyIdeal (show H ∈ subconjFamily H from le_refl (OrbitType.mk H))))
  exact Ideal.mem_span_singleton_mul.mpr
    ⟨_, he, isIdempotentElem_blockIdempotent hH⟩

/-- Multiplication by `e(H)` on the original family ideal. -/
def toBlock : ↥(familyIdeal (subconjFamily H)) →ₗ[BurnsideRing G] ↥(blockIdeal hH) where
  toFun x := ⟨blockIdempotent hH * algebraMap (BurnsideRing G) (PLocal G p) x,
    Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)⟩
  map_add' x y := Subtype.ext (by simp only [Submodule.coe_add, map_add, mul_add])
  map_smul' a x := Subtype.ext (by
    simp only [Submodule.coe_smul_of_tower, smul_eq_mul, map_mul,
      RingHom.id_apply, Algebra.smul_def]
    ring)

lemma toBlock_eq_zero {x : ↥(familyIdeal (subconjFamily H))}
    (hx : (x : BurnsideRing G) ∈ familyIdeal (subconjFamily H \ primeFamily H p)) :
    toBlock hH x = 0 := by
  apply Subtype.ext
  change blockIdempotent hH * algebraMap (BurnsideRing G) (PLocal G p) x = 0
  refine ext_pMark fun K => ?_
  rw [map_mul, pMark_algebraMap, map_zero]
  by_cases h : primeIdeal K p = primeIdeal H p
  · rw [mark_eq_zero_of_mem_offBlock hH h hx, Int.cast_zero, mul_zero]
  · rw [pMark_blockIdempotent_eq_zero hH h, zero_mul]

/-- The quotient map in the direction `[x] ↦ e(H) · x`. -/
def quotientToBlock : FamilyQuotient (subconjFamily H) (subconjFamily H \ primeFamily H p) →ₗ[
    BurnsideRing G] ↥(blockIdeal hH) :=
  Submodule.liftQ _ (toBlock hH) fun _ hx => LinearMap.mem_ker.mpr (toBlock_eq_zero hH hx)

lemma quotientToBlock_mk (x : ↥(familyIdeal (subconjFamily H))) :
    (quotientToBlock hH (Submodule.Quotient.mk x) : PLocal G p) =
      blockIdempotent hH * algebraMap (BurnsideRing G) (PLocal G p) x := rfl

/-- The projection `[x] ↦ e(H) · x` has kernel annihilated by integers prime to `p`.
First annihilate `x` with a multiplier supported on the block. -/
lemma exists_smul_eq_zero_of_quotientToBlock_eq_zero
    (z : FamilyQuotient (subconjFamily H) (subconjFamily H \ primeFamily H p))
    (hz : quotientToBlock hH z = 0) : ∃ c : pSubmonoid G p, c • z = 0 := by
  induction z using Submodule.Quotient.induction_on with
  | H x =>
  obtain ⟨s, hs, hs0⟩ := exists_block_multiplier (p := p) H
  have hzero : s * (x : BurnsideRing G) = 0 := by
    refine ext_mark fun K => ?_
    rw [map_mul, map_zero]
    by_cases hK : primeIdeal K p = primeIdeal H p
    · have he := congrArg (fun y : ↥(blockIdeal hH) => pMark p K y) hz
      change pMark p K (quotientToBlock hH (Submodule.Quotient.mk x)) = pMark p K 0 at he
      rw [quotientToBlock_mk, map_mul, pMark_algebraMap, pMark_blockIdempotent_eq_one hH hK,
        one_mul, map_zero, Int.cast_eq_zero] at he
      rw [he, mul_zero]
    · rw [hs0 K hK, zero_mul]
  obtain ⟨t, n, hn, ht⟩ := exists_mul_sub_mem hs
  refine ⟨⟨n, n, hn, rfl⟩, ?_⟩
  rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap]
  have hc := ht x x.2
  rw [mul_right_comm, hzero, zero_mul, zero_sub, neg_mem_iff] at hc
  exact hc

/-- **tom Dieck IV (10.14)**, second isomorphism. The `e(H)`-summand, with the map
`[x] ↦ e(H) · x`, is the localization of `A(G; F_H, F'_H)` at `(p)`. -/
theorem isLocalizedModule_quotientToBlock :
    IsLocalizedModule (pSubmonoid G p) (quotientToBlock hH) where
  map_units d := by
    rw [Module.End.isUnit_iff]
    change Function.Bijective fun x : ↥(blockIdeal hH) => (d : BurnsideRing G) • x
    simp only [← IsScalarTower.algebraMap_smul (PLocal G p) (d : BurnsideRing G)]
    exact (IsLocalization.map_units (PLocal G p) d).smul_bijective
  surj y := by
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp y.2
    obtain ⟨⟨a, d⟩, ha⟩ := IsLocalization.surj (pSubmonoid G p) (z * blockWeight hH)
    let b := orbitClass (OrbitType.mk H)
    have hb : b ∈ familyIdeal (subconjFamily H) :=
      orbitClass_mem_familyIdeal (show H ∈ subconjFamily H from le_refl (OrbitType.mk H))
    let x : ↥(familyIdeal (subconjFamily H)) := ⟨a * b, Ideal.mul_mem_left _ _ hb⟩
    refine ⟨⟨Submodule.Quotient.mk x, d⟩, Subtype.ext ?_⟩
    change (d : BurnsideRing G) • (y : PLocal G p) =
      blockIdempotent hH * algebraMap (BurnsideRing G) (PLocal G p) (a * b)
    rw [Algebra.smul_def, hz, map_mul, ← ha]
    change _ * (blockIdempotent hH * z) = blockIdempotent hH *
      (z * blockWeight hH * _ * algebraMap (BurnsideRing G) (PLocal G p) b)
    have he : blockIdempotent hH * (blockWeight hH *
        algebraMap (BurnsideRing G) (PLocal G p) b) = blockIdempotent hH :=
      isIdempotentElem_blockIdempotent hH
    conv_lhs => rw [← he]
    ring
  exists_of_eq {x y} h := by
    obtain ⟨c, hc⟩ := exists_smul_eq_zero_of_quotientToBlock_eq_zero hH (x - y)
      (by rw [map_sub, h, sub_self])
    exact ⟨c, sub_eq_zero.mp ((smul_sub c x y).symm.trans hc)⟩

/-- The isomorphism of (10.14) induced by projection onto the block. -/
def familyQuotientBlockEquiv :
    LocalizedModule (pSubmonoid G p)
      (FamilyQuotient (subconjFamily H) (subconjFamily H \ primeFamily H p)) ≃ₗ[BurnsideRing G]
      ↥(blockIdeal hH) :=
  have := isLocalizedModule_quotientToBlock hH
  IsLocalizedModule.iso _ (quotientToBlock hH)

end TopComb.BurnsideRing
