import SphericalRips.RipsModelDeg5Disk
import SphericalRips.RipsModelHomDeg

/-!
# The integral homology of `SO(3)/C₃`

Manuscript, proof of `prop:Y9hom` (equation `eq:stackrel`): the relative groups of the stack
bundle are the groups of `SO(3)/C₃` shifted by three, and

`H₁(SO(3)/C₃) ≅ ℤ/6`, `H₂(SO(3)/C₃) = 0`, `H₃(SO(3)/C₃) ≅ ℤ`, `Hₖ(SO(3)/C₃) = 0` for `k ≥ 4`.

Here `SO(3)/C₃` is the quotient `SphericalRips.ModelHom.Aq` of `SO(3)` by the rotations of order
three about the pole. The groups in degrees `≥ 2` come from its description as the circle bundle
`A = SO(3) ×_{SO(2)} SO(2)/C₃` over `S²` (Wang sequence). For the first group:

* `Spin(3) → SO(3)/C₃` is a covering with deck group the inverse image `C̃₃` of `C₃` in `Spin(3)`,
  so `π₁(SO(3)/C₃) ≅ C̃₃`;
* `C̃₃` has order `6`: the kernel of `Spin(3) → SO(3)` has two elements (`card_SpinC3`);
* `C̃₃` is cyclic: a lift of a generator of `C₃` has order `3` or `6`, and in the first case its
  product with the central element of order two has order `6` (`isCyclic_SpinC3`);
* by Hurewicz, `H₁` is the abelianization of `π₁`, so `H₁(SO(3)/C₃) ≅ ℤ/6`
  (`SphericalRips.StackRel.hOneAqEquiv`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology TopComb.CriticalSphere CliffordAlgebra TauCeti

namespace SphericalRips.StackRel

open SphericalRips.ModelHom hiding Rz
open SphericalRips.ModelDeg5

/-! ### The order of `C₃` and of its inverse image in `Spin(3)` -/

theorem card_C3 : Nat.card C3 = 3 := by
  rw [← zpowers_xK, Nat.card_zpowers, orderOf_xK]

theorem card_C3G : Nat.card C3G = 3 := by
  rw [C3G, Subgroup.card_map_of_injective K.subtype_injective, card_C3]

/-- The covering `Spin(3) → SO(3)`, restricted to the inverse image of `C₃`. -/
def spinRes : SpinC3 →* C3G :=
  ((spin3 : realCliffordSpinGroupZero (2 + 1) →* SO3).comp SpinC3.subtype).codRestrict C3G
    fun x ↦ x.2

theorem spinRes_surjective : Function.Surjective spinRes := by
  intro y
  obtain ⟨x, hx⟩ := spinProjection_surjective 2 (y : SO3)
  have hm : x ∈ SpinC3 := by
    change (spin3 : realCliffordSpinGroupZero (2 + 1) →* SO3) x ∈ C3G
    change spinProjection 2 x = (y : SO3) at hx
    change spinProjection 2 x ∈ C3G
    rw [hx]; exact y.2
  exact ⟨⟨x, hm⟩, Subtype.ext hx⟩

theorem mem_ker_spinRes (x : SpinC3) :
    x ∈ spinRes.ker ↔ (x : realCliffordSpinGroupZero (2 + 1)) ∈
      (spin3 : realCliffordSpinGroupZero (2 + 1) →* SO3).ker := by
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← Subtype.coe_inj]
  rfl

/-- The kernel of the restricted covering is the kernel of `Spin(3) → SO(3)`. -/
def kerSpinResEquiv :
    spinRes.ker ≃ (spin3 : realCliffordSpinGroupZero (2 + 1) →* SO3).ker where
  toFun x := ⟨(x : SpinC3), (mem_ker_spinRes _).1 x.2⟩
  invFun y := ⟨⟨y, by
      change (spin3 : realCliffordSpinGroupZero (2 + 1) →* SO3) y ∈ C3G
      rw [MonoidHom.mem_ker.1 y.2]; exact C3G.one_mem⟩, (mem_ker_spinRes _).2 y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The inverse image of `C₃` in `Spin(3)` has order six.** -/
theorem card_SpinC3 : Nat.card SpinC3 = 6 := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup spinRes.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ spinRes_surjective).toEquiv,
    Nat.card_congr kerSpinResEquiv, card_C3G, card_ker_spin3]

/-! ### A group of order six which is an extension of `C₃` by `C₂` is cyclic -/

/-- A normal subgroup of order two is central. -/
theorem mem_center_of_card_two {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    (hN : Nat.card N = 2) {z : G} (hz : z ∈ N) (g : G) : g * z = z * g := by
  by_cases h1 : z = 1
  · rw [h1, mul_one, one_mul]
  obtain ⟨⟨w, hw⟩, -, hw'⟩ := (Nat.card_eq_two_iff' (1 : N)).1 hN
  have hzN : (⟨z, hz⟩ : N) ≠ 1 := fun h ↦ h1 (congrArg Subtype.val h)
  have hc : g * z * g⁻¹ ∈ N := (inferInstance : N.Normal).conj_mem z hz g
  have hcN : (⟨g * z * g⁻¹, hc⟩ : N) ≠ 1 := fun h ↦ by
    have := congrArg Subtype.val h
    simp only [OneMemClass.coe_one, mul_inv_eq_one, mul_eq_left] at this
    exact h1 this
  have := (hw' _ hcN).trans (hw' _ hzN).symm
  have h2 : g * z * g⁻¹ = z := congrArg Subtype.val this
  calc g * z = g * z * g⁻¹ * g := by group
    _ = z * g := by rw [h2]

/-- **A finite group of order six mapping onto a group of order three with kernel of order two
is cyclic.** -/
theorem isCyclic_of_ext {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (hf : Function.Surjective f) (hG : Nat.card G = 6) (hQ : Nat.card Q = 3)
    (hK : Nat.card f.ker = 2) : IsCyclic G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  have : Finite Q := Nat.finite_of_card_ne_zero (by rw [hQ]; norm_num)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  -- a generator of `Q` and a lift of it
  obtain ⟨q, hq⟩ : ∃ q : Q, q ≠ 1 := by
    have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.1 (by rw [hQ]; norm_num)
    exact exists_ne 1
  have hoq : orderOf q = 3 := by
    have hd : orderOf q ∣ 3 := by rw [← hQ]; exact orderOf_dvd_natCard q
    rcases (Nat.dvd_prime Nat.prime_three).1 hd with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hq
    · exact h
  obtain ⟨y, rfl⟩ := hf q
  have h3 : 3 ∣ orderOf y := hoq ▸ orderOf_map_dvd f y
  have h6 : orderOf y ∣ 6 := by rw [← hG]; exact orderOf_dvd_natCard y
  -- the element of order two of the kernel
  obtain ⟨⟨z, hzK⟩, hz1⟩ : ∃ z : f.ker, z ≠ 1 := by
    have : Finite f.ker := Nat.finite_of_card_ne_zero (by rw [hK]; norm_num)
    have : Nontrivial f.ker := Finite.one_lt_card_iff_nontrivial.1 (by rw [hK]; norm_num)
    exact exists_ne 1
  have hoz : orderOf z = 2 := by
    have hd : orderOf (⟨z, hzK⟩ : f.ker) ∣ 2 := by rw [← hK]; exact orderOf_dvd_natCard _
    rw [← Subgroup.orderOf_mk z hzK]
    rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hz1
    · exact h
  have hcomm : Commute y z := mem_center_of_card_two hK hzK y
  obtain ⟨k, hk⟩ := h3
  have hk6 : 3 * k ∣ 3 * 2 := by rw [← hk]; exact h6
  have hk2 : k ∣ 2 := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hk6
  rcases (Nat.dvd_prime Nat.prime_two).1 hk2 with h | h
  · subst h
    refine isCyclic_of_orderOf_eq_card (y * z) ?_
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hk, hoz]; norm_num), hk, hoz, hG]
  · subst h
    exact isCyclic_of_orderOf_eq_card y (by rw [hk, hG])

theorem isCyclic_SpinC3 : IsCyclic SpinC3 := by
  refine isCyclic_of_ext spinRes spinRes_surjective card_SpinC3 card_C3G ?_
  rw [Nat.card_congr kerSpinResEquiv, card_ker_spin3]

/-! ### The homology of `SO(3)/C₃` -/

/-- **`H₁(SO(3)/C₃) ≅ ℤ/6`**: the fundamental group is the cyclic group `C̃₃` of order six
(`Spin(3)` is a simply connected covering), and `H₁` is its abelianization (Hurewicz). -/
def hOneAqEquiv : HS (TopCat.of Aq) 1 ≃+ ZMod 6 :=
  let _ : SimplyConnectedSpace (realCliffordSpinGroupZero (2 + 1)) :=
    simplyConnectedSpace_realCliffordSpinGroupZero _ (by norm_num)
  let x : Aq := QuotientGroup.mk (1 : SO3)
  let e : FundamentalGroup Aq x ≃* SpinC3 :=
    (spinC3Covering.fundamentalGroupEquiv ⟨1, by simp [x]⟩).trans SpinC3.mulEquivOpMop.symm
  have := isCyclic_SpinC3
  have hcyc : IsCyclic (FundamentalGroup Aq x) :=
    isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  let _ : CommGroup (FundamentalGroup Aq x) := hcyc.commGroup
  have hcard : Nat.card (Additive (FundamentalGroup Aq x)) = 6 := by
    rw [Nat.card_congr Additive.toMul, Nat.card_congr e.toEquiv, card_SpinC3]
  (HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of Aq) x).symm.trans <|
    (MulEquiv.toAdditive (Group.Abelianization.equivOfComm
      (H := FundamentalGroup Aq x)).symm).trans <|
    (zmodAddCyclicAddEquiv (isAddCyclic_additive_iff.2 hcyc)).symm.trans
      (ZMod.ringEquivCongr hcard).toAddEquiv

/-- `H₂(SO(3)/C₃) = 0`. -/
theorem isZero_Aq_two : IsZero (HS (TopCat.of Aq) 2) :=
  isZero_A_two.of_iso (hsIso amarkHomeomorph 2).symm

/-- `H₃(SO(3)/C₃) ≅ ℤ`. -/
theorem Aq_three_equiv : Nonempty (HS (TopCat.of Aq) 3 ≃+ ℤ) := by
  obtain ⟨e⟩ := hasSphereHomology_quotC3.top
  exact ⟨((hsIso amarkHomeomorph 3).symm ≪≫ ATopIso ≪≫ e).toLinearEquiv.toAddEquiv⟩

/-- `Hₖ(SO(3)/C₃) = 0` for `k ≥ 4`. -/
theorem isZero_Aq_of_four_le {k : ℕ} (hk : 4 ≤ k) : IsZero (HS (TopCat.of Aq) k) :=
  (isZero_A_of_four_le hk).of_iso (hsIso amarkHomeomorph k).symm

end SphericalRips.StackRel
