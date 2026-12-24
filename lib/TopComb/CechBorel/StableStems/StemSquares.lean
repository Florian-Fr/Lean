module

public import TopComb.CechBorel.StableStems.HopfConstruction
public import TopComb.Homotopy.Freudenthal.Hopf
public import TopComb.Homotopy.Freudenthal.StableStem

/-!
# The first stable stem and the classes detected by Steenrod squares

These statements translate the conditions on the class `[φ]` in Bredon, *Introduction to Compact
Transformation Groups*, Theorems VII.11.2–VII.11.4 (pp. 427–428), into conditions on the Steenrod
squares on the mapping cone of `φ`.

* `TopComb.Cech.stableStemOneEquiv`: `H₂ : πˢ₁ ≅ ℤ₂`. The group is cyclic of order at most two by
  the Freudenthal suspension theorem, and `H₂(η) = 1`.
* `TopComb.Cech.sq_two_mapCone_ne_zero_iff`: for `φ : Sᵐ⁺¹ → Sᵐ`, the square `Sq²` on the mapping
  cone of `φ` is nonzero if and only if `[φ] ≠ 0` in `πˢ₁`.
* `TopComb.Cech.stemSquare_eq_one_of_odd_generator`: if `H_{K+1}` is not zero, then it has the value
  `1` on every odd multiple of a generator of `πˢ_K`.
* `TopComb.Cech.exists_odd_zsmul_eq`: conversely, a class with `H_{K+1} = 1` is an odd multiple of
  every generator, and `TopComb.Cech.not_two_nsmul_of_stemSquare`: it is not divisible by two.
* `TopComb.Cech.sq_four_mapCone_ne_zero_iff`, `TopComb.Cech.sq_eight_mapCone_ne_zero_iff`: the
  squares `Sq⁴`, `Sq⁸` on the mapping cone and the values of `H₄`, `H₈`.
-/

@[expose] public section

noncomputable section

open TauCeti Module
open scoped Topology Topology.Homotopy

namespace TopComb.Cech

open CechBorel

section Multiples

variable {K : ℕ} (hK : 1 ≤ K)

theorem odd_zsmul_zmod_two {c : ℤ} (hc : Odd c) (a : ZMod 2) : c • a = a := by
  obtain ⟨b, rfl⟩ := hc
  rw [add_zsmul, one_zsmul, mul_zsmul, two_zsmul, CharTwo.add_self_eq_zero, zero_add]

/-- `H_{K+1}` has the value `1` on the odd multiples of a class on which it has the value `1`. -/
theorem stemSquare_odd_zsmul {x : stableStem K} (hx : stemSquare K hK x = 1) {c : ℤ}
    (hc : Odd c) : stemSquare K hK (c • x) = 1 := by
  rw [map_zsmul, odd_zsmul_zmod_two hc, hx]

/-- A class with `H_{K+1} = 1` is an odd multiple of every generator of `πˢ_K`. -/
theorem exists_odd_zsmul_eq {x : stableStem K} (hx : stemSquare K hK x = 1) {g : stableStem K}
    (hg : AddSubgroup.zmultiples g = ⊤) : ∃ c : ℤ, Odd c ∧ x = c • g := by
  obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg ▸ AddSubgroup.mem_top x)
  refine ⟨c, ?_, hc.symm⟩
  by_contra h
  obtain ⟨b, rfl⟩ := Int.not_odd_iff_even.1 h
  rw [← hc, add_zsmul, map_add, CharTwo.add_self_eq_zero] at hx
  exact zero_ne_one hx

/-- If `H_{K+1}` takes the value `1`, then it has the value `1` on every odd multiple of a
generator of `πˢ_K`. -/
theorem stemSquare_eq_one_of_odd_generator {x : stableStem K} (hx : stemSquare K hK x = 1)
    {g : stableStem K} (hg : AddSubgroup.zmultiples g = ⊤) {c : ℤ} (hc : Odd c) :
    stemSquare K hK (c • g) = 1 := by
  obtain ⟨b, hb, h⟩ := exists_odd_zsmul_eq hK hx hg
  rw [h, map_zsmul, odd_zsmul_zmod_two hb] at hx
  exact stemSquare_odd_zsmul hK hx hc

/-- A class with `H_{K+1} = 1` is not divisible by two. -/
theorem not_two_nsmul_of_stemSquare {x : stableStem K} (hx : stemSquare K hK x = 1) :
    ¬ ∃ y : stableStem K, x = 2 • y := by
  rintro ⟨y, rfl⟩
  rw [two_nsmul, map_add, CharTwo.add_self_eq_zero] at hx
  exact zero_ne_one hx

end Multiples

/-- `H₂ : πˢ₁ → ℤ₂` is bijective. -/
theorem bijective_stemSquare_one : Function.Bijective (stemSquare 1 le_rfl) := by
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  obtain ⟨g, hg, hg2⟩ := Freudenthal.exists_zpowers_eq_top_sq_eq_one (n := 3) le_rfl
  have hb := Freudenthal.stableStem_ι_bijective (k := 1) (j := 1) le_rfl
  let G : stableStem 1 := stableStem.ι 1 1 (Additive.ofMul g)
  have hG : G + G = 0 := by
    refine ((stableStem.ι 1 1).hom.map_add (Additive.ofMul g) (Additive.ofMul g)).symm.trans ?_
    exact (congrArg (fun a => stableStem.ι 1 1 (Additive.ofMul a))
      ((pow_two g).symm.trans hg2)).trans (stableStem.ι 1 1).hom.map_zero
  have key : ∀ x : stableStem 1, x = 0 ∨ x = G := fun x => by
    obtain ⟨a, rfl⟩ := hb.2 x
    let a' : π_ (3 + 1) (Freudenthal.Sph 3) (TauCeti.sphereNorthPole 3) := Additive.toMul a
    obtain ⟨c, hc⟩ := Subgroup.mem_zpowers_iff.1 (hg ▸ Subgroup.mem_top a')
    have e : stableStem.ι 1 1 a = c • G := by
      refine .trans ?_ ((stableStem.ι 1 1).hom.map_zsmul c (Additive.ofMul g))
      exact congrArg (fun b => stableStem.ι 1 1 (Additive.ofMul b)) hc.symm
    rw [e]
    rcases Int.even_or_odd' c with ⟨b, rfl | rfl⟩
    · exact Or.inl (by rw [mul_comm, mul_zsmul, two_zsmul, hG, zsmul_zero])
    · exact Or.inr (by rw [add_zsmul, mul_comm, mul_zsmul, two_zsmul, hG, zsmul_zero, zero_add,
        one_zsmul])
  have hGη : etaStem = G := (key etaStem).resolve_left fun h => zero_ne_one (by
    rw [← stemSquare_etaStem, h, map_zero])
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => (key x).resolve_right fun h => ?_,
    fun a => ?_⟩
  · rw [h, ← hGη, stemSquare_etaStem] at hx
    exact one_ne_zero hx
  · rcases h2 a with rfl | rfl
    · exact ⟨0, map_zero _⟩
    · exact ⟨etaStem, stemSquare_etaStem⟩

/-- **The first stable stem**: `H₂ : πˢ₁ ≅ ℤ₂`. -/
def stableStemOneEquiv : stableStem 1 ≃+ ZMod 2 :=
  AddEquiv.ofBijective (stemSquare 1 le_rfl) bijective_stemSquare_one

/-- **`Sq²` on the mapping cone and the first stable stem**: for a map `φ : Sᵐ⁺¹ → Sᵐ` the square
`Sq²` is nonzero on `Ȟᵐ` of the mapping cone of `φ` if and only if `[φ] ≠ 0` in `πˢ₁`. -/
theorem sq_two_mapCone_ne_zero_iff {m : ℕ} (φ : C(UnitSphere (m + 2), UnitSphere (m + 1))) :
    sq (∅ : Set (MapCone φ)) 2 m (m + 2) (Nat.add_comm 2 m) ≠ 0 ↔
      stableClass 1 (Nat.add_comm (m + 1) 1) φ ≠ 0 := by
  refine (stemSquare_stableClass_eq_one_iff le_rfl (Nat.add_comm (m + 1) 1)
    (Nat.add_comm 2 m) φ).symm.trans ?_
  have h2 : ∀ a : ZMod 2, a = 1 ↔ a ≠ 0 := by decide
  rw [h2, ne_eq, ne_eq, map_eq_zero_iff _ bijective_stemSquare_one.1]

/-- **`Sq⁴` on the mapping cone and the third stable stem**: for `φ : Sᵐ⁺³ → Sᵐ` the square `Sq⁴` is
nonzero on `Ȟᵐ` of the mapping cone of `φ` if and only if `H₄[φ] = 1`. -/
theorem sq_four_mapCone_ne_zero_iff {m : ℕ} (φ : C(UnitSphere (m + 4), UnitSphere (m + 1))) :
    sq (∅ : Set (MapCone φ)) 4 m (m + 4) (Nat.add_comm 4 m) ≠ 0 ↔
      stemSquare 3 (by norm_num) (stableClass 3 (Nat.add_comm (m + 1) 3) φ) = 1 :=
  (stemSquare_stableClass_eq_one_iff _ _ (Nat.add_comm 4 m) φ).symm

/-- **`Sq⁸` on the mapping cone and the seventh stable stem**: for `φ : Sᵐ⁺⁷ → Sᵐ` the square `Sq⁸`
is nonzero on `Ȟᵐ` of the mapping cone of `φ` if and only if `H₈[φ] = 1`. -/
theorem sq_eight_mapCone_ne_zero_iff {m : ℕ} (φ : C(UnitSphere (m + 8), UnitSphere (m + 1))) :
    sq (∅ : Set (MapCone φ)) 8 m (m + 8) (Nat.add_comm 8 m) ≠ 0 ↔
      stemSquare 7 (by norm_num) (stableClass 7 (Nat.add_comm (m + 1) 7) φ) = 1 :=
  (stemSquare_stableClass_eq_one_iff _ _ (Nat.add_comm 8 m) φ).symm

end TopComb.Cech
