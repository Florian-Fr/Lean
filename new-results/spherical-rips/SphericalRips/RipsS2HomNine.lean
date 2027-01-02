import SphericalRips.RipsS2HomModels

/-!
# Integral homology of `Y^{(9)}` (`prop:Y9hom`)

Manuscript, Section `sec:s2hom`, proof of `prop:Y9hom`. `Y^{(9)} = Y^{(9)}_0 ∪_{f_s} D_s` is
obtained by attaching the rank-three stack bundle `D_s = SO(3) ×_{C₃} P_s`. Write `A ⊆ Y^{(9)}` for
the image of `Y^{(9)}_0` (`stackPair` is the pair `(Y^{(9)}, A)`, `stackRel j` its relative
groups). The exact sequence of the pair contains

`0 = H₄(A) → H₄(Y⁽⁹⁾) → H₄(Y⁽⁹⁾, A) → H₃(A) ≅ ℤ/4 → H₃(Y⁽⁹⁾) → H₃(Y⁽⁹⁾, A) → H₂(A) → H₂(Y⁽⁹⁾) → 0`.

With the relative groups of `eq:stackrel` (`StackRelFour`, `StackRelHigh`), the bijectivity of
`∂₃` (`prop:stacksphere`, `StackSphereBoundary`) and the image of `∂₄` of order two (`prop:sweep`,
`RotationSweepOrderTwo`), this gives `prop:Y9hom` (`Y9_homology`):
`H₂ = 0`, `H₃ ≅ ℤ/2`, `H₄ ≅ ℤ/3`, `H₅ = 0`, `H₆ ≅ ℤ`, `H₇ ≅ ℤ`, `H₈ = 0`, `H₉ ≅ ℤ`, `Hₖ = 0` for
`k ≥ 10`. The groups in degrees `≥ 5` need only `StackRelHigh` (`Y9_homology_high`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology Set TauCeti
open SphericalRips.Attach SphericalRips.AttHom SphericalRips.Conn SphericalRips.Marked

namespace SphericalRips.S2Hom

/-! ### The pair `(Y^{(9)}, Y^{(9)}_0)` -/

/-- The image of `Y^{(9)}_0` in `Y^{(9)}`. -/
abbrev stackSub : Set (TopCat.of Y9) := Set.range (attIn (SStar attData_stack.inj) fStackZero)

/-- The pair `(Y^{(9)}, Y^{(9)}_0)`. -/
abbrev stackPair : TopPair := TopPair.ofSubset stackSub

/-- The relative groups `Hⱼ(Y^{(9)}, Y^{(9)}_0)`. -/
abbrev stackRel (j : ℕ) : ModuleCat.{0} ℤ := stackPair.singularHomology AttHom.Rz j

/-- `Hⱼ(Y^{(9)}_0)`, as the homology of the subspace. -/
abbrev subH (j : ℕ) : ModuleCat.{0} ℤ := Mono.Hs (TopCat.of stackSub) j

/-- `Hⱼ(Y^{(9)}_0) → Hⱼ(Y^{(9)})`. -/
abbrev iMap (j : ℕ) : subH j →+ Hz Y9 j :=
  (Mono.subMap (Y := TopCat.of Y9) (Q := stackSub) j).toAddMonoidHom

/-- `Hⱼ(Y^{(9)}) → Hⱼ(Y^{(9)}, Y^{(9)}_0)`. -/
abbrev πMap (j : ℕ) : Hz Y9 j →+ stackRel j :=
  (stackPair.singularHomologyπ AttHom.Rz j).hom.toAddMonoidHom

/-- The connecting homomorphism `H_{m+1}(Y^{(9)}, Y^{(9)}_0) → Hₘ(Y^{(9)}_0)`. -/
abbrev δMap (m : ℕ) : stackRel (m + 1) →+ subH m :=
  (stackPair.singularHomologyδ AttHom.Rz (m + 1) m rfl).hom.toAddMonoidHom

theorem range_iMap (j : ℕ) : (iMap j).range = (πMap j).ker := by
  have h := (stackPair.singularHomology_exact_space AttHom.Rz j).moduleCat_range_eq_ker
  exact congrArg Submodule.toAddSubgroup h

theorem range_πMap (m : ℕ) : (πMap (m + 1)).range = (δMap m).ker := by
  have h :=
    (stackPair.singularHomology_exact_relative AttHom.Rz (m + 1) m rfl).moduleCat_range_eq_ker
  exact congrArg Submodule.toAddSubgroup h

theorem range_δMap (m : ℕ) : (δMap m).range = (iMap m).ker := by
  have h :=
    (stackPair.singularHomology_exact_subspace AttHom.Rz (m + 1) m rfl).moduleCat_range_eq_ker
  exact congrArg Submodule.toAddSubgroup h

/-- `Hⱼ(Y^{(9)}_0)` is the homology of the subspace. -/
def subEquiv (j : ℕ) : Hz Y9zero j ≃+ subH j :=
  Mono.homologyAddEquivOfHomeo (attInHomeo attData_stack fStackZero) j

/-! ### The named inputs -/

/-- **The relative group `H₄(Y^{(9)}, Y^{(9)}_0) ≅ H₁(SO(3)/C₃) ≅ ℤ/6`** (`eq:stackrel`). -/
def StackRelFour : Prop := Nonempty (stackRel 4 ≃+ ZMod 6)

/-- **The relative groups of the stack bundle in degrees at least five** (`eq:stackrel`):
`H₅(Y^{(9)}, Y^{(9)}_0) = 0`, `H₆ ≅ H₃(SO(3)/C₃) ≅ ℤ`, `Hⱼ = 0` for `j ≥ 7`. -/
structure StackRelHigh : Prop where
  five : IsZero (stackRel 5)
  six : Nonempty (stackRel 6 ≃+ ℤ)
  high : ∀ j, 7 ≤ j → IsZero (stackRel j)

/-- **`prop:stacksphere`**: the boundary homomorphism `H₃(Y^{(9)}, Y^{(9)}_0) → H₂(Y^{(9)}_0)` is an
isomorphism (the boundary sphere `∂P_s` represents a generator of `H₂(Y^{(9)}_0) ≅ ℤ`). -/
def StackSphereBoundary : Prop := Function.Bijective (δMap 2)

/-- **`prop:sweep`, as used in the proof of `prop:Y9hom`**: the boundary homomorphism
`H₄(Y^{(9)}, Y^{(9)}_0) ≅ ℤ/6 → H₃(Y^{(9)}_0) ≅ ℤ/4` has image of order two. -/
def RotationSweepOrderTwo : Prop := Nat.card (δMap 3).range = 2

/-! ### The exact sequence -/

theorem iMap_surjective_two : Function.Surjective (iMap 2) := by
  intro y
  obtain ⟨x, hx⟩ := Y9_two_surjective y
  exact ⟨_, hx⟩

/-- **`H₂(Y^{(9)}) = 0`** (`prop:Y9hom`), from `prop:stacksphere`. -/
theorem isZero_Y9_two (hB : StackSphereBoundary) : IsZero (Hz Y9 2) := by
  refine ModuleCat.isZero_iff_subsingleton.mpr ⟨fun y y' => ?_⟩
  have h0 : ∀ y : Hz Y9 2, y = 0 := by
    intro y
    obtain ⟨x, rfl⟩ := iMap_surjective_two y
    obtain ⟨z, rfl⟩ := hB.2 x
    have : δMap 2 z ∈ (iMap 2).ker := range_δMap 2 ▸ (AddMonoidHom.mem_range).2 ⟨z, rfl⟩
    exact this
  rw [h0 y, h0 y']

/-- `H₃(Y^{(9)}_0) → H₃(Y^{(9)})` is onto when `∂₃` is injective. -/
theorem iMap_surjective_three (hB : StackSphereBoundary) : Function.Surjective (iMap 3) := by
  intro y
  have h1 : πMap 3 y ∈ (δMap 2).ker := range_πMap 2 ▸ (AddMonoidHom.mem_range).2 ⟨y, rfl⟩
  have h2 : πMap 3 y = 0 := hB.1 (by rw [(AddMonoidHom.mem_ker).1 h1, map_zero])
  have h3 : y ∈ (iMap 3).range := (range_iMap 3).symm ▸ (AddMonoidHom.mem_ker).2 h2
  exact h3

/-- A group with a subgroup of index `n` and order `k`. -/
theorem card_quotient_eq {G : Type*} [AddCommGroup G] (H : AddSubgroup G) {a b : ℕ}
    (hG : Nat.card G = a * b) (hH : Nat.card H = b) (hb : b ≠ 0) : Nat.card (G ⧸ H) = a := by
  have := H.card_eq_card_quotient_mul_card_addSubgroup
  rw [hG, hH] at this
  exact (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hb) this).symm

/-- **`H₃(Y^{(9)}) ≅ ℤ/2`** (`prop:Y9hom`): the cokernel of `∂₄ : ℤ/6 → ℤ/4`, whose image has order
two. -/
theorem Y9_three_equiv (hW : S2WIdent) (hB : StackSphereBoundary)
    (hS : RotationSweepOrderTwo) : Nonempty (Hz Y9 3 ≃+ ZMod 2) := by
  obtain ⟨-, -, ⟨e3⟩, -⟩ := Y9zero_homology hW
  have e : subH 3 ≃+ ZMod 4 := (subEquiv 3).symm.trans e3
  have hcard : Nat.card (subH 3) = 2 * 2 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
  have hker : Nat.card (iMap 3).ker = 2 := by rw [← range_δMap 3]; exact hS
  have hq := card_quotient_eq (iMap 3).ker hcard hker (by norm_num)
  have f := QuotientAddGroup.quotientKerEquivOfSurjective (iMap 3) (iMap_surjective_three hB)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨f.symm.trans (addEquivOfPrimeCardEq hq (Nat.card_zmod 2))⟩

/-- **`H₄(Y^{(9)}) ≅ ℤ/3`** (`prop:Y9hom`): the kernel of `∂₄ : ℤ/6 → ℤ/4`. -/
theorem Y9_four_equiv (hW : S2WIdent) (h4 : StackRelFour) (hS : RotationSweepOrderTwo) :
    Nonempty (Hz Y9 4 ≃+ ZMod 3) := by
  obtain ⟨-, -, -, hz4, -⟩ := Y9zero_homology hW
  obtain ⟨e6⟩ := h4
  have hsub : Subsingleton (subH 4) := by
    have := (ModuleCat.isZero_iff_subsingleton).1 hz4
    exact (subEquiv 4).symm.injective.subsingleton
  -- `H₄(Y⁽⁹⁾) → H₄(Y⁽⁹⁾, A)` is injective, with image the kernel of `∂₄`.
  have hinj : Function.Injective (πMap 4) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have : y ∈ (iMap 4).range := (range_iMap 4).symm ▸ (AddMonoidHom.mem_ker).2 hy
    obtain ⟨x, rfl⟩ := this
    rw [Subsingleton.elim x 0, map_zero]
  have e1 : Hz Y9 4 ≃+ (πMap 4).range := AddMonoidHom.ofInjective hinj
  have e2 : (πMap 4).range ≃+ (δMap 3).ker := AddEquiv.addSubgroupCongr (range_πMap 3)
  have hcard : Nat.card (stackRel 4) = 2 * 3 := by
    rw [Nat.card_congr e6.toEquiv, Nat.card_zmod]
  have hq : Nat.card (stackRel 4 ⧸ (δMap 3).ker) = 2 := by
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (δMap 3)).toEquiv]
    exact hS
  have hk : Nat.card (δMap 3).ker = 3 := by
    have := (δMap 3).ker.card_eq_card_quotient_mul_card_addSubgroup
    rw [hcard, hq] at this
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨(e1.trans e2).trans (addEquivOfPrimeCardEq hk (Nat.card_zmod 3))⟩

/-- `Hⱼ(Y^{(9)}_0) ≅ Hⱼ(Y^{(9)})` when the relative groups vanish in degrees `j` and `j + 1`. -/
theorem iMap_bijective_of (j : ℕ) (h1 : IsZero (stackRel (j + 1))) (h0 : IsZero (stackRel j)) :
    Function.Bijective (iMap j) := by
  have := stackPair.isIso_homologyMap_map_of_isZero AttHom.Rz h1 h0
  exact (ConcreteCategory.bijective_of_isIso
    (SSet.homologyMap (_root_.TopCat.toSSet.map stackPair.map) AttHom.Rz j))

/-- `Hⱼ(Y^{(9)}) = 0` when `Hⱼ(Y^{(9)}_0) = 0` and the relative group `Hⱼ` vanishes. -/
theorem isZero_Y9_of (j : ℕ) (hA : IsZero (subH j)) (hR : IsZero (stackRel j)) :
    IsZero (Hz Y9 j) :=
  (stackPair.singularHomology_exact_space AttHom.Rz j).isZero_X₂ (hA.eq_of_src _ _)
    (hR.eq_of_tgt _ _)

theorem isZero_subH {j : ℕ} (h : IsZero (Hz Y9zero j)) : IsZero (subH j) := by
  rw [ModuleCat.isZero_iff_subsingleton] at h ⊢
  exact (subEquiv j).symm.injective.subsingleton

/-- **`prop:Y9hom` in degrees at least five**: `H₅(Y^{(9)}) = 0`, `H₆ ≅ ℤ`, `H₇ ≅ ℤ`, `H₈ = 0`,
`H₉ ≅ ℤ` and `Hₖ = 0` for `k ≥ 10`. -/
theorem Y9_homology_high (hW : S2WIdent) (hR : StackRelHigh) :
    IsZero (Hz Y9 5) ∧ Nonempty (Hz Y9 6 ≃+ ℤ) ∧ Nonempty (Hz Y9 7 ≃+ ℤ) ∧ IsZero (Hz Y9 8) ∧
      Nonempty (Hz Y9 9 ≃+ ℤ) ∧ ∀ k, 10 ≤ k → IsZero (Hz Y9 k) := by
  obtain ⟨-, -, -, -, hz5, hz6, ⟨e7⟩, hz8, ⟨e9⟩, hz10⟩ := Y9zero_homology hW
  have hb (j : ℕ) (hj : 7 ≤ j) : Function.Bijective (iMap j) :=
    iMap_bijective_of j (hR.high _ (by omega)) (hR.high _ hj)
  refine ⟨isZero_Y9_of 5 (isZero_subH hz5) hR.five, ?_, ?_, ?_, ?_, fun k hk => ?_⟩
  · -- `H₆(Y⁽⁹⁾) → H₆(Y⁽⁹⁾, A)` is bijective: `H₆(A) = H₅(A) = 0`.
    obtain ⟨e⟩ := hR.six
    have hinj : Function.Injective (πMap 6) := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      have : y ∈ (iMap 6).range := (range_iMap 6).symm ▸ (AddMonoidHom.mem_ker).2 hy
      obtain ⟨x, rfl⟩ := this
      have hs := (ModuleCat.isZero_iff_subsingleton).1 (isZero_subH hz6)
      rw [Subsingleton.elim x 0, map_zero]
    have hsurj : Function.Surjective (πMap 6) := by
      intro z
      have hs := (ModuleCat.isZero_iff_subsingleton).1 (isZero_subH hz5)
      have : z ∈ (δMap 5).ker := (AddMonoidHom.mem_ker).2 (Subsingleton.elim _ _)
      rw [← range_πMap 5] at this
      exact this
    exact ⟨(AddEquiv.ofBijective (πMap 6) ⟨hinj, hsurj⟩).trans e⟩
  · exact ⟨((AddEquiv.ofBijective (iMap 7) (hb 7 le_rfl)).symm.trans (subEquiv 7).symm).trans e7⟩
  · exact isZero_Y9_of 8 (isZero_subH hz8) (hR.high 8 (by norm_num))
  · exact ⟨((AddEquiv.ofBijective (iMap 9) (hb 9 (by norm_num))).symm.trans
      (subEquiv 9).symm).trans e9⟩
  · exact isZero_Y9_of k (isZero_subH (hz10 k hk)) (hR.high k (by omega))

/-- **Proposition `prop:Y9hom`**: the nonzero reduced integral homology groups of `Y^{(9)}` are
`H₃ ≅ ℤ/2`, `H₄ ≅ ℤ/3`, `H₆ ≅ ℤ`, `H₇ ≅ ℤ`, `H₉ ≅ ℤ`. -/
theorem Y9_homology (hW : S2WIdent) (h4 : StackRelFour) (hR : StackRelHigh)
    (hB : StackSphereBoundary) (hS : RotationSweepOrderTwo) :
    IsZero (Hz Y9 1) ∧ IsZero (Hz Y9 2) ∧ Nonempty (Hz Y9 3 ≃+ ZMod 2) ∧
      Nonempty (Hz Y9 4 ≃+ ZMod 3) ∧ IsZero (Hz Y9 5) ∧ Nonempty (Hz Y9 6 ≃+ ℤ) ∧
      Nonempty (Hz Y9 7 ≃+ ℤ) ∧ IsZero (Hz Y9 8) ∧ Nonempty (Hz Y9 9 ≃+ ℤ) ∧
      ∀ k, 10 ≤ k → IsZero (Hz Y9 k) :=
  ⟨isZero_Y9_one, isZero_Y9_two hB, Y9_three_equiv hW hB hS, Y9_four_equiv hW h4 hS,
    Y9_homology_high hW hR⟩

end SphericalRips.S2Hom
