module

public import TopComb.ChernClasses.CoefficientRings
public import TopComb.ClassifyingSpaces.Circle.ChernAdditive
public import Mathlib.Algebra.CharP.Basic

/-!
# The generator of `H²(BS¹; K)`

The class `TopComb.circleChern K` is an Euler class of the universal line bundle, chosen for each
commutative ring `K`, so that it is determined up to a unit of `K`. Here we normalize it: the class
`TopComb.chernGenerator K ∈ H²(BS¹; K)` is the image of the generator `circleChern ℤ` of
`H²(BS¹; ℤ)` under `ℤ → K`.

* `TopComb.changeRing_chernGenerator`: it is compatible with ring homomorphisms `K → L`;
* `TopComb.exists_unit_chernGenerator`: it is a unit multiple of `circleChern K`, hence a generator
  of the free module `H²(BS¹; K)` of rank one;
* `TopComb.characterClass`: the class `(Bφ)^* c` of a character `φ : G → S¹`, which is additive in
  `φ` (`TopComb.characterClass_mul`, `TopComb.characterClass_inv`).

That the image of a generator of `H²(BS¹; ℤ)` is not zero for a ring `L ≠ 0` uses `H¹(BS¹; M) = 0`
for the abelian group `M = L / ℤ·1`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

namespace TopComb

open SimplexCochains

/-- **The generator** `c ∈ H²(BS¹; K)`: the image of the generator of `H²(BS¹; ℤ)`. -/
def chernGenerator (K : Type) [CommRing K] :
    CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2 :=
  changeRing (Int.castRingHom K) 2 (circleChern ℤ)

/-- The generator is compatible with ring homomorphisms. -/
theorem changeRing_chernGenerator {K L : Type} [CommRing K] [CommRing L] (f : K →+* L) :
    changeRing f 2 (chernGenerator K) = chernGenerator L := by
  rw [chernGenerator, changeRing_changeRing]
  exact congrArg (fun g ↦ changeRing g 2 (circleChern ℤ)) (RingHom.ext_int _ _)

/-- Every class of degree two on `BS¹` is a multiple of the generator. -/
theorem exists_smul_circleChern (K : Type) [CommRing K]
    (x : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2) :
    ∃ a : K, a • circleChern K = x := by
  obtain ⟨a, ha⟩ := (bijective_smul_circleChernPow K 1).2 x
  have h₁ : circleChernPow K 1 = circleChern K := cohomologyCup_one_left _ _
  exact ⟨a, h₁ ▸ ha⟩

theorem circleChern_ne_zero (K : Type) [CommRing K] [Nontrivial K] : circleChern K ≠ 0 := fun h ↦
  one_ne_zero (smul_circleChern_injective K (a₁ := (1 : K)) (a₂ := 0)
    (show (1 : K) • circleChern K = (0 : K) • circleChern K by rw [h, smul_zero, smul_zero]))

theorem mul_eq_one_of_smul (K : Type) [CommRing K] {a b : K}
    (h : circleChern K = a • b • circleChern K) : a * b = 1 :=
  smul_circleChern_injective K (show (a * b) • circleChern K = (1 : K) • circleChern K by
    rw [mul_smul, ← h, one_smul])

/-- The first cohomology of `BS¹` vanishes, for every group of coefficients. -/
theorem isCoboundary_of_isCocycle_circle {M : Type} [AddCommGroup M]
    {φ : Sing (TopCat.of (MilnorJoin.Base Circle)) 1 → M} (h : IsCocycle φ) : IsCoboundary φ := by
  obtain ⟨x, hx⟩ := h.exists_represents (M := ModuleCat.of ℤ M)
  obtain ⟨y, hy⟩ := (bijective_cohomology_circle_low (K := ℤ) (ModuleCat.of ℤ M)
    one_lt_two).2 x
  have h0 : y = 0 := (ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_of_contractibleSpace _ ℤ _ _ one_ne_zero)).elim y 0
  rw [h0, map_zero] at hy
  exact hx.eq_zero_iff.1 hy.symm

/-- The image of the integral generator in `H²(BS¹; L)` is not zero if `L ≠ 0`. -/
theorem chernGenerator_ne_zero (L : Type) [CommRing L] [Nontrivial L] :
    chernGenerator L ≠ 0 := by
  intro h0
  obtain ⟨φ, hφ⟩ := exists_represents (circleChern ℤ)
  obtain ⟨θ, hθ⟩ := (represents_changeRing (Int.castRingHom L) hφ).eq_zero_iff.1 h0
  let I : AddSubgroup L := (Int.castAddHom L).range
  let q : L →+ L ⧸ I := QuotientAddGroup.mk' I
  have hq (z : ℤ) : q (z : L) = 0 := (QuotientAddGroup.eq_zero_iff (N := I) _).2 ⟨z, rfl⟩
  have h₁ : IsCocycle fun σ ↦ q (θ σ) := fun σ ↦ by
    rw [coboundary_map, hθ]
    exact hq _
  obtain ⟨η, hη⟩ := isCoboundary_of_isCocycle_circle h₁
  choose s hs using fun a : L ⧸ I ↦ QuotientAddGroup.mk'_surjective I a
  let η' : Sing (TopCat.of (MilnorJoin.Base Circle)) 0 → L := fun σ ↦ s (η σ)
  have h₂ (σ) : ∃ z : ℤ, (z : L) = θ σ - coboundary η' σ := by
    refine (QuotientAddGroup.eq_zero_iff (N := I) _).1 ?_
    change q (θ σ - coboundary η' σ) = 0
    rw [map_sub, ← coboundary_map]
    have h₃ : (fun τ ↦ q (η' τ)) = η := funext fun τ ↦ hs (η τ)
    rw [h₃, hη, sub_self]
  choose β hβ using h₂
  have h₄ (σ) : ((φ σ - coboundary β σ : ℤ) : L) = 0 := by
    have h₅ : coboundary (fun τ ↦ (Int.castAddHom L) (β τ)) σ = coboundary θ σ := by
      have h₆ : (fun τ ↦ (Int.castAddHom L) (β τ)) = θ + (-1 : ℤ) • coboundary η' := by
        refine funext fun τ ↦ (hβ τ).trans ?_
        rw [Pi.add_apply, Pi.smul_apply, neg_one_smul, sub_eq_add_neg]
      rw [h₆, coboundary_add, coboundary_zsmul, coboundary_coboundary, smul_zero, add_zero]
    rw [coboundary_map, hθ] at h₅
    rw [Int.cast_sub, sub_eq_zero]
    exact h₅.symm
  have h₇ (σ) : ∃ z : ℤ, φ σ - coboundary β σ = (ringChar L : ℤ) * z :=
    (CharP.intCast_eq_zero_iff L (ringChar L) _).1 (h₄ σ)
  by_cases hn : ringChar L = 0
  · have h₈ : IsCoboundary φ := ⟨β, funext fun σ ↦ by
      obtain ⟨z, hz⟩ := h₇ σ
      rw [hn, Nat.cast_zero, zero_mul, sub_eq_zero] at hz
      exact hz.symm⟩
    exact circleChern_ne_zero ℤ (hφ.eq_zero_iff.2 h₈)
  · choose γ hγ using h₇
    have hφγ : φ - (ringChar L : ℤ) • γ = coboundary β := funext fun σ ↦ by
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hγ, sub_sub_cancel]
    have hc : IsCocycle γ := fun σ ↦ by
      have h := congrFun (congrArg coboundary (sub_eq_iff_eq_add.1 hφγ)) σ
      rw [coboundary_add, coboundary_zsmul, coboundary_coboundary, zero_add,
        show coboundary φ σ = 0 from hφ.isCocycle σ] at h
      exact (mul_eq_zero.1 h.symm).resolve_left (Int.natCast_ne_zero.2 hn)
    obtain ⟨x, hx⟩ := hc.exists_represents (M := ModuleCat.of ℤ ℤ)
    obtain ⟨a, rfl⟩ := exists_smul_circleChern ℤ x
    have h₈ := (hx.smul (ringChar L : ℤ)).of_isCoboundary (ψ := φ) ⟨β, hφγ.symm⟩
    have h₁₀ : IsUnit (ringChar L : ℤ) := .of_mul_eq_one a (mul_eq_one_of_smul ℤ (hφ.unique h₈))
    exact CharP.ringChar_ne_one (Int.isUnit_iff_natAbs_eq.1 h₁₀)

variable (K : Type) [CommRing K]

/-- **The normalized generator is a unit multiple of** `circleChern K`. -/
theorem exists_unit_chernGenerator : ∃ ε : Kˣ, chernGenerator K = (ε : K) • circleChern K := by
  obtain ⟨b, hb⟩ := exists_smul_circleChern K (chernGenerator K)
  by_cases hu : IsUnit b
  · exact ⟨hu.unit, hb.symm⟩
  · exfalso
    obtain ⟨m, hm, hbm⟩ := exists_max_ideal_of_mem_nonunits hu
    have := Ideal.Quotient.nontrivial_iff.2 hm.ne_top
    refine chernGenerator_ne_zero (K ⧸ m) ?_
    rw [← changeRing_chernGenerator (Ideal.Quotient.mk m), ← hb, changeRing_smul,
      Ideal.Quotient.eq_zero_iff_mem.2 hbm, zero_smul]

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- **The class of a character** `φ : G → S¹`: the pullback `(Bφ)^* c ∈ H²(BG; K)` of the
generator. -/
def characterClass (φ : G →ₜ* Circle) : CohomologyGroup K (TopCat.of (MilnorJoin.Base G)) 2 :=
  cohomologyMap (TopCat.ofHom (classifyingMap φ)) 2 (chernGenerator K)

theorem characterClass_id :
    characterClass K (ContinuousMonoidHom.id Circle) = chernGenerator K := by
  rw [characterClass, classifyingMap_id]
  exact cohomologyMap_id 2 _

/-- The class of a character is natural in the group. -/
theorem characterClass_comp (ψ : H →ₜ* Circle) (φ : G →ₜ* H) : characterClass K (ψ.comp φ) =
    cohomologyMap (TopCat.ofHom (classifyingMap φ)) 2 (characterClass K ψ) := by
  rw [characterClass, classifyingMap_comp, characterClass, ← cohomologyMap_comp]
  rfl

/-- **Additivity**: `c(φ ψ) = c(φ) + c(ψ)`. -/
theorem characterClass_mul (φ ψ : G →ₜ* Circle) :
    characterClass K (φ * ψ) = characterClass K φ + characterClass K ψ := by
  obtain ⟨ε, h⟩ := exists_unit_chernGenerator K
  have h' (χ : G →ₜ* Circle) : characterClass K χ = (ε : K) • characterChern K χ := by
    rw [characterClass, h, map_smul, characterChern]
  rw [h', h', h', characterChern_mul, smul_add]

/-- The class of the inverse of a character. -/
theorem characterClass_inv (φ : G →ₜ* Circle) :
    characterClass K φ⁻¹ = -characterClass K φ := by
  have h₁ : characterClass K (1 : G →ₜ* Circle) = 0 := by
    have h := characterClass_mul K (1 : G →ₜ* Circle) 1
    rw [mul_one] at h
    exact left_eq_add.1 h
  have h := characterClass_mul K φ⁻¹ φ
  rw [inv_mul_cancel, h₁] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- `c(φⁿ) = n c(φ)`. -/
theorem characterClass_pow (φ : G →ₜ* Circle) (n : ℕ) :
    characterClass K (φ ^ n) = n • characterClass K φ := by
  obtain ⟨ε, h⟩ := exists_unit_chernGenerator K
  have h' (χ : G →ₜ* Circle) : characterClass K χ = (ε : K) • characterChern K χ := by
    rw [characterClass, h, map_smul, characterChern]
  rw [h', h', characterChern_pow, smul_comm]

end TopComb
