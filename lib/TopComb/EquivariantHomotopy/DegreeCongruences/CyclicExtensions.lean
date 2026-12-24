module

public import Mathlib.Analysis.Complex.Circle
public import TopComb.GroupTheory.AdamsOperations
public import TopComb.GroupTheory.ExteriorCongruence

/-!
# Virtual characters of products with cyclic groups

Let `H` be a finite group and let `u : H → ℂ` be a function. Suppose that for every `m ≥ 1` there is
a virtual character of `H × ℤ/m` with the values `u(h)` at `(h, 0)` and the value zero at the
elements `(h, j)`, `j ≠ 0`. Then `u = 0` (`TopComb.eq_zero_of_cyclicExtensions`). For the proof the
sum of `|u(h)|²` over `H` is a multiple of `|H| m` for all `m`.

This gives the values of a virtual character of `H` at all elements, if it extends to virtual
characters of the groups `H × ℤ/m` which are known outside of `H`
(`TopComb.repRingCharacter_eq_of_extensions`).
-/

@[expose] public section

noncomputable section

open TauCeti TopComb.BorelSmith

namespace TopComb

/-- The values of a virtual character at inverse elements are the complex conjugates. -/
theorem repRingCharacter_inv {G : Type*} [Group G] [Finite G] (x : repRing ℂ G) (g : G) :
    repRingCharacter ℂ G x g⁻¹ = (starRingEnd ℂ) (repRingCharacter ℂ G x g) := by
  obtain ⟨V, W, rfl⟩ := SplitK0.exists_eq_sub x
  simp only [map_sub, Pi.sub_apply, repRingCharacter_of]
  exact congrArg₂ _ (Representation.conj_char V.ρ g).symm (Representation.conj_char W.ρ g).symm

/-- The group `ℤ/m`, written multiplicatively. -/
abbrev CyclicGroup (m : ℕ) : Type := Multiplicative (ZMod m)

/-- The sum of the values of a virtual character is a multiple of the group order. -/
theorem exists_sum_repRingCharacter {G : Type*} [Group G] [Fintype G] (x : repRing ℂ G) :
    ∃ z : ℤ, ∑ g, repRingCharacter ℂ G x g = Nat.card G * z :=
  ⟨_, ExteriorCharacters.virtual_sum x⟩

/-- A function `u` on a finite group `H` is zero, if for every `m` it is extended by zero to a
virtual character of `H × ℤ/m`. -/
theorem eq_zero_of_cyclicExtensions {H : Type} [Group H] [Finite H] {u : H → ℂ}
    (h : ∀ (m : ℕ) [NeZero m], ∃ D : repRing ℂ (H × CyclicGroup m), ∀ (g : H) (j : CyclicGroup m),
      repRingCharacter ℂ _ D (g, j) = if j = 1 then u g else 0) : u = 0 := by
  classical
  let _ := Fintype.ofFinite H
  have hcard : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have key (m : ℕ) [NeZero m] :
      ∃ z : ℤ, ∑ g, u g * (starRingEnd ℂ) (u g) = Nat.card H * m * z := by
    obtain ⟨D, hD⟩ := h m
    obtain ⟨z, hz⟩ := exists_sum_repRingCharacter
      (D * adams (Nat.card (H × CyclicGroup m) - 1) D)
    refine ⟨z, ?_⟩
    have h1 (x : H × CyclicGroup m) : x ^ (Nat.card (H × CyclicGroup m) - 1) = x⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← pow_succ, Nat.sub_add_cancel Nat.card_pos, pow_card_eq_one']
    have h2 : (Nat.card (H × CyclicGroup m) : ℂ) = Nat.card H * m := by
      rw [Nat.card_prod, Nat.cast_mul]
      congr 2
      exact Nat.card_zmod m
    rw [h2, Fintype.sum_prod_type] at hz
    rw [← hz]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.sum_eq_single 1 (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
    · rw [map_mul, Pi.mul_apply, character_adams, h1, repRingCharacter_inv, hD, ite_eq_left rfl]
    · rw [map_mul, Pi.mul_apply, hD, ite_eq_right hj, zero_mul]
  obtain ⟨z₁, hz₁⟩ := key 1
  rw [Nat.cast_one, mul_one] at hz₁
  have hz : z₁ = 0 := by
    by_contra hne
    obtain ⟨z, hz⟩ := key (z₁.natAbs + 1)
    have h3 : (z₁ : ℂ) = ((z₁.natAbs + 1 : ℕ) : ℂ) * z := by
      refine mul_left_cancel₀ hcard ?_
      rw [← hz₁, hz, mul_assoc]
    have h4 : z₁ = ((z₁.natAbs + 1 : ℕ) : ℤ) * z :=
      Int.cast_injective (α := ℂ) (by rw [h3, Int.cast_mul, Int.cast_natCast])
    have h5 := Int.natAbs_dvd_natAbs.2 (Dvd.intro z h4.symm)
    rw [Int.natAbs_natCast] at h5
    exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hne) h5) (by omega)
  rw [hz, Int.cast_zero, mul_zero] at hz₁
  have h6 : ∑ g, ‖u g‖ ^ 2 = 0 := by
    have : ((∑ g, ‖u g‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← hz₁, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun g _ ↦ by rw [Complex.mul_conj', Complex.ofReal_pow]
    exact_mod_cast this
  funext g
  have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun g _ ↦ sq_nonneg ‖u g‖).1 h6 g (Finset.mem_univ g)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h7)

/-- Two virtual characters of `H` are equal, if for every `m` they extend to virtual characters of
`H × ℤ/m` which agree at the elements `(h, j)` with `j ≠ 0`. -/
theorem repRingCharacter_eq_of_extensions {H : Type} [Group H] [Finite H] {x y : repRing ℂ H}
    (h : ∀ (m : ℕ) [NeZero m], ∃ X Y : repRing ℂ (H × CyclicGroup m),
      (∀ g, repRingCharacter ℂ _ X (g, 1) = repRingCharacter ℂ H x g) ∧
      (∀ g, repRingCharacter ℂ _ Y (g, 1) = repRingCharacter ℂ H y g) ∧
      ∀ g j, j ≠ 1 → repRingCharacter ℂ _ X (g, j) = repRingCharacter ℂ _ Y (g, j)) :
    repRingCharacter ℂ H x = repRingCharacter ℂ H y := by
  refine sub_eq_zero.1 (eq_zero_of_cyclicExtensions fun m _ ↦ ?_)
  obtain ⟨X, Y, hX, hY, hXY⟩ := h m
  refine ⟨X - Y, fun g j ↦ ?_⟩
  rw [map_sub, Pi.sub_apply]
  split_ifs with hj
  · rw [hj, hX, hY, Pi.sub_apply]
  · rw [hXY g j hj, sub_self]

/-! ### One-dimensional representations -/

/-- The one-dimensional representation given by a homomorphism to the circle. -/
def lineRep {G : Type*} [Group G] (χ : G →* Circle) : Representation ℂ G ℂ where
  toFun g := (χ g : ℂ) • LinearMap.id
  map_one' := by rw [map_one, Circle.coe_one, one_smul]; rfl
  map_mul' g h := LinearMap.ext fun z ↦ by
    rw [map_mul, Circle.coe_mul]
    exact mul_assoc _ _ _

/-- The class in the representation ring of a homomorphism to the circle. -/
def lineClass {G : Type*} [Group G] (χ : G →* Circle) : repRing ℂ G :=
  SplitK0.of (FDRep.of (lineRep χ))

@[simp]
theorem repRingCharacter_lineClass {G : Type*} [Group G] (χ : G →* Circle) (g : G) :
    repRingCharacter ℂ G (lineClass χ) g = χ g := by
  rw [lineClass, repRingCharacter_of]
  change LinearMap.trace ℂ ℂ ((χ g : ℂ) • LinearMap.id) = _
  rw [map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

end TopComb
