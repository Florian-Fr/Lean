module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TopComb.EquivariantHomotopy.DegreeCongruences.CyclicExtensions
public import TopComb.KTheory.EquivariantThom.ThomClass

/-!
# Extension of unitary representations by scalars

Let `V` be a unitary representation of a finite group `G`. The cyclic group `ℤ/m` acts on `V`
through the scalars `exp(2πij/m)`, and `V` becomes a representation of `G × ℤ/m`
(`TopComb.EquivariantStable.ScalarExt`). If `m` is prime to the order of `G`, then `(g, j)` with
`j ≠ 0` has no nonzero fixed vector (`TopComb.EquivariantStable.eq_zero_of_smul_eq`), and hence
`λ₋₁(V)` does not vanish at `(g, j)`.

The result of this file is `TopComb.EquivariantStable.eq_one_of_scalarExt`: an element `r ∈ R(G)` is
`1`, if for `m = k|G| + 1`, `k ≥ 0`, it is the restriction of an element `s ∈ R(G × ℤ/m)` with
`s λ₋₁(V) = λ₋₁(V)`. It is used to show that the Bott classes of representations are multiplicative
and natural for linear isomorphisms, since the restrictions of such equations to the origin do not
suffice for `G` alone.
-/

@[expose] public section

noncomputable section

open TauCeti Module TopComb.BorelSmith

namespace TopComb.EquivariantStable

open EquivariantThom ExteriorCharacters

universe u

/-! ### Functions which extend by zero to virtual characters -/

/-- A function `u` on a finite group `H` is zero, if for the numbers `m = k|H| + 1` it is extended
by zero to a virtual character of `H × ℤ/m`: the sum of `|u(h)|²` is a multiple of `|H| m`. -/
theorem eq_zero_of_extensions {H : Type u} [Group H] [Finite H] {u : H → ℂ}
    (h : ∀ k : ℕ, ∃ D : repRing ℂ (H × CyclicGroup (k * Nat.card H + 1)),
      ∀ (g : H) (j : CyclicGroup (k * Nat.card H + 1)),
        repRingCharacter ℂ _ D (g, j) = if j = 1 then u g else 0) : u = 0 := by
  classical
  let _ := Fintype.ofFinite H
  have hcard : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have key (k : ℕ) : ∃ z : ℤ, ∑ g, u g * (starRingEnd ℂ) (u g) =
      Nat.card H * (k * Nat.card H + 1 : ℕ) * z := by
    obtain ⟨D, hD⟩ := h k
    obtain ⟨z, hz⟩ := exists_sum_repRingCharacter
      (D * adams (Nat.card (H × CyclicGroup (k * Nat.card H + 1)) - 1) D)
    refine ⟨z, ?_⟩
    have h1 (x : H × CyclicGroup (k * Nat.card H + 1)) :
        x ^ (Nat.card (H × CyclicGroup (k * Nat.card H + 1)) - 1) = x⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← pow_succ, Nat.sub_add_cancel Nat.card_pos, pow_card_eq_one']
    have h2 : (Nat.card (H × CyclicGroup (k * Nat.card H + 1)) : ℂ) =
        Nat.card H * (k * Nat.card H + 1 : ℕ) := by
      rw [Nat.card_prod, Nat.cast_mul]
      congr 2
      exact Nat.card_zmod _
    rw [h2, Fintype.sum_prod_type] at hz
    rw [← hz]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.sum_eq_single 1 (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
    · rw [map_mul, Pi.mul_apply, character_adams, h1, repRingCharacter_inv, hD, ite_eq_left rfl]
    · rw [map_mul, Pi.mul_apply, hD, ite_eq_right hj, zero_mul]
  obtain ⟨z₁, hz₁⟩ := key 0
  rw [Nat.zero_mul, Nat.zero_add, Nat.cast_one, mul_one] at hz₁
  have hz : z₁ = 0 := by
    by_contra hne
    obtain ⟨z, hz⟩ := key z₁.natAbs
    have h3 : (z₁ : ℂ) = ((z₁.natAbs * Nat.card H + 1 : ℕ) : ℂ) * z := by
      refine mul_left_cancel₀ hcard ?_
      rw [← hz₁, hz, mul_assoc]
    have h4 : z₁ = ((z₁.natAbs * Nat.card H + 1 : ℕ) : ℤ) * z :=
      Int.cast_injective (α := ℂ) (by rw [h3, Int.cast_mul, Int.cast_natCast])
    have h5 := Int.natAbs_dvd_natAbs.2 (Dvd.intro z h4.symm)
    rw [Int.natAbs_natCast] at h5
    have h6 := Nat.le_of_dvd (Int.natAbs_pos.2 hne) h5
    have h7 := Nat.le_mul_of_pos_right z₁.natAbs (Nat.card_pos (α := H))
    omega
  rw [hz, Int.cast_zero, mul_zero] at hz₁
  have h6 : ∑ g, ‖u g‖ ^ 2 = 0 := by
    have : ((∑ g, ‖u g‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← hz₁, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun g _ ↦ by rw [Complex.mul_conj', Complex.ofReal_pow]
    exact_mod_cast this
  funext g
  have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun g _ ↦ sq_nonneg ‖u g‖).1 h6 g (Finset.mem_univ g)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h7)

/-! ### The action of the scalars -/

/-- The homomorphism `j ↦ exp(2πij/m)` from `ℤ/m` to the unit circle. -/
def scalarChar (m : ℕ) [NeZero m] : CyclicGroup m →* Circle := (ZMod.toCircle (N := m)).toMonoidHom

theorem scalarChar_injective (m : ℕ) [NeZero m] : Function.Injective (scalarChar m) :=
  ZMod.injective_toCircle

/-- The hermitian space `V` with the action of `G × ℤ/m`, where `ℤ/m` acts through scalars. -/
def ScalarExt (_m : ℕ) (V : Type) : Type := V

namespace ScalarExt

variable {G : Type u} [Group G] (m : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]

instance : NormedAddCommGroup (ScalarExt m V) := inferInstanceAs (NormedAddCommGroup V)

instance : InnerProductSpace ℂ (ScalarExt m V) := inferInstanceAs (InnerProductSpace ℂ V)

instance [FiniteDimensional ℂ V] : FiniteDimensional ℂ (ScalarExt m V) :=
  inferInstanceAs (FiniteDimensional ℂ V)

variable [NeZero m] [DistribMulAction G V] [SMulCommClass G ℂ V]

/-- The identity `V → V` as an isometry onto the space with the larger group. -/
def equiv : V ≃ₗᵢ[ℂ] ScalarExt m V := LinearIsometryEquiv.refl ℂ V

omit [SMulCommClass G ℂ V] in
variable {m V} in
/-- The action of `(g, j)` on `V`, the multiplication with `exp(2πij/m)` after the action of `g`. -/
def act (a : G × CyclicGroup m) (v : V) : V := (scalarChar m a.2 : ℂ) • (a.1 • v)

omit [SMulCommClass G ℂ V] in
variable {m V} in
theorem act_one (v : V) : act (1 : G × CyclicGroup m) v = v := by
  change ((scalarChar m 1 : Circle) : ℂ) • ((1 : G) • v) = v
  rw [map_one, Circle.coe_one, one_smul, one_smul]

variable {m V} in
theorem act_mul (a b : G × CyclicGroup m) (v : V) : act (a * b) v = act a (act b v) := by
  change ((scalarChar m (a.2 * b.2) : Circle) : ℂ) • ((a.1 * b.1) • v) =
    (scalarChar m a.2 : ℂ) • (a.1 • ((scalarChar m b.2 : ℂ) • (b.1 • v)))
  rw [map_mul, Circle.coe_mul, mul_smul, mul_smul, smul_comm a.1 (scalarChar m b.2 : ℂ)]

instance : DistribMulAction (G × CyclicGroup m) (ScalarExt m V) where
  smul a v := act (V := V) a v
  one_smul v := act_one (V := V) v
  mul_smul a b v := act_mul (V := V) a b v
  smul_zero a := (congrArg _ (smul_zero (A := V) a.1)).trans (smul_zero (A := V) _)
  smul_add a v w := (congrArg _ (smul_add (A := V) a.1 v w)).trans (smul_add (A := V) _ _ _)

instance : SMulCommClass (G × CyclicGroup m) ℂ (ScalarExt m V) := ⟨fun a c v ↦
  (congrArg _ (smul_comm (α := V) a.1 c v)).trans (smul_comm (α := V) _ c _)⟩

instance [IsIsometricSMul G V] : IsIsometricSMul (G × CyclicGroup m) (ScalarExt m V) := ⟨fun a ↦
  (isometry_smul V (scalarChar m a.2)).comp (isometry_smul V a.1)⟩

theorem equiv_smul (g : G) (v : V) : equiv m V (g • v) =
    MonoidHom.inl G (CyclicGroup m) g • equiv m V v := by
  change g • v = ((scalarChar m 1 : Circle) : ℂ) • (g • v)
  rw [map_one, Circle.coe_one, one_smul]

end ScalarExt

section Fixed

variable {G : Type u} [Group G] {k : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V]

/-- For `m = k|G| + 1` the elements `(g, j)` of `G × ℤ/m` with `j ≠ 0` have no nonzero fixed
vectors. -/
theorem eq_zero_of_smul_eq {g : G} {j : CyclicGroup (k * Nat.card G + 1)} (hj : j ≠ 1)
    {v : ScalarExt (k * Nat.card G + 1) V} (hv : (g, j) • v = v) : v = 0 := by
  have h1 (n : ℕ) : (g, j) ^ n • v = v := by
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih => rw [pow_succ, mul_smul, hv, ih]
  have h2 : j ^ Nat.card G ≠ 1 := fun h ↦ hj (by
    have h3 : j ^ (k * Nat.card G + 1) = 1 := by
      have h4 := pow_card_eq_one' (x := j)
      rwa [show Nat.card (CyclicGroup (k * Nat.card G + 1)) = k * Nat.card G + 1 from
        Nat.card_zmod _] at h4
    refine Eq.trans ?_ h3
    rw [pow_succ, pow_mul', h, one_pow, one_mul])
  have h3 := h1 (Nat.card G)
  rw [Prod.pow_mk, pow_card_eq_one'] at h3
  let w : V := v
  replace h3 : (scalarChar _ (j ^ Nat.card G) : ℂ) • ((1 : G) • w) = w := h3
  rw [one_smul] at h3
  have h4 : ((scalarChar _ (j ^ Nat.card G) : ℂ) - 1) • w = 0 := by
    rw [sub_smul, one_smul, h3, sub_self]
  refine (smul_eq_zero.1 h4).resolve_left fun h5 ↦ h2 (scalarChar_injective _ ?_)
  rw [map_one]
  exact Circle.ext (by rw [Circle.coe_one]; exact sub_eq_zero.1 h5)

variable [Finite G] [FiniteDimensional ℂ V]

variable (V) in
/-- **Detection of the unit.** An element `r` of `R(G)` is `1`, if for all `m = k|G| + 1` it is the
restriction of an element `s ∈ R(G × ℤ/m)` with `s λ₋₁(V) = λ₋₁(V)`, where `ℤ/m` acts on `V` through
scalars. -/
theorem eq_one_of_scalarExt {r : repRing ℂ G}
    (h : ∀ k : ℕ, ∃ s : repRing ℂ (G × CyclicGroup (k * Nat.card G + 1)),
      repRingRes ℂ (MonoidHom.inl G _) s = r ∧
        s * lambda (repObj (G × CyclicGroup (k * Nat.card G + 1))
          (ScalarExt (k * Nat.card G + 1) V)) =
            lambda (repObj (G × CyclicGroup (k * Nat.card G + 1))
              (ScalarExt (k * Nat.card G + 1) V))) : r = 1 := by
  refine repRingCharacter_injective (sub_eq_zero.1 (eq_zero_of_extensions fun k ↦ ?_))
  obtain ⟨s, hs, h1⟩ := h k
  refine ⟨s - 1, fun g j ↦ ?_⟩
  rw [map_sub, map_one, map_one, Pi.sub_apply, Pi.sub_apply]
  split_ifs with hj
  · subst hj
    rw [← hs, repRingCharacter_repRingRes_apply]
    rfl
  · have h2 := congrFun (congrArg (repRingCharacter ℂ _) h1) (g, j)
    rw [map_mul, Pi.mul_apply] at h2
    have h3 : repRingCharacter ℂ _ (lambda (repObj (G × CyclicGroup (k * Nat.card G + 1))
        (ScalarExt (k * Nat.card G + 1) V))) (g, j) ≠ 0 :=
      (character_lambda_ne_zero _ _).2 fun v hv ↦ eq_zero_of_smul_eq (V := V) hj hv
    rw [mul_right_cancel₀ h3 (h2.trans (one_mul _).symm)]
    exact sub_self _

end Fixed

end TopComb.EquivariantStable
