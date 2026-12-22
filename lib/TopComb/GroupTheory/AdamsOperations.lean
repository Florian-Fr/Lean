module

public import TopComb.GroupTheory.DimensionRestriction
public import TauCeti.RepresentationTheory.RepresentationRing.Injective
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Molien
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Trace
public import TauCeti.RepresentationTheory.Character.Charpoly

/-!
# Adams operations on the representation ring

For any characteristic-zero field, power substitution on characters preserves the
integral virtual-character ring. We prove this first for the coefficients of the
reverse characteristic polynomial using the traces of symmetric powers, then for
all power sums by Newton's identities. Thus the construction works over the reals
without having to descend a virtual representation from the complex numbers.

For an exponent coprime to the order of the group the operation preserves every
fixed-space dimension, giving tom Dieck, *Transformation Groups*, III (5.8).
-/

@[expose] public section

noncomputable section

open TauCeti
open scoped Classical

namespace TopComb.BorelSmith

variable {k : Type*} [Field k] [CharZero k] {G : Type*} [Group G] [Fintype G]

namespace Adams

variable (V : FDRep k G)

/-- The coefficients of det(1 - tρ(g)) as functions of g. -/
def detCoeff (n : ℕ) (g : G) := (V.ρ g).charpoly.reverse.coeff n

omit [CharZero k] [Fintype G] in
lemma detCoeff_zero : detCoeff V 0 = 1 := by
  ext g
  simp [detCoeff, Polynomial.coeff_zero_reverse, (LinearMap.charpoly_monic (V.ρ g)).leadingCoeff]

/-- The character of the n-th symmetric power. -/
def symChar (n : ℕ) := (Representation.symmetricAlgebraHomogeneous V.ρ n).character

omit [CharZero k] [Fintype G] in
lemma symChar_mem (n : ℕ) : symChar V n ∈ (repRingCharacter k G).range := by
  refine ⟨SplitK0.of (FDRep.of (Representation.symmetricAlgebraHomogeneous V.ρ n)), ?_⟩
  rw [repRingCharacter_of]
  rfl

lemma convolution (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), symChar V i * detCoeff V (n - i) =
      if n = 0 then 1 else 0 := by
  ext g
  have h := Module.End.mk_trace_homogeneousSubmoduleMapₛₗ_mul_reverse_charpoly_of_pow_eq_one
    (f := V.ρ g) (Nat.cast_ne_zero (R := k) |>.mpr (Fintype.card_pos (α := G)).ne')
    (by rw [← map_pow, pow_card_eq_one, map_one])
  have he := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at he
  simp only [PowerSeries.coeff_mk, Polynomial.coeff_coe] at he
  have he' : (∑ p ∈ Finset.antidiagonal n, symChar V p.1 g * detCoeff V p.2 g) =
      if n = 0 then 1 else 0 := by
    simpa only [symChar, Representation.character, Representation.symmetricAlgebraHomogeneous_apply,
      detCoeff] using he
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => symChar V i g * detCoeff V j g)] at he'
  rw [Finset.sum_apply, apply_ite (fun f : G → k => f g)]
  exact he'

lemma symChar_zero : symChar V 0 = 1 := by
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, detCoeff_zero,
    mul_one, ite_true] using convolution V 0

/-- The reverse characteristic polynomial has virtual characters as coefficients. -/
theorem detCoeff_mem (n : ℕ) : detCoeff V n ∈ (repRingCharacter k G).range := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn, detCoeff_zero]
      exact one_mem _
    have h := convolution V n
    rw [Finset.sum_range_succ', symChar_zero, one_mul, Nat.sub_zero, ite_eq_right hn,
      add_eq_zero_iff_neg_eq] at h
    rw [← h]
    apply neg_mem
    apply Subring.sum_mem
    intro i hi
    exact mul_mem (symChar_mem V _) (ih _ (by omega))

omit [CharZero k] [Fintype G] in
/-- Newton's identities isolate the last power sum with coefficient one. -/
lemma newton (n : ℕ) :
    (fun g : G => V.character (g ^ (n + 1))) =
      -((n + 1 : ℕ) : G → k) * detCoeff V (n + 1) -
      ∑ i ∈ Finset.range n, detCoeff V (n - i) * (fun g => V.character (g ^ (i + 1))) := by
  ext g
  have h := Representation.mul_coeff_reverse_charpoly_eq_neg_sum V.ρ g (n + 1)
  rw [Finset.sum_range_succ] at h
  have h0 : (V.ρ g).charpoly.reverse.coeff 0 = 1 := congrFun (detCoeff_zero V) g
  simp only [Nat.add_sub_add_right, Nat.sub_self, h0, one_mul] at h
  rw [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, Pi.neg_apply, Pi.natCast_apply,
    neg_mul, detCoeff, h]
  have he (x : G) : Representation.character V.ρ x = V.character x := rfl
  simp only [Pi.mul_apply, detCoeff, neg_neg, he, add_sub_cancel_left]

theorem power_succ_mem (n : ℕ) :
    (fun g : G => V.character (g ^ (n + 1))) ∈ (repRingCharacter k G).range := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [newton]
    apply sub_mem (mul_mem (neg_mem (natCast_mem _ _)) (detCoeff_mem V _))
    exact Subring.sum_mem _ fun i hi => mul_mem (detCoeff_mem V _) (ih i (Finset.mem_range.mp hi))

theorem power_mem (n : ℕ) :
    (fun g : G => V.character (g ^ n)) ∈ (repRingCharacter k G).range := by
  cases n with
  | zero =>
    have he : (fun g : G => V.character (g ^ 0)) =
        (Module.finrank k V.V : G → k) := by
      ext g
      rw [pow_zero, FDRep.char_one, Pi.natCast_apply]
    rw [he]
    exact natCast_mem _ _
  | succ n => exact power_succ_mem V n

theorem exists_power_character (x : repRing k G) (n : ℕ) :
    ∃ y : repRing k G, repRingCharacter k G y =
      fun g => repRingCharacter k G x (g ^ n) := by
  obtain ⟨U, W, rfl⟩ := SplitK0.exists_eq_sub x
  rw [map_sub, repRingCharacter_of, repRingCharacter_of]
  exact sub_mem (power_mem U n) (power_mem W n)

end Adams

/-- The n-th Adams operation on virtual representations. -/
def adams (n : ℕ) : repRing k G →+* repRing k G where
  toFun x := (Adams.exists_power_character x n).choose
  map_zero' := by
    apply repRingCharacter_injective
    rw [(Adams.exists_power_character _ _).choose_spec, map_zero]
    rfl
  map_one' := by
    apply repRingCharacter_injective
    rw [(Adams.exists_power_character _ _).choose_spec, map_one]
    rfl
  map_add' x y := by
    apply repRingCharacter_injective
    rw [(Adams.exists_power_character _ _).choose_spec, map_add, map_add,
      (Adams.exists_power_character _ _).choose_spec, (Adams.exists_power_character _ _).choose_spec]
    rfl
  map_mul' x y := by
    apply repRingCharacter_injective
    rw [(Adams.exists_power_character _ _).choose_spec, map_mul, map_mul,
      (Adams.exists_power_character _ _).choose_spec, (Adams.exists_power_character _ _).choose_spec]
    rfl

theorem character_adams (n : ℕ) (x : repRing k G) (g : G) :
    repRingCharacter k G (adams n x) g = repRingCharacter k G x (g ^ n) :=
  congrFun (Adams.exists_power_character x n).choose_spec g

theorem adams_mul (a b : ℕ) (x : repRing k G) :
    adams (a * b) x = adams a (adams b x) := by
  apply repRingCharacter_injective
  ext g
  rw [character_adams, character_adams, character_adams, pow_mul]

theorem adams_one (x : repRing k G) : adams 1 x = x := by
  apply repRingCharacter_injective
  ext g
  rw [character_adams, pow_one]

/-- Power substitution permutes each subgroup if the exponent is prime to the group order. -/
theorem dim_adams {n : ℕ} (hn : n.Coprime (Nat.card G)) (x : repRing k G) :
    dim k G (adams n x) = dim k G x := by
  ext H
  apply Int.cast_injective (α := k)
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := k) |>.mpr (Nat.card_pos (α := H)).ne')
  rw [← sum_character, ← sum_character]
  have hH := hn.symm.coprime_dvd_left (Subgroup.card_subgroup_dvd_card H)
  exact Fintype.sum_equiv (powCoprime hH) _ _ fun g => by
    rw [character_adams, powCoprime_apply, Subgroup.coe_pow]

/-- Power substitution commutes with restriction along any group homomorphism. -/
theorem adams_res {H : Type*} [Group H] [Fintype H] (φ : H →* G) (n : ℕ)
    (x : repRing k G) : adams n (repRingRes k φ x) = repRingRes k φ (adams n x) := by
  apply repRingCharacter_injective
  ext g
  rw [character_adams, repRingCharacter_repRingRes_apply, map_pow,
    repRingCharacter_repRingRes_apply, character_adams]

/-- The character equation in the definition of Adams differences gives the graph
of the operation, including over the real field. -/
theorem eq_adams_iff (n : ℕ) (x y : repRing k G) :
    y = adams n x ↔ ∀ g : G, repRingCharacter k G y g = repRingCharacter k G x (g ^ n) := by
  rw [← (repRingCharacter_injective (k := k) (G := G)).eq_iff, funext_iff]
  simp only [character_adams]

/-- The original subgroup of character differences is generated by the operations
constructed here. -/
theorem adamsDifferences_eq_span :
    adamsDifferences k G = Submodule.span ℤ
      {z | ∃ (n : ℕ) (x : repRing k G), (Nat.card G).Coprime n ∧ z = x - adams n x} := by
  unfold adamsDifferences
  congr 1
  ext z
  constructor
  · rintro ⟨n, x, y, hn, h, rfl⟩
    exact ⟨n, x, hn, by rw [(eq_adams_iff n x y).mpr h]⟩
  · rintro ⟨n, x, hn, rfl⟩
    exact ⟨n, x, adams n x, hn, character_adams n x, rfl⟩

end TopComb.BorelSmith
