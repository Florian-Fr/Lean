module

public import TopComb.BurnsideRing.Exercises.LocalRings
public import TopComb.BurnsideRing.Exercises.MackeySplitting
public import TopComb.EquivariantHomotopy.RationalFamilies.LocalComparison

/-!
# The prime ideals `q(H, 0)` of the Burnside ring and rational idempotents

Let `G` be a finite group. The prime ideal `q(H, 0)` of `A(G)` is the kernel of the mark `φ_H`; the
index `(0)` stands for the localization at the nonzero integers, that is, for the tensor product
with `ℚ`.

* `primeIdeal_zero_eq_iff`: `q(K, 0) = q(H, 0)` if and only if `K` and `H` are conjugate.
* `rationalBlock H`: the idempotent `e(H)` of `A(G)_(0)` with `φ_H(e(H)) = 1` and `φ_K(e(H)) = 0`
  for the subgroups `K` which are not conjugate to `H` (`localizedMark_rationalBlock`).
* `isLocalBlock_rationalBlock`: `e(H)` splits off the localization at `q(H, 0)`.
* `isLocalBlock_blockIdempotent`: the same for the idempotent `e(H)` of `A(G)_(p)` and the prime
  ideal `q(H, p)`, for a prime `p` with `p ∤ |WH|`.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.(4.1), (4.2), (10.14).
-/

@[expose] public section

noncomputable section

namespace TopComb.BurnsideRing

variable {G : Type*} [Group G] [Finite G] {H K : Subgroup G}

instance isPrime_primeIdeal_zero (H : Subgroup G) : (primeIdeal H 0).IsPrime :=
  primeIdeal_isPrime H (.inr rfl)

/-- The prime ideal `q(H, 0)` determines the conjugacy class of `H`. -/
theorem primeIdeal_zero_eq_iff :
    primeIdeal K 0 = primeIdeal H 0 ↔ OrbitType.mk K = OrbitType.mk H := by
  refine ⟨fun h ↦ OrbitType.mk_eq_mk_iff.2 (isConjugate_of_primeIdeal_eq (p := 0) ?_ ?_ h),
    fun h ↦ primeIdeal_eq_of_isConjugate (OrbitType.mk_eq_mk_iff.1 h) 0⟩ <;>
  · rw [Nat.cast_zero, zero_dvd_iff, Nat.cast_eq_zero]
    exact Nat.card_pos.ne'

variable (G) in
/-- The nonzero integers in `A(G)`: localizing at them is localizing at `(0)`. -/
def rationalSubmonoid : Submonoid (BurnsideRing G) where
  carrier := {x | ∃ n : ℤ, n ≠ 0 ∧ (n : BurnsideRing G) = x}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_ne_zero ha hb, by push_cast; rfl⟩
  one_mem' := ⟨1, one_ne_zero, by simp⟩

variable (G) in
/-- The Burnside ring with the nonzero integers inverted. -/
abbrev Rational := Localization (rationalSubmonoid G)

local notation "ι" => algebraMap (BurnsideRing G) (Rational G)

theorem rationalSubmonoid_le (H : Subgroup G) :
    rationalSubmonoid G ≤ (primeIdeal H 0).primeCompl := by
  rintro _ ⟨n, hn, rfl⟩ h
  rw [SetLike.mem_coe, mem_primeIdeal_zero, map_intCast, Int.cast_id] at h
  exact hn h

/-- The mark at `K`, extended to `A(G)_(0)`, with values in the rational numbers. -/
def localizedMark (K : Subgroup G) : Rational G →+* ℚ :=
  IsLocalization.lift (M := rationalSubmonoid G) (g := (Int.castRingHom ℚ).comp (mark K)) (by
    rintro ⟨_, n, hn, rfl⟩
    simpa using hn)

@[simp]
theorem localizedMark_algebraMap (K : Subgroup G) (x : BurnsideRing G) :
    localizedMark K (ι x) = mark K x :=
  IsLocalization.lift_eq _ _

/-- The marks separate the elements of `A(G)_(0)`. -/
theorem ext_localizedMark {x y : Rational G}
    (h : ∀ K : Subgroup G, localizedMark K x = localizedMark K y) : x = y := by
  obtain ⟨a, b, d, ha, hb⟩ := IsLocalization.surj₂ (rationalSubmonoid G) _ x y
  apply (IsLocalization.map_units (Rational G) d).mul_right_cancel
  rw [ha, hb]
  suffices a = b by rw [this]
  refine ext_mark fun K => Int.cast_injective (α := ℚ) ?_
  rw [← localizedMark_algebraMap, ← localizedMark_algebraMap, ← ha, ← hb, map_mul, map_mul, h K]

/-! ### The idempotents -/

variable (H) in
/-- An element `b ∈ A(G)` with `φ_H(b) = |G|` and `φ_K(b) = 0` if `K` is not conjugate to `H`. -/
def orbitMultiplier : BurnsideRing G := (MackeyFunctor.exists_mark_eq H).choose

theorem mark_orbitMultiplier (h : OrbitType.mk K = OrbitType.mk H) :
    mark K (orbitMultiplier H) = Nat.card G := by
  rw [mark_eq_of_isConjugate (OrbitType.mk_eq_mk_iff.1 h)]
  exact (MackeyFunctor.exists_mark_eq H).choose_spec.1

theorem mark_orbitMultiplier_of_ne (h : OrbitType.mk K ≠ OrbitType.mk H) :
    mark K (orbitMultiplier H) = 0 :=
  (MackeyFunctor.exists_mark_eq H).choose_spec.2 K h

theorem orbitMultiplier_notMem : orbitMultiplier H ∉ primeIdeal H 0 := by
  rw [mem_primeIdeal_zero, mark_orbitMultiplier rfl, Nat.cast_eq_zero]
  exact Nat.card_pos.ne'

variable (H) in
/-- **The idempotent `e(H)` of `A(G)_(0)`** with the marks `1` at the subgroups conjugate to `H` and
`0` at the other subgroups. -/
def rationalBlock : Rational G :=
  IsLocalization.mk' (Rational G) (orbitMultiplier H)
    (⟨((Nat.card G : ℤ) : BurnsideRing G), _, Nat.cast_ne_zero.2 Nat.card_pos.ne', rfl⟩ :
      rationalSubmonoid G)

variable (H) in
/-- `|G| e(H)` is the element `orbitMultiplier H` of `A(G)`. -/
theorem card_mul_rationalBlock :
    ι ((Nat.card G : ℤ) : BurnsideRing G) * rationalBlock H = ι (orbitMultiplier H) := by
  rw [mul_comm]
  exact IsLocalization.mk'_spec (Rational G) (orbitMultiplier H) _

theorem card_mul_localizedMark_rationalBlock (K : Subgroup G) :
    (Nat.card G : ℚ) * localizedMark K (rationalBlock H) = mark K (orbitMultiplier H) := by
  have h1 := congrArg (localizedMark K) (card_mul_rationalBlock H)
  rw [map_mul, localizedMark_algebraMap, localizedMark_algebraMap, map_intCast] at h1
  exact_mod_cast h1

open scoped Classical in
/-- The marks of the idempotent `e(H)`. -/
theorem localizedMark_rationalBlock (K : Subgroup G) :
    localizedMark K (rationalBlock H) = if OrbitType.mk K = OrbitType.mk H then 1 else 0 := by
  have h0 : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine mul_left_cancel₀ h0 ((card_mul_localizedMark_rationalBlock K).trans ?_)
  split_ifs with h
  · rw [mark_orbitMultiplier h, mul_one, Int.cast_natCast]
  · rw [mark_orbitMultiplier_of_ne h, mul_zero, Int.cast_zero]

theorem isIdempotentElem_rationalBlock : IsIdempotentElem (rationalBlock H) := by
  refine ext_localizedMark fun K ↦ ?_
  rw [map_mul, localizedMark_rationalBlock]
  split_ifs <;> simp

theorem rationalBlock_mul_eq_zero (h : OrbitType.mk K ≠ OrbitType.mk H) :
    rationalBlock K * rationalBlock H = 0 := by
  refine ext_localizedMark fun L ↦ ?_
  rw [map_mul, localizedMark_rationalBlock, localizedMark_rationalBlock, map_zero]
  split_ifs with h1 h2
  · exact (h (h1.symm.trans h2)).elim
  all_goals simp

theorem sum_rationalBlock [Fintype (OrbitType G)] :
    ∑ o : OrbitType G, rationalBlock o.out = 1 := by
  classical
  refine ext_localizedMark fun K ↦ ?_
  rw [map_sum, map_one, Finset.sum_eq_single (OrbitType.mk K)]
  · rw [localizedMark_rationalBlock, ite_eq_left (OrbitType.mk_out _).symm]
  · intro o _ ho
    rw [localizedMark_rationalBlock, ite_eq_right]
    rw [OrbitType.mk_out]
    exact ho.symm
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- An element of `A(G)` acts on `e(H)` through its mark at `H`. -/
theorem algebraMap_mul_rationalBlock (a : BurnsideRing G) :
    ι a * rationalBlock H = ι ((mark H a : ℤ) : BurnsideRing G) * rationalBlock H := by
  refine ext_localizedMark fun K ↦ ?_
  rw [map_mul, map_mul, localizedMark_algebraMap, localizedMark_algebraMap, map_intCast,
    localizedMark_rationalBlock]
  split_ifs with h
  · rw [mark_eq_of_isConjugate (OrbitType.mk_eq_mk_iff.1 h), Int.cast_id]
  · simp

/-- **The idempotent `e(H)` splits off the localization at `q(H, 0)`.** -/
theorem isLocalBlock_rationalBlock (H : Subgroup G) :
    IsLocalBlock (rationalSubmonoid G) (primeIdeal H 0).primeCompl (rationalBlock H) where
  le := rationalSubmonoid_le H
  isIdempotentElem := isIdempotentElem_rationalBlock
  exists_inv a ha := by
    have h1 : mark H a ≠ 0 := fun h ↦ ha (mem_primeIdeal_zero.2 h)
    let d : rationalSubmonoid G := ⟨_, mark H a, h1, rfl⟩
    obtain ⟨w, hw⟩ := (IsLocalization.map_units (Rational G) d).exists_right_inv
    refine ⟨w, ?_⟩
    rw [mul_right_comm, algebraMap_mul_rationalBlock, mul_right_comm]
    exact (congrArg (· * rationalBlock H) hw).trans (one_mul _)
  exists_mul_eq := by
    refine ⟨orbitMultiplier H, orbitMultiplier_notMem, ?_⟩
    rw [← card_mul_rationalBlock, mul_assoc, isIdempotentElem_rationalBlock.eq]

/-- For `L ∈ F_H` which is not conjugate to `H` all subgroups subconjugate to `L` have this
property. -/
theorem sdiff_primeFamily_zero_closed {L K : Subgroup G} (h : OrbitType.mk L ≤ OrbitType.mk K)
    (hK : K ∈ subconjFamily H \ primeFamily H 0) : L ∈ subconjFamily H \ primeFamily H 0 := by
  have h1 : OrbitType.mk K ≤ OrbitType.mk H := hK.1
  refine ⟨h.trans h1, fun h' ↦ hK.2 (primeIdeal_zero_eq_iff.2 ?_)⟩
  exact le_antisymm h1 ((primeIdeal_zero_eq_iff.1 h').symm.le.trans h)

theorem orbitClass_notMem_zero (H : Subgroup G) :
    orbitClass (OrbitType.mk H) ∉ primeIdeal H 0 := by
  rw [mem_primeIdeal_zero, mark_orbitClass_mk_self, Nat.cast_eq_zero]
  exact Nat.card_pos.ne'

/-! ### The idempotents for a prime number -/

/-- For a prime `p` with `p ∤ |WH|` the idempotent `e(H) ∈ A(G)_(p)` splits off the localization at
`q(H, p)`. -/
theorem isLocalBlock_blockIdempotent {p : ℕ} [Fact p.Prime]
    (hH : ¬ p ∣ Nat.card H.WeylGroup) :
    IsLocalBlock (pSubmonoid G p) (primeIdeal H p).primeCompl (blockIdempotent hH) where
  le := pSubmonoid_le_primeCompl H
  isIdempotentElem := isIdempotentElem_blockIdempotent hH
  exists_inv _ ha := exists_mul_blockIdempotent hH ha
  exists_mul_eq := exists_mul_blockIdempotent_eq_self hH

end TopComb.BurnsideRing
