module

public import TopComb.BurnsideRing.Exercises.CyclicRepresentations
public import TopComb.BurnsideRing.BlockIdempotents
public import TopComb.BurnsideRing.CartanCharacters
public import Mathlib.RingTheory.Localization.Basic

/-!
# The representation ring of a cyclic subgroup, localized over the Burnside ring

T. tom Dieck, *Transformation Groups* (1987), IV (10.22), Exercise 8, p. 292, second part.

Let `H` be a cyclic subgroup of a finite group `M`, let `g` be a generator of `H`, let `m` be the
order of `H` and let `u` be a primitive `m`-th root of unity. The Burnside ring `A(M)` acts on
`R(H)` through restriction to `H` and permutation characters (`burnsideToRepRing`).

* If `p` does not divide `m`, then the evaluation of characters at `g` exhibits `ℤ_(p)[u]` as the
  localization of `R(H)` at the prime ideal `q(H, p)` of `A(M)`; if `p` divides `m`, then it does
  not (`isLocalization_primeIdeal_iff`).
* An element `n` of the normalizer of `H` acts on `ℤ_(p)[u]` by the automorphism `u ↦ u^a`, where
  `n⁻¹ g n = g^a` (`exists_ringEquiv_rootRing`). The action is trivial if and only if `n`
  centralizes `H` (`character_conjRepRing_iff`).
-/

@[expose] public section

noncomputable section

open TauCeti Module MulAction TopComb.BurnsideRing

namespace TopComb.ExteriorCharacters

universe v

variable {M : Type v} [Group M] [Finite M] {H : Subgroup M} {p : ℕ} [Fact p.Prime]

/-- The ring homomorphism `A(M) → A(H) → R(H)`: restriction to the subgroup `H` followed by the
permutation representation. -/
def burnsideToRepRing (H : Subgroup M) : BurnsideRing M →+* repRing ℂ H :=
  (linearization ℂ H).comp (res H.subtype)

lemma character_burnsideToRepRing (a : BurnsideRing M) (h : H) :
    repRingCharacter ℂ H (burnsideToRepRing H a) h =
      (mark (Subgroup.zpowers (h : M)) a : ℂ) := by
  change repRingCharacter ℂ H (linearization ℂ H (res H.subtype a)) h = _
  rw [character_linearization, mark_res, MonoidHom.map_zpowers]
  rfl

/-- The image in `R(H)` of the complement of the prime ideal `q(H, p)` of `A(M)`. The localization
of the `A(M)`-module `R(H)` at `q(H, p)` is the localization of the ring `R(H)` at this
multiplicative subset. -/
def markComplement (H : Subgroup M) (p : ℕ) [Fact p.Prime] : Submonoid (repRing ℂ H) :=
  (primeIdeal H p).primeCompl.map (burnsideToRepRing H)

variable {g : H} (hg : ∀ h : H, h ∈ Subgroup.zpowers g) {u : ℂ}
  (hu : IsPrimitiveRoot u (Nat.card H))

include hg in
omit [Finite M] in
lemma zpowers_generator : Subgroup.zpowers (g : M) = H := by
  have h : Subgroup.zpowers g = ⊤ := top_le_iff.mp fun h _ => hg h
  rw [← Subgroup.coe_subtype, ← MonoidHom.map_zpowers, h, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype]

include hg in
lemma character_burnsideToRepRing_generator (a : BurnsideRing M) :
    repRingCharacter ℂ H (burnsideToRepRing H a) g = (mark H a : ℂ) := by
  rw [character_burnsideToRepRing, zpowers_generator hg]

/-- If the order of `H` is prime to `p`, then a proper subgroup of `H` does not define the prime
ideal `q(H, p)`. -/
lemma primeIdeal_ne_of_lt (hp : ¬ p ∣ Nat.card H) {K : Subgroup M} (hK : K < H) :
    primeIdeal K p ≠ primeIdeal H p := by
  intro h
  obtain ⟨D, -, hD, hq, -⟩ := exists_defining (p := p) H
  have hKp : ¬ p ∣ Nat.card K := fun hd => hp (hd.trans (Subgroup.card_dvd_of_le hK.le))
  obtain ⟨a, ha⟩ := exists_conj_eq_pResidual hD hp hq
  obtain ⟨b, hb⟩ := exists_conj_eq_pResidual hD hKp (hq.trans h.symm)
  have hc : Nat.card K = Nat.card H :=
    (Subgroup.IsConjugate.card_eq ⟨b, hb⟩).trans (Subgroup.IsConjugate.card_eq ⟨a, ha⟩).symm
  exact hK.ne (Subgroup.eq_of_le_of_card_ge hK.le hc.ge)

include hg in
/-- **IV(10.22), Exercise 8**, second part. Let `H` be a cyclic subgroup of order `m` of the finite
group `M`, and let `p` be a prime number which does not divide `m`. The evaluation of characters
at a generator of `H` exhibits `ℤ_(p)[u]` as the localization of `R(H)` at `q(H, p) ⊂ A(M)`. -/
theorem isLocalization_primeIdeal (hp : ¬ p ∣ Nat.card H) :
    letI := (evalGenerator {n : ℕ | ¬ p ∣ n} g hu).toAlgebra
    IsLocalization (markComplement H p) (rootRing u {n : ℕ | ¬ p ∣ n}) := by
  let _ := (evalGenerator {n : ℕ | ¬ p ∣ n} g hu).toAlgebra
  refine isLocalization_rootRing _ (fun h => (h : ¬ p ∣ 0) (dvd_zero p)) (fun z hz => ?_)
    (fun t ht => ?_)
    (fun n hn => ?_) fun y hy => ?_
  · rw [← Subalgebra.mem_toSubring, ← range_atElement hg hu] at hz
    exact hz
  · obtain ⟨a, ha, rfl⟩ := ht
    refine ⟨((mark H a).sign : ℂ), intCast_mem _ _, (mark H a).natAbs,
      Submonoid.subset_closure fun h => ha (mem_primeIdeal.mpr (Int.natCast_dvd.mpr h)), ?_⟩
    change repRingCharacter ℂ H (burnsideToRepRing H a) g * _ = _
    rw [character_burnsideToRepRing_generator hg, ← Int.cast_mul, Int.mul_sign_self,
      Int.cast_natCast]
  · refine ⟨_, ⟨(n : BurnsideRing M), fun h => hn ?_, rfl⟩, ?_⟩
    · rw [SetLike.mem_coe, mem_primeIdeal, map_natCast] at h
      exact_mod_cast h
    · change repRingCharacter ℂ H (burnsideToRepRing H n) g = _
      rw [map_natCast, map_natCast]
      rfl
  · have hy' : repRingCharacter ℂ H y g = 0 := congrArg Subtype.val hy
    obtain ⟨s, hs, h0⟩ := exists_block_multiplier (p := p) H
    refine ⟨_, ⟨s, hs, rfl⟩, repRingCharacter_injective (funext fun h => ?_)⟩
    rw [map_mul, Pi.mul_apply, map_zero, Pi.zero_apply]
    by_cases hz : Subgroup.zpowers (h : M) = H
    · obtain ⟨n, rfl⟩ := exists_eq_pow hg h
      rw [character_eq_zero_of_generator hy', mul_zero]
      have h1 : orderOf (g ^ n) = Nat.card H := by
        rw [← Subgroup.orderOf_coe, ← Nat.card_zpowers, hz]
      rw [orderOf_pow, orderOf_generator hg] at h1
      have h2 := (Nat.div_eq_self.mp h1).resolve_left Nat.card_pos.ne'
      exact h2
    · have hlt : Subgroup.zpowers (h : M) < H :=
        lt_of_le_of_ne ((Subgroup.zpowers_le).mpr h.2) hz
      rw [character_burnsideToRepRing, h0 _ (primeIdeal_ne_of_lt hp hlt), Int.cast_zero,
        zero_mul]

include hg in
/-- If `p` divides the order of `H`, then there is a virtual representation of `H` whose character
vanishes at the generator but which is not annihilated by any element of `A(M)` outside
`q(H, p)`. -/
lemma exists_not_annihilated (hp : p ∣ Nat.card H) :
    ∃ y : repRing ℂ H, repRingCharacter ℂ H y g = 0 ∧ ∀ t ∈ markComplement H p, t * y ≠ 0 := by
  have hm : 0 < Nat.card H := Nat.card_pos
  obtain ⟨k, m', hm', hk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p (Fact.out : p.Prime).ne_one
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hk
    exact hm' (hk ▸ hp)
  have hpk : 1 < p ^ k := Nat.one_lt_pow hk0 (Fact.out : p.Prime).one_lt
  have hm0 : 0 < m' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hk; omega
  let h : H := g ^ p ^ k
  have hcard : Nat.card (Subgroup.zpowers h) < Nat.card H := by
    rw [Nat.card_zpowers]
    refine lt_of_le_of_lt (orderOf_le_of_pow_eq_one hm0 ?_) (by rw [hk]; nlinarith : m' < _)
    rw [← pow_mul, ← hk]
    exact pow_card_eq_one'
  refine ⟨linearization ℂ H (orbitClass (OrbitType.mk (Subgroup.zpowers h))), ?_, ?_⟩
  · rw [character_linearization, mark_orbitClass, Int.cast_eq_zero]
    by_contra hne
    have hle := (markBasis_ne_zero_iff _ _).mp hne
    have htop : Subgroup.zpowers g = ⊤ := top_le_iff.mp fun x _ => hg x
    rw [htop] at hle
    have := (OrbitType.mk_eq_mk_iff.mp (le_antisymm hle (mk_le_mk_of_le le_top))).card_eq
    rw [Subgroup.card_top] at this
    omega
  · rintro _ ⟨a, ha, rfl⟩ h0
    have h1 := congrFun (congrArg (repRingCharacter ℂ H) h0) h
    rw [map_mul, Pi.mul_apply, map_zero, Pi.zero_apply, character_burnsideToRepRing,
      character_linearization, mark_orbitClass, mul_eq_zero, Int.cast_eq_zero,
      Int.cast_eq_zero] at h1
    refine h1.elim (fun h1 => ha ?_) ((markBasis_ne_zero_iff _ _).mpr le_rfl)
    have hq : primeIdeal (Subgroup.zpowers (h : M)) p = primeIdeal H p := by
      refine primeIdeal_eq_of_pow_mem (Subgroup.zpowers_le.mpr h.2) (fun x hx => ?_)
        fun x hx => ⟨k, ?_⟩
      · rw [Subgroup.mem_normalizer_iff]
        intro y
        have hcomm : ∀ y ∈ H, x * y * x⁻¹ = y := fun y hy => by
          obtain ⟨a, ha⟩ := exists_eq_pow hg ⟨x, hx⟩
          obtain ⟨b, hb⟩ := exists_eq_pow hg ⟨y, hy⟩
          have := congrArg Subtype.val ((Commute.pow_pow_self g a b).eq)
          rw [ha, hb] at this
          rw [mul_inv_eq_iff_eq_mul]
          exact this
        constructor
        · intro hy
          rw [hcomm y (Subgroup.zpowers_le.mpr h.2 hy)]
          exact hy
        · intro hy
          have hyH : y ∈ H := by
            have h2 := mul_mem (mul_mem (inv_mem hx) (Subgroup.zpowers_le.mpr h.2 hy)) hx
            have e : x⁻¹ * (x * y * x⁻¹) * x = y := by group
            rwa [e] at h2
          rwa [hcomm y hyH] at hy
      · obtain ⟨a, ha⟩ := exists_eq_pow hg ⟨x, hx⟩
        have : x ^ p ^ k = (h : M) ^ a := by
          have h2 : x = ((g ^ a : H) : M) := (congrArg Subtype.val ha).symm
          rw [h2]
          change ((g ^ a : H) : M) ^ p ^ k = ((g ^ p ^ k : H) : M) ^ a
          rw [← Subgroup.coe_pow, ← Subgroup.coe_pow, ← pow_mul, ← pow_mul, mul_comm]
        rw [this]
        exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) a
    rw [SetLike.mem_coe, ← hq, mem_primeIdeal, h1]
    exact dvd_zero _

include hg in
/-- The evaluation of characters at a generator of the cyclic subgroup `H` of `M` exhibits
`ℤ_(p)[u]` as the localization of `R(H)` at `q(H, p)` if and only if `p` does not divide the order
of `H`. -/
theorem isLocalization_primeIdeal_iff :
    (letI := (evalGenerator {n : ℕ | ¬ p ∣ n} g hu).toAlgebra
    IsLocalization (markComplement H p) (rootRing u {n : ℕ | ¬ p ∣ n})) ↔ ¬ p ∣ Nat.card H := by
  refine ⟨fun h hp => ?_, isLocalization_primeIdeal hg hu⟩
  let _ := (evalGenerator {n : ℕ | ¬ p ∣ n} g hu).toAlgebra
  obtain ⟨y, hy, h0⟩ := exists_not_annihilated hg hp
  have h1 : algebraMap (repRing ℂ H) (rootRing u {n : ℕ | ¬ p ∣ n}) y =
      algebraMap (repRing ℂ H) (rootRing u {n : ℕ | ¬ p ∣ n}) 0 := by
    rw [map_zero]
    exact Subtype.ext hy
  obtain ⟨t, ht⟩ := h.exists_of_eq h1
  exact h0 t t.2 (by rw [ht, mul_zero])

section Normalizer

omit [Finite M] in
lemma coe_normalizerMonoidHom_inv (n : Subgroup.normalizer (H : Set M)) (h : H) :
    (Subgroup.normalizerMonoidHom H n⁻¹ h : M) = (n : M)⁻¹ * h * n := by
  change ((n⁻¹ : Subgroup.normalizer (H : Set M)) : M) * (h : M) *
    ((n⁻¹ : Subgroup.normalizer (H : Set M)) : M)⁻¹ = _
  rw [Subgroup.coe_inv, inv_inv]

/-- The action of an element `n` of the normalizer of `H` on `R(H)`: the character of `n • V` at
`h` is the character of `V` at `n⁻¹ h n`. -/
def conjRepRing (n : Subgroup.normalizer (H : Set M)) : repRing ℂ H ≃+* repRing ℂ H :=
  repRingResEquiv (Subgroup.normalizerMonoidHom H n⁻¹)

omit [Finite M] in
lemma character_conjRepRing (n : Subgroup.normalizer (H : Set M)) (x : repRing ℂ H) (h : H) :
    repRingCharacter ℂ H (conjRepRing n x) h =
      repRingCharacter ℂ H x (Subgroup.normalizerMonoidHom H n⁻¹ h) := by
  rw [conjRepRing, repRingResEquiv_apply, repRingCharacter_repRingRes_apply]
  rfl

lemma conjRepRing_burnside (n : Subgroup.normalizer (H : Set M)) (a : BurnsideRing M) :
    conjRepRing n (burnsideToRepRing H a) = burnsideToRepRing H a := by
  refine repRingCharacter_injective (funext fun h => ?_)
  rw [character_conjRepRing, character_burnsideToRepRing, character_burnsideToRepRing]
  congr 2
  refine mark_eq_of_isConjugate ⟨(n : M), ?_⟩
  refine (MonoidHom.map_zpowers (MulAut.conj (n : M)).toMonoidHom _).trans ?_
  congr 1
  change (n : M) * (Subgroup.normalizerMonoidHom H n⁻¹ h : M) * (n : M)⁻¹ = h
  rw [coe_normalizerMonoidHom_inv]
  group

include hg in
/-- **IV(10.22), Exercise 8**, the action of `NH/H`. Let `n` be an element of the normalizer of the
cyclic subgroup `H = ⟨g⟩`, and let `n⁻¹ g n = g^a`. Under the evaluation at `g` the action of `n`
on `R(H)` corresponds to the automorphism of `ℤ_(p)[u]` with `u ↦ u^a`. -/
theorem exists_ringEquiv_rootRing (hp : ¬ p ∣ Nat.card H)
    (n : Subgroup.normalizer (H : Set M)) {a : ℕ}
    (ha : (n : M)⁻¹ * g * n = (g : M) ^ a) :
    ∃ σ : rootRing u {n : ℕ | ¬ p ∣ n} ≃+* rootRing u {n : ℕ | ¬ p ∣ n},
      σ ⟨u, self_mem_rootRing _ _⟩ = ⟨u, self_mem_rootRing _ _⟩ ^ a ∧
      ∀ x : repRing ℂ H, σ (evalGenerator {n : ℕ | ¬ p ∣ n} g hu x) =
        evalGenerator {n : ℕ | ¬ p ∣ n} g hu (conjRepRing n x) := by
  let _ := (evalGenerator {n : ℕ | ¬ p ∣ n} g hu).toAlgebra
  have hloc := isLocalization_primeIdeal hg hu hp
  have hS : (markComplement H p).map (conjRepRing n).toMonoidHom = markComplement H p := by
    ext x
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨b, hb, (conjRepRing_burnside n b).symm⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨_, ⟨b, hb, rfl⟩, conjRepRing_burnside n b⟩
  let σ := IsLocalization.ringEquivOfRingEquiv (rootRing u {n : ℕ | ¬ p ∣ n})
    (rootRing u {n : ℕ | ¬ p ∣ n}) (conjRepRing n) hS
  have hσ : ∀ x : repRing ℂ H, σ (evalGenerator {n : ℕ | ¬ p ∣ n} g hu x) =
      evalGenerator {n : ℕ | ¬ p ∣ n} g hu (conjRepRing n x) :=
    fun x => IsLocalization.ringEquivOfRingEquiv_eq hS x
  refine ⟨σ, ?_, hσ⟩
  have h1 : (⟨u, self_mem_rootRing _ _⟩ : rootRing u {n : ℕ | ¬ p ∣ n}) =
      evalGenerator {n : ℕ | ¬ p ∣ n} g hu (standardClass hg hu) := Subtype.ext (by
    rw [evalGenerator_apply, standardClass, character_lineClass, standardCharacter_generator])
  rw [h1, hσ]
  refine Subtype.ext ?_
  rw [← h1, evalGenerator_apply, character_conjRepRing]
  have h2 : Subgroup.normalizerMonoidHom H n⁻¹ g = g ^ a := Subtype.ext (by
    rw [Subgroup.coe_pow, ← ha, coe_normalizerMonoidHom_inv])
  rw [h2, standardClass, character_lineClass, standardCharacter_pow]
  rfl

include hg hu in
/-- The action of `n` on the values at the generator is trivial if and only if `n` centralizes
`H`. In particular `NH/H` acts on `ℤ_(p)[u]` through the group `NH/CH` of automorphisms of `H`
induced by conjugation. -/
theorem character_conjRepRing_iff (n : Subgroup.normalizer (H : Set M)) :
    (∀ x : repRing ℂ H, repRingCharacter ℂ H (conjRepRing n x) g = repRingCharacter ℂ H x g) ↔
      (n : M) ∈ Subgroup.centralizer (H : Set M) := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_eq_pow hg (Subgroup.normalizerMonoidHom H n⁻¹ g)
    have h1 := h (standardClass hg hu)
    rw [character_conjRepRing, ← ha, standardClass, character_lineClass, character_lineClass,
      standardCharacter_pow, standardCharacter_generator] at h1
    have h2 : g ^ a = g := by
      have hu0 : u ≠ 0 := hu.ne_zero Nat.card_pos.ne'
      have h5 : u ^ ((a : ℤ) - 1) = 1 := by
        rw [zpow_sub₀ hu0, zpow_natCast, zpow_one, h1, div_self hu0]
      rw [hu.zpow_eq_one_iff_dvd, ← orderOf_generator hg, orderOf_dvd_iff_zpow_eq_one, zpow_sub,
        zpow_natCast, zpow_one, mul_inv_eq_one] at h5
      exact h5
    have h3 : (n : M)⁻¹ * g * n = g := by
      rw [← coe_normalizerMonoidHom_inv, ← ha, h2]
    have h4 : Commute (g : M) (n : M) := by
      rw [commute_iff_eq, ← mul_left_cancel_iff (a := (n : M)⁻¹), ← mul_assoc, h3]
      group
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    obtain ⟨b, hb⟩ := exists_eq_pow hg ⟨x, hx⟩
    have hx' : x = (g : M) ^ b := by rw [← Subgroup.coe_pow, hb]
    rw [hx']
    exact h4.pow_left b
  · intro h x
    rw [character_conjRepRing]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_normalizerMonoidHom_inv, mul_assoc, Subgroup.mem_centralizer_iff.mp h g g.2,
      inv_mul_cancel_left]

end Normalizer

end TopComb.ExteriorCharacters
