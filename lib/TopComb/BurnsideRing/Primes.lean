module

public import TopComb.BurnsideRing.Functoriality
public import TopComb.GroupTheory.PResidual
public import Mathlib.Algebra.CharP.Quotient
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.PGroup
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Prime ideals of the Burnside ring of a finite group

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV §4 (after A. Dress, 1969), for finite
groups `G`.

* `primeIdeal H p = q(H, p) = φ_H⁻¹(pℤ)` (IV(4.1)), prime for `p` prime or `0`
  (`primeIdeal_isPrime`).
* IV(4.3): `[G/H]·x = φ_H(x)[G/H] + Σ_{(K) < (H)} a_K [G/K]` (`orbitClass_mul_eq`).
* IV(4.2): every prime ideal `q` is `q(K, p)` for a unique `(K)` with `p ∤ |WK|`, `p` the
  characteristic of `A(G)/q` (`existsUnique_primeIdeal_eq`).
* IV(4.4): ring homomorphisms into a domain are marks (`exists_eq_mark_of_isDomain`).
* IV(4.5)(i): `q(H, p) = q(K, p)` if `H ◁ K` and `K/H` is a `p`-group
  (`primeIdeal_eq_of_pow_mem`, from the congruence `mark_sub_mark_dvd`).
* IV(4.8): for `p ∤ |WH|`, `q(H, p) = q(K, p)` if and only if `(O^p H) ≤ (K) ≤ (H)`
  (`primeIdeal_eq_iff`); IV(4.7) for finite `G` (`exists_conj_eq_pResidual`).
-/

@[expose] public section

noncomputable section

open MulAction
open scoped Pointwise

namespace TopComb

namespace BurnsideRing

variable {G : Type*} [Group G] [Finite G]

/-- The prime ideal `q(H, p) = φ_H⁻¹(pℤ)` of `A(G)` (IV(4.1)). -/
def primeIdeal (H : Subgroup G) (p : ℕ) : Ideal (BurnsideRing G) :=
  Ideal.comap (mark H) (Ideal.span {(p : ℤ)})

lemma mem_primeIdeal {H : Subgroup G} {p : ℕ} {x : BurnsideRing G} :
    x ∈ primeIdeal H p ↔ (p : ℤ) ∣ mark H x := by
  rw [primeIdeal, Ideal.mem_comap, Ideal.mem_span_singleton]

/-- **IV(4.1)**: `q(H, p)` is a prime ideal for `p` a prime or `0`. -/
theorem primeIdeal_isPrime (H : Subgroup G) {p : ℕ} (hp : p.Prime ∨ p = 0) :
    (primeIdeal H p).IsPrime := by
  have : (Ideal.span {(p : ℤ)}).IsPrime := by
    rcases hp with hp | rfl
    · exact (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp)
    · simpa using Ideal.isPrime_bot (α := ℤ)
  exact Ideal.comap_isPrime (mark H) _

lemma primeIdeal_eq_of_isConjugate {H K : Subgroup G} (h : Subgroup.IsConjugate H K) (p : ℕ) :
    primeIdeal H p = primeIdeal K p := by
  rw [primeIdeal, primeIdeal, mark_eq_of_isConjugate h]

/-! ### Supports -/

omit [Finite G] in
lemma mk_le_mk_of_le {H K : Subgroup G} (h : H ≤ K) : OrbitType.mk H ≤ OrbitType.mk K :=
  OrbitType.mk_le_mk_iff.mpr ⟨1, by simpa using h⟩

omit [Finite G] in
/-- `x` only involves basis elements `[G/K]` with `(K) ≤ o`. -/
def SupportedLE (o : OrbitType G) (x : BurnsideRing G) : Prop :=
  ∀ o', coeff x o' ≠ 0 → o' ≤ o

omit [Finite G] in
lemma supportedLE_zero (o : OrbitType G) : SupportedLE o (0 : BurnsideRing G) :=
  fun _ h => absurd rfl h

omit [Finite G] in
lemma SupportedLE.add {o : OrbitType G} {x y : BurnsideRing G} (hx : SupportedLE o x)
    (hy : SupportedLE o y) : SupportedLE o (x + y) := fun o' h => by
  by_cases hx' : coeff x o' = 0
  · rw [coeff_add, Finsupp.add_apply, hx', zero_add] at h
    exact hy o' h
  · exact hx o' hx'

omit [Finite G] in
lemma SupportedLE.zsmul {o : OrbitType G} {x : BurnsideRing G} (hx : SupportedLE o x) (n : ℤ) :
    SupportedLE o (n • x) := fun o' h => hx o' fun h' => h (by
      rw [coeff_zsmul, Finsupp.smul_apply, h', smul_zero])

omit [Finite G] in
lemma SupportedLE.sub {o : OrbitType G} {x y : BurnsideRing G} (hx : SupportedLE o x)
    (hy : SupportedLE o y) : SupportedLE o (x - y) := fun o' h => by
  by_cases hx' : coeff x o' = 0
  · rw [coeff_sub, Finsupp.sub_apply, hx', zero_sub] at h
    exact hy o' (neg_ne_zero.mp h)
  · exact hx o' hx'

lemma supportedLE_sum {ι : Type*} (s : Finset ι) {o : OrbitType G} {f : ι → BurnsideRing G}
    (h : ∀ i ∈ s, SupportedLE o (f i)) : SupportedLE o (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supportedLE_zero o
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [Finite G] in
lemma supportedLE_orbitClass (o : OrbitType G) : SupportedLE o (orbitClass o) := fun o' h => by
  classical
  rw [coeff_orbitClass, Finsupp.single_apply] at h
  split_ifs at h with h'
  · exact h'.symm.le
  · exact absurd rfl h

/-- The orbits of `G/H × S` have isotropy subconjugate to `H`. -/
lemma supportedLE_orbitClass_mul (o : OrbitType G) (x : BurnsideRing G) :
    SupportedLE o (orbitClass o * x) := by
  have := Fintype.ofFinite (OrbitType G)
  rw [← sum_coeff_smul_orbitClass x, Finset.mul_sum]
  refine supportedLE_sum _ fun o'' _ => ?_
  rw [mul_smul_comm]
  refine SupportedLE.zsmul (fun o' h => ?_) _
  have hprod : (orbitClass o * orbitClass o'' : BurnsideRing G) =
      classOf ((G ⧸ o.out) × (G ⧸ o''.out)) := by
    rw [classOf_prod, classOf_quotient, classOf_quotient, OrbitType.mk_out, OrbitType.mk_out]
  rw [hprod, coeff_classOf_apply] at h
  obtain ⟨⟨ω, rfl⟩⟩ := Nat.card_ne_zero.mp (by exact_mod_cast h) |>.1
  calc OrbitType.mk (stabilizer G ω.out) ≤ OrbitType.mk (stabilizer G ω.out.1) :=
        mk_le_mk_of_le fun g hg => congrArg Prod.fst (mem_stabilizer_iff.mp hg)
    _ = o := by rw [orbitType_stabilizer_quotient, OrbitType.mk_out]

/-- **IV(4.3)**: `[G/H]·x - φ_H(x)[G/H]` only involves `[G/K]` with `(K) < (H)`. -/
theorem orbitClass_mul_sub_lt (H : Subgroup G) (x : BurnsideRing G) (o' : OrbitType G)
    (h : coeff (orbitClass (OrbitType.mk H) * x - mark H x • orbitClass (OrbitType.mk H)) o' ≠ 0) :
    o' < OrbitType.mk H := by
  set y := orbitClass (OrbitType.mk H) * x - mark H x • orbitClass (OrbitType.mk H)
  have hy : SupportedLE (OrbitType.mk H) y :=
    (supportedLE_orbitClass_mul _ x).sub ((supportedLE_orbitClass _).zsmul _)
  have hcoeff : coeff y (OrbitType.mk H) = 0 := by
    have h1 := markFun_out_eq_coeff_mul y (OrbitType.mk H) fun o'' ho'' hle =>
      le_antisymm (hy o'' (Finsupp.mem_support_iff.mp ho'')) hle
    have h2 : markFun (OrbitType.mk H).out y = 0 := by
      change mark (OrbitType.mk H).out y = 0
      rw [mark_eq_of_isConjugate (OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out _))]
      simp [y, map_sub, map_mul, mul_comm]
    rw [h2] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right (weylCard_cast_ne_zero _)
  refine lt_of_le_of_ne (hy o' h) fun he => h ?_
  rw [he, hcoeff]

/-- **IV(4.3)**, book form: `[G/H]x = φ_H(x)[G/H] + Σ_{(K) < (H)} a_K [G/K]`. -/
theorem orbitClass_mul_eq (H : Subgroup G) (x : BurnsideRing G) :
    ∃ a : OrbitType G → ℤ, (∀ o, a o ≠ 0 → o < OrbitType.mk H) ∧
      ∀ [Fintype (OrbitType G)], orbitClass (OrbitType.mk H) * x =
        mark H x • orbitClass (OrbitType.mk H) + ∑ o, a o • orbitClass o := by
  refine ⟨coeff (orbitClass (OrbitType.mk H) * x - mark H x • orbitClass (OrbitType.mk H)),
    orbitClass_mul_sub_lt H x, ?_⟩
  intro _
  rw [sum_coeff_smul_orbitClass, add_sub_cancel]

/-! ### Prime ideals -/

lemma orbitClass_top : orbitClass (OrbitType.mk (⊤ : Subgroup G)) = (1 : BurnsideRing G) := by
  have := QuotientGroup.subsingleton_quotient_top (G := G)
  have : Unique (G ⧸ (⊤ : Subgroup G)) := uniqueOfSubsingleton ((1 : G) : G ⧸ ⊤)
  rw [← classOf_quotient, classOf_unique]

/-- For a prime ideal `q` there is a subgroup `H` with `[G/H] ∉ q` and `x ≡ φ_H(x)` modulo `q`
for all `x` (the proof of IV(4.2)). -/
theorem exists_sub_mark_mem (q : Ideal (BurnsideRing G)) [hq : q.IsPrime] :
    ∃ H : Subgroup G, orbitClass (OrbitType.mk H) ∉ q ∧
      ∀ x, x - ((mark H x : ℤ) : BurnsideRing G) ∈ q := by
  classical
  have := Fintype.ofFinite (OrbitType G)
  have hne : (Finset.univ.filter fun o => orbitClass o ∉ q).Nonempty :=
    ⟨OrbitType.mk ⊤, by simpa [orbitClass_top] using hq.ne_top' ∘ (Ideal.eq_top_iff_one q).mpr⟩
  obtain ⟨o, ho⟩ := Finset.exists_minimal hne
  have ho₁ : orbitClass o ∉ q := (Finset.mem_filter.mp ho.1).2
  refine ⟨o.out, by rwa [OrbitType.mk_out], fun x => ?_⟩
  obtain ⟨a, ha, hx⟩ := orbitClass_mul_eq o.out x
  rw [OrbitType.mk_out] at ha hx
  have hmem : orbitClass o * (x - ((mark o.out x : ℤ) : BurnsideRing G)) ∈ q := by
    rw [mul_sub, hx, mul_comm, ← zsmul_eq_mul, add_sub_cancel_left]
    refine Submodule.sum_mem _ fun o' _ => ?_
    by_cases h : a o' = 0
    · rw [h, zero_smul]
      exact q.zero_mem
    · rw [zsmul_eq_mul]
      refine q.mul_mem_left _ ?_
      by_contra h'
      exact ho.not_lt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩) (ha o' h)
  exact (hq.mem_or_mem hmem).resolve_left ho₁

lemma mem_iff_of_sub_mark_mem {q : Ideal (BurnsideRing G)} [q.IsPrime] {H : Subgroup G}
    (h : ∀ x, x - ((mark H x : ℤ) : BurnsideRing G) ∈ q) (x : BurnsideRing G) :
    x ∈ q ↔ (ringChar (BurnsideRing G ⧸ q) : ℤ) ∣ mark H x := by
  rw [← CharP.intCast_eq_zero_iff (BurnsideRing G ⧸ q), ← map_intCast (Ideal.Quotient.mk q),
    Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro hx
    simpa using q.sub_mem hx (h x)
  · intro hm
    simpa using q.add_mem (h x) hm

lemma mark_orbitClass_mk_self (H : Subgroup G) :
    mark H (orbitClass (OrbitType.mk H)) = Nat.card H.WeylGroup := by
  rw [mark_orbitClass, markBasis_mk_self]

/-- Defining subgroups of equal primes are conjugate (the uniqueness in IV(4.2)). -/
theorem isConjugate_of_primeIdeal_eq {p : ℕ} {D H : Subgroup G}
    (hD : ¬ (p : ℤ) ∣ Nat.card D.WeylGroup) (hH : ¬ (p : ℤ) ∣ Nat.card H.WeylGroup)
    (h : primeIdeal D p = primeIdeal H p) : Subgroup.IsConjugate D H := by
  have key : ∀ {A B : Subgroup G}, ¬ (p : ℤ) ∣ Nat.card A.WeylGroup →
      primeIdeal A p = primeIdeal B p → OrbitType.mk B ≤ OrbitType.mk A := by
    intro A B hA hAB
    have h1 : orbitClass (OrbitType.mk A) ∉ primeIdeal A p := by
      rw [mem_primeIdeal, mark_orbitClass_mk_self]
      exact hA
    rw [hAB, mem_primeIdeal, mark_orbitClass] at h1
    exact (markBasis_ne_zero_iff B _).mp fun h0 => h1 (by rw [h0]; exact dvd_zero _)
  exact OrbitType.mk_eq_mk_iff.mp (le_antisymm (key hH h.symm) (key hD h))

/-- **IV(4.2)** for finite `G`: every prime ideal `q` of `A(G)` is `q(K, p)`, `p` the
characteristic of `A(G)/q`, for a unique conjugacy class `(K)` with `φ_K(G/K) = |WK| ≢ 0 mod p`. -/
theorem existsUnique_primeIdeal_eq (q : Ideal (BurnsideRing G)) [hq : q.IsPrime] :
    ∃! o : OrbitType G, q = primeIdeal o.out (ringChar (BurnsideRing G ⧸ q)) ∧
      ¬ (ringChar (BurnsideRing G ⧸ q) : ℤ) ∣ o.weylCard := by
  obtain ⟨H, hH, hx⟩ := exists_sub_mark_mem q
  have hq' : q = primeIdeal H (ringChar (BurnsideRing G ⧸ q)) := by
    ext x
    rw [mem_primeIdeal, mem_iff_of_sub_mark_mem hx]
  have hW : ¬ (ringChar (BurnsideRing G ⧸ q) : ℤ) ∣ Nat.card H.WeylGroup := by
    rw [hq', mem_primeIdeal, mark_orbitClass_mk_self] at hH
    exact hH
  have hconj := OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk H))
  refine ⟨OrbitType.mk H, ⟨?_, ?_⟩, ?_⟩
  · exact hq'.trans (primeIdeal_eq_of_isConjugate hconj _).symm
  · rwa [OrbitType.weylCard_mk]
  · rintro o ⟨ho, hoW⟩
    induction o using OrbitType.ind with | h K => ?_
    have hc := OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk K))
    rw [primeIdeal_eq_of_isConjugate hc] at ho
    rw [OrbitType.weylCard_mk] at hoW
    exact OrbitType.mk_eq_mk_iff.mpr (isConjugate_of_primeIdeal_eq hoW hW (ho.symm.trans hq'))

/-- **IV(4.4)** for finite `G`: every ring homomorphism from `A(G)` into a domain is a mark,
`f(x) = φ_K(x)·1`. -/
theorem exists_eq_mark_of_isDomain {R : Type*} [CommRing R] [IsDomain R]
    (f : BurnsideRing G →+* R) : ∃ K : Subgroup G, ∀ x, f x = (mark K x : R) := by
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨K, -, hx⟩ := exists_sub_mark_mem (RingHom.ker f)
  refine ⟨K, fun x => ?_⟩
  have := hx x
  rw [RingHom.mem_ker, map_sub, map_intCast, sub_eq_zero] at this
  exact this

/-! ### Congruences along `p`-group extensions -/

/-- An integer-valued additive map on `A(G)` is divisible by `n` if it is on the basis. -/
lemma dvd_of_forall_orbitClass (f : BurnsideRing G →+ ℤ) {n : ℤ}
    (h : ∀ o, n ∣ f (orbitClass o)) (x : BurnsideRing G) : n ∣ f x := by
  have := Fintype.ofFinite (OrbitType G)
  rw [← sum_coeff_smul_orbitClass x, map_sum]
  exact Finset.dvd_sum fun o _ => by rw [map_zsmul, smul_eq_mul]; exact dvd_mul_of_dvd_right (h o) _

omit [Finite G] in
/-- The image of `K` in `WH` for `H ≤ K ≤ NH`. -/
def weylImage (H K : Subgroup G) : Subgroup H.WeylGroup :=
  (K.subgroupOf (Subgroup.normalizer (H : Set G))).map H.normalizerQuotientMk

omit [Finite G] in
lemma weylPreimage_weylImage {H K : Subgroup G} (hHK : H ≤ K)
    (hK : K ≤ Subgroup.normalizer (H : Set G)) : weylPreimage H (weylImage H K) = K := by
  ext g
  constructor
  · rintro ⟨n, ⟨k, hk, hkn⟩, rfl⟩
    have h1 : ((k : G)⁻¹ * n : G) ∈ H := by
      have := (H.normalizerQuotientMk_eq_one_iff (k⁻¹ * n)).mp (by rw [map_mul, map_inv, hkn,
        inv_mul_cancel])
      simpa using this
    have : (n : G) = k * ((k : G)⁻¹ * n) := by group
    change (n : G) ∈ K
    rw [this]
    exact K.mul_mem hk (hHK h1)
  · intro hg
    exact ⟨⟨g, hK hg⟩, ⟨⟨g, hK hg⟩, hg, rfl⟩, rfl⟩

/-- **The congruence of IV(4.5)(i)** for finite `G`: if `H ≤ K ≤ NH` and `K/H` is a `p`-group,
then `φ_H(x) ≡ φ_K(x) mod p`. -/
theorem mark_sub_mark_dvd {p : ℕ} [hp : Fact p.Prime] {H K : Subgroup G} (hHK : H ≤ K)
    (hK : K ≤ Subgroup.normalizer (H : Set G)) (hpow : ∀ k ∈ K, ∃ n : ℕ, k ^ p ^ n ∈ H)
    (x : BurnsideRing G) : (p : ℤ) ∣ mark H x - mark K x := by
  refine dvd_of_forall_orbitClass ((mark H).toAddMonoidHom - (mark K).toAddMonoidHom)
    (fun o => ?_) x
  change (p : ℤ) ∣ mark H (orbitClass o) - mark K (orbitClass o)
  rw [← OrbitType.mk_out o, ← classOf_quotient, mark_classOf, mark_classOf]
  set L := weylImage H K
  have hL : IsPGroup p L := by
    rintro ⟨_, ⟨k, hk, rfl⟩⟩
    obtain ⟨n, hn⟩ := hpow k hk
    refine ⟨n, Subtype.ext ?_⟩
    change (H.normalizerQuotientMk k) ^ p ^ n = 1
    rw [← map_pow, H.normalizerQuotientMk_eq_one_iff]
    simpa using hn
  have hmod := hL.card_modEq_card_fixedPoints (WeylFixed H (G ⧸ o.out))
  have h1 : Nat.card (WeylFixed H (G ⧸ o.out)) = Nat.card (fixedPointsSet H (G ⧸ o.out)) := rfl
  have h2 : Nat.card (fixedPoints L (WeylFixed H (G ⧸ o.out))) =
      Nat.card (fixedPointsSet K (G ⧸ o.out)) := by
    rw [← fixedPointsSet_eq_fixedPoints, WeylFixed.card_fixedPointsSet,
      weylPreimage_weylImage hHK hK]
  rw [h1, h2] at hmod
  exact (Nat.ModEq.dvd hmod.symm)

/-- **IV(4.5)(i)** for finite `G`: if `H ≤ K ≤ NH` and `K/H` is a `p`-group, then
`q(H, p) = q(K, p)`. -/
theorem primeIdeal_eq_of_pow_mem {p : ℕ} [Fact p.Prime] {H K : Subgroup G} (hHK : H ≤ K)
    (hK : K ≤ Subgroup.normalizer (H : Set G)) (hpow : ∀ k ∈ K, ∃ n : ℕ, k ^ p ^ n ∈ H) :
    primeIdeal H p = primeIdeal K p := by
  ext x
  rw [mem_primeIdeal, mem_primeIdeal]
  have := mark_sub_mark_dvd hHK hK hpow x
  constructor
  · intro h
    simpa using dvd_sub h this
  · intro h
    simpa using dvd_add h this

/-! ### The `p`-residual and IV(4.8) -/

omit [Finite G] in
lemma weylPreimage_le_normalizer (H : Subgroup G) (L : Subgroup H.WeylGroup) :
    weylPreimage H L ≤ Subgroup.normalizer (H : Set G) := by
  rintro _ ⟨n, -, rfl⟩
  exact n.2

lemma primeIdeal_pResidual {p : ℕ} [Fact p.Prime] (H : Subgroup G) :
    primeIdeal (pResidual p H) p = primeIdeal H p :=
  primeIdeal_eq_of_pow_mem (pResidual_le H) (le_normalizer_pResidual H)
    fun _ hh => exists_pow_mem_pResidual hh

/-- Climbing along `p`-extensions: every `K` lies in a subgroup `D` with `p ∤ |WD|`,
`q(D, p) = q(K, p)` and `O^p(D) ≤ K`. -/
theorem exists_defining {p : ℕ} [hp : Fact p.Prime] (K : Subgroup G) :
    ∃ D : Subgroup G, K ≤ D ∧ ¬ p ∣ Nat.card D.WeylGroup ∧ primeIdeal D p = primeIdeal K p ∧
      pResidual p D ≤ K := by
  induction hK : Nat.card G - Nat.card K using Nat.strong_induction_on generalizing K with
  | _ n ih =>
  by_cases hdvd : p ∣ Nat.card K.WeylGroup
  · obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' p hdvd
    set K₁ := weylPreimage K (Subgroup.zpowers w)
    have hle : K ≤ K₁ := le_weylPreimage K _
    have hpow : ∀ x ∈ K₁, ∃ n : ℕ, x ^ p ^ n ∈ K := by
      rintro _ ⟨m, hm, rfl⟩
      refine ⟨1, ?_⟩
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hm
      have h1 : K.normalizerQuotientMk (m ^ p ^ 1) = 1 := by
        rw [map_pow, pow_one]
        rw [← hj, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hw,
          pow_orderOf_eq_one, one_zpow]
      have := (K.normalizerQuotientMk_eq_one_iff _).mp h1
      simpa using this
    have hlt : K < K₁ := by
      refine lt_of_le_of_ne hle fun heq => ?_
      obtain ⟨m, hm⟩ := K.normalizerQuotientMk_surjective w
      have hmK₁ : (m : G) ∈ K₁ := ⟨m, by
        change K.normalizerQuotientMk m ∈ Subgroup.zpowers w
        rw [hm]; exact Subgroup.mem_zpowers w, rfl⟩
      rw [← heq] at hmK₁
      have : w = 1 := by rw [← hm]; exact (K.normalizerQuotientMk_eq_one_iff m).mpr hmK₁
      rw [this, orderOf_one] at hw
      exact hp.out.one_lt.ne hw
    have hcard : Nat.card K < Nat.card K₁ := Subgroup.card_lt_of_lt hlt
    have hcardG : Nat.card K₁ ≤ Nat.card G := Subgroup.card_le_card_group K₁
    obtain ⟨D, hD₁, hD₂, hD₃, hD₄⟩ := ih (Nat.card G - Nat.card K₁) (by omega) K₁ rfl
    refine ⟨D, hle.trans hD₁, hD₂, ?_, ?_⟩
    · rw [hD₃]
      exact (primeIdeal_eq_of_pow_mem hle (weylPreimage_le_normalizer K _) hpow).symm
    · calc pResidual p D = pResidual p (pResidual p D) := (pResidual_pResidual D).symm
        _ ≤ pResidual p K₁ := pResidual_mono hD₄
        _ ≤ K := pResidual_le_of_forall_pow_mem hpow
  · exact ⟨K, le_rfl, hdvd, rfl, pResidual_le K⟩

lemma not_dvd_int {p n : ℕ} (h : ¬ p ∣ n) : ¬ (p : ℤ) ∣ n := by exact_mod_cast h

/-- For `K' ≤ H` and `O^p(H)` subconjugate to `K'`, `O^p(K') = O^p(H)`. -/
lemma pResidual_eq_of_isSubconjugate {p : ℕ} {H K' : Subgroup G} (hK' : K' ≤ H)
    (h : OrbitType.mk (pResidual p H) ≤ OrbitType.mk K') : pResidual p K' = pResidual p H := by
  obtain ⟨a, ha⟩ := OrbitType.mk_le_mk_iff.mp h
  have h1 : pResidual p K' ≤ pResidual p H := pResidual_mono hK'
  have h2 : MulAut.conj a • pResidual p H ≤ pResidual p K' := by
    calc MulAut.conj a • pResidual p H = MulAut.conj a • pResidual p (pResidual p H) := by
          rw [pResidual_pResidual]
      _ = pResidual p (MulAut.conj a • pResidual p H) := (pResidual_conj a _).symm
      _ ≤ pResidual p K' := pResidual_mono ha
  have hcard : Nat.card (pResidual p H) ≤ Nat.card (pResidual p K') := by
    calc Nat.card (pResidual p H) = Nat.card (MulAut.conj a • pResidual p H : Subgroup G) :=
          Subgroup.IsConjugate.card_eq ⟨a, rfl⟩
      _ ≤ _ := Subgroup.card_le_of_le h2
  exact Subgroup.eq_of_le_of_card_ge h1 hcard

/-- **IV(4.8)**: let `G` be finite and `p ∤ |WH|`. Then `q(H, p) = q(K, p)` if and only if
`(O^p H) ≤ (K) ≤ (H)`. -/
theorem primeIdeal_eq_iff {p : ℕ} [Fact p.Prime] {H : Subgroup G}
    (hH : ¬ p ∣ Nat.card H.WeylGroup) (K : Subgroup G) :
    primeIdeal H p = primeIdeal K p ↔
      OrbitType.mk (pResidual p H) ≤ OrbitType.mk K ∧ OrbitType.mk K ≤ OrbitType.mk H := by
  constructor
  · intro h
    have hKH : OrbitType.mk K ≤ OrbitType.mk H := by
      have h1 : orbitClass (OrbitType.mk H) ∉ primeIdeal H p := by
        rw [mem_primeIdeal, mark_orbitClass_mk_self]
        exact not_dvd_int hH
      rw [h, mem_primeIdeal, mark_orbitClass] at h1
      exact (markBasis_ne_zero_iff K _).mp fun h0 => h1 (by rw [h0]; exact dvd_zero _)
    refine ⟨?_, hKH⟩
    obtain ⟨D, -, hD, hDK, hDp⟩ := exists_defining (p := p) K
    have hc := isConjugate_of_primeIdeal_eq (not_dvd_int hD) (not_dvd_int hH) (hDK.trans h.symm)
    rw [← OrbitType.mk_eq_mk_iff.mpr (isConjugate_pResidual hc)]
    exact mk_le_mk_of_le hDp
  · rintro ⟨h₁, h₂⟩
    obtain ⟨b, hb⟩ := OrbitType.mk_le_mk_iff.mp h₂
    have hK' : OrbitType.mk (MulAut.conj b • K) = OrbitType.mk K := OrbitType.mk_conj_smul b K
    have heq := pResidual_eq_of_isSubconjugate hb (by rw [hK']; exact h₁)
    calc primeIdeal H p = primeIdeal (pResidual p H) p := (primeIdeal_pResidual H).symm
      _ = primeIdeal (pResidual p (MulAut.conj b • K)) p := by rw [heq]
      _ = primeIdeal (MulAut.conj b • K) p := primeIdeal_pResidual _
      _ = primeIdeal K p :=
        primeIdeal_eq_of_isConjugate (Subgroup.isConjugate_symm ⟨b, rfl⟩) p

/-- **IV(4.7)** for finite `G`: if `q(H, p) = q(K, p)` with `p ∤ |WH|` and `p ∤ |K|`, then, up to
conjugation, `K ◁ H` and `H/K` is a `p`-group: some conjugate `K'` of `K` is `O^p(H)`. -/
theorem exists_conj_eq_pResidual {p : ℕ} [hp : Fact p.Prime] {H K : Subgroup G}
    (hH : ¬ p ∣ Nat.card H.WeylGroup) (hK : ¬ p ∣ Nat.card K)
    (h : primeIdeal H p = primeIdeal K p) :
    ∃ g : G, MulAut.conj g • K = pResidual p H := by
  obtain ⟨h₁, h₂⟩ := (primeIdeal_eq_iff hH K).mp h
  obtain ⟨b, hb⟩ := OrbitType.mk_le_mk_iff.mp h₂
  have hK' : OrbitType.mk (MulAut.conj b • K) = OrbitType.mk K := OrbitType.mk_conj_smul b K
  have heq := pResidual_eq_of_isSubconjugate hb (by rw [hK']; exact h₁)
  refine ⟨b, ?_⟩
  rw [← heq]
  refine le_antisymm ?_ (pResidual_le _)
  intro x hx
  refine mem_pResidual_of hx fun hpx => hK ?_
  have hcard : Nat.card (MulAut.conj b • K : Subgroup G) = Nat.card K :=
    (Subgroup.IsConjugate.card_eq ⟨b, rfl⟩).symm
  rw [← hcard]
  exact hpx.trans (Subgroup.orderOf_dvd_natCard _ hx)

end BurnsideRing

end TopComb

end
