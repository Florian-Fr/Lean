module

public import TopComb.BurnsideRingLie.Components
public import Mathlib.Algebra.CharP.Quotient

/-!
# The prime ideals of the Burnside ring of a compact Lie group

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section IV.4, pp. 251–252. Let `G` be a
compact Lie group and `p` a prime number or `0`.

* `LieBurnsideRing.primeIdeal H p`: the ideal `q(H, p) = {x | φ_H(x) ≡ 0 mod p}` of `A(G)`;
* `LieBurnsideRing.orbit_mul_eq` ((4.3)): `[G/H] x = φ_H(x) [G/H] + ∑ a_K [G/K]`, the sum over
  `(K) < (H)`;
* `LieBurnsideRing.existsUnique_eq_primeIdeal` ((4.2)): for a prime ideal `q` and the characteristic
  `p` of `A(G)/q` there is exactly one `(K) ∈ φ(G)` with `q = q(K, p)` and `φ_K(G/K) ≢ 0 mod p`;
* `LieBurnsideRing.exists_eq_mark_of_isDomain` ((4.4)): the homomorphisms from `A(G)` into integral
  domains.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise

namespace TopComb

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

attribute [local instance] finiteFixedOrbits_of_fact

namespace LieBurnsideRing

/-! ### Coefficients and marks -/

/-- `[G/G] = 1`. -/
theorem orbit_top : orbit (⊤ : SubgroupSpace G) = 1 := by
  refine ext_mark fun H => ?_
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  have : Unique (fixedSubMulAction H.toSubgroup (G ⧸ (⊤ : Subgroup G))) :=
    { default := ⟨((1 : G) : G ⧸ (⊤ : Subgroup G)), fun _ _ => Subsingleton.elim _ _⟩
      uniq := fun _ => Subtype.ext (Subsingleton.elim _ _) }
  have : IsClosed ((⊤ : Subgroup G) : Set G) := isClosed_univ
  refine (fixedEulerChar_eq_card (X := G ⧸ (⊤ : Subgroup G)) H.toSubgroup).trans ?_
  rw [Nat.card_unique, map_one, Nat.cast_one]

/-- `φ_K[G/H] ≠ 0` only if `(K) ≤ (H)`. -/
theorem le_of_mark_orbit_ne_zero {H K : SubgroupSpace G} (h : mark K (orbit H) ≠ 0) :
    (SubgroupClassSpace.mk K).toOrbitType ≤ (SubgroupClassSpace.mk H).toOrbitType :=
  le_of_fixedEulerChar_quotient_ne_zero h

/-- `φ_H[G/H] = |NH/H|` if `NH/H` is finite. -/
theorem mark_orbit_self (H : SubgroupSpace G) [Finite (NormalizerQuotient H.toSubgroup)] :
    mark H (orbit H) = Nat.card (NormalizerQuotient H.toSubgroup) :=
  fixedEulerChar_quotient_self hG.out H

/-- If `(K)` is maximal among the classes with nonzero coefficient `n_K` in the expansion
`x = ∑ n_L [G/L]`, then `φ_K(x) = n_K |NK/K|`. -/
theorem apply_of_maximal (x : LieBurnsideRing G) (k : finiteWeylClasses G)
    (hk : ∀ c, (basis G).repr x c ≠ 0 → k.1.toOrbitType ≤ c.1.toOrbitType → c = k) :
    x.1 k.1 = (basis G).repr x k * Nat.card (NormalizerQuotient k.1.rep.toSubgroup) := by
  have h₀ : mark k.1.rep x = x.1 k.1 := by rw [mark_apply, k.1.mk_rep]
  rw [← h₀]
  conv_lhs => rw [← (basis G).linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_eq_single k]
  · rw [map_zsmul, basis_apply, mark_orbit_self, smul_eq_mul]
  · intro c hc hck
    rw [map_zsmul, basis_apply, smul_eq_mul]
    by_contra h
    have hle := le_of_mark_orbit_ne_zero (right_ne_zero_of_mul h)
    rw [k.1.mk_rep, c.1.mk_rep] at hle
    exact hck (hk c (Finsupp.mem_support_iff.1 hc) hle)
  · intro h
    rw [Finsupp.notMem_support_iff.1 h, zero_smul, map_zero]

/-- If the numbers `φ_L(x)`, `(L) ∈ φ(G)`, are zero except for `(L) ≤ o`, then only orbits `G/L`
with `(L) ≤ o` occur in the expansion of `x`. -/
theorem le_of_repr_ne_zero {x : LieBurnsideRing G} {o : OrbitType G}
    (hx : ∀ c : finiteWeylClasses G, x.1 c.1 ≠ 0 → c.1.toOrbitType ≤ o) {c : finiteWeylClasses G}
    (hc : (basis G).repr x c ≠ 0) : c.1.toOrbitType ≤ o := by
  classical
  by_contra hco
  let a : finiteWeylClasses G →₀ ℤ :=
    ((basis G).repr x).filter fun d => ¬ d.1.toOrbitType ≤ o
  have ha : a ≠ 0 := fun h => hc (by
    rw [← Finsupp.filter_apply_pos (fun d : finiteWeylClasses G => ¬ d.1.toOrbitType ≤ o) _ hco]
    exact DFunLike.congr_fun h c)
  obtain ⟨k, hk, hmax⟩ := exists_maximal_support a ha
  have hko : ¬ k.1.toOrbitType ≤ o := fun h =>
    hk (Finsupp.filter_apply_neg (fun d : finiteWeylClasses G => ¬ d.1.toOrbitType ≤ o) _
      (not_not.2 h))
  have hk' : (basis G).repr x k ≠ 0 := by
    rwa [← Finsupp.filter_apply_pos (fun d : finiteWeylClasses G => ¬ d.1.toOrbitType ≤ o) _ hko]
  refine hko (hx k ?_)
  rw [apply_of_maximal x k fun d hd hkd => hmax d ?_ hkd]
  · exact mul_ne_zero hk' (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  · have : ¬ d.1.toOrbitType ≤ o := fun h => hko (le_trans hkd h)
    exact (Finsupp.filter_apply_pos (fun d : finiteWeylClasses G => ¬ d.1.toOrbitType ≤ o) _
      this).trans_ne hd

/-- **The product with `[G/H]`** (tom Dieck, *Transformation Groups*, IV.(4.3) (p. 251)): for a
closed subgroup `H` and `x ∈ A(G)` one has `[G/H] x = φ_H(x) [G/H] + ∑ a_K [G/K]`, a finite sum over
classes `(K) ∈ φ(G)` with `(K) ≤ (H)` and `(K) ≠ (H)`. -/
theorem orbit_mul_eq (H : SubgroupSpace G) (x : LieBurnsideRing G) :
    ∃ a : finiteWeylClasses G →₀ ℤ,
      (∀ c, a c ≠ 0 → c.1.toOrbitType ≤ (SubgroupClassSpace.mk H).toOrbitType ∧
        c.1 ≠ SubgroupClassSpace.mk H) ∧
      orbit H * x = mark H x • orbit H + a.sum fun c n => n • orbit c.1.rep := by
  set y : LieBurnsideRing G := orbit H * x - mark H x • orbit H with hy
  have hmark : ∀ K : SubgroupSpace G, mark K y = mark K (orbit H) * (mark K x - mark H x) :=
    fun K => by rw [hy, map_sub, map_mul, map_zsmul, smul_eq_mul]; ring
  have hle : ∀ c : finiteWeylClasses G, (basis G).repr y c ≠ 0 →
      c.1.toOrbitType ≤ (SubgroupClassSpace.mk H).toOrbitType := fun c => by
    refine le_of_repr_ne_zero fun d hd => ?_
    rw [← d.1.mk_rep] at hd ⊢
    exact le_of_mark_orbit_ne_zero (left_ne_zero_of_mul (hmark d.1.rep ▸ hd))
  refine ⟨(basis G).repr y, fun c hc => ⟨hle c hc, fun hcH => hc ?_⟩, ?_⟩
  · have h := apply_of_maximal y c fun d hd hcd => Subtype.ext
      (SubgroupClassSpace.toOrbitType_antisymm (hcH ▸ hle d hd) hcd)
    have h₀ : y.1 c.1 = 0 := by
      rw [hcH]
      exact (hmark H).trans (by rw [sub_self, mul_zero])
    rw [h₀] at h
    exact (mul_eq_zero.1 h.symm).resolve_right (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  · have h := (basis G).linearCombination_repr y
    rw [Finsupp.linearCombination_apply] at h
    simp only [basis_apply] at h
    rw [h, hy, add_sub_cancel]

/-! ### The prime ideals -/

/-- **The ideal `q(H, p)`** of `A(G)`: the elements `x` with `φ_H(x) ≡ 0 mod p` (tom Dieck,
*Transformation Groups*, IV.(4.1) (p. 251)). It is prime if `p` is a prime number or `0`. -/
def primeIdeal (H : SubgroupSpace G) (p : ℕ) : Ideal (LieBurnsideRing G) :=
  (Ideal.span {(p : ℤ)}).comap (mark H)

/-- `x ∈ q(H, p)` if and only if `p` divides `φ_H(x)`. -/
theorem mem_primeIdeal {H : SubgroupSpace G} {p : ℕ} {x : LieBurnsideRing G} :
    x ∈ primeIdeal H p ↔ (p : ℤ) ∣ mark H x := by
  rw [primeIdeal, Ideal.mem_comap, Ideal.mem_span_singleton]

/-- `q(H, p)` is a prime ideal if `p` is a prime number or `0`. -/
theorem isPrime_primeIdeal (H : SubgroupSpace G) {p : ℕ} (hp : p.Prime ∨ p = 0) :
    (primeIdeal H p).IsPrime := by
  have : (Ideal.span {(p : ℤ)}).IsPrime := by
    rcases hp with hp | rfl
    · exact (Ideal.span_singleton_prime (Nat.cast_ne_zero.2 hp.ne_zero)).2
        (Nat.prime_iff_prime_int.1 hp)
    · rw [Nat.cast_zero, Ideal.span_singleton_eq_bot.2 rfl]
      exact Ideal.isPrime_bot
  exact Ideal.IsPrime.comap _

/-- The ideal `q(H, p)` as a point of the prime spectrum. -/
theorem asIdeal_primeAt_eq (H : SubgroupSpace G) {p : ℕ} {P : PrimeSpectrum ℤ}
    (hP : P.asIdeal = Ideal.span {(p : ℤ)}) :
    (primeAt (.mk H) P).asIdeal = primeIdeal H p := by
  ext x
  rw [mem_primeAt_mk, hP, primeIdeal, Ideal.mem_comap]

/-- `q(H, p)` depends only on the conjugacy class of `H`. -/
theorem primeIdeal_congr {H K : SubgroupSpace G}
    (h : SubgroupClassSpace.mk H = SubgroupClassSpace.mk K) (p : ℕ) :
    primeIdeal H p = primeIdeal K p := by
  obtain ⟨g, rfl⟩ := SubgroupClassSpace.mk_eq_mk_iff.1 h
  rw [primeIdeal, mark_smul, primeIdeal]

/-- `φ_H[G/H]` depends only on the conjugacy class of `H`. -/
theorem mark_orbit_congr {H K : SubgroupSpace G}
    (h : SubgroupClassSpace.mk H = SubgroupClassSpace.mk K) :
    mark H (orbit H) = mark K (orbit K) := by
  obtain ⟨g, rfl⟩ := SubgroupClassSpace.mk_eq_mk_iff.1 h
  rw [mark_smul, orbit_smul]

/-- **Uniqueness of `(K)`** (tom Dieck, *Transformation Groups*, Theorem IV.(4.2) (p. 251)): if
`q(H, p) = q(K, p)` and neither `φ_H(G/H)` nor `φ_K(G/K)` is divisible by `p`, then `H` and `K` are
conjugate. -/
theorem mk_eq_mk_of_primeIdeal_eq {H K : SubgroupSpace G} {p : ℕ}
    (h : primeIdeal H p = primeIdeal K p) (hH : ¬ (p : ℤ) ∣ mark H (orbit H))
    (hK : ¬ (p : ℤ) ∣ mark K (orbit K)) : SubgroupClassSpace.mk H = SubgroupClassSpace.mk K := by
  have key : ∀ {H K : SubgroupSpace G}, primeIdeal H p = primeIdeal K p →
      ¬ (p : ℤ) ∣ mark H (orbit H) →
        (SubgroupClassSpace.mk K).toOrbitType ≤ (SubgroupClassSpace.mk H).toOrbitType :=
    fun {H K} h hH => le_of_mark_orbit_ne_zero fun h0 => hH (by
      rw [← mem_primeIdeal, h, mem_primeIdeal, h0]
      exact dvd_zero _)
  exact SubgroupClassSpace.toOrbitType_antisymm (key h.symm hK) (key h hH)

/-- **Existence of `(K)`** (tom Dieck, *Transformation Groups*, Theorem IV.(4.2) (p. 251)): for a
prime ideal `q` of `A(G)` let `H` be a closed subgroup which is minimal with the property
`[G/H] ∉ q`. Then `x - φ_H(x) ∈ q` for all `x`. -/
theorem exists_forall_sub_mem (q : Ideal (LieBurnsideRing G)) [hq : q.IsPrime] :
    ∃ H : SubgroupSpace G, orbit H ∉ q ∧ ∀ x : LieBurnsideRing G, x - (mark H x : ℤ) ∈ q := by
  have htop : ∃ K : Subgroup G, ∃ hK : IsClosed (K : Set G), orbit (.mk K hK) ∉ q :=
    ⟨⊤, isClosed_univ, fun h => hq.ne_top ((Ideal.eq_top_iff_one q).2 (orbit_top (G := G) ▸ h))⟩
  obtain ⟨H, ⟨hHc, hH⟩, hmin⟩ := (wellFounded_isClosed_lt hG.out).has_min
    {K : Subgroup G | ∃ hK : IsClosed (K : Set G), orbit (.mk K hK) ∉ q} htop
  refine ⟨.mk H hHc, hH, fun x => ?_⟩
  obtain ⟨a, ha, hx⟩ := orbit_mul_eq (.mk H hHc) x
  have h₁ : (a.sum fun c n => n • orbit c.1.rep) ∈ q := by
    refine sum_mem fun c hc => zsmul_mem ?_ _
    obtain ⟨hle, hne⟩ := ha c (Finsupp.mem_support_iff.1 hc)
    rw [← c.1.mk_rep] at hle hne
    obtain ⟨g, hg⟩ := SubgroupClassSpace.toOrbitType_mk_le_mk_iff.1 hle
    by_contra hcq
    refine hmin (g • c.1.rep).toSubgroup ⟨(g • c.1.rep).isClosed, ?_⟩
      ⟨(g • c.1.rep).isClosed, lt_of_le_of_ne hg fun h => hne ?_⟩
    · rw [← orbit_smul g] at hcq
      exact hcq
    · rw [← SubgroupClassSpace.mk_smul g]
      exact congrArg SubgroupClassSpace.mk (SubgroupSpace.toSubgroup_injective h)
  refine (hq.mem_or_mem ?_).resolve_left hH
  rw [mul_sub, hx]
  convert h₁ using 1
  rw [zsmul_eq_mul]
  ring

/-- **The prime ideals of `A(G)`** (tom Dieck, *Transformation Groups*, Theorem IV.(4.2) (p. 251)):
for a prime ideal `q` of `A(G)` and the characteristic `p` of `A(G)/q` there is exactly one class
`(K) ∈ φ(G)` with `q = q(K, p)` and `φ_K(G/K) ≢ 0 mod p`. -/
theorem existsUnique_eq_primeIdeal (q : Ideal (LieBurnsideRing G)) [q.IsPrime] :
    ∃! c : finiteWeylClasses G, q = primeIdeal c.1.rep (ringChar (LieBurnsideRing G ⧸ q)) ∧
      ¬ (ringChar (LieBurnsideRing G ⧸ q) : ℤ) ∣ mark c.1.rep (orbit c.1.rep) := by
  obtain ⟨H, hH, hx⟩ := exists_forall_sub_mem q
  set p := ringChar (LieBurnsideRing G ⧸ q)
  have hmem : ∀ x, x ∈ q ↔ (p : ℤ) ∣ mark H x := fun x => by
    rw [← CharP.intCast_eq_zero_iff (LieBurnsideRing G ⧸ q), ← map_intCast (Ideal.Quotient.mk q),
      Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun h => by simpa using sub_mem h (hx x), fun h => by simpa using add_mem (hx x) h⟩
  have hfin : Finite (NormalizerQuotient H.toSubgroup) := by
    by_contra h
    exact hH (orbit_eq_zero (not_finite_iff_infinite.1 h) ▸ q.zero_mem)
  have hrep := (SubgroupClassSpace.mk H).mk_rep
  refine ⟨⟨.mk H, hfin⟩, ⟨?_, ?_⟩, fun c hc => Subtype.ext ?_⟩
  · dsimp only
    rw [primeIdeal_congr hrep]
    ext x
    rw [mem_primeIdeal, hmem]
  · dsimp only
    rwa [mark_orbit_congr hrep, ← hmem]
  · rw [← c.1.mk_rep]
    refine mk_eq_mk_of_primeIdeal_eq (p := p) (hc.1.symm.trans ?_) hc.2 (by rwa [← hmem])
    ext x
    rw [mem_primeIdeal, hmem]

/-- **Homomorphisms into integral domains** (tom Dieck, *Transformation Groups*,
Proposition IV.(4.4) (p. 252)): every ring homomorphism `f` from `A(G)` into an integral domain has
the form `f(x) = φ_K(x) · 1`, with `(K) ∈ φ(G)`. -/
theorem exists_eq_mark_of_isDomain {R : Type*} [CommRing R] [IsDomain R]
    (f : LieBurnsideRing G →+* R) :
    ∃ K : SubgroupSpace G, Finite (NormalizerQuotient K.toSubgroup) ∧
      ∀ x, f x = (mark K x : R) := by
  have hker : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨K, hK, hx⟩ := exists_forall_sub_mem (RingHom.ker f)
  refine ⟨K, ?_, fun x => ?_⟩
  · by_contra h
    exact hK (orbit_eq_zero (not_finite_iff_infinite.1 h) ▸ (RingHom.ker f).zero_mem)
  · have := (RingHom.mem_ker (f := f)).1 (hx x)
    rwa [map_sub, map_intCast, sub_eq_zero] at this

end LieBurnsideRing

end TopComb
