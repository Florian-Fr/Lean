module

public import TopComb.BurnsideRing.Congruences
public import TopComb.BurnsideRing.LocallyConstantSpectrum
public import TopComb.BurnsideRing.Rational

/-!
# Chapter IV, Section 4: prime ideals (finite groups)

T. tom Dieck, *Transformation Groups*, IV §4, pp. 251–255, for finite groups `G` (the book's
(4.8) is about finite groups; the others are stated for compact Lie groups). For finite `G`,
`Φ(G)` is the set of all conjugacy classes, a torus in `G` is trivial and `C(G)` is the ring of
all functions `Φ(G) → ℤ`. `TopComb.BurnsideRing.primeIdeal H p` is `q(H, p)` and
`TopComb.pResidual p H` is `H_p`.

(4.9)–(4.13): `A(G)₀ = A(G) ⊗ ℚ` is `ℚ ⊗[ℤ] A(G)`; `C(X, ℚ)` with `ℚ` discrete is the ring
`LocallyConstant X ℚ` (any field in place of `ℚ`), and `C(Φ(G), ℚ)` is the ring of all functions
`OrbitType G → ℚ` for finite `G`.
-/

@[expose] public section

open MulAction TopComb TopComb.BurnsideRing
open scoped Pointwise TensorProduct

namespace TomDieck

variable {G : Type*} [Group G] [Finite G]

/-- **IV(4.1)**: `q(H, p) = φ_H⁻¹(pℤ)` is a prime ideal of `A(G)` (`p` a prime or `0`). -/
theorem display_IV_4_1 (H : Subgroup G) {p : ℕ} (hp : p.Prime ∨ p = 0) :
    (primeIdeal H p).IsPrime :=
  primeIdeal_isPrime H hp

/-- **IV(4.2)** for finite `G`: for a prime ideal `q` of `A(G)` with `A(G)/q` of characteristic
`p` there is a unique `(K) ∈ Φ(G)` with `q = q(K, p)` and `φ_K(G/K) ≢ 0 mod p`. -/
theorem theorem_IV_4_2 (q : Ideal (BurnsideRing G)) [q.IsPrime] :
    ∃! o : OrbitType G, q = primeIdeal o.out (ringChar (BurnsideRing G ⧸ q)) ∧
      ¬ (ringChar (BurnsideRing G ⧸ q) : ℤ) ∣ mark o.out (classOf (G ⧸ o.out)) := by
  have h := existsUnique_primeIdeal_eq q
  have key : ∀ o : OrbitType G, mark o.out (classOf (G ⧸ o.out)) = (o.weylCard : ℤ) := by
    intro o
    rw [classOf_quotient, OrbitType.mk_out, mark_orbitClass, markBasis_out_self]
  simpa only [key] using h

/-- **IV(4.3)**: `[G/H]x = φ_H(x)[G/H] + Σ_{(K) < (H)} a_K [G/K]`. -/
theorem display_IV_4_3 [Fintype (OrbitType G)] (H : Subgroup G) (x : BurnsideRing G) :
    ∃ a : OrbitType G → ℤ, (∀ o, a o ≠ 0 → o < OrbitType.mk H) ∧
      classOf (G ⧸ H) * x = mark H x • classOf (G ⧸ H) + ∑ o, a o • classOf (G ⧸ o.out) := by
  obtain ⟨a, ha, hx⟩ := orbitClass_mul_eq H x
  refine ⟨a, ha, ?_⟩
  simp only [classOf_quotient, OrbitType.mk_out]
  exact hx

/-- **IV(4.4)** for finite `G`: every ring homomorphism `f : A(G) → R` into an integral domain
has the form `f(x) = φ_K(x)·1`. -/
theorem proposition_IV_4_4 {R : Type*} [CommRing R] [IsDomain R] (f : BurnsideRing G →+* R) :
    ∃ K : Subgroup G, ∀ x, f x = (mark K x : R) :=
  exists_eq_mark_of_isDomain f

/-- **IV(4.5)(i)** for finite `G`: if `H ◁ K` and `K/H` is a `p`-group, then
`q(H, p) = q(K, p)`. -/
theorem proposition_IV_4_5_i {p : ℕ} [Fact p.Prime] {H K : Subgroup G} (hHK : H ≤ K)
    [(H.subgroupOf K).Normal] (hp : IsPGroup p (K ⧸ H.subgroupOf K)) :
    primeIdeal H p = primeIdeal K p := by
  refine primeIdeal_eq_of_pow_mem hHK
    ((Subgroup.normal_subgroupOf_iff_le_normalizer hHK).mp inferInstance) fun k hk => ?_
  obtain ⟨n, hn⟩ := hp (QuotientGroup.mk (⟨k, hk⟩ : K))
  refine ⟨n, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hn
  exact hn

/-- **IV(4.5)(ii)** for finite `G`: if `q(K, 0) = q(L, 0)`, then `L` is conjugate to `K` (the
torus `K/L` of the book is trivial for finite groups). -/
theorem proposition_IV_4_5_ii {K L : Subgroup G} (h : primeIdeal K 0 = primeIdeal L 0) :
    Subgroup.IsConjugate K L := by
  refine isConjugate_of_primeIdeal_eq ?_ ?_ h <;>
    exact fun h0 => (Nat.card_pos (α := Subgroup.WeylGroup _)).ne'
      (by exact_mod_cast zero_dvd_iff.mp (by exact_mod_cast h0))

/-- **IV(4.5)(iii)** for finite `G`: for every `L` there is `K` with `(K) ∈ Φ(G)`, `L ◁ K`, `K/L`
a torus (here `K = L`) and `φ_L = φ_K`. -/
theorem proposition_IV_4_5_iii (L : Subgroup G) :
    ∃ K : Subgroup G, L ≤ K ∧ K ≤ Subgroup.normalizer (L : Set G) ∧ Finite K.WeylGroup ∧
      Nat.card (K ⧸ L.subgroupOf K) = 1 ∧ mark L = (mark K : BurnsideRing G →+* ℤ) := by
  refine ⟨L, le_rfl, Subgroup.le_normalizer, inferInstance, ?_, rfl⟩
  rw [Subgroup.subgroupOf_self, ← Subgroup.index_eq_card, Subgroup.index_top]

/-- **IV(4.6)** for finite `G`: `φ : A(G) → C(G) = ∏_{(H) ∈ Φ(G)} ℤ` is an injective ring
homomorphism. -/
theorem proposition_IV_4_6 :
    Function.Injective (ghostHom : BurnsideRing G →+* (OrbitType G → ℤ)) :=
  ghostHom_injective

/-- **IV(4.7)** for finite `G`: if `q(H, p) = q(K, p)`, `|WH| ≢ 0 mod p` and `|K| ≢ 0 mod p`
(`K₀ = 1`), `p ≠ 0`, then up to conjugation `K ◁ H` and `H/K` is a `p`-group (every element of
`H` has a `p`-power power in `K`). -/
theorem proposition_IV_4_7 {p : ℕ} [Fact p.Prime] {H K : Subgroup G}
    (h : primeIdeal H p = primeIdeal K p) (hH : ¬ p ∣ Nat.card H.WeylGroup)
    (hK : ¬ p ∣ Nat.card K) :
    ∃ g : G, MulAut.conj g • K ≤ H ∧ H ≤ Subgroup.normalizer ((MulAut.conj g • K : Subgroup G) :
      Set G) ∧ ∀ x ∈ H, ∃ n : ℕ, x ^ p ^ n ∈ MulAut.conj g • K := by
  obtain ⟨g, hg⟩ := exists_conj_eq_pResidual hH hK h
  refine ⟨g, hg ▸ pResidual_le H, hg ▸ le_normalizer_pResidual H, fun x hx => ?_⟩
  rw [hg]
  exact exists_pow_mem_pResidual hx

/-- **IV(4.8)**: let `G` be finite and `|WH| ≢ 0 mod p`. Then `q(H, p) = q(K, p)` if and only if
`(H_p) ≤ (K) ≤ (H)`, `H_p` the smallest normal subgroup of `H` with `p`-group quotient. -/
theorem proposition_IV_4_8 {p : ℕ} [Fact p.Prime] {H : Subgroup G}
    (hH : ¬ p ∣ Nat.card H.WeylGroup) (K : Subgroup G) :
    primeIdeal H p = primeIdeal K p ↔
      OrbitType.mk (pResidual p H) ≤ OrbitType.mk K ∧ OrbitType.mk K ≤ OrbitType.mk H :=
  primeIdeal_eq_iff hH K

/-- **IV(4.14)** for finite `G`: `C(G)` is the free abelian group with basis
`x_H = |WH|⁻¹ φ(G/H)`, `(H) ∈ Φ(G)`; in particular `C(G)/A(G)` is a torsion group (`|G|·C(G)` lies
in the image of `A(G)`). -/
theorem proposition_IV_4_14 :
    (∃ b : Module.Basis (OrbitType G) ℤ (OrbitType G → ℤ), ∀ H : Subgroup G,
      (Nat.card H.WeylGroup : ℤ) • b (OrbitType.mk H) = ghostHom (classOf (G ⧸ H))) ∧
    ∀ f : OrbitType G → ℤ, ∃ n : ℕ, n ≠ 0 ∧
      (n : ℤ) • f ∈ Set.range (ghostHom : BurnsideRing G →+* _) := by
  refine ⟨⟨ghostBasis, fun H => ?_⟩, fun f => ⟨Nat.card G, Nat.card_pos.ne',
    card_smul_mem_range_ghostHom f⟩⟩
  rw [ghostBasis_apply, classOf_quotient, ← weylCard_smul_ghostBasisFun, OrbitType.weylCard_mk]

/-- **IV(4.9)** for finite `G`: `ς : Φ(G) → Spec A(G)₀`, `(H) ↦ ker(φ_H ⊗ ℚ)`, is bijective. -/
theorem display_IV_4_9 :
    (∀ (H : Subgroup G) (q : ℚ) (x : BurnsideRing G),
      rationalMark H (q ⊗ₜ x : ℚ ⊗[ℤ] BurnsideRing G) = q * mark H x) ∧
    (∀ o : OrbitType G, (rationalPrime o).asIdeal = RingHom.ker (rationalMark o.out)) ∧
    Function.Bijective (rationalPrime : OrbitType G → PrimeSpectrum (ℚ ⊗[ℤ] BurnsideRing G)) :=
  ⟨rationalMark_tmul, fun _ => rfl, bijective_rationalPrime⟩

/-- **IV(4.10)** for finite `G`: `φ` induces an injective ring homomorphism
`φ : A(G)₀ → C(Φ(G), ℚ)`, `q ⊗ x ↦ q φ(x)`. -/
theorem display_IV_4_10 :
    (∀ (q : ℚ) (x : BurnsideRing G) (o : OrbitType G),
      rationalGhost (q ⊗ₜ x : ℚ ⊗[ℤ] BurnsideRing G) o = q * ghostHom x o) ∧
    Function.Injective (rationalGhost : ℚ ⊗[ℤ] BurnsideRing G → OrbitType G → ℚ) := by
  refine ⟨fun q x o => ?_, bijective_rationalGhost.1⟩
  rw [rationalGhost_tmul]
  rfl

/-- **IV(4.11)**: for a space `X`, `F : X → Spec C(X, ℚ)`, `F(x) = {f | f(x) = 0}`. -/
theorem display_IV_4_11 {X : Type*} [TopologicalSpace X] (x : X) (f : LocallyConstant X ℚ) :
    f ∈ (LocallyConstantSpectrum.pointPrime X ℚ x).asIdeal ↔ f x = 0 :=
  Iff.rfl

/-- **IV(4.12)** for finite `G`: `Spec φ ∘ F = ς`, with `F(H) = {f | f(H) = 0}`. -/
theorem display_IV_4_12 (o : OrbitType G) :
    PrimeSpectrum.comap (rationalGhost : ℚ ⊗[ℤ] BurnsideRing G →ₐ[ℚ] _).toRingHom
      (evalPrime o) = rationalPrime o ∧
    ∀ f : OrbitType G → ℚ, f ∈ (evalPrime o).asIdeal ↔ f o = 0 :=
  ⟨comap_rationalGhost_evalPrime o, fun _ => Iff.rfl⟩

/-- **IV(4.13)(i)**: for a compact, totally disconnected Hausdorff space `X`, the map
`F : X → Spec C(X, ℚ)` is a homeomorphism (for every field in place of `ℚ`). -/
theorem proposition_IV_4_13_i (X K : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] [Field K] :
    ∃ F : X ≃ₜ PrimeSpectrum (LocallyConstant X K),
      ∀ x, F x = LocallyConstantSpectrum.pointPrime X K x :=
  ⟨LocallyConstantSpectrum.pointPrimeHomeomorph X K, fun _ => rfl⟩

/-- **IV(4.13)(ii)** for finite `G`: `ς : Φ(G) → Spec A(G)₀` is a homeomorphism: it is bijective
and `Spec A(G)₀` is discrete, as is the finite space `Φ(G)`. -/
theorem proposition_IV_4_13_ii :
    Function.Bijective (rationalPrime : OrbitType G → PrimeSpectrum (ℚ ⊗[ℤ] BurnsideRing G)) ∧
      DiscreteTopology (PrimeSpectrum (ℚ ⊗[ℤ] BurnsideRing G)) :=
  ⟨bijective_rationalPrime, inferInstance⟩

/-- **IV(4.13)(iii)** for finite `G`: `φ : A(G)₀ → C(Φ(G), ℚ)` is an isomorphism. -/
theorem proposition_IV_4_13_iii :
    Function.Bijective (rationalGhost : ℚ ⊗[ℤ] BurnsideRing G → OrbitType G → ℚ) :=
  bijective_rationalGhost

end TomDieck
