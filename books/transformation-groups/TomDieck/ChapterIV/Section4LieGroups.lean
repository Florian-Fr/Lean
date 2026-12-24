module

public import TopComb.BurnsideRingLie.FixedPointComponents
public import TopComb.BurnsideRingLie.OrthogonalGroupTwo
public import TopComb.BurnsideRingLie.RationalSpectrum
public import TopComb.BurnsideRingLie.SylowExtensions

/-!
# Chapter IV, Section 4: prime ideals of the Burnside ring of a compact Lie group

T. tom Dieck, *Transformation Groups*, IV §4, pp. 251–256, for a compact Lie group `G`: (4.2)–(4.5),
(4.7), (4.9)–(4.13), and Exercises 1, 3, 4 and 5 of (4.15); as an application of Exercise 5 also
Proposition (7.8), pp. 269–270. The items (4.1), (4.6), (4.14) and Exercise 2 of (4.15) are in
`TomDieck.ChapterIV.Section4Lie`; (4.8) is a statement on finite groups.

* `A(G)` is `TopComb.LieBurnsideRing G`, `φ_H` is `LieBurnsideRing.mark H`, and `[G/H]` is
  `LieBurnsideRing.orbit H`; so `φ_K(G/K)` is `mark K (orbit K)`.
* `q(H, p) = φ_H⁻¹(p)` is `LieBurnsideRing.primeIdeal H p` for a prime number `p` or `p = 0`
  (`display_IV_4_1_lie_nat`).
* `ψ(G)` is `SubgroupClassSpace G`, `φ(G)` is `finiteWeylClasses G`. For `c ∈ ψ(G)` the subgroup
  `c.rep` is a chosen element of the conjugacy class `c`; `g • K` is the subgroup `g K g⁻¹`.
* `IsTorusExtension H K`: `H ⊴ K` and `K/H` is a torus. `IsTorusByPGroupExtension p H K`: `H ⊴ K`
  and `K/H` is an extension of a torus by a finite `p`-group.
* `A(G)₀` is `ℚ ⊗[ℤ] LieBurnsideRing G`; `C(X, ℚ)` is `LocallyConstant X ℚ`.
* `χ(X)` is `Cech.eulerChar X ∅`, and `χ(X^H)` is `fixedEulerChar H X`.
* `G` is a group in the lowest universe.
-/

@[expose] public section

open TopComb TopologicalSpace TensorProduct TauCeti.Lie

namespace TomDieck

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **IV(4.1)** (p. 251), for the generator `p` of a prime ideal of `ℤ`, a prime number or `0`:
`q(H, p)` is the prime ideal of the `x ∈ A(G)` with `φ_H(x) ≡ 0 mod p`. -/
theorem display_IV_4_1_lie_nat (H : SubgroupSpace G) (p : ℕ) :
    (∀ x, x ∈ LieBurnsideRing.primeIdeal H p ↔ LieBurnsideRing.mark H x ≡ 0 [ZMOD p]) ∧
      (p.Prime ∨ p = 0 → (LieBurnsideRing.primeIdeal H p).IsPrime) :=
  ⟨fun _ => LieBurnsideRing.mem_primeIdeal.trans Int.modEq_zero_iff_dvd.symm,
    LieBurnsideRing.isPrime_primeIdeal H⟩

/-- **Theorem IV(4.2)** (p. 251): let `q` be a prime ideal of `A(G)` and `p` the characteristic of
`A(G)/q`. There is a unique `(K) ∈ φ(G)` with `q = q(K, p)` and `φ_K(G/K) ≢ 0 mod p`. -/
theorem theorem_IV_4_2_lie (q : Ideal (LieBurnsideRing G)) [q.IsPrime] (p : ℕ)
    [CharP (LieBurnsideRing G ⧸ q) p] :
    ∃! c : finiteWeylClasses G, q = LieBurnsideRing.primeIdeal c.1.rep p ∧
      ¬ LieBurnsideRing.mark c.1.rep (LieBurnsideRing.orbit c.1.rep) ≡ 0 [ZMOD p] := by
  have h := LieBurnsideRing.existsUnique_eq_primeIdeal q
  rw [ringChar.eq (LieBurnsideRing G ⧸ q) p] at h
  simpa only [Int.modEq_zero_iff_dvd] using h

/-- **IV(4.3)** (p. 251): for `x ∈ A(G)` there is a relation
`[G/H] x = φ_H(x) [G/H] + Σ a_K [G/K]`, where the sum is taken over `(K) ∈ φ(G)` with `(K) ≤ (H)`
and `(K) ≠ (H)`. -/
theorem display_IV_4_3_lie (H : SubgroupSpace G) (x : LieBurnsideRing G) :
    ∃ a : finiteWeylClasses G →₀ ℤ,
      (∀ c, a c ≠ 0 → c.1.toOrbitType ≤ (SubgroupClassSpace.mk H).toOrbitType ∧
        c.1 ≠ SubgroupClassSpace.mk H) ∧
      LieBurnsideRing.orbit H * x = LieBurnsideRing.mark H x • LieBurnsideRing.orbit H +
        a.sum fun c n => n • LieBurnsideRing.orbit c.1.rep :=
  LieBurnsideRing.orbit_mul_eq H x

/-- **Proposition IV(4.4)** (p. 252): every homomorphism `f : A(G) → R` into an integral domain `R`
has the form `f(x) = φ_K(x) · 1` for a suitable `K`; one can choose `(K) ∈ φ(G)`. -/
theorem proposition_IV_4_4_lie {R : Type*} [CommRing R] [IsDomain R]
    (f : LieBurnsideRing G →+* R) :
    ∃ K : SubgroupSpace G, Finite (NormalizerQuotient K.toSubgroup) ∧
      ∀ x, f x = LieBurnsideRing.mark K x • (1 : R) := by
  obtain ⟨K, hK, h⟩ := LieBurnsideRing.exists_eq_mark_of_isDomain f
  exact ⟨K, hK, fun x => by rw [h, zsmul_one]⟩

/-- **Proposition IV(4.5)(i)** (p. 252): let `H ⊴ K` be closed subgroups of `G`. If `K/H` is an
extension of a torus by a finite `p`-group, then `q(H, p) = q(K, p)`. If `K/H` is a torus, then
`q(H, 0) = q(K, 0)`, and `q(H, p) = q(K, p)` for all `p`. -/
theorem proposition_IV_4_5_i_extension_lie (H K : SubgroupSpace G) :
    (∀ p : ℕ, p.Prime → IsTorusByPGroupExtension p H.toSubgroup K.toSubgroup →
      LieBurnsideRing.primeIdeal H p = LieBurnsideRing.primeIdeal K p) ∧
    (IsTorusExtension H.toSubgroup K.toSubgroup →
      ∀ p : ℕ, LieBurnsideRing.primeIdeal H p = LieBurnsideRing.primeIdeal K p) :=
  ⟨fun _ hp h => LieBurnsideRing.primeIdeal_eq_of_torusByPGroup hp h,
    LieBurnsideRing.primeIdeal_eq_of_torus⟩

/-- **Proposition IV(4.5)(ii)** (p. 252): if `q(K, 0) = q(L, 0)` and `(K) ∈ φ(G)`, then, up to
conjugation, `L ⊴ K` and `K/L` is a torus. -/
theorem proposition_IV_4_5_ii_lie {K L : SubgroupSpace G}
    (hK : Finite (NormalizerQuotient K.toSubgroup))
    (h : LieBurnsideRing.primeIdeal K 0 = LieBurnsideRing.primeIdeal L 0) :
    ∃ g : G, IsTorusExtension L.toSubgroup (g • K).toSubgroup :=
  LieBurnsideRing.exists_isTorusExtension_of_primeIdeal_eq h

/-- **Proposition IV(4.5)(iii)** (p. 252): for every closed subgroup `L` there is `(K) ∈ φ(G)` such
that `L ⊴ K` and `K/L` is a torus. In this case `φ_L = φ_K`. -/
theorem proposition_IV_4_5_iii_lie (L : SubgroupSpace G) :
    (∃ K : SubgroupSpace G, Finite (NormalizerQuotient K.toSubgroup) ∧
      IsTorusExtension L.toSubgroup K.toSubgroup) ∧
    ∀ K : SubgroupSpace G, IsTorusExtension L.toSubgroup K.toSubgroup →
      LieBurnsideRing.mark L = LieBurnsideRing.mark K := by
  obtain ⟨K, h, hK⟩ := exists_isTorusExtension_finite hG.out L
  exact ⟨⟨K, hK, h⟩, fun K h => RingHom.ext fun x => LieBurnsideRing.apply_eq_of_torus x h⟩

/-- **Proposition IV(4.7)** (p. 253): let `(H), (K) ∈ φ(G)` and let `p` be a prime number with
`q(H, p) = q(K, p)`, `|WH| ≢ 0 mod p` and `|K/K₀| ≢ 0 mod p`, where `K₀` is the component of `e` in
`K`. Then, up to conjugation, `K ⊴ H` and `H/K` is a finite `p`-group. -/
theorem proposition_IV_4_7_lie {p : ℕ} (hp : p.Prime) {H K : SubgroupSpace G}
    (hWH : Finite (NormalizerQuotient H.toSubgroup))
    (hWK : Finite (NormalizerQuotient K.toSubgroup))
    (h : LieBurnsideRing.primeIdeal H p = LieBurnsideRing.primeIdeal K p)
    (hH : ¬ p ∣ Nat.card (NormalizerQuotient H.toSubgroup))
    (hK : ¬ p ∣ Nat.card (K.toSubgroup ⧸ Subgroup.connectedComponentOfOne K.toSubgroup)) :
    ∃ g : G, K ≤ g • H ∧ (K.toSubgroup.subgroupOf (g • H).toSubgroup).Normal ∧
      ∃ k, Nat.card ((g • H).toSubgroup ⧸ K.toSubgroup.subgroupOf (g • H).toSubgroup) = p ^ k := by
  obtain ⟨g, hle, hn, k, hk⟩ := LieBurnsideRing.exists_extension_of_primeIdeal_eq hp h hH hK
  exact ⟨g, hle, (Subgroup.normal_subgroupOf_iff_le_normalizer hle).2 hn, k, hk⟩

/-! ### The rational Burnside ring -/

open LieBurnsideRing in
/-- **IV(4.9)** (p. 253): the map `q : φ(G) → Spec A(G)₀` with `q(H, 0) = ker(φ_H ⊗ ℚ)` is
bijective. Here `(φ_H ⊗ ℚ)(r ⊗ x) = r φ_H(x)`. -/
theorem display_IV_4_9_lie :
    (∀ (H : SubgroupSpace G) (r : ℚ) (x : LieBurnsideRing G),
      rationalMark H (r ⊗ₜ x : ℚ ⊗[ℤ] LieBurnsideRing G) = r * mark H x) ∧
    (∀ c : finiteWeylClasses G, (rationalPrime c).asIdeal =
      RingHom.ker (rationalMark c.1.rep).toRingHom) ∧
    Function.Bijective
      (rationalPrime : finiteWeylClasses G → PrimeSpectrum (ℚ ⊗[ℤ] LieBurnsideRing G)) :=
  ⟨rationalMark_tmul, fun _ => rfl, by
    simpa only [← funext (rationalPrimeHomeomorph_apply (G := G))] using
      (rationalPrimeHomeomorph G).bijective⟩

open LieBurnsideRing in
/-- **IV(4.10)** (p. 253): `φ` induces an injective homomorphism of rings
`φ : A(G)₀ → C(φ(G), ℚ)`, `r ⊗ x ↦ r φ(x)`. -/
theorem display_IV_4_10_lie :
    (∀ (r : ℚ) (x : LieBurnsideRing G) (c : finiteWeylClasses G),
      rationalGhost G (r ⊗ₜ x : ℚ ⊗[ℤ] LieBurnsideRing G) c = r * ghost G x c) ∧
    Function.Injective (rationalGhost G) := by
  refine ⟨fun r x c => ?_, injective_rationalGhost G⟩
  rw [rationalGhost_tmul]
  rfl

open LieBurnsideRing in
/-- **IV(4.11), (4.12)** (p. 254): for the map `F : φ(G) → Spec C(φ(G), ℚ)`,
`F(x) = {f | f(x) = 0}`, one has `Spec φ ∘ F = q`. -/
theorem display_IV_4_12_lie (c : finiteWeylClasses G) :
    (∀ f : LocallyConstant (finiteWeylClasses G) ℚ,
      f ∈ (LocallyConstantSpectrum.pointPrime (finiteWeylClasses G) ℚ c).asIdeal ↔ f c = 0) ∧
    PrimeSpectrum.comap (rationalGhost G).toRingHom
      (LocallyConstantSpectrum.pointPrime (finiteWeylClasses G) ℚ c) = rationalPrime c :=
  ⟨fun _ => Iff.rfl, comap_rationalGhost_pointPrime c⟩

/-- **Proposition IV(4.13)(i)** (p. 254): the map `F : φ(G) → Spec C(φ(G), ℚ)` is a homeomorphism.
The space `φ(G)` is compact and totally disconnected. -/
theorem proposition_IV_4_13_i_lie :
    CompactSpace (finiteWeylClasses G) ∧ TotallyDisconnectedSpace (finiteWeylClasses G) ∧
      ∃ F : finiteWeylClasses G ≃ₜ PrimeSpectrum (LocallyConstant (finiteWeylClasses G) ℚ),
        ∀ c, F c = LocallyConstantSpectrum.pointPrime (finiteWeylClasses G) ℚ c :=
  have h1 := compactSpace_finiteWeylClasses (G := G)
  have h2 := totallyDisconnectedSpace_finiteWeylClasses (G := G)
  ⟨h1, h2, LocallyConstantSpectrum.pointPrimeHomeomorph (finiteWeylClasses G) ℚ, fun _ => rfl⟩

/-- **Proposition IV(4.13)(ii)** (p. 254): the map `q : φ(G) → Spec A(G)₀` is a homeomorphism. -/
theorem proposition_IV_4_13_ii_lie :
    ∃ q : finiteWeylClasses G ≃ₜ PrimeSpectrum (ℚ ⊗[ℤ] LieBurnsideRing G),
      ∀ c, q c = LieBurnsideRing.rationalPrime c :=
  ⟨LieBurnsideRing.rationalPrimeHomeomorph G, LieBurnsideRing.rationalPrimeHomeomorph_apply⟩

/-- **Proposition IV(4.13)(iii)** (p. 254): the map `φ : A(G)₀ → C(φ(G), ℚ)` of (4.10) is an
isomorphism. -/
theorem proposition_IV_4_13_iii_lie : Function.Bijective (LieBurnsideRing.rationalGhost G) :=
  LieBurnsideRing.bijective_rationalGhost G

/-- **`C(G)/A(G)` is a torsion group** (p. 255): every `z ∈ C(G)` has a multiple `N z`, `N ≠ 0`, in
the image of `φ : A(G) → C(G)`. -/
theorem torsion_IV_4_lie (z : LocallyConstant (finiteWeylClasses G) ℤ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ x : LieBurnsideRing G, LieBurnsideRing.ghost G x = N • z :=
  LieBurnsideRing.exists_smul_mem_range_ghost z

/-! ### Exercises -/

/-- **Exercise IV(4.15) 1** (p. 255), the groups in `φ(O(2))`: for a closed subgroup `H` of `O(2)`
the group `NH/H` is finite if and only if `H` is `O(2)`, `SO(2)` or conjugate to one of the groups
`D_m`, `m ≥ 1`. The group `D_m` consists of the rotations `ρ(z)` and the reflections `ρ(z) s`,
`zᵐ = 1`, where `s = diag(1, -1)`; it is isomorphic to the dihedral group of order `2m`. -/
theorem exercise_IV_4_15_1_classes :
    (∀ H : Subgroup OrthogonalTwo, IsClosed (H : Set OrthogonalTwo) →
      (Finite (NormalizerQuotient H) ↔ H = ⊤ ∨ H = OrthogonalTwo.specialOrthogonal ∨
        ∃ m : ℕ, 0 < m ∧ ∃ g : OrthogonalTwo,
          H.map (MulAut.conj g).toMonoidHom = OrthogonalTwo.dihedral m)) ∧
    (∀ g : OrthogonalTwo, g ∈ OrthogonalTwo.specialOrthogonal ↔
      (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1) ∧
    ∀ m : ℕ, 0 < m → Nat.card (OrthogonalTwo.dihedral m) = 2 * m ∧
      Nonempty (DihedralGroup m ≃* OrthogonalTwo.dihedral m) :=
  ⟨fun _ hH => OrthogonalTwo.finite_normalizerQuotient_iff hH, fun _ => Iff.rfl, fun _ hm =>
    ⟨OrthogonalTwo.card_dihedral hm, OrthogonalTwo.nonempty_dihedralGroup_mulEquiv hm⟩⟩

/-- **Exercise IV(4.15) 1** (p. 255), normalizers and prime ideals: `N D_m = D_{2m}`, and
`q(D_m, 2) = q(D_n, 2)` for `n = 2ʲ m`. -/
theorem exercise_IV_4_15_1 {m : ℕ} (hm : 0 < m) :
    Subgroup.normalizer (OrthogonalTwo.dihedral m : Set OrthogonalTwo) =
        OrthogonalTwo.dihedral (2 * m) ∧
      ∀ j n : ℕ, n = 2 ^ j * m →
        LieBurnsideRing.primeIdeal (.mk (OrthogonalTwo.dihedral m)
          (OrthogonalTwo.isClosed_dihedral m)) 2 =
        LieBurnsideRing.primeIdeal (.mk (OrthogonalTwo.dihedral n)
          (OrthogonalTwo.isClosed_dihedral n)) 2 :=
  ⟨OrthogonalTwo.normalizer_dihedral m, fun j _ hn =>
    hn ▸ OrthogonalTwo.primeIdeal_dihedral_eq hm j⟩

section Exercise3

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- **Exercise IV(4.15) 3** (p. 256): `A(G)₀` is the total quotient ring of `A(G)`, the localization
at the set of the elements which are not zero divisors, for the homomorphism `x ↦ 1 ⊗ x`; and `C(G)`
is the integral closure of `A(G)` in its total quotient ring: an element of `A(G)₀` is integral over
`A(G)` if and only if its image in `C(φ(G), ℚ)` under the isomorphism of (4.13) belongs to
`C(G)`. -/
theorem exercise_IV_4_15_3_lie :
    IsFractionRing (LieBurnsideRing G) (ℚ ⊗[ℤ] LieBurnsideRing G) ∧
    ∀ t : ℚ ⊗[ℤ] LieBurnsideRing G, IsIntegral (LieBurnsideRing G) t ↔
      ∃ z : LocallyConstant (finiteWeylClasses G) ℤ,
        ∀ c, LieBurnsideRing.rationalGhost G t c = z c :=
  ⟨LieBurnsideRing.isFractionRing G, LieBurnsideRing.isIntegral_iff⟩

end Exercise3

/-- **Exercise IV(4.15) 4** (p. 256), Euler characteristics: for a maximal torus `T` of `G` one has
`χ(G/T) = χ((G/T)^T) = |NT/T|` and `χ(G/NT) = 1`. -/
theorem exercise_IV_4_15_4_euler {T : Subgroup G} (hT : IsMaximalTorus T) :
    Cech.eulerChar (G ⧸ T) ∅ = fixedEulerChar T (G ⧸ T) ∧
      fixedEulerChar T (G ⧸ T) = Nat.card (NormalizerQuotient T) ∧
      Cech.eulerChar (G ⧸ Subgroup.normalizer (T : Set G)) ∅ = 1 := by
  have h := fixedEulerChar_quotient_eq_eulerChar hG.out hT.isTorus hT.isTorus.isClosed
  exact ⟨h.symm, h.trans (cechEulerChar_quotient_maximalTorus hG.out hT),
    eulerChar_quotient_normalizer_maximalTorus hG.out hT⟩

omit [T2Space G] in
/-- **Exercise IV(4.15) 4** (p. 256), components: for a maximal torus `T` of `G` the homomorphism
`NT → G → G/G₀` is surjective, and `|NT/T| = |G/G₀| |W|`, where `W` is the Weyl group of the
component `G₀` of `e`, that is `W = N_{G₀}(T)/T`. -/
theorem exercise_IV_4_15_4_components {T : Subgroup G} (hT : IsMaximalTorus T) :
    Function.Surjective ((QuotientGroup.mk' (Subgroup.connectedComponentOfOne G)).comp
        (Subgroup.normalizer (T : Set G)).subtype) ∧
      T ≤ Subgroup.connectedComponentOfOne G ∧
      Nat.card (NormalizerQuotient T) = Nat.card (G ⧸ Subgroup.connectedComponentOfOne G) *
        Nat.card (NormalizerQuotient (T.subgroupOf (Subgroup.connectedComponentOfOne G))) :=
  ⟨surjective_normalizer_components hG.out hT,
    fun _ ht => hT.isTorus.isConnected.isPreconnected.subset_connectedComponent T.one_mem ht,
    card_normalizerQuotient_eq_mul hG.out hT⟩

/-- **Exercise IV(4.15) 4** (p. 256), the relation `[G/T]² = |NT/T| [G/T]` in `A(G)` for a maximal
torus `T` of `G`. -/
theorem exercise_IV_4_15_4_square {T : SubgroupSpace G} (hT : IsMaximalTorus T.toSubgroup) :
    LieBurnsideRing.orbit T ^ 2 =
      Nat.card (NormalizerQuotient T.toSubgroup) • LieBurnsideRing.orbit T := by
  rw [sq, LieBurnsideRing.orbit_maximalTorus_mul_self hT, natCast_zsmul]

/-- **Exercise IV(4.15) 4** (p. 256), `p`-groups: let `T` be a maximal torus of `G` and `N_pT` the
preimage in `NT` of a `p`-Sylow group of `NT/T`. Then `χ(G/N_pT) ≢ 0 mod p`. If `H` is an extension
of a torus `S` by a finite `p`-group, then `χ((G/N_pT)^H) ≢ 0 mod p`, and `H` is conjugate to a
subgroup of `N_pT`. -/
theorem exercise_IV_4_15_4_sylow {T : Subgroup G} (hT : IsMaximalTorus T) {p : ℕ}
    [hp : Fact p.Prime] (P : Sylow p (NormalizerQuotient T)) :
    let NpT := (P.toSubgroup.comap (QuotientGroup.mk' _)).map
      (Subgroup.normalizer (T : Set G)).subtype
    ¬ Cech.eulerChar (G ⧸ NpT) ∅ ≡ 0 [ZMOD p] ∧
      ∀ H S : Subgroup G, IsTorus S → S ≤ H → (S.subgroupOf H).Normal →
        (∃ k, Nat.card (H ⧸ S.subgroupOf H) = p ^ k) →
          ¬ fixedEulerChar H (G ⧸ NpT) ≡ 0 [ZMOD p] ∧
          ∃ g : G, H.map (MulAut.conj g).toMonoidHom ≤ NpT := by
  intro NpT
  set N := Subgroup.normalizer (T : Set G) with hN
  have hfin : Finite (NormalizerQuotient T) :=
    Nat.finite_of_card_ne_zero (relIndex_normalizer_maximalTorus_ne_zero hG.out hT)
  have hsub : NpT.subgroupOf N = P.toSubgroup.comap (QuotientGroup.mk' _) :=
    Subgroup.comap_map_eq_self_of_injective N.subtype_injective _
  have hle : NpT ≤ N := Subgroup.map_subtype_le _
  have hTP : T ≤ NpT := fun t ht => ⟨⟨t, Subgroup.le_normalizer ht⟩, by
    change ((⟨t, Subgroup.le_normalizer ht⟩ : N) : NormalizerQuotient T) ∈ P.toSubgroup
    rw [(QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 ht)]
    exact one_mem _, rfl⟩
  have hidx : ¬ p ∣ NpT.relIndex N := by
    rw [Subgroup.relIndex, hsub,
      Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
    exact P.not_dvd_index
  have hTP0 : T.relIndex NpT ≠ 0 := fun h => relIndex_normalizer_maximalTorus_ne_zero hG.out hT
    (by rw [← Subgroup.relIndex_mul_relIndex T NpT N hTP hle, h, zero_mul])
  have hPc := isClosed_of_relIndex_ne_zero hT.isTorus.isClosed hTP hTP0
  refine ⟨fun h => not_dvd_eulerChar_quotient hG.out hT hPc hTP hidx
    (Int.modEq_zero_iff_dvd.1 h), fun H S hS hSH hn hk => ?_⟩
  have hH : IsTorusByPGroup p H S :=
    ⟨hS, hSH, (Subgroup.normal_subgroupOf_iff_le_normalizer hSH).1 hn, hk⟩
  exact ⟨fun h => not_dvd_fixedEulerChar_quotient hT hPc hTP hp.out hidx hH
    (Int.modEq_zero_iff_dvd.1 h), exists_map_conj_le_of_isTorusByPGroup hT hPc hTP hp.out hidx hH⟩

/-- **Exercise IV(4.15) 5** (p. 256): for a closed subgroup `H` of `G` one has `χ(G/H) ≠ 0` if and
only if `H` has maximal rank, i.e. contains a maximal torus of `G`. -/
theorem exercise_IV_4_15_5 {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    Cech.eulerChar (G ⧸ H) ∅ ≠ 0 ↔ ∃ T : Subgroup G, IsMaximalTorus T ∧ T ≤ H :=
  eulerChar_quotient_ne_zero_iff hG.out hH

/-! ### Proposition (7.8) -/

omit [T2Space G] in
/-- **Proposition IV(7.8)** (p. 269): let `H` and `K` be closed subgroups of `G` such that `H_s` and
`K_s` are conjugate, and suppose `χ((G/H)^K) ≠ 0`. Then `(G/H)^K` has finitely many components, and
they are open. Let `d` be the minimal dimension of the components. For each component `M` one has
`χ(M) ≠ 0` if and only if `dim M = d`. The component of `x` is `connectedComponent x`, and `dim` is
the covering dimension. -/
theorem proposition_IV_7_8 {H K : SubgroupSpace G}
    (hHK : ∃ g : G, H.solvableResidual = g • K.solvableResidual)
    (hχ : fixedEulerChar K.toSubgroup (G ⧸ H.toSubgroup) ≠ 0) :
    Finite (ConnectedComponents (fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup))) ∧
    (∀ x : fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup), IsOpen (connectedComponent x)) ∧
    ∃ d : ℕ, (∃ x : fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup),
        coveringDim (connectedComponent x) = d) ∧
      (∀ x : fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup),
        d ≤ coveringDim (connectedComponent x)) ∧
      ∀ x : fixedSubMulAction K.toSubgroup (G ⧸ H.toSubgroup),
        Cech.eulerChar (connectedComponent x) ∅ ≠ 0 ↔ coveringDim (connectedComponent x) = d := by
  obtain ⟨g, hg⟩ := hHK
  exact eulerChar_component_fixedPoints_ne_zero_iff
    (SubgroupClassSpace.mk_eq_mk_iff.2 ⟨g, hg.symm⟩) hχ

end TomDieck
