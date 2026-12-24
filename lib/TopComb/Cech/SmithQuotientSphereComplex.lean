module

public import TopComb.Cech.SmithQuotientSphereAlgebra
public import TopComb.Smith.QuotientSphere
public import TopComb.Smith.FreeActions

/-!
# The integral homology of the orbit complex of a sphere

Exercise III.3 of Bredon, *Introduction to Compact Transformation Groups* (p. 167), integral part:
let `G` be cyclic of prime order `p`, acting regularly on a finite-dimensional complex `K` which is
an integral homology `n`-sphere. By Theorem III.5.1 the fixed complex `K^G` is a mod `p` homology
`r`-sphere, `−1 ≤ r ≤ n`, and `n − r` is even if `p` is odd. The mod `p` homology of `K/G` is known
(`TopComb/Smith/QuotientSphere.lean`), and the coefficient sequence `0 → ℤ → ℤ → ℤ_p → 0` together
with the transfer determines `H_i(K/G; ℤ)`
(`TopComb/Cech/SmithQuotientSphereAlgebra.lean`).

* `Smith.IsFixedSphere p G K s`: `K^G` is a mod `p` homology sphere of dimension `s − 1`, where the
  empty complex is the sphere of dimension `−1`.
* `Smith.rankENat_quotient_homology_of_isFixedSphere`: the ranks of `H_i(K/G; 𝔽_p)`.
* `Smith.isMixedGroup_quotient_homology`: the groups `H_i(K/G; ℤ)`.
* `Smith.odd_iff_forall_homologyMap_eq_id`: for `p = 2`, `n − r` is even if and only if `G` acts
  trivially on `H_n(K; ℤ)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex TauCeti AbstractSimplicialComplex

namespace TopComb.Smith

universe u

section Card

variable {p : ℕ} [Fact p.Prime]

/-- A vector space over `𝔽_p` of rank `k` has `pᵏ` elements. -/
theorem card_eq_pow_of_rankENat {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {k : ℕ}
    (h : rankENat (ZMod p) V = k) : Nat.card V = p ^ k := by
  have hfd : FiniteDimensional (ZMod p) V := finiteDimensional_of_rankENat_lt_top (by
    rw [h]; exact ENat.natCast_lt_top _)
  rw [rankENat_eq_finrank, Nat.cast_inj] at h
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := V), Nat.card_zmod, h]

end Card

section FixedSphere

variable (p : ℕ) {ι : Type u} [LinearOrder ι] (G : Type*) [Group G] [MulAction G ι]
  (K : AbstractSimplicialComplex ι) [K.IsSimplicialAction G]

/-- **`K^G` is a mod `p` homology sphere of dimension `s − 1`**; for `s = 0` this means that `K^G`
is empty. -/
def IsFixedSphere (s : ℕ) : Prop :=
  (s = 0 ∧ IsEmpty (MulAction.fixedPoints G ι)) ∨
    ∃ r, s = r + 1 ∧ IsModHomologySphere p (fixedComplex G K) r

end FixedSphere

section Quotient

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {G : Type*} [Group G]
  [MulAction G ι] [IsRegularAction K G] [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [IsOrbitOrder G ι] {p : ℕ} [Fact p.Prime] {g : G}
  (hS : SmithHypotheses K p g) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ}

include hS hK in
/-- **The orbit complex of a sphere with a fixed sphere of the same dimension**: if `K` and `K^G`
are mod `p` homology `n`-spheres, then `K/G` has the mod `p` homology of an `n`-sphere. The special
homology groups `H^σ_i(K) ≅ H_i(K/G, K^G)` vanish. -/
theorem rankENat_quotient_homology_of_sphere_top (hsph : IsModHomologySphere p K n)
    (hfix : IsModHomologySphere p (fixedComplex G K) n) (i : ℕ) :
    rankENat (ZMod p) ((relChainComplex (K.quotient G) ⊥ (ZMod p)).homology i) =
      (Cech.sphereBetti n i : ℕ) := by
  have hLK : (⊥ : PreAbstractSimplicialComplex ι) ≤ K.toPreAbstractSimplicialComplex :=
    fun _ h => h.elim
  have hp := (Fact.out : p.Prime).two_le
  have hex := quotientTripleShortComplex_shortExact (K := K) (L := ⊥) (G := G) hLK (ZMod p)
  have hσ0 : ∀ m, Subsingleton ((relChainComplex (K.quotient G)
      (preQuotient G (fixedSupSubcomplex G K ⊥)) (ZMod p)).homology m) := fun m => by
    have h : Subsingleton (smithHomology K ⊥ p g (p - 1) m) := by
      rcases Nat.lt_or_ge n m with h | h
      · exact subsingleton_smithHomology_sphere_of_lt hS hK hsph (by omega) le_rfl h
      · exact subsingleton_smithHomology_sphere_of_le hS hK hsph hfix le_rfl (by omega) le_rfl h
    exact (smithHomologySigmaIso hLK hS m).toLinearEquiv.toEquiv.symm.subsingleton
  have hinj := injective_of_exact_of_subsingleton (shortExact_exact_homologyMap₁ hex i)
    (hσ0 (i + 1))
  have hsurj := surjective_of_exact_of_subsingleton (shortExact_exact_homologyMap₂ hex i) (hσ0 i)
  have h1 := rankENat_congr (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩)
  have h2 : rankENat (ZMod p) ((relChainComplex (fixedComplex G K) (preFixedComplex G ⊥)
      (ZMod p)).homology i) = (Cech.sphereBetti n i : ℕ) := by
    rw [preFixedComplex_bot]
    exact hfix i
  have h3 := h1.symm.trans h2
  have h4 : rankENat (ZMod p) ((relChainComplex (K.quotient G) (preQuotient G ⊥)
      (ZMod p)).homology i) = (Cech.sphereBetti n i : ℕ) := h3
  rwa [preQuotient_bot] at h4

include hS hK in
/-- **The mod `p` homology of the orbit complex of a sphere** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise III.3, p. 167), for a fixed sphere of dimension `s − 1 ≤ n`. -/
theorem rankENat_quotient_homology_of_isFixedSphere (hsph : IsModHomologySphere p K n) {s : ℕ}
    (hs : s ≤ n + 1) (hfix : IsFixedSphere p G K s) (i : ℕ) :
    rankENat (ZMod p) ((relChainComplex (K.quotient G) ⊥ (ZMod p)).homology i) =
      (Cech.quotientSphereBetti n s i : ℕ) := by
  rcases hfix with ⟨rfl, hF⟩ | ⟨r, rfl, hF⟩
  · rw [rankENat_quotient_homology_of_isEmpty hS hK hsph, Cech.quotientSphereBetti]
    by_cases h0 : i = 0
    · subst h0
      simp
    · by_cases hi : i ≤ n
      · rw [ite_eq_left hi, ite_eq_right h0, ite_eq_left ⟨by omega, hi⟩, ite_eq_right (by omega)]
        rfl
      · rw [ite_eq_right hi, ite_eq_right h0, ite_eq_right (by omega), ite_eq_right (by omega)]
        rfl
  · rcases Nat.lt_or_ge r n with hr | hr
    · rw [rankENat_quotient_homology_of_sphere hS hK hsph hF hr, Cech.quotientSphereBetti]
      by_cases h0 : i = 0
      · rw [ite_eq_left (Or.inl h0), ite_eq_left h0, ite_eq_right (by omega),
          ite_eq_right (by omega)]
        rfl
      · by_cases hi : r + 2 ≤ i ∧ i ≤ n
        · rw [ite_eq_left (Or.inr hi), ite_eq_right h0, ite_eq_left (by omega),
            ite_eq_right (by omega)]
          rfl
        · rw [ite_eq_right (by omega), ite_eq_right h0, ite_eq_right (by omega),
            ite_eq_right (by omega)]
          rfl
    · obtain rfl : r = n := by omega
      rw [rankENat_quotient_homology_of_sphere_top hS hK hsph hF, Cech.quotientSphereBetti,
        Cech.sphereBetti, ite_eq_right (c := r + 1 + 1 ≤ i ∧ i ≤ r) (by omega)]
      simp

end Quotient

section Sequence

variable {κ : Type u} [LinearOrder κ] (K : AbstractSimplicialComplex κ)
  (L : PreAbstractSimplicialComplex κ) (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem homologyMap_coefficient_f_apply (i : ℕ) (x : (relChainComplex K L ℤ).homology i) :
    (homologyMap (coefficientShortComplex K L p).f i).hom x = p • x := by
  have hmap : homologyMap (p • 𝟙 (relChainComplex K L ℤ)) i = p • 𝟙 _ := by
    change (homologyFunctor _ _ i).map (p • 𝟙 _) = _
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rfl
  change (homologyMap (p • 𝟙 (relChainComplex K L ℤ)) i).hom x = _
  rw [hmap]
  rfl

/-- **Reduction mod `p`** `H_i(K, L; ℤ) → H_i(K, L; ℤ_p)`, a homomorphism of abelian groups. -/
def homologyReduction (i : ℕ) :
    (relChainComplex K L ℤ).homology i →+ (modPChainComplex K L p).homology i :=
  (homologyMap (coefficientShortComplex K L p).g i).hom.toAddMonoidHom

/-- **The Bockstein map** `H_{i+1}(K, L; ℤ_p) → H_i(K, L; ℤ)`. -/
def homologyBockstein (i : ℕ) :
    (modPChainComplex K L p).homology (i + 1) →+ (relChainComplex K L ℤ).homology i :=
  ((coefficientShortComplex_shortExact (K := K) (L := L) p).δ (i + 1) i rfl).hom.toAddMonoidHom

/-- The coefficient sequence at `H_i(K, L; ℤ)`, the target of the multiplication by `p`. -/
theorem homologyReduction_eq_zero_iff (i : ℕ) (x : (relChainComplex K L ℤ).homology i) :
    homologyReduction K L p i x = 0 ↔ ∃ y, p • y = x := by
  have h := shortExact_exact_homologyMap₂ (coefficientShortComplex_shortExact (K := K) (L := L) p) i
  refine (h x).trans ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, (homologyMap_coefficient_f_apply K L p i y).symm.trans hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, (homologyMap_coefficient_f_apply K L p i y).trans hy⟩

/-- The coefficient sequence at `H_{i+1}(K, L; ℤ_p)`. -/
theorem homologyBockstein_eq_zero_iff (i : ℕ) (y : (modPChainComplex K L p).homology (i + 1)) :
    homologyBockstein K L p i y = 0 ↔ ∃ x, homologyReduction K L p (i + 1) x = y :=
  shortExact_exact_homologyMap₃ (coefficientShortComplex_shortExact (K := K) (L := L) p) i y

/-- The coefficient sequence at `H_i(K, L; ℤ)`, the source of the multiplication by `p`. -/
theorem nsmul_eq_zero_iff_exists_homologyBockstein (i : ℕ)
    (x : (relChainComplex K L ℤ).homology i) :
    p • x = 0 ↔ ∃ y, homologyBockstein K L p i y = x := by
  rw [← homologyMap_coefficient_f_apply]
  exact shortExact_exact_homologyMap₁ (coefficientShortComplex_shortExact (K := K) (L := L) p) i x

theorem surjective_homologyReduction_zero : Function.Surjective (homologyReduction K L p 0) :=
  surjective_homologyMap_zero _ (reduction_surjective (K := K) (L := L) p 0)

theorem card_modP_homology {i k : ℕ}
    (h : rankENat (ZMod p) ((relChainComplex K L (ZMod p)).homology i) = k) :
    Nat.card ((modPChainComplex K L p).homology i) = p ^ k := by
  rw [← card_eq_pow_of_rankENat h]
  exact Nat.card_congr (modPHomologyIso (K := K) (L := L) p i).toLinearEquiv.toEquiv

/-- If `p x = 0` and `q` is coprime to `p`, then `x` is divisible by `q`. -/
theorem _root_.TopComb.exists_nsmul_eq_of_coprime {A : Type*} [AddCommGroup A] {p q : ℕ}
    (h : p.Coprime q) {x : A} (hx : p • x = 0) : ∃ y, q • y = x := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 h
  refine ⟨b • x, ?_⟩
  have hx' : (p : ℤ) • x = 0 := (natCast_zsmul x p).trans hx
  calc q • b • x = (b * q : ℤ) • x := by rw [mul_comm, mul_smul, natCast_zsmul]
    _ = (a * p + b * q : ℤ) • x := by rw [add_smul, mul_smul a, hx', smul_zero, zero_add]
    _ = x := by rw [hab, one_smul]

omit [Fact p.Prime] in
/-- **`H_0(K; ℤ)` is not killed by a prime** for a complex `K` with a vertex: otherwise reduction
mod another prime would be zero on it. -/
theorem exists_nsmul_ne_zero (hp : p.Prime) (v : κ) :
    ∃ x : (relChainComplex K ⊥ ℤ).homology 0, p • x ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨q, hq, hqp⟩ : ∃ q : ℕ, q.Prime ∧ q ≠ p := by
    by_cases h2 : p = 2
    · exact ⟨3, Nat.prime_three, by omega⟩
    · exact ⟨2, Nat.prime_two, Ne.symm h2⟩
  have : Fact q.Prime := ⟨hq⟩
  have hsub : Subsingleton ((modPChainComplex K ⊥ q).homology 0) := by
    suffices h0 : ∀ y : (modPChainComplex K ⊥ q).homology 0, y = 0 from
      ⟨fun x y => (h0 x).trans (h0 y).symm⟩
    intro y
    obtain ⟨x, rfl⟩ := surjective_homologyReduction_zero K ⊥ q y
    refine (homologyReduction_eq_zero_iff K ⊥ q 0 x).2 ?_
    exact exists_nsmul_eq_of_coprime ((Nat.coprime_primes hp hq).2 (Ne.symm hqp)) (h x)
  have hsub' : Subsingleton ((relChainComplex K ⊥ (ZMod q)).homology 0) :=
    (modPHomologyIso (K := K) (L := ⊥) q 0).toLinearEquiv.toEquiv.symm.subsingleton
  have h1 := one_le_rankENat_homology_zero (K := K) (k := ZMod q) v
  rw [rankENat_eq_zero (A := (relChainComplex K ⊥ (ZMod q)).homology 0)] at h1
  exact absurd h1 (by simp)

end Sequence

section Integral

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {G : Type*} [Group G]
  [Fintype G] [MulAction G ι] [IsRegularAction K G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι]

omit [LinearOrder ι] in
theorem bot_le_complex : (⊥ : PreAbstractSimplicialComplex ι) ≤ K.toPreAbstractSimplicialComplex :=
  fun _ h => h.elim

variable (K G) in
/-- **The transfer** `H_i(K/G; ℤ) → H_i(K; ℤ)`. -/
def intTransfer (i : ℕ) :
    (relChainComplex (K.quotient G) (preQuotient G ⊥) ℤ).homology i →+
      (relChainComplex K ⊥ ℤ).homology i :=
  (transfer G (bot_le_complex (K := K)) ℤ i).hom.toAddMonoidHom

variable (K G) in
/-- **The projection** `H_i(K; ℤ) → H_i(K/G; ℤ)`. -/
def intProjection (i : ℕ) :
    (relChainComplex K ⊥ ℤ).homology i →+
      (relChainComplex (K.quotient G) (preQuotient G ⊥) ℤ).homology i :=
  (homologyMap (quotientChainComplexMap (K := K) (L := ⊥) (G := G) ℤ) i).hom.toAddMonoidHom

theorem intProjection_intTransfer (i : ℕ)
    (x : (relChainComplex (K.quotient G) (preQuotient G ⊥) ℤ).homology i) :
    intProjection K G i (intTransfer K G i x) = Fintype.card G • x :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (transfer_comp_quotientHomologyMap (G := G) (bot_le_complex (K := K)) ℤ i)) x

theorem homologyMap_smul_intTransfer (i : ℕ) (g : G)
    (x : (relChainComplex (K.quotient G) (preQuotient G ⊥) ℤ).homology i) :
    (homologyMap (relChainComplexSmul (K := K) (L := ⊥) ℤ g) i).hom (intTransfer K G i x) =
      intTransfer K G i x :=
  transfer_mem_invariants (G := G) (bot_le_complex (K := K)) ℤ x g

theorem intTransfer_intProjection (i : ℕ)
    (h : ∀ g : G, homologyMap (relChainComplexSmul (K := K) (L := ⊥) ℤ g) i = 𝟙 _)
    (x : (relChainComplex K ⊥ ℤ).homology i) :
    intTransfer K G i (intProjection K G i x) = Fintype.card G • x :=
  transfer_quotientHomologyMap_of_mem_invariants (G := G) (bot_le_complex (K := K)) ℤ fun g => by
    rw [homologyRep_apply, h g]
    rfl

variable {p : ℕ} [Fact p.Prime] {g : G} (hS : SmithHypotheses K p g)
  (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ}

omit [Fintype G] [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] in
include hS hK in
/-- **The fixed complex of an integral homology sphere** is a mod `p` homology sphere of some
dimension `s − 1 ≤ n`, with `n − (s − 1)` even if `p` is odd (Theorem III.5.1). -/
theorem exists_isFixedSphere (hsph : IsModHomologySphere p K n) :
    ∃ s ≤ n + 1, IsFixedSphere p G K s ∧ (p ≠ 2 → Odd (n + s)) := by
  rcases prime_fixed_isModHomologySphere hS hK hsph with ⟨hF, hn⟩ | ⟨r, hr, hF, hn⟩
  · exact ⟨0, by omega, Or.inl ⟨rfl, hF⟩, fun hp => by simpa using hn hp⟩
  · refine ⟨r + 1, by omega, Or.inr ⟨r, rfl, hF⟩, fun hp => ?_⟩
    obtain ⟨k, hk⟩ := hn hp
    exact ⟨r + k, by omega⟩

include hS hK in
/-- **Exercise III.3, integral part** (Bredon, *Introduction to Compact Transformation Groups*,
p. 167): let `G` of prime order `p` act regularly on a finite-dimensional integral homology
`n`-sphere `K` with `K^G` a mod `p` homology sphere of dimension `r = s − 1 ≤ n`. Then `H_i(K/G; ℤ)`
is `(ℤ/p)ᵗ × ℤᶜ`, where `t = 1` for `i = r + 2, r + 4, …` below `n` and `t = 0` otherwise, and `c`
counts `1` for `i = 0`, and `1` for `i = n` if `n − r` is even. -/
theorem isMixedGroup_quotient_homology (hsph : IsIntHomologySphere K n) {s : ℕ} (hs : s ≤ n + 1)
    (hfix : IsFixedSphere p G K s) (i : ℕ) :
    Cech.IsMixedGroup p ((relChainComplex (K.quotient G) ⊥ ℤ).homology i)
      (Cech.quotientSphereTorsion n s i) (Cech.quotientSphereFree n s i) := by
  have hG : Fintype.card G = p := by rw [← Nat.card_eq_fintype_card, hS.card_eq]
  have hmod := hsph.isModHomologySphere p
  have : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h1 := subsingleton_homology_of_isEmpty (K := K) (k := ZMod p) ⊥ 0
    have h2 := hmod 0
    rw [rankENat_eq_zero (A := (relChainComplex K ⊥ (ZMod p)).homology 0), ite_eq_left rfl] at h2
    exact absurd h2.symm (by positivity)
  obtain ⟨v⟩ := this
  have hne : ∃ x : (relChainComplex (K.quotient G) (preQuotient G ⊥) ℤ).homology 0,
      p • x ≠ 0 := by
    rw [preQuotient_bot]
    exact exists_nsmul_ne_zero (K.quotient G) p Fact.out (orbitQuotMk G v)
  have hB : ∀ i, rankENat (ZMod p) ((relChainComplex (K.quotient G) (preQuotient G ⊥)
      (ZMod p)).homology i) = (Cech.quotientSphereBetti n s i : ℕ) := by
    rw [preQuotient_bot]
    exact rankENat_quotient_homology_of_isFixedSphere hS hK hmod hs hfix
  have key := Cech.isMixedGroup_of_homology_sequence (p := p) (n := n) (s := s) hs
    (homologyReduction (K.quotient G) (preQuotient G ⊥) p)
    (homologyBockstein (K.quotient G) (preQuotient G ⊥) p)
    (homologyReduction_eq_zero_iff _ _ p) (homologyBockstein_eq_zero_iff _ _ p)
    (nsmul_eq_zero_iff_exists_homologyBockstein _ _ p) (surjective_homologyReduction_zero _ _ p)
    (fun i => card_modP_homology _ _ p (hB i))
    (fun i => (hsph i).map LinearEquiv.toAddEquiv) (intTransfer K G) (intProjection K G)
    (fun i x => by rw [intProjection_intTransfer, hG]) hne i
  rwa [preQuotient_bot] at key

include hS hK in
/-- **Exercise III.3, parity** (Bredon, *Introduction to Compact Transformation Groups*, p. 167):
let `G` of prime order `p` act regularly on a finite-dimensional integral homology `n`-sphere `K`
with `K^G` a mod `p` homology sphere of dimension `r = s − 1 ≤ n`. Then `n − r` is even if and only
if `G` acts trivially on `H_n(K; ℤ)`. -/
theorem odd_iff_forall_homologyMap_eq_id (hsph : IsIntHomologySphere K n) {s : ℕ}
    (hs : s ≤ n + 1) (hfix : IsFixedSphere p G K s) :
    Odd (n + s) ↔ ∀ g : G, homologyMap (relChainComplexSmul (K := K) (L := ⊥) ℤ g) n = 𝟙 _ := by
  have hG : Fintype.card G = p := by rw [← Nat.card_eq_fintype_card, hS.card_eq]
  have hA : Cech.IsMixedGroup p
      ((relChainComplex (K.quotient G) (preQuotient G ⊥) ℤ).homology n)
      (Cech.quotientSphereTorsion n s n) (Cech.quotientSphereFree n s n) := by
    rw [preQuotient_bot]
    exact isMixedGroup_quotient_homology hS hK hsph hs hfix n
  obtain ⟨e⟩ := (hsph n).map LinearEquiv.toAddEquiv
  have e' : (relChainComplex K ⊥ ℤ).homology n ≃+ (Fin (Cech.sphereBetti n n) → ℤ) := e
  rw [Cech.odd_iff_quotientSphereFree_eq]
  constructor
  · intro h g
    rw [h] at hA
    ext x
    exact Cech.eq_self_of_comp_transfer_eq hA e' (intTransfer K G n) (intProjection K G n)
      (fun x => by rw [intProjection_intTransfer, hG])
      (homologyMap (relChainComplexSmul (K := K) (L := ⊥) ℤ g) n).hom.toAddMonoidHom
      (homologyMap_smul_intTransfer n g) x
  · intro h
    have h1 := Cech.le_of_transfer_comp_eq hA e' (intTransfer K G n) (intProjection K G n)
      (fun x => by rw [intTransfer_intProjection n h, hG])
    refine le_antisymm ?_ h1
    rw [Cech.quotientSphereFree, Cech.sphereBetti, ite_eq_left (c := n = n) rfl]
    split_ifs <;> omega

end Integral

end TopComb.Smith
