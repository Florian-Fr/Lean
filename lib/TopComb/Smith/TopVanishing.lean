module

public import TopComb.Smith.QuotientVanishing
public import TopComb.Smith.CohomologyRank
public import TauCeti.Algebra.Homology.LinearYoneda
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Int.Basic

@[expose] public section

/-!
# Vanishing of homology above a degree passes to orbit complexes

Bredon, *Introduction to Compact Transformation Groups*, Exercise III.9 (p. 168), in the form
used by Blagojević, Frick, Haase and Ziegler (arXiv:1502.02975, Lemma 6.4): if a finite group `G`
acts regularly on a finite-dimensional simplicial complex `K`, `L` is an invariant subcomplex and
`H_i(K, L; 𝔽_p) = 0` for all `i ≥ m`, then `H_i(K/G, L/G; 𝔽_p) = 0` for all `i ≥ m`. This is the
counterpart, for vanishing above a degree, of Theorem III.5.5 (`Smith.QuotientVanishing`), and
needs no hypothesis on fixed points.

* For `G` of prime order (`Smith.quotient_subsingleton_homology_ge_of_card_eq_prime`): Floyd's
  inequality III.4.1 for `ρ = σ` gives `H^σ_i(K, L) = 0` and `H_i(K^G, L^G) = 0` for `i ≥ m`;
  then `H_i(K*, K^G ∪ L*) = 0` by (3.4), and the sequence of the triple `(K*, K^G ∪ L*, L*)` gives
  the claim.
* For `p`-groups (`Smith.quotient_subsingleton_homology_ge_of_isPGroup`), by induction on `|G|`
  with a normal subgroup `Z` of order `p` and `K/G ≅ (K/Z)/(G/Z)`.
* For finite groups (`Smith.quotient_subsingleton_homology_ge`), through a Sylow `p`-subgroup and
  (2.6).

**Integral cohomology** (`Smith.quotient_subsingleton_cohomology_int_gt`, Lemma 6.4 of
arXiv:1502.02975): for a finite complex, `H^i(K, L; ℤ) = 0` for `i > n` implies
`H^i(K/G, L/G; ℤ) = 0` for `i > n`. The passage between integral cohomology and mod `p` homology
uses the coefficient sequence of `Hom(C(K, L; ℤ), −)` for `0 → ℤ → ℤ → ℤ/p → 0` (TauCeti's
`ChainComplex.shortExact_map_linearYonedaObjFunctor`), the identification of
`Hom_ℤ(C(K, L; ℤ), ℤ/p)` with `Hom_{𝔽_p}(C(K, L; 𝔽_p), 𝔽_p)` through reduction mod `p`
(`Smith.subsingleton_relCohomology_modP_iff`), `rk H^i = rk H_i` over `𝔽_p`, and the fact that a
finitely generated abelian group that is divisible by every prime is zero (Nakayama's lemma,
`Smith.subsingleton_of_finite_of_surjective_smul`).
-/

noncomputable section

open Finset Finsupp CategoryTheory CategoryTheory.Limits TauCeti AbstractSimplicialComplex

namespace TopComb.Smith

universe u v

section PrimeOrder

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G] [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [IsOrbitOrder G ι] (hLK : L ≤ K.toPreAbstractSimplicialComplex)

include hLK in
/-- **Vanishing above `m` passes to the orbit complex, `G` of prime order `p`**, with
coefficients `𝔽_p`. -/
theorem quotient_subsingleton_homology_ge_of_card_eq_prime [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) (m : ℕ)
    (hKL : ∀ i, m ≤ i → Subsingleton ((relChainComplex K L (ZMod p)).homology i)) :
    ∀ i, m ≤ i → Subsingleton
      ((relChainComplex (K.quotient G) (preQuotient G L) (ZMod p)).homology i) := by
  have : Fact (Nat.card G).Prime := hG ▸ inferInstance
  obtain ⟨g, hg⟩ := (isCyclic_of_prime_card (p := Nat.card G) rfl).exists_generator
  have hS : SmithHypotheses K p g := SmithHypotheses.of_isRegularAction hG hg
  have hp2 := (Fact.out : p.Prime).two_le
  intro i hi
  have h := floyd_rank_inequality (L := L) hS hK (i := p - 1) (by omega) le_rfl i
  have hzero : ∑' j : Set.Ici i, rankENat (ZMod p) (relHomology K L p j) = 0 := by
    refine tsum_eq_zero_iff.mpr fun j => ?_
    have := hKL j (hi.trans j.2)
    exact rankENat_eq_zero
  rw [hzero, nonpos_iff_eq_zero, add_eq_zero] at h
  obtain ⟨hσ, hfix⟩ := h
  have hfixi : rankENat (ZMod p) (fixedHomology K L p G i) = 0 :=
    tsum_eq_zero_iff.mp hfix ⟨i, Set.mem_Ici.mpr le_rfl⟩
  have hrel : IsZero ((relChainComplex (K.quotient G)
      (preQuotient G (fixedSupSubcomplex G K L)) (ZMod p)).homology i) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    have := subsingleton_of_rankENat_eq_zero hσ
    exact (smithHomologySigmaIso hLK hS i).symm.toLinearEquiv.toEquiv.subsingleton
  have hF : IsZero ((relChainComplex (fixedComplex G K) (preFixedComplex G L)
      (ZMod p)).homology i) := by
    have := subsingleton_of_rankENat_eq_zero hfixi
    exact ModuleCat.isZero_of_subsingleton _
  have hex := (quotientTripleShortComplex_shortExact (K := K) (L := L) (G := G) hLK
    (ZMod p)).homology_exact₂ i
  exact ModuleCat.isZero_iff_subsingleton.mp
    (hex.isZero_X₂ (hF.eq_of_src _ _) (hrel.eq_of_tgt _ _))

end PrimeOrder

section PGroup

/-- **Vanishing above `m` passes to the orbit complex of a `p`-group**, with coefficients
`𝔽_p`, for any vertex orders: by induction on `|P|`, with a normal subgroup `Z` of order `p` and
`K/P ≅ (K/Z)/(P/Z)`. -/
theorem quotient_subsingleton_homology_ge_of_isPGroup {p : ℕ} [Fact p.Prime] (c : ℕ) :
    ∀ {P : Type*} [Group P] [Finite P], Nat.card P = c → IsPGroup p P →
    ∀ {ι : Type u} [LinearOrder ι] [MulAction P ι] (K : AbstractSimplicialComplex ι)
      [IsRegularAction K P] (L : PreAbstractSimplicialComplex ι) [IsInvariant L P],
      L ≤ K.toPreAbstractSimplicialComplex →
      ∀ [LinearOrder (MulAction.orbitRel.Quotient P ι)], (∃ N, ∀ s ∈ K, s.card ≤ N) →
      ∀ m : ℕ, (∀ i, m ≤ i → Subsingleton ((relChainComplex K L (ZMod p)).homology i)) →
      ∀ i, m ≤ i → Subsingleton
        ((relChainComplex (K.quotient P) (preQuotient P L) (ZMod p)).homology i) := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro P _ _ hc hP ι oι _ K _ L _ hLK oQ hK m hKL i hi
  rcases subsingleton_or_nontrivial P with hsub | hnt
  · exact subsingleton_homology_of_iso (relChainComplexIsoOfEquiv (ZMod p) (K.quotient P)
      (preQuotient P L) K L (trivialOrbitEquiv (G := P)) mem_quotient_trivial_iff
      (mem_preQuotient_trivial_iff L)).symm i (hKL i hi)
  obtain ⟨Z, hZn, hZp⟩ := exists_normal_subgroup_card_eq_prime hP
  let o₁ : LinearOrder ι := orbitLinearOrder Z ι
  let oZ : LinearOrder (MulAction.orbitRel.Quotient Z ι) := orbitQuotientLinearOrder Z ι
  have : @IsOrbitOrder Z ι _ _ o₁ oZ := isOrbitOrder_orbitLinearOrder Z ι
  let oPZ : LinearOrder (MulAction.orbitRel.Quotient (P ⧸ Z) (MulAction.orbitRel.Quotient Z ι)) :=
    orbitQuotientLinearOrder _ _
  -- the step for `Z`
  have hKL₁ : ∀ j, m ≤ j → Subsingleton ((@relChainComplex ι K L o₁ (ZMod p) _).homology j) :=
    fun j hj => subsingleton_homology_order_switch oι o₁ K L j (hKL j hj)
  have hLK₁ : L ≤ K.toPreAbstractSimplicialComplex := hLK
  have hZ := @quotient_subsingleton_homology_ge_of_card_eq_prime ι o₁ K L Z _ _ _ _ oZ this
    hLK₁ _ p _ hZp hK m hKL₁
  -- the induction hypothesis for `P/Z` acting on `(K/Z, L/Z)`
  have hcard : Nat.card (P ⧸ Z) < c := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
    rw [hZp, ← hc] at *
    have hpos : 0 < Nat.card (P ⧸ Z) := Nat.card_pos
    have := (Fact.out : p.Prime).one_lt
    nlinarith
  have hLK' : preQuotient Z L ≤ (K.quotient Z).toPreAbstractSimplicialComplex := by
    rw [← preQuotient_self]
    exact preQuotient_mono hLK
  obtain ⟨N, hN⟩ := hK
  have hPZ := @ih _ hcard (P ⧸ Z) _ _ rfl (hP.to_quotient Z) _ oZ _ (K.quotient Z)
    (isRegularAction_quotient Z) (preQuotient Z L) (isInvariant_preQuotient Z L) hLK' oPZ
    ⟨N, card_le_of_mem_quotient hN⟩ m hZ i hi
  exact subsingleton_homology_of_iso (relChainComplexQuotientQuotientIsoRel Z (ZMod p) K L) i hPZ

end PGroup

section FiniteGroup

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [Fintype G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G] [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [IsOrbitOrder G ι] (hLK : L ≤ K.toPreAbstractSimplicialComplex)

include hLK in
/-- **Vanishing above `m` passes to the orbit complex** (Bredon, Exercise III.9, mod `p`): if `G`
is finite, `K` finite-dimensional and `H_i(K, L; 𝔽_p) = 0` for `i ≥ m`, then
`H_i(K/G, L/G; 𝔽_p) = 0` for `i ≥ m`. -/
theorem quotient_subsingleton_homology_ge (p : ℕ) [Fact p.Prime]
    (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) (m : ℕ)
    (hKL : ∀ i, m ≤ i → Subsingleton ((relChainComplex K L (ZMod p)).homology i)) :
    ∀ i, m ≤ i → Subsingleton
      ((relChainComplex (K.quotient G) (preQuotient G L) (ZMod p)).homology i) := by
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  let _ := orbitQuotientLinearOrder (P : Subgroup G) ι
  have hP := quotient_subsingleton_homology_ge_of_isPGroup (Nat.card P) rfl P.isPGroup K L hLK
    hK m hKL
  have hunit : IsUnit ((P : Subgroup G).index : ZMod p) := by
    rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
    exact P.not_dvd_index
  exact fun i hi => quotient_subsingleton_homology_of_subgroup hLK (P : Subgroup G) hunit i
    (hP i hi)

end FiniteGroup

section Divisible

/-- A finitely generated abelian group in which multiplication by every prime is onto is zero. -/
theorem subsingleton_of_finite_of_surjective_smul {M : Type*} [AddCommGroup M] [Module ℤ M]
    [Module.Finite ℤ M] (h : ∀ p : ℕ, p.Prime → Function.Surjective fun x : M => p • x) :
    Subsingleton M := by
  obtain rfl : ‹Module ℤ M› = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  -- for every prime `p`, some `r ≡ 1 mod p` kills `M` (Nakayama)
  have hr : ∀ p : ℕ, p.Prime → ∃ r : ℤ, r - 1 ∈ Ideal.span {(p : ℤ)} ∧ ∀ x : M, r • x = 0 := by
    intro p hp
    have hle : (⊤ : Submodule ℤ M) ≤ Ideal.span {(p : ℤ)} • ⊤ := by
      intro x _
      obtain ⟨y, rfl⟩ := h p hp x
      change p • y ∈ _
      rw [← Nat.cast_smul_eq_nsmul ℤ p y]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
    obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      (Ideal.span {(p : ℤ)}) ⊤ (Module.Finite.fg_top) hle
    exact ⟨r, hr1, fun x => hr x trivial⟩
  refine ⟨fun x y => ?_⟩
  suffices hz : ∀ z : M, z = 0 by rw [hz x, hz y]
  intro z
  let J : Ideal ℤ := LinearMap.ker (LinearMap.toSpanSingleton ℤ M z)
  have hJ : ∀ r : ℤ, r ∈ J ↔ r • z = 0 := fun r => by
    simp [J, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
  obtain ⟨a, ha⟩ : ∃ a : ℤ, J = Ideal.span {a} :=
    ⟨Submodule.IsPrincipal.generator J, (Ideal.span_singleton_generator J).symm⟩
  have ha1 : a.natAbs = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqa⟩ := Int.exists_prime_and_dvd hne
    have hqn : (q.natAbs).Prime := Int.prime_iff_natAbs_prime.mp hq
    obtain ⟨r, hr1, hrz⟩ := hr _ hqn
    have hrJ : r ∈ J := (hJ r).mpr (hrz z)
    rw [ha, Ideal.mem_span_singleton] at hrJ
    rw [Ideal.mem_span_singleton] at hr1
    have hq1 : q ∣ r - 1 := (Int.dvd_natAbs.mpr (dvd_refl q)).trans hr1
    have hqr : q ∣ r := hqa.trans hrJ
    have : q ∣ 1 := by
      have := dvd_sub hqr hq1
      simpa using this
    exact hq.not_isUnit (isUnit_of_dvd_one this)
  have h1 : (1 : ℤ) ∈ J := by
    rw [ha, Ideal.mem_span_singleton]
    rcases Int.natAbs_eq_iff.mp ha1 with h | h <;> rw [h] <;> simp
  simpa using (hJ 1).mp h1

end Divisible

section IntegralCoefficients

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  (L : PreAbstractSimplicialComplex ι)

/-- The integers as a coefficient module in the universe of the chains of a complex on
`ι : Type u`. -/
abbrev intCoeff : ModuleCat.{u} ℤ :=
  ModuleCat.of ℤ (ULift.{u} ℤ)

/-- `ℤ/p` as an abelian group, in the universe of the chains. -/
abbrev modPCoeff (p : ℕ) : ModuleCat.{u} ℤ :=
  ModuleCat.of ℤ (ULift.{u} (ZMod p))

/-- Vanishing of `H^{n+1}(K, L; A)`, elementwise: every cocycle is a coboundary. -/
theorem subsingleton_relCohomology_succ_iff (R : Type v) [CommRing R]
    (A : ModuleCat.{max u v} R) (n : ℕ) :
    Subsingleton (relCohomology K L R A (n + 1)) ↔
      ∀ f : RelChain K L R (n + 1) →ₗ[R] A, f ∘ₗ RelChain.boundary R (n + 1) = 0 →
        ∃ g : RelChain K L R n →ₗ[R] A, g ∘ₗ RelChain.boundary R n = f := by
  rw [← ModuleCat.isZero_iff_subsingleton, ← HomologicalComplex.exactAt_iff_isZero_homology,
    ChainComplex.exactAt_linearYonedaObj_succ_iff]
  simp only [relChainComplex_d]
  constructor
  · intro H f hf
    obtain ⟨g, hg⟩ := H (ModuleCat.ofHom f)
      (ModuleCat.hom_ext (LinearMap.ext fun x => LinearMap.congr_fun hf x))
    exact ⟨g.hom, LinearMap.ext fun x => congrArg (fun φ => φ.hom x) hg⟩
  · intro H f hf
    obtain ⟨g, hg⟩ := H f.hom (LinearMap.ext fun x => congrArg (fun φ => φ.hom x) hf)
    exact ⟨ModuleCat.ofHom g, ModuleCat.hom_ext (LinearMap.ext fun x => LinearMap.congr_fun hg x)⟩

variable (p : ℕ) [Fact p.Prime]

/-- A `ℤ`-linear map `C_n(K, L; ℤ) → ℤ/p` as an `𝔽_p`-linear map on `C_n(K, L; 𝔽_p)`. -/
def modPLift {n : ℕ} (f : RelChain K L ℤ n →ₗ[ℤ] ULift.{u} (ZMod p)) :
    RelChain K L (ZMod p) n →ₗ[ZMod p] ULift.{u} (ZMod p) :=
  Finsupp.linearCombination (ZMod p) fun c => f (single c 1)

omit [LinearOrder ι] in
theorem modPLift_reduction {n : ℕ} (f : RelChain K L ℤ n →ₗ[ℤ] ULift.{u} (ZMod p))
    (x : RelChain K L ℤ n) : modPLift K L p f (reduction p n x) = f x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single c r =>
    rw [reduction_single, modPLift, Finsupp.linearCombination_single, Int.cast_smul_eq_zsmul,
      ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The `𝔽_p`-linear map of a `ℤ`-linear map on `C_n(K, L; 𝔽_p)`, composed with reduction. -/
def modPRestrict {n : ℕ} (f : RelChain K L (ZMod p) n →ₗ[ZMod p] ULift.{u} (ZMod p)) :
    RelChain K L ℤ n →ₗ[ℤ] ULift.{u} (ZMod p) where
  toFun x := f (reduction p n x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' z x := by
    simp only [RingHom.id_apply]
    rw [show reduction p n (z • x) = (z : ZMod p) • reduction p n x by ext c; simp, map_smul,
      Int.cast_smul_eq_zsmul]

/-- **`Hom_ℤ(C(K, L; ℤ), ℤ/p)` and `Hom_{𝔽_p}(C(K, L; 𝔽_p), 𝔽_p)` have the same cohomology**
(here: the same vanishing), through reduction mod `p`. -/
theorem subsingleton_relCohomology_modP_iff (n : ℕ) :
    Subsingleton (relCohomology K L ℤ (modPCoeff.{u} p) (n + 1)) ↔
      Subsingleton (relCohomology K L (ZMod p) (fieldCoeff.{0, u} (ZMod p)) (n + 1)) := by
  rw [subsingleton_relCohomology_succ_iff, subsingleton_relCohomology_succ_iff]
  constructor
  · intro H f hf
    obtain ⟨g, hg⟩ := H (modPRestrict K L p f) (by
      refine LinearMap.ext fun x => ?_
      change f (reduction p (n + 1) (RelChain.boundary ℤ (n + 1) x)) = 0
      rw [reduction_boundary]
      exact LinearMap.congr_fun hf _)
    refine ⟨modPLift K L p g, LinearMap.ext fun y => ?_⟩
    obtain ⟨x, rfl⟩ := reduction_surjective (K := K) (L := L) p (n + 1) y
    change modPLift K L p g (RelChain.boundary (ZMod p) n (reduction p (n + 1) x)) =
      f (reduction p (n + 1) x)
    rw [← reduction_boundary, modPLift_reduction]
    exact LinearMap.congr_fun hg x
  · intro H f hf
    obtain ⟨g, hg⟩ := H (modPLift K L p f) (by
      refine LinearMap.ext fun y => ?_
      obtain ⟨x, rfl⟩ := reduction_surjective (K := K) (L := L) p (n + 2) y
      change modPLift K L p f (RelChain.boundary (ZMod p) (n + 1) (reduction p (n + 2) x)) = 0
      rw [← reduction_boundary, modPLift_reduction]
      exact LinearMap.congr_fun hf x)
    refine ⟨modPRestrict K L p g, LinearMap.ext fun x => ?_⟩
    change g (reduction p n (RelChain.boundary ℤ n x)) = f x
    rw [reduction_boundary, ← modPLift_reduction K L p f]
    exact LinearMap.congr_fun hg _

/-- Reduction `ℤ → ℤ/p` of the coefficients. -/
def coeffReduction : ULift.{u} ℤ →ₗ[ℤ] ULift.{u} (ZMod p) where
  toFun x := ⟨(x.down : ZMod p)⟩
  map_add' x y := ULift.ext (by simp)
  map_smul' z x := ULift.ext (by simp)

/-- The coefficient sequence `0 → ℤ → ℤ → ℤ/p → 0`. -/
def coeffShortComplex : ShortComplex (ModuleCat.{u} ℤ) :=
  ShortComplex.mk (p • 𝟙 intCoeff.{u}) (ModuleCat.ofHom (coeffReduction.{u} p))
    (ModuleCat.hom_ext (LinearMap.ext fun x => ULift.ext (by
      change ((p • x).down : ZMod p) = 0
      simp)))

theorem coeffShortComplex_shortExact : (coeffShortComplex.{u} p).ShortExact := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hx' : ((x.down : ℤ) : ZMod p) = 0 := congrArg ULift.down hx
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hx'
    refine ⟨⟨y⟩, ULift.ext ?_⟩
    change p • y = x.down
    rw [hy, nsmul_eq_mul]
  · rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    have h : p • x.down = p • y.down := congrArg ULift.down hxy
    rw [nsmul_eq_mul, nsmul_eq_mul] at h
    exact ULift.ext (mul_left_cancel₀ hp h)
  · rw [ModuleCat.epi_iff_surjective]
    intro y
    exact ⟨⟨(y.down.val : ℤ)⟩, ULift.ext (by
      change (((y.down.val : ℤ)) : ZMod p) = y.down
      simp)⟩

instance projective_relChainComplex_X (R : Type v) [Ring R] (n : ℕ) :
    Projective ((relChainComplex K L R).X n) :=
  ModuleCat.projective_of_free (M := ModuleCat.of R (RelChain K L R n)) Finsupp.basisSingleOne

/-- The long exact sequence of `Hom(C(K, L; ℤ), −)` for `0 → ℤ → ℤ → ℤ/p → 0`. -/
theorem coeffCochain_shortExact :
    ((coeffShortComplex.{u} p).map
      ((relChainComplex K L ℤ).linearYonedaObjFunctor ℤ)).ShortExact :=
  (relChainComplex K L ℤ).shortExact_map_linearYonedaObjFunctor ℤ
    (coeffShortComplex_shortExact p)

/-- If `H^{n+1}(K, L; ℤ) = H^{n+2}(K, L; ℤ) = 0`, then `H^{n+1}(K, L; ℤ/p) = 0`. -/
theorem subsingleton_relCohomology_modPCoeff (n : ℕ)
    (h₁ : Subsingleton (relCohomology K L ℤ intCoeff.{u} (n + 1)))
    (h₂ : Subsingleton (relCohomology K L ℤ intCoeff.{u} (n + 2))) :
    Subsingleton (relCohomology K L ℤ (modPCoeff.{u} p) (n + 1)) := by
  have hex := (coeffCochain_shortExact K L p).homology_exact₃ (n + 1) (n + 2) rfl
  have hz₁ : IsZero ((((coeffShortComplex.{u} p).map
      ((relChainComplex K L ℤ).linearYonedaObjFunctor ℤ)).X₂).homology (n + 1)) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    exact h₁
  have hz₂ : IsZero ((((coeffShortComplex.{u} p).map
      ((relChainComplex K L ℤ).linearYonedaObjFunctor ℤ)).X₁).homology (n + 2)) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    exact h₂
  exact ModuleCat.isZero_iff_subsingleton.mp (hex.isZero_X₂ (hz₁.eq_of_src _ _) (hz₂.eq_of_tgt _ _))

/-- If `H^{n+1}(K, L; ℤ/p) = 0`, multiplication by `p` on `H^{n+1}(K, L; ℤ)` is onto. -/
theorem surjective_smul_relCohomology_int (n : ℕ)
    (h : Subsingleton (relCohomology K L ℤ (modPCoeff.{u} p) (n + 1))) :
    Function.Surjective fun x : relCohomology K L ℤ intCoeff.{u} (n + 1) => p • x := by
  have hS := coeffCochain_shortExact K L p
  have hz : IsZero ((((coeffShortComplex.{u} p).map
      ((relChainComplex K L ℤ).linearYonedaObjFunctor ℤ)).X₃).homology (n + 1)) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    exact h
  have hepi : Epi (HomologicalComplex.homologyMap ((coeffShortComplex.{u} p).map
      ((relChainComplex K L ℤ).linearYonedaObjFunctor ℤ)).f (n + 1)) :=
    (hS.homology_exact₂ (n + 1)).epi_f (hz.eq_of_tgt _ _)
  have hsurj := (ModuleCat.epi_iff_surjective _).mp hepi
  have hf : ((coeffShortComplex.{u} p).map
      ((relChainComplex K L ℤ).linearYonedaObjFunctor ℤ)).f = p • 𝟙 _ := by
    change ((relChainComplex K L ℤ).linearYonedaObjFunctor ℤ).map (p • 𝟙 intCoeff.{u}) = _
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rfl
  have hmap : HomologicalComplex.homologyMap
      (p • 𝟙 ((relChainComplex K L ℤ).linearYonedaObj ℤ intCoeff.{u})) (n + 1) = p • 𝟙 _ := by
    change (HomologicalComplex.homologyFunctor _ _ (n + 1)).map (p • 𝟙 _) = _
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rfl
  intro y
  obtain ⟨x, hx⟩ := hsurj y
  refine ⟨x, ?_⟩
  rw [← hx, hf]
  change _ = (HomologicalComplex.homologyMap
    (p • 𝟙 ((relChainComplex K L ℤ).linearYonedaObj ℤ intCoeff.{u})) (n + 1)).hom x
  rw [hmap]
  rfl

end IntegralCoefficients

section Finiteness

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  (L : PreAbstractSimplicialComplex ι)

/-- **The integral cohomology of a finite complex is finitely generated.** -/
theorem finite_relCohomology_int [Finite ι] (n : ℕ) :
    Module.Finite ℤ (relCohomology K L ℤ intCoeff.{u} n) := by
  classical
  have : Finite (RelCell K L n) := Finite.of_injective (fun c : RelCell K L n => c.cell.1.1)
    fun _ _ h => RelCell.cell_injective (RealizationCell.ext h)
  let X := relCochainComplex K L ℤ intCoeff.{u}
  have hX : Module.Finite ℤ (X.X n) := by
    change Module.Finite ℤ ((relChainComplex K L ℤ).X n ⟶ intCoeff.{u})
    have : Module.Free ℤ ((relChainComplex K L ℤ).X n) :=
      Module.Free.of_basis (Finsupp.basisSingleOne : Module.Basis (RelCell K L n) ℤ
        ((relChainComplex K L ℤ).X n))
    have : Module.Finite ℤ ((relChainComplex K L ℤ).X n) :=
      Module.Finite.of_basis (Finsupp.basisSingleOne : Module.Basis (RelCell K L n) ℤ
        ((relChainComplex K L ℤ).X n))
    have : Module.Finite ℤ intCoeff.{u} := Module.Finite.equiv ULift.moduleEquiv.symm
    have : Module.Finite ℤ ((relChainComplex K L ℤ).X n →ₗ[ℤ] intCoeff.{u}) := inferInstance
    exact Module.Finite.equiv (ModuleCat.homLinearEquiv (S := ℤ)).symm
  have hc : Module.Finite ℤ (X.cycles n) := Module.Finite.of_injective (X.iCycles n).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
  exact Module.Finite.of_surjective (X.homologyπ n).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

end Finiteness

section IntegralQuotient

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [Fintype G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G] [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [IsOrbitOrder G ι] (hLK : L ≤ K.toPreAbstractSimplicialComplex)

/-- On a finite complex, `H^i(K, L; ℤ) = 0` for all `i > n` gives `H_i(K, L; 𝔽_p) = 0` for all
`i > n`. -/
theorem subsingleton_homology_modP_of_int {κ : Type u} [LinearOrder κ]
    (K' : AbstractSimplicialComplex κ) (L' : PreAbstractSimplicialComplex κ) (p : ℕ)
    [Fact p.Prime] (n : ℕ)
    (h : ∀ i, n < i → Subsingleton (relCohomology K' L' ℤ intCoeff.{u} i)) :
    ∀ i, n < i → Subsingleton ((relChainComplex K' L' (ZMod p)).homology i) := by
  intro i hi
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have h₁ := subsingleton_relCohomology_modPCoeff K' L' p j (h (j + 1) hi) (h (j + 2) (by omega))
  have h₂ := (subsingleton_relCohomology_modP_iff K' L' p j).mp h₁
  have hr := rankENat_relCohomology (K := K') (L := L') (p := p) (j + 1)
  rw [rankENat_eq_zero] at hr
  exact subsingleton_of_rankENat_eq_zero hr.symm

/-- On a finite complex, `H_i(K, L; 𝔽_p) = 0` for all `i > n` and all primes `p` gives
`H^i(K, L; ℤ) = 0` for all `i > n`. -/
theorem subsingleton_cohomology_int_of_modP {κ : Type u} [LinearOrder κ] [Finite κ]
    (K' : AbstractSimplicialComplex κ) (L' : PreAbstractSimplicialComplex κ) (n : ℕ)
    (h : ∀ p : ℕ, p.Prime → ∀ i, n < i →
      Subsingleton ((relChainComplex K' L' (ZMod p)).homology i)) :
    ∀ i, n < i → Subsingleton (relCohomology K' L' ℤ intCoeff.{u} i) := by
  intro i hi
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have := finite_relCohomology_int K' L' (j + 1)
  refine subsingleton_of_finite_of_surjective_smul fun p hp => ?_
  have : Fact p.Prime := ⟨hp⟩
  have h₁ := h p hp (j + 1) hi
  have hr : rankENat (ZMod p) (relCohomology K' L' (ZMod p) (fieldCoeff.{0, u} (ZMod p))
      (j + 1)) = 0 := by
    rw [rankENat_relCohomology]
    exact rankENat_eq_zero
  have h₂ := (subsingleton_relCohomology_modP_iff K' L' p j).mpr
    (subsingleton_of_rankENat_eq_zero hr)
  exact surjective_smul_relCohomology_int K' L' p j h₂

include hLK in
/-- Bredon, Exercise III.9, integral form, for an orbit-compatible vertex order; see
`Smith.quotient_subsingleton_cohomology_int_gt` for any orders. -/
theorem quotient_subsingleton_cohomology_int_gt_of_isOrbitOrder [Finite ι] (n : ℕ)
    (h : ∀ i, n < i → Subsingleton (relCohomology K L ℤ intCoeff.{u} i)) :
    ∀ i, n < i → Subsingleton
      (relCohomology (K.quotient G) (preQuotient G L) ℤ intCoeff.{u} i) := by
  have hK : ∃ N, ∀ s ∈ K, s.card ≤ N := ⟨Nat.card ι, fun s _ => by
    have := Fintype.ofFinite ι
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ s⟩
  refine subsingleton_cohomology_int_of_modP _ _ n fun p hp => ?_
  have : Fact p.Prime := ⟨hp⟩
  have hK' := subsingleton_homology_modP_of_int K L p n h
  exact fun i hi => quotient_subsingleton_homology_ge hLK p hK (n + 1)
    (fun j hj => hK' j hj) i hi

end IntegralQuotient

section AnyOrder

/-- Vanishing cohomology does not depend on the vertex order. -/
theorem subsingleton_cohomology_order_switch {κ : Type u} (o₁ o₂ : LinearOrder κ)
    (K : AbstractSimplicialComplex κ) (L : PreAbstractSimplicialComplex κ) {R : Type v}
    [CommRing R] (A : ModuleCat.{max u v} R) (i : ℕ)
    (h : Subsingleton (@relCohomology κ o₁ K L R _ A i)) :
    Subsingleton (@relCohomology κ o₂ K L R _ A i) := by
  let e := @relChainComplexIsoOfEquiv κ κ o₂ o₁ R _ K L K L (Equiv.refl κ) (fun s => by simp)
    (fun s => by simp)
  exact @Equiv.subsingleton _ _ (cohomologyIsoOfIso A e i).toLinearEquiv.toEquiv h

/-- **Bredon, Exercise III.9, integral form (Lemma 6.4 of arXiv:1502.02975)**: for a finite group
`G` acting regularly on a finite complex `K` with an invariant subcomplex `L`,
`H^i(K, L; ℤ) = 0` for all `i > n` implies `H^i(K/G, L/G; ℤ) = 0` for all `i > n`. The vertex
orders of `K` and of `K/G` are arbitrary. -/
theorem quotient_subsingleton_cohomology_int_gt {ι : Type u} [LinearOrder ι] [Finite ι]
    {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G]
    [Finite G] [MulAction G ι] [IsRegularAction K G] [IsInvariant L G]
    [LinearOrder (MulAction.orbitRel.Quotient G ι)] (hLK : L ≤ K.toPreAbstractSimplicialComplex)
    (n : ℕ) (h : ∀ i, n < i → Subsingleton (relCohomology K L ℤ intCoeff.{u} i)) :
    ∀ i, n < i → Subsingleton
      (relCohomology (K.quotient G) (preQuotient G L) ℤ intCoeff.{u} i) := by
  have := Fintype.ofFinite G
  let oι : LinearOrder ι := inferInstance
  let oQ : LinearOrder (MulAction.orbitRel.Quotient G ι) := inferInstance
  let o₁ : LinearOrder ι := orbitLinearOrder G ι
  let o₂ : LinearOrder (MulAction.orbitRel.Quotient G ι) := orbitQuotientLinearOrder G ι
  have : @IsOrbitOrder G ι _ _ o₁ o₂ := isOrbitOrder_orbitLinearOrder G ι
  have h₁ : ∀ i, n < i → Subsingleton (@relCohomology ι o₁ K L ℤ _ intCoeff.{u} i) :=
    fun i hi => subsingleton_cohomology_order_switch oι o₁ K L _ i (h i hi)
  have h₂ := @quotient_subsingleton_cohomology_int_gt_of_isOrbitOrder ι o₁ K L G _ _ _ _ _ o₂
    this hLK _ n h₁
  exact fun i hi => subsingleton_cohomology_order_switch o₂ oQ _ _ _ i (h₂ i hi)

end AnyOrder

end TopComb.Smith
