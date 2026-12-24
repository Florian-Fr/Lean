module

public import TopComb.EulerCharacteristic.Basic
public import TopComb.Cech.IntegralSpheres

@[expose] public section

/-!
# Euler characteristics of fixed point sets and ranks of invariants

Let a group `G` of prime order `p` act on a finitistic paracompact Hausdorff space `X`, let
`A ⊆ X` be closed and invariant, and let the pair `(X, A)` be of finite type: the groups
`Ȟⁱ(X, A; ℤ)` are finitely generated and vanish for large `i`. Then

`χ(X, A) + (p − 1) χ(X^G, A^G) = p ∑ (−1)ⁱ rank Ȟⁱ(X, A; ℤ)^G`

(`Cech.eulerChar_add_fixed_eq_sum_invariants`), where the Euler characteristic of `(X^G, A^G)` is
computed with coefficients in `𝔽_p`. This is Theorem III.7.10 of Bredon, *Introduction to Compact
Transformation Groups*, together with the transfer, by which `Ȟⁱ(X/G, A/G; ℤ)` and the invariants
of `Ȟⁱ(X, A; ℤ)` have the same rank (`Cech.finrank_quotient_cohomology_eq_invariants`).

* `finrank_invariants_eq_iff_sub_mem_torsion`: the invariants of a representation of a finite group
  on a finitely generated module `W` have the rank of `W` if and only if the group acts
  trivially on `W` modulo torsion.
-/

noncomputable section

open Set CategoryTheory MulAction
open scoped Pointwise

universe u v

namespace TopComb

section Algebra

variable {R : Type*} [CommRing R]

/-- **The rank of the invariants** `W^G` of a representation of `G` on an `R`-module `W`. -/
def invariantsFinrank {G : Type*} [Group G] {W : Type*} [AddCommGroup W] [Module R W]
    (ρ : Representation R G W) : ℕ :=
  Module.finrank R ρ.invariants

variable [IsDomain R]

/-- **The rank of the invariants and trivial actions modulo torsion**: for a finite group `G`
acting on a finitely generated module `W` over an integral domain (for example a finitely
generated abelian group), the rank of `W^G` is the rank of `W` if and only if `G` acts trivially on
`W` modulo its torsion submodule. -/
theorem finrank_invariants_eq_iff_sub_mem_torsion {G : Type*} [Group G] [Finite G] {W : Type*}
    [AddCommGroup W] [Module R W] [Module.Finite R W] (ρ : Representation R G W) :
    invariantsFinrank ρ = Module.finrank R W ↔
      ∀ g x, ρ g x - x ∈ Submodule.torsion R W := by
  have hsum := ρ.invariants.finrank_quotient_add_finrank
  have h0 : Module.finrank R ρ.invariants = Module.finrank R W ↔
      Module.finrank R (W ⧸ ρ.invariants) = 0 := by omega
  rw [invariantsFinrank, h0, Module.finrank_eq_zero_iff]
  constructor
  · intro h g x
    obtain ⟨a, ha, hax⟩ := h (ρ.invariants.mkQ x)
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hax
    refine (Submodule.mem_torsion_iff _).2 ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, ?_⟩
    change a • (ρ g x - x) = 0
    rw [smul_sub, ← map_smul, hax g, sub_self]
  · intro h y
    obtain ⟨x, rfl⟩ := ρ.invariants.mkQ_surjective y
    have := Fintype.ofFinite G
    choose a ha using fun g => (Submodule.mem_torsion_iff _).1 (h g x)
    refine ⟨∏ g, (a g : R), Finset.prod_ne_zero_iff.2 fun g _ => nonZeroDivisors.coe_ne_zero _, ?_⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    intro g
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun g => (a g : R)) (Finset.mem_univ g)
    have h1 : (a g : R) • (ρ g x - x) = 0 := ha g
    rw [map_smul, ← sub_eq_zero, ← smul_sub, hc, mul_comm, mul_smul, h1, smul_zero]

/-- **Ranks and transfer maps**: let `π : V → W` and `μ : W → V` be homomorphisms of finitely
generated modules over a principal ideal domain and let `I ⊆ W` contain the image of `π`. If `μ π`
is multiplication by an integer `c` that is not zero in the ring, and `π μ` is multiplication by
`c` on `I`, then `V` and `I` have the same rank. -/
theorem finrank_eq_finrank_of_transfer [IsPrincipalIdealRing R] {V W : Type*}
    [AddCommGroup V] [Module R V] [Module.Finite R V] [AddCommGroup W] [Module R W]
    [Module.Finite R W] {I : Submodule R W}
    {c : ℕ} (hc : (c : R) ≠ 0) (π : V →ₗ[R] W) (μ : W →ₗ[R] V) (hμπ : ∀ z, μ (π z) = c • z)
    (hI : ∀ z, π z ∈ I) (hπμ : ∀ x ∈ I, π (μ x) = c • x) :
    Module.finrank R V = Module.finrank R I := by
  let π' := π.codRestrict I hI
  have hker : Module.finrank R (LinearMap.ker π') = 0 := by
    refine Module.finrank_eq_zero_iff.2 fun z => ⟨_, hc, Subtype.ext ?_⟩
    have h := hμπ z.1
    rw [show π z.1 = 0 from congrArg Subtype.val z.2, map_zero] at h
    exact (Nat.cast_smul_eq_nsmul R c z.1).trans h.symm
  have hq : Module.finrank R (I ⧸ LinearMap.range π') = 0 := by
    refine Module.finrank_eq_zero_iff.2 fun y => ⟨_, hc, ?_⟩
    obtain ⟨x, rfl⟩ := (LinearMap.range π').mkQ_surjective y
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨μ x.1, Subtype.ext ((hπμ x.1 x.2).trans (Nat.cast_smul_eq_nsmul R c x.1).symm)⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker π'
  have h2 := (LinearMap.range π').finrank_quotient_add_finrank
  omega

end Algebra

namespace Cech

section Transfer

variable {G : Type v} [Group G] [Finite G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X] {A : Set X}
  (hA : ∀ g : G, g • A ⊆ A) (i : ℕ)

/-- **The rank of the cohomology of an orbit space**: for a finite group `G`, the rank of
`Ȟⁱ(X/G, A/G; ℤ)` is the rank of the invariants of `Ȟⁱ(X, A; ℤ)`, if these groups are finitely
generated: `μ^* π^*` and, on the invariants, `π^* μ^*` are multiplication by `|G|`. -/
theorem finrank_quotient_cohomology_eq_invariants
    [Module.Finite ℤ (cohomology PUnit.{1} X A intCoeff.{u} i)]
    [Module.Finite ℤ (cohomology PUnit.{1} (orbitRel.Quotient G X)
      (Quotient.mk (orbitRel G X) '' A) intCoeff.{u} i)] :
    Module.finrank ℤ (cohomology PUnit.{1} (orbitRel.Quotient G X)
        (Quotient.mk (orbitRel G X) '' A) intCoeff.{u} i) =
      invariantsFinrank (cohomologyRep intCoeff.{u} i hA) := by
  let := Fintype.ofFinite G
  refine finrank_eq_finrank_of_transfer (R := ℤ)
    (I := (cohomologyRep intCoeff.{u} i hA).invariants) (c := Fintype.card G)
    (by exact_mod_cast Fintype.card_ne_zero)
    (quotientProjCohomologyMap G A intCoeff.{u} i).hom
    (transferCohomology intCoeff.{u} i hA).hom (fun z => ?_) (fun z => ?_) fun x hx => ?_
  · exact congrArg (fun φ => φ.hom z)
      (quotientProjCohomologyMap_comp_transferCohomology intCoeff.{u} i hA)
  · exact quotientProjCohomologyMap_mem_invariants intCoeff.{u} i hA z
  · refine (congrArg (fun φ => φ.hom x)
      (transferCohomology_comp_quotientProjCohomologyMap intCoeff.{u} i hA)).trans ?_
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    have h1 := (mem_cohomologyRep_invariants_iff intCoeff.{u} i hA x).1 hx
    rw [Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_const, Finset.card_univ]

end Transfer

section Ranks

variable {X : Type u} [TopologicalSpace X] {A : Set X} (p : ℕ) [Fact p.Prime]

/-- **The rank of `Ȟⁱ(X, A; ℤ)` is at most the dimension of `Ȟⁱ(X, A; 𝔽_p)`** for a pair of finite
type, by the coefficient sequence. -/
theorem finrank_int_le_finrank_mod (h : CohomologyFG X A intCoeff.{u}) (i : ℕ) :
    Module.finrank ℤ (cohomology PUnit.{1} X A intCoeff.{u} i) ≤
      Module.finrank (ZMod p)
        (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) i) := by
  have := (gradedFG_cohomology_mod p h).1 i
  have hf : ∀ j, Module.Finite ℤ (cohomology PUnit.{1} X A intCoeff.{u} j) := h.1
  obtain ⟨s, hs⟩ := exists_card_ker_nsmul_eq_pow
    (cohomology PUnit.{1} X A intCoeff.{u} i) p
  obtain ⟨t, ht⟩ := exists_card_ker_nsmul_eq_pow
    (cohomology PUnit.{1} X A intCoeff.{u} (i + 1)) p
  have key := card_cohomology_mod p h i
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, hs, ht, ← pow_add,
    ← pow_add] at key
  have := Nat.pow_right_injective (Fact.out : p.Prime).two_le key
  omega

/-- **The Euler characteristic of a mod `p` Čech cohomology `n`-disk is `(−1)ⁿ`.** -/
theorem gradedEulerChar_of_isModCohomologyDisk {n : ℕ} {p : ℕ} [Fact p.Prime]
    (h : IsModCohomologyDisk p X A n) :
    gradedEulerChar (ZMod p)
      (fun j => (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) =
        (-1) ^ n := by
  have hfr : ∀ j, Module.finrank (ZMod p)
      (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) j) = if j = n then 1 else 0 :=
    fun j => by
      have hj := h j
      have : FiniteDimensional (ZMod p)
          (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) j) :=
        finiteDimensional_of_rankENat_lt_top (by rw [hj]; exact ENat.natCast_lt_top _)
      rw [rankENat_eq_finrank] at hj
      exact_mod_cast hj
  rw [gradedEulerChar_eq_sum (n + 1) fun j hj => rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp
    (by rw [← rankENat, h j]; simp [show j ≠ n by omega]))]
  rw [Finset.sum_congr rfl fun j _ => by rw [hfr j]]
  simp

end Ranks

section Euler

variable {G : Type v} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p)
  {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
  [ContinuousConstSMul G X] (hX : Finitistic X) {A : Set X} (hAc : IsClosed A)
  (hA : ∀ g : G, g • A ⊆ A) (h : CohomologyFG X A intCoeff.{u})

include hG hX hAc hA h in
/-- **Finite type passes to the orbit space** of a group of prime order. -/
theorem cohomologyFG_quotient_of_card_eq_prime :
    CohomologyFG (orbitRel.Quotient G X) (Quotient.mk (orbitRel G X) '' A) intCoeff.{u} := by
  obtain ⟨hf, n, hn⟩ := h
  exact ⟨finite_quotient_intCohomology_of_card_eq_prime hG hX hAc hA hf hn, n,
    subsingleton_quotient_intCohomology_of_card_eq_prime hG hX hAc hA hn⟩

include hG hX hAc h in
/-- **Euler characteristics and invariants.** Let a group `G` of prime order `p` act on a
finitistic paracompact Hausdorff space `X`, let `A ⊆ X` be closed and invariant and `(X, A)` of
finite type. Then `χ(X, A) + (p − 1) χ(X^G, A^G) = p ∑ (−1)ⁱ rank Ȟⁱ(X, A; ℤ)^G`, with the Euler
characteristic of `(X^G, A^G)` taken with coefficients in `𝔽_p`. -/
theorem eulerChar_add_fixed_eq_sum_invariants :
    eulerChar X A + ((p : ℤ) - 1) * gradedEulerChar (ZMod p)
        (fun j => (cohomology PUnit.{1} (fixedPoints G X) (Subtype.val ⁻¹' A)
          (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) =
      (p : ℤ) * ∑ᶠ i : ℕ, (-1) ^ i *
        (invariantsFinrank (cohomologyRep intCoeff.{u} i hA) : ℤ) := by
  have := isCyclic_of_prime_card hG
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hq := cohomologyFG_quotient_of_card_eq_prime hG hX hAc hA h
  have hfin : ∑' j, rankENat (ZMod p)
      (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) j) < ⊤ := by
    obtain ⟨hf, m, hm⟩ := gradedFG_cohomology_mod p h
    rw [tsum_eq_sum (s := Finset.range (m + 1)) fun j hj => ?_]
    · refine ENat.sum_lt_top.2 fun j _ => ?_
      have := hf j
      rw [rankENat_eq_finrank]
      exact ENat.natCast_lt_top _
    · have := hm j (by simpa using hj)
      exact rankENat_eq_zero
  have key := (floyd_euler hA _ hAc hG hg hX hfin).2.2
  have e : eulerChar (orbitRel.Quotient G X) (Quotient.mk (orbitRel G X) '' A) =
      ∑ᶠ i : ℕ, (-1) ^ i *
        (invariantsFinrank (cohomologyRep intCoeff.{u} i hA) : ℤ) :=
    finsum_congr fun i => by
      have := h.1 i
      have := hq.1 i
      rw [finrank_quotient_cohomology_eq_invariants hA i]
  rw [eulerChar_eq_mod p h, ← e, eulerChar_eq_mod p hq]
  exact key

end Euler

end Cech

end TopComb
