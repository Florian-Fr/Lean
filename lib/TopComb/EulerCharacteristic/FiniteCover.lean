module

public import TopComb.EulerCharacteristic.Additivity
public import Mathlib.RepresentationTheory.Character

@[expose] public section

/-!
# Euler characteristics of finite free quotients

A finite group `Γ` acts on a compact Hausdorff space `X`, freely outside a closed invariant set
`A`, so that `X − A → (X − A)/Γ` is a principal covering. Then
`χ(X, A) = |Γ| χ(X/Γ, A/Γ)` when both pairs are of finite type (`Cech.eulerChar_eq_card_mul`):
Euler characteristics with compact support are multiplicative for finite coverings.

* For a group of prime order `p` this is Floyd's formula `χ(X, A) + (p − 1) χ(X^Γ, A^Γ) =
  p χ(X/Γ, A/Γ)`, in which the pair of fixed point sets does not contribute
  (`Cech.eulerChar_eq_prime_mul`).
* The case of a finite commutative group follows by induction on the order
  (`Cech.eulerChar_eq_card_mul_of_comm`).
* In general, let `ℓ` be a prime not dividing `|Γ|` and `L(γ)` the alternating sum of the traces
  of `γ` on `Ȟ*(X, A; 𝔽_ℓ)`. Since `Ȟ*(X/C, A/C; 𝔽_ℓ)` is the space of invariants of a subgroup `C`,
  `∑_{γ ∈ C} L(γ) = |C| χ(X/C, A/C)`, which is `L(1) = χ(X, A)` for cyclic `C`. Hence the sum of
  `L` over all of `Γ` is `L(1)` (`sum_eq_of_sum_zpowers_eq`), and the asserted equality holds
  modulo every such `ℓ`.
-/

noncomputable section

open Set Topology CategoryTheory MulAction
open scoped Pointwise

universe u v

namespace TopComb

/-- **Sums over a finite group from the sums over its cyclic subgroups**: if the sum of
`f : Γ → B` over every cyclic subgroup of `Γ` is `f 1`, so is the sum over `Γ`. -/
theorem sum_eq_of_sum_zpowers_eq {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ] {B : Type*}
    [AddCommGroup B] (f : Γ → B)
    (hf : ∀ γ : Γ, ∑ g with g ∈ Subgroup.zpowers γ, f g = f 1) : ∑ g, f g = f 1 := by
  classical
  let f' : Γ → B := fun g => if g = 1 then 0 else f g
  have hsplit : ∀ s : Finset Γ, 1 ∈ s → ∑ g ∈ s, f g = f 1 + ∑ g ∈ s, f' g := by
    intro s hs
    rw [← Finset.add_sum_erase s f hs, ← Finset.add_sum_erase s f' hs]
    simp only [f', ite_true, zero_add]
    congr 1
    exact Finset.sum_congr rfl fun g hg => (ite_eq_right (Finset.ne_of_mem_erase hg)).symm
  have hf' : ∀ γ : Γ, ∑ g with g ∈ Subgroup.zpowers γ, f' g = 0 := by
    intro γ
    have h := hf γ
    rw [hsplit _ (by simp)] at h
    exact add_eq_left.1 h
  -- the sum over the generators of a subgroup vanishes
  have key : ∀ C : Subgroup Γ, ∑ g with Subgroup.zpowers g = C, f' g = 0 := by
    intro C
    induction C using WellFoundedLT.induction with
    | _ C ih =>
    by_cases hC : ∃ γ, Subgroup.zpowers γ = C
    · obtain ⟨γ, rfl⟩ := hC
      have h := hf' γ
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.filter
        fun D : Subgroup Γ => D ≤ Subgroup.zpowers γ) (g := Subgroup.zpowers) (fun g hg => by
          simpa using hg)] at h
      have hD : ∀ D ≤ Subgroup.zpowers γ, ∑ g ∈ Finset.univ.filter
          (fun g : Γ => g ∈ Subgroup.zpowers γ) with Subgroup.zpowers g = D, f' g =
          ∑ g with Subgroup.zpowers g = D, f' g := by
        intro D hD
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hg => hg.2, fun hg => ⟨hD (hg ▸ Subgroup.mem_zpowers g), hg⟩⟩
      rw [Finset.sum_congr rfl fun D hD' => hD D (by simpa using hD')] at h
      rwa [Finset.sum_eq_single_of_mem (Subgroup.zpowers γ) (by simp) fun D hD' hne =>
        ih D (lt_of_le_of_ne (by simpa using hD') hne)] at h
    · refine Finset.sum_eq_zero fun g hg => absurd ⟨g, ?_⟩ hC
      simpa using hg
  rw [hsplit _ (Finset.mem_univ 1), ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
    (g := Subgroup.zpowers) (fun _ _ => Finset.mem_univ _), Finset.sum_eq_zero fun C _ => key C,
    add_zero]

/-- **An integer divisible by all large primes is zero.** -/
theorem eq_zero_of_forall_prime_dvd {a : ℤ} {n : ℕ}
    (h : ∀ p : ℕ, p.Prime → n < p → (p : ℤ) ∣ a) : a = 0 := by
  obtain ⟨p, hpn, hp⟩ := Nat.exists_infinite_primes (a.natAbs + n + 1)
  refine Int.eq_zero_of_abs_lt_dvd (h p hp (by omega)) ?_
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (show a.natAbs < p by omega)

namespace Cech

/-- **Total ranks of finitely generated graded vector spaces are finite.** -/
theorem tsum_rankENat_lt_top_of_gradedFG {k : Type v} [Field k] {V : ℕ → Type u}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (h : GradedFG k V) :
    ∑' j, rankENat k (V j) < ⊤ := by
  obtain ⟨hf, n, hn⟩ := h
  rw [tsum_eq_sum (s := Finset.range (n + 1)) fun j hj => ?_]
  · have hj : ∀ j ∈ Finset.range (n + 1), rankENat k (V j) < ⊤ := fun j _ => by
      rw [Cardinal.toENat_lt_top, Module.rank_lt_aleph0_iff]
      exact hf j
    exact WithTop.sum_lt_top.2 hj
  · have := hn j (by simpa using hj)
    rw [rankENat, rank_subsingleton', map_zero]

section Prime

variable {K : Type v} [Group K] [Finite K] {p : ℕ} [Fact p.Prime] (hK : Nat.card K = p)
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] [MulAction K Y]
  [ContinuousConstSMul K Y] (hY : Finitistic Y) {B : Set Y} (hBc : IsClosed B)
  (hB : ∀ g : K, g • B ⊆ B) (hfree : ∀ g : K, g ≠ 1 → ∀ y ∉ B, g • y ≠ y)

include hK hY hBc hB hfree in
/-- **Free quotients by a group of prime order `p`, with coefficients `𝔽_p`**: if `K` acts freely
outside the closed invariant set `B` and `(Y, B)` is of finite type, `χ(Y, B)` is `p` times the
Euler characteristic of `Ȟ*(Y/K, B/K; 𝔽_p)`. -/
theorem eulerChar_eq_prime_mul_mod (h : CohomologyFG Y B intCoeff.{u}) :
    eulerChar Y B = p * gradedEulerChar (ZMod p) (fun j => (cohomology PUnit.{1}
      (orbitRel.Quotient K Y) (Quotient.mk (orbitRel K Y) '' B)
        (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨g, hg⟩ : ∃ g : K, ∀ h : K, h ∈ Subgroup.zpowers g :=
    (isCyclic_of_prime_card hK).exists_generator
  obtain ⟨hf, n, hn⟩ := gradedFG_cohomology_mod p h
  have hfin : ∑' j, rankENat (ZMod p) (cohomology PUnit.{1} Y B
      (Smith.fieldCoeff.{0, u} (ZMod p)) j) < ⊤ :=
    tsum_rankENat_lt_top_of_gradedFG ⟨hf, n, hn⟩
  have key := (floyd_euler hB (Smith.fieldCoeff.{0, u} (ZMod p)) hBc hK hg hY hfin).2.2
  have hfix : (Subtype.val ⁻¹' B : Set ↥(fixedPoints K Y)) = univ := by
    refine eq_univ_of_forall fun y => by_contra fun hy => ?_
    have : Nontrivial K := by
      rw [← Finite.one_lt_card_iff_nontrivial, hK]
      exact hp.one_lt
    obtain ⟨k, hk⟩ := exists_ne (1 : K)
    exact hfree k hk y hy (y.2 k)
  have hzero : gradedEulerChar (ZMod p) (fun j => (fixedPointsCohomology K Y p
      (Smith.fieldCoeff.{0, u} (ZMod p)) B j : Type u)) = 0 := by
    rw [gradedEulerChar_eq_sum 0 fun j _ => subsingleton_cohomology_of_eq_univ hfix .rel _ j]
    rfl
  rw [hzero, mul_zero, add_zero] at key
  rw [eulerChar_eq_mod p h, key]

include hK hY hBc hB hfree in
/-- **Free quotients by a group of prime order**: if `K` of prime order `p` acts freely outside
the closed invariant set `B` and `(Y, B)` is of finite type, then so is `(Y/K, B/K)`, and
`χ(Y, B) = p χ(Y/K, B/K)`. -/
theorem eulerChar_eq_prime_mul (h : CohomologyFG Y B intCoeff.{u}) :
    CohomologyFG (orbitRel.Quotient K Y) (Quotient.mk (orbitRel K Y) '' B) intCoeff.{u} ∧
      eulerChar Y B = p * eulerChar (orbitRel.Quotient K Y) (Quotient.mk (orbitRel K Y) '' B) := by
  obtain ⟨n, hn⟩ := h.2
  have h' : CohomologyFG (orbitRel.Quotient K Y) (Quotient.mk (orbitRel K Y) '' B)
      intCoeff.{u} :=
    GradedFG.mk (finite_quotient_intCohomology_of_card_eq_prime hK hY hBc hB h.1 hn)
      (subsingleton_quotient_intCohomology_of_card_eq_prime hK hY hBc hB hn)
  exact ⟨h', by rw [eulerChar_eq_prime_mul_mod hK hY hBc hB hfree h, eulerChar_eq_mod p h']⟩

end Prime

section Commutative

/-- **Free quotients by finite commutative groups**: if the finite commutative group `G` acts on a
paracompact Hausdorff finitistic space `Y`, freely outside the closed invariant set `B`, and
`(Y, B)` is of finite type, then so is `(Y/G, B/G)`, and `χ(Y, B) = |G| χ(Y/G, B/G)`. -/
theorem eulerChar_eq_card_mul_of_comm (G : Type v) [CommGroup G] [Finite G] (Y : Type u)
    [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
    (hY : Finitistic Y) {B : Set Y} (hBc : IsClosed B) (hB : ∀ g : G, g • B ⊆ B)
    (hfree : ∀ g : G, g ≠ 1 → ∀ y ∉ B, g • y ≠ y) (h : CohomologyFG Y B intCoeff.{u}) :
    CohomologyFG (orbitRel.Quotient G Y) (Quotient.mk (orbitRel G Y) '' B) intCoeff.{u} ∧
      eulerChar Y B =
        Nat.card G * eulerChar (orbitRel.Quotient G Y) (Quotient.mk (orbitRel G Y) '' B) := by
  induction hm : Nat.card G using Nat.strong_induction_on generalizing G Y with
  | _ m ih =>
  by_cases h1 : m ≤ 1
  · have : Subsingleton G := Finite.card_le_one_iff_subsingleton.1 (hm ▸ h1)
    have he : (orbitMkHomeomorphOfSubsingleton (G := G) (Y := Y)) ⁻¹'
        (Quotient.mk (orbitRel G Y) '' B) = B := by
      ext y
      exact mk_mem_image_mk_iff hB
    have hm1 : m = 1 := le_antisymm h1 (hm ▸ Nat.card_pos)
    refine ⟨(cohomologyFG_iff_of_homeomorph _ he).1 h, ?_⟩
    rw [hm1, eulerChar_eq_of_homeomorph orbitMkHomeomorphOfSubsingleton he, Nat.cast_one, one_mul]
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (n := m) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) p (hm ▸ hpm)
  obtain ⟨Z, hZ⟩ : ∃ Z : Subgroup G, Nat.card Z = p :=
    ⟨Subgroup.zpowers g, (Nat.card_zpowers g).trans hg⟩
  have hY' := finitistic_orbitRel_quotient (G := Z) hY
  have i₁ := t2Space_orbitRel_quotient_of_finite (G := Z) (X := Y)
  have i₂ := paracompactSpace_orbitRel_quotient_of_finite (G := Z) (X := Y)
  have i₃ := continuousConstSMul_quotient (Y := Y) Z
  obtain ⟨hf₁, hχ₁⟩ := eulerChar_eq_prime_mul hZ hY hBc (fun z => hB z)
    (fun z hz y hy => hfree z (fun hz' => hz (Subtype.ext hz')) y hy) h
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
  rw [hZ, hm] at hmul
  have hcard : Nat.card (G ⧸ Z) < m := by
    have := hp.two_le
    nlinarith
  have hfree' : ∀ a : G ⧸ Z, a ≠ 1 → ∀ ξ ∉ Quotient.mk (orbitRel Z Y) '' B, a • ξ ≠ ξ := by
    intro a ha ξ hξ haξ
    induction a using QuotientGroup.induction_on with | H g => ?_
    induction ξ using Quotient.inductionOn with | h y => ?_
    obtain ⟨z, hz⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact haξ))
    have hy : y ∉ B := fun hy => hξ ⟨y, hy, rfl⟩
    have hzg : ((z : G)⁻¹ * g) • y = y := by
      rw [mul_smul, inv_smul_eq_iff]
      exact hz.symm
    by_cases h1 : (z : G)⁻¹ * g = 1
    · refine ha ((QuotientGroup.eq_one_iff g).2 ?_)
      rw [← inv_mul_eq_one.1 h1]
      exact z.2
    · exact hfree _ h1 y hy hzg
  obtain ⟨hf₂, hχ₂⟩ := @ih _ hcard (G ⧸ Z) _ _ (orbitRel.Quotient Z Y) _ _ _ _ i₃ hY'
    (Quotient.mk (orbitRel Z Y) '' B) (isClosed_image_mk hBc fun z => hB z)
    (smul_image_mk_subset Z hB) hfree' hf₁ rfl
  have he := preimage_quotOrbitHomeomorph_image Z hB
  refine ⟨(cohomologyFG_iff_of_homeomorph _ he).1 hf₂, ?_⟩
  rw [hχ₁, hχ₂, eulerChar_eq_of_homeomorph (quotOrbitHomeomorph Z) he, hmul]
  push_cast
  ring

/-- **Free quotients by finite groups with commuting elements**:
`Cech.eulerChar_eq_card_mul_of_comm`
for a group whose elements commute with each other, such as a cyclic subgroup. -/
theorem eulerChar_eq_card_mul_of_forall_comm (G : Type v) [inst : Group G] [Finite G]
    (hcomm : ∀ a b : G, a * b = b * a) (Y : Type u) [TopologicalSpace Y] [T2Space Y]
    [ParacompactSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] (hY : Finitistic Y) {B : Set Y}
    (hBc : IsClosed B) (hB : ∀ g : G, g • B ⊆ B) (hfree : ∀ g : G, g ≠ 1 → ∀ y ∉ B, g • y ≠ y)
    (h : CohomologyFG Y B intCoeff.{u}) :
    CohomologyFG (orbitRel.Quotient G Y) (Quotient.mk (orbitRel G Y) '' B) intCoeff.{u} ∧
      eulerChar Y B =
        Nat.card G * eulerChar (orbitRel.Quotient G Y) (Quotient.mk (orbitRel G Y) '' B) := by
  obtain ⟨c, hc⟩ : ∃ c : CommGroup G, c.toGroup = inst := ⟨{ inst with mul_comm := hcomm }, rfl⟩
  subst hc
  exact eulerChar_eq_card_mul_of_comm G Y hY hBc hB hfree h

end Commutative

section Trace

variable {G : Type v} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction G X] [ContinuousConstSMul G X] {A : Set X} (hA : ∀ g : G, g • A ⊆ A)
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- **The alternating sum of the traces of `g`** on the groups `Ȟⁱ(X, A; 𝔽_ℓ)`, `i < N`. -/
def traceSum (N : ℕ) (g : G) : ZMod ℓ :=
  ∑ i ∈ Finset.range N,
    (-1) ^ i * (cohomologyRep (Smith.fieldCoeff.{0, u} (ZMod ℓ)) i hA).character g

omit [T2Space X] [ParacompactSpace X] in
/-- **The alternating trace of the identity** is the Euler characteristic modulo `ℓ`. -/
theorem traceSum_one {N : ℕ} (h : CohomologyFG X A intCoeff.{u})
    (hN : ∀ i, N ≤ i → Subsingleton (cohomology PUnit.{1} X A
      (Smith.fieldCoeff.{0, u} (ZMod ℓ)) i)) :
    traceSum hA ℓ N 1 = (eulerChar X A : ZMod ℓ) := by
  rw [eulerChar_eq_mod ℓ h, gradedEulerChar_eq_sum N hN]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have : Module.Finite (ZMod ℓ) (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod ℓ)) i) :=
    (gradedFG_cohomology_mod ℓ h).1 i
  rw [Representation.char_one]

/-- **The sum of the alternating traces over a finite group `G`** of order prime to `ℓ` is `|G|`
times the Euler characteristic of `Ȟ*(X/G, A/G; 𝔽_ℓ)`, the space of invariants. -/
theorem sum_traceSum [Fintype G] (hℓ : ¬ ℓ ∣ Nat.card G) {N : ℕ} (h : CohomologyFG X A intCoeff.{u})
    (hN : ∀ i, N ≤ i → Subsingleton (cohomology PUnit.{1} X A
      (Smith.fieldCoeff.{0, u} (ZMod ℓ)) i)) :
    ∑ g : G, traceSum hA ℓ N g = Nat.card G * ((gradedEulerChar (ZMod ℓ) (fun j =>
      (cohomology PUnit.{1} (orbitRel.Quotient G X) (Quotient.mk (orbitRel G X) '' A)
        (Smith.fieldCoeff.{0, u} (ZMod ℓ)) j : Type u)) : ℤ) : ZMod ℓ) := by
  have hne : (Nat.card G : ZMod ℓ) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hunit : IsUnit (Fintype.card G : ZMod ℓ) := by
    rw [Fintype.card_eq_nat_card]
    exact hne.isUnit
  have := invertibleOfNonzero hne
  set M := Smith.fieldCoeff.{0, u} (ZMod ℓ)
  rw [gradedEulerChar_eq_sum N fun i hi =>
    have := hN i hi
    (injective_quotientProjCohomologyMap (A := A) hA hunit).subsingleton]
  simp only [traceSum]
  rw [Finset.sum_comm]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : Module.Finite (ZMod ℓ) (cohomology PUnit.{1} X A M i) := (gradedFG_cohomology_mod ℓ h).1 i
  have key := Representation.card_inv_mul_sum_char_eq_finrank (cohomologyRep M i hA)
  rw [inv_mul_eq_iff_eq_mul₀ hne] at key
  rw [← Finset.mul_sum, key,
    (LinearEquiv.ofBijective _
      (bijective_quotientProjCohomologyMap_invariants hA hunit)).finrank_eq]
  ring

end Trace

section General

/-- **Euler characteristics of finite principal coverings**: let the finite group `Γ` act on a
compact Hausdorff space `X`, freely outside the closed invariant set `A`. If `(X, A)` and
`(X/Γ, A/Γ)` are of finite type, then `χ(X, A) = |Γ| χ(X/Γ, A/Γ)`. -/
theorem eulerChar_eq_card_mul (Γ : Type v) [Group Γ] [Finite Γ] {X : Type u} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X] {A : Set X}
    (hAc : IsClosed A) (hA : ∀ g : Γ, g • A ⊆ A) (hfree : ∀ g : Γ, g ≠ 1 → ∀ x ∉ A, g • x ≠ x)
    (h : CohomologyFG X A intCoeff.{u})
    (h' : CohomologyFG (orbitRel.Quotient Γ X) (Quotient.mk (orbitRel Γ X) '' A) intCoeff.{u}) :
    eulerChar X A =
      Nat.card Γ * eulerChar (orbitRel.Quotient Γ X) (Quotient.mk (orbitRel Γ X) '' A) := by
  classical
  have := Fintype.ofFinite Γ
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_prime_dvd (n := Nat.card Γ) fun ℓ hℓ hℓΓ => ?_
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hnd : ¬ ℓ ∣ Nat.card Γ := Nat.not_dvd_of_pos_of_lt Nat.card_pos hℓΓ
  obtain ⟨n, hn⟩ := (gradedFG_cohomology_mod ℓ h).2
  have hN : ∀ i, n + 1 ≤ i → Subsingleton (cohomology PUnit.{1} X A
    (Smith.fieldCoeff.{0, u} (ZMod ℓ)) i) := fun i hi => hn i (by omega)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, Int.cast_mul,
    Int.cast_natCast, eulerChar_eq_mod ℓ h', ← sum_traceSum hA ℓ hnd h hN, ← traceSum_one hA ℓ h hN]
  refine (sum_eq_of_sum_zpowers_eq (traceSum hA ℓ (n + 1)) fun γ => ?_).symm
  -- the sum over a cyclic subgroup
  have hC := eulerChar_eq_card_mul_of_forall_comm (Subgroup.zpowers γ) (by
      rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
      exact Subtype.ext ((zpow_add γ i j).symm.trans ((congrArg _ (add_comm i j)).trans
        (zpow_add γ j i)))) X finitistic_of_compactSpace hAc (fun g => hA g)
    (fun g hg x hx => hfree g (fun hg' => hg (Subtype.ext hg')) x hx) h
  have hndC : ¬ ℓ ∣ Nat.card (Subgroup.zpowers γ) := fun hd =>
    hnd (hd.trans (Subgroup.card_subgroup_dvd_card _))
  have hsum := sum_traceSum (G := Subgroup.zpowers γ) (fun g => hA g) ℓ hndC h hN
  rw [← eulerChar_eq_mod ℓ hC.1, ← Int.cast_natCast (Nat.card (Subgroup.zpowers γ)),
    ← Int.cast_mul, ← hC.2, ← traceSum_one hA ℓ h hN] at hsum
  rw [← hsum]
  exact Finset.sum_subtype _ (by simp) _

end General

end Cech

end TopComb
