module

public import TopComb.Cech.QuotientVanishing
public import TopComb.Cech.Floyd
public import TopComb.Cech.FinitisticOrbit

/-!
# Vanishing of Čech cohomology above a degree passes to orbit spaces

Bredon, *Introduction to Compact Transformation Groups*, Exercise III.9 (p. 168): a finite group
`G` acts on a finitistic space `X` (paracompact Hausdorff), `A ⊆ X` is closed and invariant, and
`Ȟⁱ(X, A; ℤ) = 0` for `i > n`; then `Ȟⁱ(X/G, A/G; ℤ) = 0` for `i > n`.

* Groups of prime order, mod `p` (`Cech.subsingleton_quotient_cohomology_ge_of_card_eq_prime`):
  Floyd's downward induction (proof of Theorem III.7.9) gives `Ȟⁱ_σ(X, A) = 0` and
  `Ȟⁱ(X^G, A^G) = 0` for `i ≥ N`; then `Ȟⁱ(X*, A* ∪ X^G) ≅ Ȟⁱ_σ(X, A) = 0` by (7.6), and the
  sequence of the triple `(X*, A* ∪ X^G, A*)`.
* `p`-groups (`Cech.subsingleton_quotient_cohomology_ge_of_isPGroup`), by induction on the order
  through a normal subgroup `Z` of order `p`, `X/Z` being finitistic, and `(X/Z)/(P/Z) ≃ₜ X/P`.
* Finite groups (`Cech.subsingleton_quotient_cohomology_ge`), through a Sylow `p`-subgroup and the
  subgroup transfer.
* Integral coefficients (`Cech.subsingleton_quotient_cohomology_int_gt`): the coefficient
  sequences give `Ȟⁱ(X, A; 𝔽_q) = 0` for `i > n` and every prime `q`, hence
  `Ȟⁱ(X/G, A/G; 𝔽_q) = 0`, so multiplication by `q` is onto `Ȟⁱ(X/G, A/G; ℤ)`; and `|G|` kills
  `Ȟⁱ(X/G, A/G; ℤ)` since `μ^* π^* = |G|` and `Ȟⁱ(X, A; ℤ) = 0`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits MulAction
open scoped Pointwise

namespace TopComb.Cech

universe u v

section PrimeOrder

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {X : Type u}
  [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {A : Set X} (hAc : IsClosed A) (hA : ∀ g : G, g • A ⊆ A) (M : ModuleCat.{u} (ZMod p))

include hAc hA in
/-- **Vanishing above a degree passes to the orbit space, `G` of prime order** (Bredon, Exercise
III.9, mod `p`): for `G` of prime order `p` acting on a finitistic space `X` and `A` closed and
invariant, if `Ȟᵏ(X, A; M) = 0` for `k ≥ N`, then `Ȟᵏ(X*, A*; M) = 0` for `k ≥ N`. -/
theorem subsingleton_quotient_cohomology_ge_of_card_eq_prime (hX : Finitistic X)
    (hG : Nat.card G = p) {N : ℕ}
    (hN : ∀ k, N ≤ k → Subsingleton (cohomology PUnit.{1} X A M k)) :
    ∀ k, N ≤ k → Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient G X)
      (Quotient.mk (orbitRel G X) '' A) M k) := by
  have : Fact (Nat.card G).Prime := hG ▸ inferInstance
  obtain ⟨g, hg⟩ := (isCyclic_of_prime_card (p := Nat.card G) rfl).exists_generator
  intro k hk
  have : Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient G X)
      (Quotient.mk (orbitRel G X) '' (A ∪ fixedPoints G X)) M k) := by
    have := subsingleton_smithCohomology_of_finitistic hA .rel M hG hg hX hN
      (Smith.one_le_prime_sub_one p) le_rfl hk
    exact (smithSigmaOrbitCohomologyIso hA M hG hg k).toLinearEquiv.symm.toEquiv.subsingleton
  have := subsingleton_fixedPointsCohomology_of_finitistic hA M hG hg hX hAc hN hk
  have hx : ∀ z : cohomology PUnit.{1} (orbitRel.Quotient G X)
      (Quotient.mk (orbitRel G X) '' A) M k, z = 0 := fun z => by
    obtain ⟨w, hw⟩ := (exact_orbitTripleProjection_restriction hA M hAc k z).mp
      (Subsingleton.elim _ _)
    rw [← hw, Subsingleton.elim w 0, map_zero]
  exact ⟨fun x y => (hx x).trans (hx y).symm⟩

end PrimeOrder

section PGroup

variable {p : ℕ} [Fact p.Prime]

/-- **Vanishing above a degree passes to the orbit space, `p`-groups of order `m`**, by
induction on `m`. -/
theorem subsingleton_quotient_cohomology_ge_of_card (m : ℕ) :
    ∀ {P : Type v} [Group P] [Finite P], Nat.card P = m → IsPGroup p P →
    ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction P X]
      [ContinuousConstSMul P X] {A : Set X}, Finitistic X → IsClosed A →
      (∀ g : P, g • A ⊆ A) → ∀ (M : ModuleCat.{u} (ZMod p)) {N : ℕ},
      (∀ k, N ≤ k → Subsingleton (cohomology PUnit.{1} X A M k)) →
      ∀ k, N ≤ k → Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient P X)
        (Quotient.mk (orbitRel P X) '' A) M k) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro P _ _ hm hP X _ _ _ _ _ A hX hAc hA M N hN
  rcases subsingleton_or_nontrivial P with hsub | hnt
  · refine fun k hk => subsingleton_cohomology_of_homeomorph
      (quotientHomeomorphOfSubsingleton P X) ?_ (hN k hk)
    exact Set.ext fun x => mk_mem_image_mk_iff hA
  obtain ⟨Z, hZn, hZp⟩ := Smith.exists_normal_subgroup_card_eq_prime hP
  have hNZ := subsingleton_quotient_cohomology_ge_of_card_eq_prime (G := Z) hAc
    (fun z => hA z) M hX hZp hN
  have : T2Space (orbitRel.Quotient Z X) := t2Space_orbitRel_quotient_of_finite
  have : ParacompactSpace (orbitRel.Quotient Z X) := paracompactSpace_orbitRel_quotient_of_finite
  have hGZ := ih _ (hm ▸ card_quotient_lt_of_card_eq_prime Z hZp) rfl (hP.to_quotient Z)
    (finitistic_orbitRel_quotient hX) (isClosed_image_mk (G := Z) hAc fun z => hA z)
    (smul_image_mk_subset Z hA) M hNZ
  refine fun k hk => subsingleton_cohomology_of_homeomorph (quotientQuotientHomeomorph X Z) ?_
    (hGZ k hk)
  ext u
  induction u using Quotient.inductionOn' with | h u =>
  induction u using Quotient.inductionOn' with | h x =>
  exact (mk_mem_image_mk_iff hA).trans ((mk_mem_image_mk_iff (G := Z) fun z => hA z).symm.trans
    (mk_mem_image_mk_iff (smul_image_mk_subset Z hA)).symm)

/-- **Vanishing above a degree passes to the orbit space, `p`-groups** (Bredon, Exercise III.9,
mod `p`): for a `p`-group `P` acting on a finitistic space `X` and `A` closed and invariant, if
`Ȟᵏ(X, A; M) = 0` for `k ≥ N`, then `Ȟᵏ(X/P, A/P; M) = 0` for `k ≥ N`. -/
theorem subsingleton_quotient_cohomology_ge_of_isPGroup {P : Type v} [Group P] [Finite P]
    (hP : IsPGroup p P) {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    [MulAction P X] [ContinuousConstSMul P X] {A : Set X} (hX : Finitistic X) (hAc : IsClosed A)
    (hA : ∀ g : P, g • A ⊆ A) (M : ModuleCat.{u} (ZMod p)) {N : ℕ}
    (hN : ∀ k, N ≤ k → Subsingleton (cohomology PUnit.{1} X A M k)) :
    ∀ k, N ≤ k → Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient P X)
      (Quotient.mk (orbitRel P X) '' A) M k) :=
  subsingleton_quotient_cohomology_ge_of_card _ rfl hP hX hAc hA M hN

end PGroup

section FiniteGroup

variable {G : Type v} [Group G] [Finite G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X] {A : Set X}

/-- **Vanishing above a degree passes to the orbit space, mod `p`** (Bredon, Exercise III.9, mod
`p`): for a finite group `G` acting on a finitistic space `X` and `A` closed and invariant, if
`Ȟᵏ(X, A; 𝔽_p) = 0` for `k ≥ N`, then `Ȟᵏ(X/G, A/G; 𝔽_p) = 0` for `k ≥ N`, through a Sylow
`p`-subgroup `P`, since `Ȟ(X/G, A/G) → Ȟ(X/P, A/P)` is injective. -/
theorem subsingleton_quotient_cohomology_ge (hX : Finitistic X) (hAc : IsClosed A)
    (hA : ∀ g : G, g • A ⊆ A) (p : ℕ) [Fact p.Prime] (M : ModuleCat.{u} (ZMod p)) {N : ℕ}
    (hN : ∀ k, N ≤ k → Subsingleton (cohomology PUnit.{1} X A M k)) :
    ∀ k, N ≤ k → Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient G X)
      (Quotient.mk (orbitRel G X) '' A) M k) := by
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hP := subsingleton_quotient_cohomology_ge_of_isPGroup P.isPGroup hX hAc
    (fun g => hA g) M hN
  have hunit : IsUnit ((P : Subgroup G).index : ZMod p) := by
    rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
    exact P.not_dvd_index
  intro k hk
  have := hP k hk
  exact (injective_subgroupQuotientCohomologyMap (P : Subgroup G) M k hA hunit).subsingleton

end FiniteGroup

section Integral

/-- **Divisible groups killed by `N`**: in an abelian group on which multiplication by every
prime is surjective and which is killed by `N ≠ 0`, every element is zero. -/
theorem eq_zero_of_surjective_prime_smul {B : Type*} [AddCommGroup B]
    (h : ∀ q : ℕ, q.Prime → ∀ z : B, ∃ w, q • w = z) {N : ℕ} (hN : N ≠ 0)
    (hk : ∀ z : B, N • z = 0) (z : B) : z = 0 := by
  have hdiv : ∀ {N : ℕ}, N ≠ 0 → ∀ z : B, ∃ w, N • w = z := by
    intro N hN
    induction N using induction_on_primes with
    | zero => exact absurd rfl hN
    | one => exact fun z => ⟨z, one_smul ℕ z⟩
    | prime_mul q a hq ih =>
      intro z
      obtain ⟨w, rfl⟩ := h q hq z
      obtain ⟨w', rfl⟩ := ih (right_ne_zero_of_mul hN) w
      exact ⟨w', mul_smul q a w'⟩
  obtain ⟨w, rfl⟩ := hdiv hN z
  exact hk w

variable {Y : Type u} [TopologicalSpace Y] {B : Set Y}

/-- **Integral vanishing in two consecutive degrees gives mod `q` vanishing**: if
`Ȟᵏ(Y, B; ℤ) = 0` and `Ȟᵏ⁺¹(Y, B; ℤ) = 0`, then `Ȟᵏ(Y, B; 𝔽_q) = 0`, by the coefficient
sequence. -/
theorem subsingleton_cohomology_mod_of_int (q : ℕ) [Fact q.Prime] (k : ℕ)
    (h₀ : Subsingleton (cohomology PUnit.{1} Y B intCoeff.{u} k))
    (h₁ : Subsingleton (cohomology PUnit.{1} Y B intCoeff.{u} (k + 1))) :
    Subsingleton (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod q)) k) := by
  have hz : ∀ z : cohomology PUnit.{1} Y B (modCoeff.{u} q) k, z = 0 := fun z => by
    obtain ⟨w, hw⟩ := (exact_coefficientMap_reduction_bockstein q .rel B k z).mp
      (Subsingleton.elim _ _)
    rw [← hw, Subsingleton.elim w 0, map_zero]
  have : Subsingleton (cohomology PUnit.{1} Y B (modCoeff.{u} q) k) :=
    ⟨fun x y => (hz x).trans (hz y).symm⟩
  have : Subsingleton ((Smith.restrictModP q).obj
      (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod q)) k)) :=
    (modCohomologyIso q .rel B k).toLinearEquiv.toEquiv.subsingleton
  exact this

/-- **Mod `q` vanishing makes multiplication by `q` onto**: if `Ȟᵏ(Y, B; 𝔽_q) = 0`, then every
element of `Ȟᵏ(Y, B; ℤ)` is divisible by `q`, by the coefficient sequence. -/
theorem exists_prime_smul_eq_of_subsingleton (q : ℕ) [Fact q.Prime] (k : ℕ)
    (h : Subsingleton (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod q)) k))
    (z : cohomology PUnit.{1} Y B intCoeff.{u} k) : ∃ w, q • w = z := by
  have : Subsingleton ((Smith.restrictModP q).obj
      (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod q)) k)) := h
  have : Subsingleton (cohomology PUnit.{1} Y B (modCoeff.{u} q) k) :=
    (modCohomologyIso q .rel B k).toLinearEquiv.toEquiv.symm.subsingleton
  obtain ⟨w, hw⟩ := (exact_coefficientMap_mul_reduction q .rel B k z).mp (Subsingleton.elim _ _)
  exact ⟨w, (coefficientMap_mul_apply q .rel B k w).symm.trans hw⟩

variable {G : Type v} [Group G] [Finite G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X] {A : Set X}

/-- **Integral vanishing above a degree passes to the orbit space** (Bredon, *Introduction to
Compact Transformation Groups*, Exercise III.9, p. 168): for a finite group `G` acting on a
finitistic space `X` and `A ⊆ X` closed and invariant, if `Ȟⁱ(X, A; ℤ) = 0` for `i > n`, then
`Ȟⁱ(X/G, A/G; ℤ) = 0` for `i > n`. -/
theorem subsingleton_quotient_cohomology_int_gt (hX : Finitistic X) (hAc : IsClosed A)
    (hA : ∀ g : G, g • A ⊆ A) {n : ℕ}
    (hint : ∀ i, n < i → Subsingleton (cohomology PUnit.{1} X A intCoeff.{u} i)) :
    ∀ i, n < i → Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient G X)
      (Quotient.mk (orbitRel G X) '' A) intCoeff.{u} i) := by
  have : Fintype G := Fintype.ofFinite G
  intro i hi
  have hmod : ∀ q : ℕ, q.Prime → Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient G X)
      (Quotient.mk (orbitRel G X) '' A) (Smith.fieldCoeff.{0, u} (ZMod q)) i) := fun q hq => by
    have : Fact q.Prime := ⟨hq⟩
    exact subsingleton_quotient_cohomology_ge hX hAc hA q _ (N := n + 1)
      (fun k hk => subsingleton_cohomology_mod_of_int q k (hint k (by omega))
        (hint (k + 1) (by omega))) i hi
  have := hint i hi
  have hz : ∀ z : cohomology PUnit.{1} (orbitRel.Quotient G X)
      (Quotient.mk (orbitRel G X) '' A) intCoeff.{u} i, z = 0 := by
    refine eq_zero_of_surjective_prime_smul (fun q hq z => ?_) (Fintype.card_ne_zero (α := G))
      fun z => ?_
    · have : Fact q.Prime := ⟨hq⟩
      exact exists_prime_smul_eq_of_subsingleton q i (hmod q hq) z
    · have h := congrArg (fun φ => φ.hom z)
        (quotientProjCohomologyMap_comp_transferCohomology intCoeff.{u} i hA)
      refine h.symm.trans ?_
      change (transferCohomology intCoeff.{u} i hA).hom
        ((quotientProjCohomologyMap G A intCoeff.{u} i).hom z) = 0
      rw [Subsingleton.elim ((quotientProjCohomologyMap G A intCoeff.{u} i).hom z) 0, map_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end Integral

end TopComb.Cech
