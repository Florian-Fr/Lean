module

public import TopComb.Cech.QuaternionGysinUnit
public import TopComb.Cech.SmithGysinRational
public import TopComb.Cech.SemifreeElementary
public import TopComb.Cech.SmithQuotientSphereComplex
public import TopComb.Cech.SmithQuotientSphereIntegral

/-!
# Chapter III: Exercises III.3, III.10 and III.12

Bredon, *Introduction to Compact Transformation Groups*, pp. 167–169.

Exercises III.10 and III.12 are stated in Čech cohomology. In Exercise III.12 the group `G = S³` of
unit quaternions (`unitary ℍ[ℝ]`) acts continuously on a paracompact Hausdorff space `X`;
`X* = MulAction.orbitRel.Quotient G X` is the orbit space with the orbit map `π`, and `X^G` is
regarded as the subspace `π(X^G)` of `X*`.
`Ȟⁿ(Y, B; M)` is the Čech cohomology
`TopComb.Cech.cohomology PUnit.{1} Y B M n` with coefficients in a module `M` over a commutative
ring `R`; `Ȟⁿ(X^G, A^G; M)` is that of the subspace `X^G` relative to `A ∩ X^G`. The action is
semifree when `G` acts freely on `X ∖ X^G`. The orbit space `X*` is assumed finitistic
(`TopComb.Cech.Finitistic`), as for the circle in (10.5) and (10.6), so that the Thom isomorphism
of the free part of the action applies.

`M_π = TopComb.Cech.OrbitCyl G X` is the mapping cylinder of `π`, `F ⊆ M_π` the mapping cylinder of
`π` restricted to `X^G`, `X' = X ∪ F`, and `M_A` the part of `M_π` over a closed invariant `A ⊆ X`.
The maps of the sequence are those of the braid of the triple `(M_π, X' ∪ M_A, F ∪ M_A)` relative
to `M_A` after the isomorphisms `ψ : Ȟⁱ⁺⁴(M_π, X' ∪ M_A) ≅ Ȟⁱ(X*, A* ∪ X^G)`
(`TopComb.Cech.EvenThom.quaternionThomIso`): `π^*`
(`TopComb.Cech.EvenThom.smithGysinPullback`), the restriction to `X^G`
(`TopComb.Cech.EvenThom.smithGysinRestrict`), the connecting map `∂` of `(M_π, X' ∪ M_A, M_A)`
followed by `ψ` (`TopComb.Cech.EvenThom.smithGysinBoundary`), the map
`μ^* : Ȟⁱ(X*, A* ∪ X^G) → Ȟⁱ⁺⁴(X*, A* ∪ X^G)` (`TopComb.Cech.EvenThom.smithGysinEuler`) and the
connecting map `δ` of `(M_π, F ∪ M_A, M_A)` (`TopComb.Cech.EvenThom.smithGysinFixedConnecting`);
`TopComb.Cech.EvenThom.smithGysinMap₂` and `TopComb.Cech.EvenThom.smithGysinMap₃` are
`(∂, restriction)` and `(a, h) ↦ μ^* a − δ h`.

In Exercise III.3 (integral part) the homology of `K` and `K/G` is that of ordered chains for the
canonical orbit-compatible vertex order (`TopComb.Smith.orbitLinearOrder`), "finite-dimensional" is
`K.dimension < ⊤`, and `K` is an integral homology `n`-sphere if `H_i(K; ℤ)` is `ℤ` for `i = 0` and
`i = n` (`ℤ ⊕ ℤ` for `i = n = 0`) and zero otherwise (`TopComb.Smith.IsIntHomologySphere`). The
dimension `r` of `K^G` is an integer `r ≥ −1`, with `r = −1` for `K^G = ∅`. The cohomology forms are
stated for finitistic paracompact Hausdorff spaces and Čech cohomology, with
`TopComb.Cech.IsIntCohomologySphere`; there the torsion groups `ℤ_p` occur one degree higher, for
`i = r + 3, r + 5, …`.

In Exercise III.10 the group `ℤ_p ⊕ ℤ_p` is `Multiplicative (ZMod p × ZMod p)`, a mod `p`
cohomology `n`-sphere is `TopComb.Cech.IsModCohomologySphere p X n`, and the mod `p` cohomology
sphere of dimension `−1` is the empty set, as in Theorem III.7.11.

* Exercise III.3, integral part and parity: `exercise_III_3_integral`; in cohomology, for finitistic
  spaces: `exercise_III_3_cohomology` (mod `p` part) and `exercise_III_3_cohomology_integral`
  (integral part and parity).
* Exercise III.10: `exercise_III_10`.
* Exercise III.12: `exercise_III_12` (the sequence of `X`) and `exercise_III_12_pair` (the
  sequence of `(X, A)`).
-/

@[expose] public section

noncomputable section

open Set MulAction TopComb TopComb.Cech Quaternion
open TopComb.Cech.EvenThom (smithGysinPullback smithGysinRestrict smithGysinFixedConnecting
  smithGysinMap₂ smithGysinMap₃ quaternionThomIso)
open scoped Pointwise

namespace CompactTransformationGroups

universe u v

section UnitQuaternions

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction (unitary ℍ[ℝ]) X] [ContinuousSMul (unitary ℍ[ℝ]) X]

/-- **Exercise III.12** (p. 169), pairs. Let the group `G = S³` of unit quaternions act semifreely
on the paracompact space `X` and let `A ⊆ X` be closed and invariant. Then the Smith–Gysin sequence
`⋯ → Ȟⁱ(X*, A* ∪ X^G) → Ȟⁱ(X, A) → Ȟⁱ⁻³(X*, A* ∪ X^G) ⊕ Ȟⁱ(X^G, A^G) → Ȟⁱ⁺¹(X*, A* ∪ X^G) → ⋯`
is exact for arbitrary coefficients, with the maps `π^*`, `(∂, restriction)` and
`(a, h) ↦ μ^* a − δ h` described above. The first part is the sequence in the degrees `n < 3`, in
which the summand `Ȟⁿ⁻³` is absent; it starts with `0 → Ȟ⁰(X*, A* ∪ X^G)`. The second part is the
sequence in the degrees `i + 3`. -/
theorem exercise_III_12_pair
    (hfree : ∀ (g : unitary ℍ[ℝ]) (x : X), x ∉ fixedPoints (unitary ℍ[ℝ]) X → g • x = x → g = 1)
    (hB : Finitistic (orbitRel.Quotient (unitary ℍ[ℝ]) X)) {A : Set X}
    (hA : ∀ g : unitary ℍ[ℝ], g • A ⊆ A) (hAc : IsClosed A) {R : Type v} [CommRing R]
    (M : ModuleCat.{max u v} R) :
    haveI := t2Space_orbitRel_quotient (G := unitary ℍ[ℝ]) (X := X)
    haveI := paracompactSpace_orbitRel_quotient (G := unitary ℍ[ℝ]) (X := X)
    (Function.Injective (smithGysinPullback M (G := unitary ℍ[ℝ]) (A := A) 0) ∧
      ∀ n < 3,
        Function.Exact (smithGysinPullback M (G := unitary ℍ[ℝ]) (A := A) n)
          (smithGysinRestrict M (G := unitary ℍ[ℝ]) (A := A) n) ∧
        Function.Exact (smithGysinRestrict M (G := unitary ℍ[ℝ]) (A := A) n)
          (smithGysinFixedConnecting M hA hAc n) ∧
        Function.Exact (smithGysinFixedConnecting M hA hAc n)
          (smithGysinPullback M (G := unitary ℍ[ℝ]) (A := A) (n + 1))) ∧
    ∀ i : ℕ,
      Function.Exact (smithGysinPullback M (G := unitary ℍ[ℝ]) (A := A) (i + 3))
        (smithGysinMap₂ M hA hAc (quaternionThomIso M hfree hB hA hAc) i) ∧
      Function.Exact (smithGysinMap₂ M hA hAc (quaternionThomIso M hfree hB hA hAc) i)
        (smithGysinMap₃ M hA hAc (quaternionThomIso M hfree hB hA hAc) i) ∧
      Function.Exact (smithGysinMap₃ M hA hAc (quaternionThomIso M hfree hB hA hAc) i)
        (smithGysinPullback M (G := unitary ℍ[ℝ]) (A := A) (i + 4)) := by
  have := t2Space_orbitRel_quotient (G := unitary ℍ[ℝ]) (X := X)
  have := paracompactSpace_orbitRel_quotient (G := unitary ℍ[ℝ]) (X := X)
  have hS : ∀ {j : ℕ}, j < 4 → Subsingleton (cohomology PUnit.{1} (OrbitCyl (unitary ℍ[ℝ]) X)
      (orbitCylAug (unitary ℍ[ℝ]) X ∪ orbitCylOver (unitary ℍ[ℝ]) X A) M j) := fun hj =>
    EvenThom.subsingleton_cohomology_unitQuaternion M hfree hB hA hAc hj
  exact ⟨⟨EvenThom.injective_smithGysinPullback_zero M hA hAc (hS (by norm_num)), fun n hn =>
      ⟨EvenThom.exact_smithGysinPullback_restrict M hA hAc n (hS (by omega)),
        EvenThom.exact_smithGysinRestrict_fixedConnecting M hA hAc n (hS (by omega)),
        EvenThom.exact_smithGysinFixedConnecting_pullback M hA hAc n (hS (by omega))⟩⟩, fun i =>
    ⟨EvenThom.exact_smithGysin₁ M hA hAc _ i, EvenThom.exact_smithGysin₂ M hA hAc _ i,
      EvenThom.exact_smithGysin₃ M hA hAc _ i⟩⟩

/-- **Exercise III.12** (p. 169). Let the group `G = S³` of unit quaternions act semifreely on the
paracompact space `X`. Then the Smith–Gysin sequence
`⋯ → Ȟⁱ(X*, X^G) → Ȟⁱ(X) → Ȟⁱ⁻³(X*, X^G) ⊕ Ȟⁱ(X^G) → Ȟⁱ⁺¹(X*, X^G) → ⋯`
is exact for arbitrary coefficients (the case `A = ∅` of `exercise_III_12_pair`): in the degrees
`n < 3`, in which the summand `Ȟⁿ⁻³` is absent, starting with `0 → Ȟ⁰(X*, X^G)`, and in the degrees
`i + 3`. -/
theorem exercise_III_12
    (hfree : ∀ (g : unitary ℍ[ℝ]) (x : X), x ∉ fixedPoints (unitary ℍ[ℝ]) X → g • x = x → g = 1)
    (hB : Finitistic (orbitRel.Quotient (unitary ℍ[ℝ]) X)) {R : Type v} [CommRing R]
    (M : ModuleCat.{max u v} R) :
    haveI := t2Space_orbitRel_quotient (G := unitary ℍ[ℝ]) (X := X)
    haveI := paracompactSpace_orbitRel_quotient (G := unitary ℍ[ℝ]) (X := X)
    (Function.Injective (smithGysinPullback M (G := unitary ℍ[ℝ]) (A := (∅ : Set X)) 0) ∧
      ∀ n < 3,
        Function.Exact (smithGysinPullback M (G := unitary ℍ[ℝ]) (A := (∅ : Set X)) n)
          (smithGysinRestrict M (G := unitary ℍ[ℝ]) (A := (∅ : Set X)) n) ∧
        Function.Exact (smithGysinRestrict M (G := unitary ℍ[ℝ]) (A := (∅ : Set X)) n)
          (smithGysinFixedConnecting M (A := (∅ : Set X)) smul_empty_subset isClosed_empty n) ∧
        Function.Exact
          (smithGysinFixedConnecting M (A := (∅ : Set X)) smul_empty_subset isClosed_empty n)
          (smithGysinPullback M (G := unitary ℍ[ℝ]) (A := (∅ : Set X)) (n + 1))) ∧
    ∀ i : ℕ,
      Function.Exact (smithGysinPullback M (G := unitary ℍ[ℝ]) (A := (∅ : Set X)) (i + 3))
        (smithGysinMap₂ M smul_empty_subset isClosed_empty
          (quaternionThomIso M hfree hB smul_empty_subset isClosed_empty) i) ∧
      Function.Exact (smithGysinMap₂ M smul_empty_subset isClosed_empty
          (quaternionThomIso M hfree hB smul_empty_subset isClosed_empty) i)
        (smithGysinMap₃ M smul_empty_subset isClosed_empty
          (quaternionThomIso M hfree hB smul_empty_subset isClosed_empty) i) ∧
      Function.Exact (smithGysinMap₃ M smul_empty_subset isClosed_empty
          (quaternionThomIso M hfree hB smul_empty_subset isClosed_empty) i)
        (smithGysinPullback M (G := unitary ℍ[ℝ]) (A := (∅ : Set X)) (i + 4)) :=
  exercise_III_12_pair hfree hB smul_empty_subset isClosed_empty M

end UnitQuaternions

section Elementary

/-- **Exercise III.10** (p. 168). The group `ℤ_p ⊕ ℤ_p` cannot act semifreely on a finitistic mod
`p` cohomology `n`-sphere `X` with fixed set a mod `p` cohomology `r`-sphere, `−1 ≤ r < n`, where
`r = −1` means that the fixed set is empty: the group does not act freely outside `X^G`. -/
theorem exercise_III_10 {p : ℕ} [Fact p.Prime] {X : Type u} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] [MulAction (Multiplicative (ZMod p × ZMod p)) X]
    [ContinuousConstSMul (Multiplicative (ZMod p × ZMod p)) X] (hX : Finitistic X) {n : ℕ}
    (hS : IsModCohomologySphere p X n)
    (hF : IsEmpty (fixedPoints (Multiplicative (ZMod p × ZMod p)) X) ∨
      ∃ r < n, IsModCohomologySphere p (fixedPoints (Multiplicative (ZMod p × ZMod p)) X) r) :
    ¬ ∀ (g : Multiplicative (ZMod p × ZMod p)) (x : X),
      x ∉ fixedPoints (Multiplicative (ZMod p × ZMod p)) X → g • x = x → g = 1 :=
  not_semifree_of_card_eq_prime_sq hX Smith.card_zmod_prod Smith.not_isCyclic_zmod_prod
    hS hF

end Elementary

section QuotientSphere

open TauCeti AbstractSimplicialComplex TopComb.Smith CategoryTheory

/-- **Exercise III.3**, integral part and parity (p. 167). Let `G` be cyclic of prime order `p` and
let `K` be a finite-dimensional regular `G`-complex which is an integral homology `n`-sphere, with
no further assumption on `K^G`. Then `K^G` is a mod `p` homology `r`-sphere for some
`−1 ≤ r ≤ n` (empty for `r = −1`), and:
* if `n − r` is even, then `H_i(K/G; ℤ) ≅ ℤ` for `i = 0` and `i = n`, `H_i(K/G; ℤ) ≅ ℤ_p` for
  `i = r + 2, r + 4, …, n − 2`, and `H_i(K/G; ℤ) = 0` otherwise (for `n = 0` the two groups `ℤ` are
  in the same degree, `H_0(K/G; ℤ) ≅ ℤ ⊕ ℤ`);
* if `n − r` is odd, then `p = 2`, `H_i(K/G; ℤ) ≅ ℤ` for `i = 0`, `H_i(K/G; ℤ) ≅ ℤ_p` for
  `i = r + 2, r + 4, …, n − 1`, and `H_i(K/G; ℤ) = 0` otherwise;
* `n − r` is even if and only if `G` acts trivially on `H_n(K; ℤ)`. This is the statement for
  `p = 2`; for odd `p` both sides hold. -/
theorem exercise_III_3_integral {V : Type u} (K : AbstractSimplicialComplex V) (G : Type*)
    [Group G] [MulAction G V] [IsRegularAction K G] {p : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p) (hK : K.dimension < ⊤) {n : ℕ}
    (hsph : letI := orbitLinearOrder G V; IsIntHomologySphere K n) :
    letI := orbitLinearOrder G V
    letI := orbitQuotientLinearOrder G V
    letI H (i : ℕ) := (relChainComplex (K.quotient G) ⊥ ℤ).homology i
    ∃ r : ℤ, -1 ≤ r ∧ r ≤ n ∧
      ((r = -1 ∧ IsEmpty (fixedPoints G V)) ∨
        ∃ m : ℕ, r = m ∧ IsModHomologySphere p (fixedComplex G K) m) ∧
      (Even (n - r) →
        (n ≠ 0 → Nonempty (H 0 ≃+ ℤ) ∧ Nonempty (H n ≃+ ℤ)) ∧
        (n = 0 → Nonempty (H 0 ≃+ (Fin 2 → ℤ))) ∧
        (∀ i : ℕ, r + 2 ≤ i → (i : ℤ) ≤ n - 2 → Even (i - r) → Nonempty (H i ≃+ ZMod p)) ∧
        ∀ i : ℕ, i ≠ 0 → i ≠ n → ¬ (r + 2 ≤ i ∧ (i : ℤ) ≤ n - 2 ∧ Even (i - r)) →
          Subsingleton (H i)) ∧
      (Odd (n - r) →
        p = 2 ∧ Nonempty (H 0 ≃+ ℤ) ∧
        (∀ i : ℕ, r + 2 ≤ i → (i : ℤ) ≤ n - 1 → Even (i - r) → Nonempty (H i ≃+ ZMod p)) ∧
        ∀ i : ℕ, i ≠ 0 → ¬ (r + 2 ≤ i ∧ (i : ℤ) ≤ n - 1 ∧ Even (i - r)) →
          Subsingleton (H i)) ∧
      (Even (n - r) ↔ ∀ g : G, HomologicalComplex.homologyMap
        (relChainComplexSmul (K := K) (L := ⊥) ℤ g) n = 𝟙 _) := by
  let _ := orbitLinearOrder G V
  let _ := orbitQuotientLinearOrder G V
  have := isOrbitOrder_orbitLinearOrder G V
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ (Fact.out : p.Prime).ne_zero)
  let _ := Fintype.ofFinite G
  obtain ⟨g, hg⟩ := exists_generator_of_card_eq_prime hG
  have hS := SmithHypotheses.of_isRegularAction (K := K) hG hg
  have hK' := AbstractSimplicialComplex.dimension_lt_top_iff.mp hK
  obtain ⟨s, hs, hfix, hpar⟩ := exists_isFixedSphere hS hK' (hsph.isModHomologySphere p)
  have hH := isMixedGroup_quotient_homology hS hK' hsph hs hfix
  have hr : (s : ℤ) = (s - 1 : ℤ) + 1 := by ring
  have hodd := odd_iff_even_sub hr n
  refine ⟨s - 1, by omega, by omega, ?_, fun he => quotientSphere_homology_groups_of_even hH hr he,
    fun ho => ⟨?_, quotientSphere_homology_groups_of_odd hH hr ho⟩,
    hodd.symm.trans (odd_iff_forall_homologyMap_eq_id hS hK' hsph hs hfix)⟩
  · rcases hfix with ⟨rfl, h⟩ | ⟨m, rfl, h⟩
    · exact Or.inl ⟨by simp, h⟩
    · exact Or.inr ⟨m, by push_cast; ring, h⟩
  · by_contra hp
    exact Int.not_even_iff_odd.2 ho (hodd.1 (hpar hp))

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {G : Type*} [Group G]
  [Finite G] [MulAction G X] [ContinuousConstSMul G X] {p : ℕ} [Fact p.Prime]

/-- **Exercise III.3**, mod `p` part, in cohomology for finitistic spaces (p. 167). Let `G` be
cyclic of prime order `p`, acting on a finitistic space `X` which is a mod `p` cohomology
`n`-sphere, and suppose that `X^G` is a mod `p` cohomology `r`-sphere, `r < n`. Then
`Ȟⁱ(X/G; 𝔽_p) ≅ 𝔽_p` for `i = 0` and for `r + 2 ≤ i ≤ n`, and `Ȟⁱ(X/G; 𝔽_p) = 0` otherwise; here
`≅ 𝔽_p` and `= 0` are stated as rank `1` and rank `0`. The case `r = −1` is `X^G = ∅`, where the
formula reads `Ȟⁱ(X/G; 𝔽_p) ≅ 𝔽_p` for `0 ≤ i ≤ n`. -/
theorem exercise_III_3_cohomology (hG : Nat.card G = p) (hX : Finitistic X) {n : ℕ}
    (hsph : IsModCohomologySphere p X n) :
    (IsEmpty (fixedPoints G X) → ∀ i : ℕ,
      rankENat (ZMod p) (cohomology PUnit.{1} (orbitRel.Quotient G X) ∅
        (fieldCoeff.{0, u} (ZMod p)) i) = if i ≤ n then 1 else 0) ∧
    ∀ r < n, IsModCohomologySphere p (fixedPoints G X) r →
      ∀ i : ℕ, rankENat (ZMod p) (cohomology PUnit.{1} (orbitRel.Quotient G X) ∅
        (fieldCoeff.{0, u} (ZMod p)) i) = if i = 0 ∨ (r + 2 ≤ i ∧ i ≤ n) then 1 else 0 := by
  obtain ⟨g, hg⟩ := exists_generator_of_card_eq_prime hG
  refine ⟨fun hF i => ?_, fun r hr hF i => ?_⟩
  · rw [rankENat_quotient_cohomology_of_isFixedCohomologySphere hG hg hX hsph (Nat.zero_le _)
      (Or.inl ⟨rfl, hF⟩), quotientSphereBetti_zero]
    split_ifs <;> rfl
  · rw [rankENat_quotient_cohomology_of_isFixedCohomologySphere hG hg hX hsph (by omega)
      (Or.inr ⟨r, rfl, hF⟩), quotientSphereBetti_succ hr]
    split_ifs <;> rfl

/-- **Exercise III.3**, integral part and parity, in cohomology for finitistic spaces (p. 167). Let
`G` be cyclic of prime order `p`, acting on a finitistic space `X` which is an integral cohomology
`n`-sphere. Then `X^G` is a mod `p` cohomology `r`-sphere for some `−1 ≤ r ≤ n` (empty for
`r = −1`), and:
* if `n − r` is even, then `Ȟⁱ(X/G; ℤ) ≅ ℤ` for `i = 0` and `i = n`, `Ȟⁱ(X/G; ℤ) ≅ ℤ_p` for
  `i = r + 3, r + 5, …, n − 1`, and `Ȟⁱ(X/G; ℤ) = 0` otherwise (for `n = 0` the two groups `ℤ` are
  in the same degree, `Ȟ⁰(X/G; ℤ) ≅ ℤ ⊕ ℤ`);
* if `n − r` is odd, then `p = 2`, `Ȟⁱ(X/G; ℤ) ≅ ℤ` for `i = 0`, `Ȟⁱ(X/G; ℤ) ≅ ℤ_p` for
  `i = r + 3, r + 5, …, n`, and `Ȟⁱ(X/G; ℤ) = 0` otherwise;
* `n − r` is even if and only if `G` acts trivially on `Ȟⁿ(X; ℤ)`. -/
theorem exercise_III_3_cohomology_integral (hG : Nat.card G = p) (hX : Finitistic X) {n : ℕ}
    (hsph : IsIntCohomologySphere X n) :
    letI H (i : ℕ) := cohomology PUnit.{1} (orbitRel.Quotient G X) ∅ intCoeff.{u} i
    ∃ r : ℤ, -1 ≤ r ∧ r ≤ n ∧
      ((r = -1 ∧ IsEmpty (fixedPoints G X)) ∨
        ∃ m : ℕ, r = m ∧ IsModCohomologySphere p (fixedPoints G X) m) ∧
      (Even (n - r) →
        (n ≠ 0 → Nonempty (H 0 ≃+ ℤ) ∧ Nonempty (H n ≃+ ℤ)) ∧
        (n = 0 → Nonempty (H 0 ≃+ (Fin 2 → ℤ))) ∧
        (∀ i : ℕ, r + 3 ≤ i → (i : ℤ) ≤ n - 1 → Odd (i - r) → Nonempty (H i ≃+ ZMod p)) ∧
        ∀ i : ℕ, i ≠ 0 → i ≠ n → ¬ (r + 3 ≤ i ∧ (i : ℤ) ≤ n - 1 ∧ Odd (i - r)) →
          Subsingleton (H i)) ∧
      (Odd (n - r) →
        p = 2 ∧ Nonempty (H 0 ≃+ ℤ) ∧
        (∀ i : ℕ, r + 3 ≤ i → i ≤ n → Odd (i - r) → Nonempty (H i ≃+ ZMod p)) ∧
        ∀ i : ℕ, i ≠ 0 → ¬ (r + 3 ≤ i ∧ i ≤ n ∧ Odd (i - r)) → Subsingleton (H i)) ∧
      (Even (n - r) ↔ ∀ g : G, cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} n
        (continuous_const_smul g : Continuous fun x : X => g • x) (fun _ _ => rfl)
        (empty_subset _ : (∅ : Set X) ⊆ (fun x => g • x) ⁻¹' ∅) = 𝟙 _) := by
  let _ := Fintype.ofFinite G
  obtain ⟨s, hs, hfix, hpar⟩ := exists_isFixedCohomologySphere hG hX (hsph.isModCohomologySphere p)
  have hH := isMixedGroup_quotient_cohomology hG hX hsph hs hfix
  have hr : (s : ℤ) = (s - 1 : ℤ) + 1 := by ring
  have hodd := odd_iff_even_sub hr n
  refine ⟨s - 1, by omega, by omega, ?_,
    fun he => quotientSphere_cohomology_groups_of_even hH hr he,
    fun ho => ⟨?_, quotientSphere_cohomology_groups_of_odd hH hr ho⟩,
    hodd.symm.trans (odd_iff_forall_smulCohomologyMap_eq_id hG hX hsph hs hfix)⟩
  · rcases hfix with ⟨rfl, h⟩ | ⟨m, rfl, h⟩
    · exact Or.inl ⟨by simp, h⟩
    · exact Or.inr ⟨m, by push_cast; ring, h⟩
  · by_contra hp
    exact Int.not_even_iff_odd.2 ho (hodd.1 (hpar hp))

end QuotientSphere

end CompactTransformationGroups
