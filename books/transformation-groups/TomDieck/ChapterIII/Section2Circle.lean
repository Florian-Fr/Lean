module

public import TopComb.ClassifyingSpaces.Circle.RootsCohomology

/-!
# Chapter III, Section 2: the cohomology of `BS¹`, `BT(n)` and the map `Bℤ/m → BS¹`

T. tom Dieck, *Transformation Groups*, III.2, pp. 183–186: Proposition (2.1), Proposition (2.2),
Lemma (2.3), the Gysin sequences on pp. 184 and 185, the Euler class `e(γᵐ) = m c` (p. 185) and the
map `q^* : H*(BS¹) → H*(Bℤ/m)` (p. 186).

`BG` is the orbit space of Milnor's countable join `EG`, cohomology is singular cohomology, and
`CohomologyRing K X` is the graded ring `⨁ₙ Hⁿ(X; K)` with the cup product. The results of the book
are for `K = ℤ`; the proofs hold for every commutative ring `K`, and the Gysin sequences for all
coefficient modules `M`. The group `ℤ/m` is the group `circleRoots m` of the `m`-th roots of unity.
The bundle `γᵐ` is given by the `m`-th powers of the transition functions of `γ`; its total space is
`ES¹ ×_{S¹} Vᵐ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb Bundle

namespace TomDieck

/-! ### The circle -/

section Circle

variable (K : Type) [CommRing K]

/-- **Proposition (2.1)** (p. 183), for every commutative ring `K`: there is an isomorphism of
`K`-algebras `K[c] ≅ H*(BS¹; K)` that maps the variable to a class `c ∈ H²(BS¹; K)` and the
monomials of degree `k` to classes of degree `2k`. The class `c` is an Euler class of the universal
complex line bundle. -/
theorem proposition_III_2_1_ring :
    ∃ (c : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2)
      (e : Polynomial K ≃ₐ[K] CohomologyRing K (TopCat.of (MilnorJoin.Base Circle))),
      universalNumeration.IsLineEulerClass 1 c ∧ e Polynomial.X = cohomologyOf 2 c ∧
      ∀ (k : ℕ) (a : K), ∃ x, e (Polynomial.monomial k a) = cohomologyOf (2 * k) x :=
  ⟨circleChern K, circleRingEquiv K, isLineEulerClass_circleChern K, circleRingEquiv_X K,
    fun k a ↦ ⟨_, circleRingEquiv_monomial K k a⟩⟩

/-- **Proposition (2.1)** (p. 183): `H*(BS¹; ℤ) ≅ ℤ[c]` as graded rings, with the generator
`c ∈ H²(BS¹; ℤ)`. -/
theorem proposition_III_2_1 :
    ∃ (c : CohomologyGroup ℤ (TopCat.of (MilnorJoin.Base Circle)) 2)
      (e : Polynomial ℤ ≃ₐ[ℤ] CohomologyRing ℤ (TopCat.of (MilnorJoin.Base Circle))),
      universalNumeration.IsLineEulerClass 1 c ∧ e Polynomial.X = cohomologyOf 2 c ∧
      ∀ (k : ℕ) (a : ℤ), ∃ x, e (Polynomial.monomial k a) = cohomologyOf (2 * k) x :=
  proposition_III_2_1_ring ℤ

/-- **Proposition (2.1)**, additively: `H²ᵏ(BS¹; K)` is free of rank one with the generator `cᵏ`,
and the groups in odd degrees vanish. -/
theorem proposition_III_2_1_groups :
    (∀ k, Function.Bijective fun a : K ↦ a • circleChernPow K k) ∧
    ∀ n, Odd n → Subsingleton (CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) n) :=
  ⟨bijective_smul_circleChernPow K, fun _ ↦ subsingleton_cohomology_circle_of_odd K⟩

variable {K}

/-- **The Gysin sequence of `ES¹ → BS¹`** (p. 184): with `c` the Euler class of the universal line
bundle, the sequence `Hⁱ(BS¹) → Hⁱ⁺²(BS¹) → Hⁱ⁺²(ES¹) → Hⁱ⁺¹(BS¹) → ⋯` with the maps `a ↦ a ⌣ c`,
`p^*` and `ψ` is exact, for all coefficients `M`, and `p^*` is injective in degrees `0` and `1`. -/
theorem unnumbered_III_2_p184_gysin (M : ModuleCat.{0} K) :
    (∃ ψ : ∀ n p, n + 1 = p + 2 →
      ((TopCat.of (MilnorJoin Circle)).singularCohomology (ModuleCat.of K K) K M n
        →ₗ[K] (TopCat.of (MilnorJoin.Base Circle)).singularCohomology (ModuleCat.of K K) K M p),
      (∀ p n (h : p + 2 = n), Function.Exact (cupRight M (circleChern K) p n h)
        (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
          (TopCat.ofHom ⟨CircleNumeration.proj (P := MilnorJoin Circle),
            continuous_quotient_mk'⟩) n)) ∧
      (∀ n p (h : n + 1 = p + 2), Function.Exact
        (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
          (TopCat.ofHom ⟨CircleNumeration.proj (P := MilnorJoin Circle),
            continuous_quotient_mk'⟩) n) (ψ n p h)) ∧
      ∀ n p (h : n + 1 = p + 2),
        Function.Exact (ψ n p h) (cupRight M (circleChern K) p (n + 1) h.symm)) ∧
    ∀ n < 2, Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := M) (TopCat.ofHom ⟨CircleNumeration.proj (P := MilnorJoin Circle),
        continuous_quotient_mk'⟩) n) :=
  (isLineEulerClass_circleChern K).exists_gysin M

/-- **Periodicity** (p. 184): multiplication by `c` is an isomorphism `Hⁱ(BS¹; M) → Hⁱ⁺²(BS¹; M)`
for `i ≥ 0` and all coefficients `M`. -/
theorem unnumbered_III_2_p184_periodicity (M : ModuleCat.{0} K) (i : ℕ) :
    Function.Bijective (cupRight M (circleChern K) i (i + 2) rfl) :=
  bijective_cup_circleChern M i

end Circle

/-! ### The torus -/

section Torus

variable (K : Type) [CommRing K] (n : ℕ)

/-- **Proposition (2.2)** (p. 185), for every commutative ring `K`: an isomorphism of `K`-algebras
`K[t₁, …, tₙ] ≅ H*(BT(n); K)` with `tᵢ = Bᵢ^* c ∈ H²(BT(n); K)`, where `Bᵢ = B(prᵢ)`. It maps the
homogeneous polynomials of degree `d` to classes of degree `2d`. -/
theorem proposition_III_2_2_ring :
    ∃ e : MvPolynomial (Fin n) K ≃ₐ[K]
      CohomologyRing K (TopCat.of (MilnorJoin.Base (Fin n → Circle))),
      (∀ i, e (MvPolynomial.X i) = cohomologyOf 2
        (cohomologyMap (TopCat.ofHom (classifyingMap (torusProj i))) 2 (circleChern K))) ∧
      ∀ (d : ℕ) (f : MvPolynomial (Fin n) K), f.IsHomogeneous d →
        ∃ x, e f = cohomologyOf (2 * d) x :=
  ⟨torusRingEquiv K n, torusRingEquiv_X K, fun _ _ hf ↦ ⟨_, torusRingEquiv_of_isHomogeneous hf⟩⟩

/-- **Proposition (2.2)** (p. 185): `H*(BT(n); ℤ) ≅ ℤ[t₁, …, tₙ]` as graded rings, with
`tᵢ = Bᵢ^* c ∈ H²(BT(n); ℤ)`. -/
theorem proposition_III_2_2 :
    ∃ e : MvPolynomial (Fin n) ℤ ≃ₐ[ℤ]
      CohomologyRing ℤ (TopCat.of (MilnorJoin.Base (Fin n → Circle))),
      (∀ i, e (MvPolynomial.X i) = cohomologyOf 2
        (cohomologyMap (TopCat.ofHom (classifyingMap (torusProj i))) 2 (circleChern ℤ))) ∧
      ∀ (d : ℕ) (f : MvPolynomial (Fin n) ℤ), f.IsHomogeneous d →
        ∃ x, e f = cohomologyOf (2 * d) x :=
  proposition_III_2_2_ring ℤ n

end Torus

/-! ### The cyclic groups -/

section Cyclic

variable (m : ℕ)

/-- **The bundle `γᵐ`** (p. 185): its transition functions are the `m`-th powers of those of `γ`, in
the sense that they are compatible with the product `z₁ ⊗ ⋯ ⊗ z_m ↦ z₁ ⋯ z_m` of `m` factors, and
its total space is `ES¹ ×_{S¹} Vᵐ`, where `Vᵐ` is `ℂ` with the action `(λ, z) ↦ λᵐ z`. -/
theorem unnumbered_III_2_p185_power :
    (∀ (i j : ℕ) (b) (z : Fin m → ℂ), (universalNumeration.powerLine m).coordChange i j b
      (∏ k, z k) =
      ∏ k, (universalNumeration.powerLine 1).coordChange i j b (z k)) ∧
    Nonempty (BalancedProduct Circle (MilnorJoin Circle) (CirclePowerRep m) ≃ₜ
      TotalSpace ℂ (universalNumeration.powerLine m).Fiber) :=
  ⟨fun i j b z ↦ universalNumeration.powerLine_coordChange_prod m i j b z,
    ⟨universalNumeration.balancedHomeomorph m⟩⟩

variable {m} (hm : m ≠ 0)

include hm

/-- **Lemma (2.3)** (p. 185), `m ≥ 1`: the sphere bundle `S(γᵐ) → BS¹` is isomorphic to
`q : ES¹/G → BS¹` for the group `G` of the `m`-th roots of unity. The homeomorphism maps the orbit
of `e` to the class of `(e, 1)`. -/
theorem lemma_III_2_3 :
    ∃ Φ : RootsOrbit m ≃ₜ sphereBundle ℂ (universalNumeration.powerLine m).Fiber,
      (∀ y, sphereBundleProj ℂ (universalNumeration.powerLine m).Fiber (Φ y) =
        rootsOrbitProj m y) ∧
      ∀ e : MilnorJoin Circle, (Φ (Quotient.mk _ e)).1 = universalNumeration.balancedHomeomorph m
        (BalancedProduct.mk Circle e (CirclePowerRep.one m)) :=
  ⟨universalNumeration.rootsQuotientHomeomorph m hm, fun y ↦ Quotient.inductionOn y fun x ↦
    universalNumeration.sphereBundleProj_rootsQuotientHomeomorph m hm x, fun _ ↦ rfl⟩

/-- **The model `ES¹/G` of `BG`** (p. 185), for the group `G` of the `m`-th roots of unity: there is
a homotopy equivalence `BG ≃ ES¹/G` under which `q : ES¹/G → BS¹` is the map `BG → BS¹` induced by
the inclusion `G ⊂ S¹`. -/
theorem unnumbered_III_2_p185_model :
    ∃ Ψ : ContinuousMap.HomotopyEquiv (MilnorJoin.Base (circleRoots m)) (RootsOrbit m),
      ∀ x, rootsOrbitProj m (Ψ x) = classifyingMap (rootsIncl m) x :=
  ⟨rootsClassifyingEquiv hm, rootsProj_rootsClassifyingEquiv hm⟩

variable (K : Type) [CommRing K]

omit hm in
/-- **The Euler class `e(γᵐ) = m c`** (p. 185), where `c = e(γ)`. -/
theorem unnumbered_III_2_p185_euler (m : ℕ) :
    universalNumeration.IsLineEulerClass 1 (circleChern K) ∧
      universalNumeration.IsLineEulerClass m (m • circleChern K) :=
  ⟨isLineEulerClass_circleChern K, isLineEulerClass_smul_circleChern K m⟩

variable {K} (M : ModuleCat.{0} K)

/-- **The Gysin sequence of `S(γᵐ) → BS¹`** (p. 185), `m ≥ 1`, with `S(γᵐ) = ES¹/G`:
`Hⁱ⁻¹(Sγᵐ) → Hⁱ⁻²(BS¹) → Hⁱ(BS¹) → Hⁱ(Sγᵐ)` with the middle map `a ↦ m (a ⌣ c)` is exact, for all
coefficients `M`. -/
theorem unnumbered_III_2_p185_gysin :
    (∃ ψ : ∀ n p, n + 1 = p + 2 →
      ((TopCat.of (RootsOrbit m)).singularCohomology (ModuleCat.of K K) K M n
        →ₗ[K] (TopCat.of (MilnorJoin.Base Circle)).singularCohomology (ModuleCat.of K K) K M p),
      (∀ p n (h : p + 2 = n), Function.Exact (m • cupRight M (circleChern K) p n h)
        (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
          (TopCat.ofHom (rootsOrbitProj m)) n)) ∧
      (∀ n p (h : n + 1 = p + 2), Function.Exact
        (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
          (TopCat.ofHom (rootsOrbitProj m)) n) (ψ n p h)) ∧
      ∀ n p (h : n + 1 = p + 2),
        Function.Exact (ψ n p h) (m • cupRight M (circleChern K) p (n + 1) h.symm)) ∧
    ∀ n < 2, Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := M) (TopCat.ofHom (rootsOrbitProj m)) n) :=
  exists_gysin_rootsProj M hm

variable (K) in
omit M in
/-- **The map `q^*`** (p. 186) for coefficients `K` in which `m` is not a zero divisor, for example
`K = ℤ`: `q^*` is surjective in even degrees; with `tⁱ = q^* cⁱ` the group `H²ⁱ(Sγᵐ; K)` is
generated by `tⁱ`, with `a tⁱ = 0` if and only if `m` divides `a` for `i ≥ 1`, and it is free on
`t⁰ = 1` for `i = 0`; the groups in odd degrees vanish. -/
theorem unnumbered_III_2_p186_chern (hK : IsLeftRegular (m : K)) :
    (∀ i, Function.Surjective (cohomologyMap (K := K) (TopCat.ofHom (rootsOrbitProj m)) (2 * i))) ∧
    (∀ i, cohomologyOf (2 * i) (rootsChernPow K m i) = cohomologyOf 2 (cohomologyMap
      (TopCat.ofHom (rootsOrbitProj m)) 2 (circleChern K)) ^ i) ∧
    (∀ i, Function.Surjective fun a : K ↦ a • rootsChernPow K m i) ∧
    (∀ i ≠ 0, ∀ a : K, a • rootsChernPow K m i = 0 ↔ (m : K) ∣ a) ∧
    (Function.Bijective fun a : K ↦ a • rootsChernPow K m 0) ∧
    ∀ n, Odd n → Subsingleton (CohomologyGroup K (TopCat.of (RootsOrbit m)) n) :=
  ⟨surjective_rootsProj_even K hm, cohomologyOf_rootsChernPow K m,
    surjective_smul_rootsChernPow K hm,
    fun _ hi a ↦ smul_rootsChernPow_eq_zero_iff K hm hi a, bijective_smul_rootsChernPow_zero K hm,
    fun _ hn ↦ subsingleton_cohomology_roots_of_odd K hm hK hn⟩

/-- **The split Gysin sequence** (p. 186): if `m = 0` in `K`, for example for `K = ℤ/p` and `m = p`,
the sequences `0 → Hⁱ(BS¹; M) → Hⁱ(Sγᵐ; M) → Hⁱ⁻¹(BS¹; M) → 0` are exact. -/
theorem unnumbered_III_2_p186_split (hK : (m : K) = 0) :
    ∃ ψ : ∀ n p, n = p + 1 →
      ((TopCat.of (RootsOrbit m)).singularCohomology (ModuleCat.of K K) K M n
        →ₗ[K] (TopCat.of (MilnorJoin.Base Circle)).singularCohomology (ModuleCat.of K K) K M p),
      (∀ n, Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
        (M := M) (TopCat.ofHom (rootsOrbitProj m)) n)) ∧
      (∀ n p (h : n = p + 1), Function.Exact
        (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
          (TopCat.ofHom (rootsOrbitProj m)) n) (ψ n p h)) ∧
      ∀ n p (h : n = p + 1), Function.Surjective (ψ n p h) :=
  exists_split_gysin_rootsProj M hm hK

end Cyclic

end TomDieck
