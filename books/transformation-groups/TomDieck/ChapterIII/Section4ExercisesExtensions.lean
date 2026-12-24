module

public import TopComb.Cohomology.PeriodicExtensions.EulerExtension
public import TopComb.Cohomology.PeriodicExtensions.SemidirectGrading

/-!
# Section III.4: Exercises 1 and 3 of (4.45)

## Exercise 1

T. tom Dieck, *Transformation Groups*, p. 208, Exercise 1 of (4.45): the cellular chain complex of
a free `G`-complex `X` of dimension `n - 1`, homotopy equivalent to `Sⁿ⁻¹` and with trivial action
on `Hₙ₋₁(X; ℤ)`, is an exact sequence `0 → ℤ → Cₙ₋₁ → ⋯ → C₀ → ℤ → 0`. Its class in
`Extⁿ(ℤ, ℤ) ≅ Hⁿ(BG; ℤ)` is compared with the Euler class of (4.44).

The exercise leaves the sign convention open. Two conventions are treated.

* The class represented by the cocycle `g : Pₙ → ℤ`, where `f : P → C` is a chain map from a
  projective resolution of `ℤ` over the identity of `ℤ` and `f ∘ d = ι ∘ g` on `Pₙ`. This is the
  Euler class: `TomDieck.exercise_III_4_45_1_cocycle`.
* The product of the classes of the short exact sequences of cycles, for the products and the
  extension classes of Mathlib. This is `(-1)^(n(n+1)/2)` times the Euler class:
  `TomDieck.exercise_III_4_45_1`.

Below the sphere has dimension `m + 1`, so that `n = m + 2`. For `n = 1` the hypotheses hold only
for the trivial group.

## Exercise 3

Let `p` be an odd prime and `G = ℤ/p ⋊ ℤ/q` for an injective homomorphism `φ : ℤ/q → Aut(ℤ/p)`, so
that `q` divides `p - 1`. The exercise (pp. 208-209) is stated for an odd prime `q`; this is not
used.

* `H^*(BG; 𝔽_p) = 𝔽_p[u] ⊗ Λ(v)` with `u` of degree `2q` and `v` of degree `2q - 1`:
  `TomDieck.exercise_III_4_45_3_ring`. The formula `H^*(BG; 𝔽_p) = 𝔽_p[u]` of the exercise is read
  as a statement on the classes of even degree (`TomDieck.exercise_III_4_45_3_even`) or on the
  quotient by the nilpotent elements (`TomDieck.exercise_III_4_45_3_reduced`).
* There is exactly one homomorphism of algebras `η : H^*(BG; 𝔽_p) → 𝔽_p` with `η(u) = 1`, and it is
  zero in the degrees not divisible by `2q`: `TomDieck.exercise_III_4_45_3_eta`.
* The analogue of (4.34) is `H_G^*(X; 𝔽_p) ⊗_{H^*(BG; 𝔽_p)} (𝔽_p)_η ≅ H^*(X^{ℤ/p}; 𝔽_p)`, for
  `G`-spaces satisfying the hypotheses of the localization theorem for `ℤ/p`:
  `TomDieck.exercise_III_4_45_3`. Here `ℤ/p` is not central and `ℤ/q` acts on `X^{ℤ/p}`. The grading
  by `ℤ/2q` corresponds to a grading of `H^*(X^{ℤ/p}; 𝔽_p)` which combines the degree and the
  characters of `ℤ/q`: `TomDieck.exercise_III_4_45_3_graded`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Abelian TopComb TopComb.SpherePeriod TopComb.PeriodicExtensions

namespace TomDieck

universe w

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  (K : GCWComplex G (Set.univ : Set X)) (hfree : ∀ x : X, MulAction.stabilizer G x = ⊥)
  {m : ℕ} (hdim : ∀ i > m + 1, IsEmpty (K.cell i))
  (e : ContinuousMap.HomotopyEquiv X (TopCat.sphere.{0} (m + 1)))
  (ho : ∀ (g : G) x, (homologyRep G ℤ X (m + 1)).ρ g x = x)

/-- The cellular chains of `X` as a complex of `ℤG`-modules with the homology of a sphere. -/
abbrev sphereChains : Oriented (K.cellularChains ℤ) (m + 1) :=
  resolution K hfree ⟨m + 1, hdim⟩ (homotopySphere e ho)

include hdim in
theorem isZero_sphereChains : IsZero ((K.cellularChains ℤ).X (m + 1 + 1)) :=
  have := hdim (m + 1 + 1) (Nat.lt_succ_self _)
  K.isZero_cellularChains_X_of_isEmpty ℤ (m + 1 + 1)

/-- The map `ι : ℤ → Cₙ₋₁` onto the cycles. -/
abbrev sphereInclusion : Rep.trivial ℤ G ℤ ⟶ (K.cellularChains ℤ).X (m + 1) :=
  fundamentalCycle (sphereChains K hfree hdim e ho) (isZero_sphereChains K hdim)

/-- The augmentation `ε : C₀ → ℤ`. -/
abbrev sphereAugmentation : (K.cellularChains ℤ).X 0 ⟶ Rep.trivial ℤ G ℤ :=
  augment (sphereChains K hfree hdim e ho) (𝟙 _)

/-- **Exercise III(4.45).1** (p. 208), the sequence `0 → ℤ → Cₙ₋₁ → ⋯ → C₀ → ℤ → 0` is exact. -/
theorem exercise_III_4_45_1_exact :
    Mono (sphereInclusion K hfree hdim e ho) ∧ Epi (sphereAugmentation K hfree hdim e ho) ∧
      (∃ w : sphereInclusion K hfree hdim e ho ≫ (K.cellularChains ℤ).d (m + 1) m = 0,
        (ShortComplex.mk _ _ w).Exact) ∧
      (∀ i < m, (ShortComplex.mk _ _ ((K.cellularChains ℤ).d_comp_d (i + 2) (i + 1) i)).Exact) ∧
      ∃ w : (K.cellularChains ℤ).d 1 0 ≫ sphereAugmentation K hfree hdim e ho = 0,
        (ShortComplex.mk _ _ w).Exact := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := exact_sequence (sphereChains K hfree hdim e ho)
    (isZero_sphereChains K hdim)
  exact ⟨h1, h2, ⟨_, h3 m (fundamentalCycle_d _ _ _) rfl⟩, fun i hi => h4 i (by lia),
    ⟨_, h5 (d_augment _)⟩⟩

variable [Fintype G] [HasExt.{w} (Rep.{0} ℤ G)]

/-- **Exercise III(4.45).1** (p. 208). For `n = m + 2`, the class of the exact sequence in
`Extⁿ(ℤ, ℤ) ≅ Hⁿ(BG; ℤ)` is `(-1)^(n(n+1)/2) e(X)`, if the class of an exact sequence is the
product of the classes of its short exact pieces in Mathlib's conventions. -/
theorem exercise_III_4_45_1 :
    extClassifying G (m + 1) (extensionClass (sphereChains K hfree hdim e ho)) =
      (-1 : ℤ) ^ ((m + 2) * (m + 3) / 2) •
        baseEuler K hfree ⟨m + 1, hdim⟩ (homotopySphere e ho) :=
  extClassifying_extensionClass _

/-- **Exercise III(4.45).1** (p. 208), without a sign. For a projective resolution `P` of `ℤ`, a
chain map `φ : P → C` over the identity of `ℤ` and `g : Pₙ → ℤ` with `ι ∘ g = φ ∘ d`, `n = m + 2`,
the class of `g` is the Euler class. Such `φ` and `g` exist. -/
theorem exercise_III_4_45_1_cocycle (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) :
    (∃ (φ : PartialMap P (sphereChains K hfree hdim e ho))
        (g : P.complex.X (m + 2) ⟶ Rep.trivial ℤ G ℤ),
        g ≫ sphereInclusion K hfree hdim e ho = P.complex.d (m + 2) (m + 1) ≫ φ.f (m + 1)) ∧
      ∀ (φ : PartialMap P (sphereChains K hfree hdim e ho))
        (g : P.complex.X (m + 2) ⟶ Rep.trivial ℤ G ℤ),
        g ≫ sphereInclusion K hfree hdim e ho = P.complex.d (m + 2) (m + 1) ≫ φ.f (m + 1) →
        ∃ hg : P.complex.d (m + 3) (m + 2) ≫ g = 0,
          extClassifying G (m + 1) (P.extMk g (m + 3) rfl hg) =
            baseEuler K hfree ⟨m + 1, hdim⟩ (homotopySphere e ho) := by
  refine ⟨?_, fun φ g hg => ?_⟩
  · obtain ⟨φ⟩ := PartialMap.nonempty P (sphereChains K hfree hdim e ho)
    exact ⟨φ, φ.topCocycle, PartialMap.topCocycle_comp _ _ φ⟩
  · obtain rfl := PartialMap.topCocycle_unique _ _ φ g hg
    exact ⟨φ.d_topCocycle, extClassifying_topCocycle φ⟩

/-! ### Exercise 3 -/

section Exercise3

open TauCeti AlgebraicTopology SemidirectProduct Polynomial
open Volovikov.Periodicity (Cg Fp)
open CyclicCohomologyRing (Coh)

variable {p q : ℕ} [Fact p.Prime] [NeZero q] (φ : Cg q →* MulAut (Cg p))

/-- The cohomology ring `H^*(BG; 𝔽_p)` of `G = ℤ/p ⋊ ℤ/q`. -/
abbrev SemidirectRing : Type :=
  CohomologyRing (ZMod p) (TopCat.of (classifyingSpace (Cg p ⋊[φ] Cg q)))

/-- The restriction `H^*(BG; 𝔽_p) → H^*(Bℤ/p; 𝔽_p)`. -/
abbrev semidirectRestriction :
    SemidirectRing φ →ₐ[ZMod p] CohomologyRing (ZMod p) (TopCat.of (classifyingSpace (Cg p))) :=
  cohomologyRingMap (TopCat.ofHom (inl : Cg p →* Cg p ⋊[φ] Cg q).classifyingSpaceMap)

/-- `u ∈ H^(2q)(BG; 𝔽_p)` and `v ∈ H^(2q-1)(BG; 𝔽_p)` are the classes with the restrictions
`t^q` and `t^(q-1) s` to `ℤ/p`. -/
structure SemidirectGenerators (t : Coh p 2) (s : Coh p 1)
    (u : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace (Cg p ⋊[φ] Cg q))) (2 * q))
    (v : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace (Cg p ⋊[φ] Cg q))) (2 * q - 1)) :
    Prop where
  restriction_u : semidirectRestriction φ (cohomologyOf _ u) = baseOf p 2 t ^ q
  restriction_v :
    semidirectRestriction φ (cohomologyOf _ v) = baseOf p 2 t ^ (q - 1) * baseOf p 1 s

variable (hφ : Function.Injective φ) {t : Coh p 2} {s : Coh p 1}

theorem card_cyclic : Fintype.card (Cg q) = q := by
  rw [Fintype.card_multiplicative, ZMod.card]

omit [NeZero q] in
theorem semidirectRestriction_eq : semidirectRestriction φ = (baseModel p φ).resRing := by
  rw [CoverModel.resRing, baseModel_map]

include hφ

/-- The order `q` divides `p - 1`. -/
theorem exercise_III_4_45_3_dvd : q ∣ p - 1 := by
  have h := card_dvd_sub_one φ hφ
  rwa [card_cyclic] at h

/-- The generators exist and are unique. -/
theorem exercise_III_4_45_3_generators (t : Coh p 2) (s : Coh p 1) :
    ∃! w : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace (Cg p ⋊[φ] Cg q))) (2 * q) ×
        CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace (Cg p ⋊[φ] Cg q))) (2 * q - 1),
      SemidirectGenerators φ t s w.1 w.2 := by
  let := invertibleOfNonzero (card_ne_zero_of_injective φ hφ)
  have h1 : ∀ n, Fintype.card (Cg q) = n →
      ∃ u : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace (Cg p ⋊[φ] Cg q))) (2 * n),
        (baseModel p φ).resRing (cohomologyOf _ u) = baseOf p 2 t ^ n := by
    rintro _ rfl
    exact ⟨_, resRing_evenGen φ t⟩
  have h2 : ∀ n e, Fintype.card (Cg q) = n → 2 * (n - 1) + 1 = e →
      ∃ v : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace (Cg p ⋊[φ] Cg q))) e,
        (baseModel p φ).resRing (cohomologyOf _ v) = baseOf p 2 t ^ (n - 1) * baseOf p 1 s := by
    rintro _ _ rfl rfl
    exact ⟨_, resRing_oddGen φ t s⟩
  have hq : 0 < q := NeZero.pos q
  obtain ⟨u, hu⟩ := h1 q card_cyclic
  obtain ⟨v, hv⟩ := h2 q (2 * q - 1) card_cyclic (by omega)
  rw [← semidirectRestriction_eq] at hu hv
  refine ⟨(u, v), ⟨hu, hv⟩, fun w hw => ?_⟩
  have hi := injective_resRing φ
  rw [← semidirectRestriction_eq] at hi
  exact Prod.ext (DirectSum.of_injective _ (hi (hw.restriction_u.trans hu.symm)))
    (DirectSum.of_injective _ (hi (hw.restriction_v.trans hv.symm)))

variable {φ}
variable {u : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace (Cg p ⋊[φ] Cg q))) (2 * q)}
  {v : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace (Cg p ⋊[φ] Cg q))) (2 * q - 1)}
  (hu : SemidirectGenerators φ t s u v) (ht : t ≠ 0) (hs : s ≠ 0) (hp : p ≠ 2)

include hu

omit hφ in
theorem SemidirectGenerators.eq [Invertible (Fintype.card (Cg q) : ZMod p)] :
    cohomologyOf _ u = evenGen φ t ∧ cohomologyOf _ v = oddGen φ t s := by
  have hi := injective_resRing φ
  refine ⟨hi ?_, hi ?_⟩
  · rw [resRing_evenGen, ← semidirectRestriction_eq, hu.restriction_u, card_cyclic]
  · rw [resRing_oddGen, ← semidirectRestriction_eq, hu.restriction_v, card_cyclic]

include ht hs hp

theorem SemidirectGenerators.isExteriorPolynomial :
    IsExteriorPolynomial (ZMod p) (cohomologyOf _ u) (cohomologyOf _ v) := by
  let := invertibleOfNonzero (card_ne_zero_of_injective φ hφ)
  rw [(hu.eq).1, (hu.eq).2]
  exact isExteriorPolynomial_semidirect φ hφ ht hs hp

/-- **Exercise III(4.45).3** (p. 208), the cohomology ring: `H^*(BG; 𝔽_p) = 𝔽_p[u] ⊗ Λ(v)` for
`G = ℤ/p ⋊ ℤ/q`, with `u` of degree `2q` and `v` of degree `2q - 1`. The elements `uᵏ` and `uᵏ v`
form a basis, `u` is central and `v² = 0`. -/
theorem exercise_III_4_45_3_ring :
    (Function.Bijective fun f : (ZMod p)[X] × (ZMod p)[X] =>
      aeval (cohomologyOf _ u : SemidirectRing φ) f.1 +
        aeval (cohomologyOf _ u : SemidirectRing φ) f.2 * cohomologyOf _ v) ∧
      (∀ x : SemidirectRing φ, Commute x (cohomologyOf _ u)) ∧
      (cohomologyOf _ v * cohomologyOf _ v : SemidirectRing φ) = 0 :=
  have h := hu.isExteriorPolynomial hφ ht hs hp
  ⟨h.bijective, commute_of_even (even_two_mul q) u, h.mul_self⟩

/-- **Exercise III(4.45).3**, first reading of `H^*(BG; 𝔽_p) = 𝔽_p[u]`: the classes with components
in even degrees only are the polynomials in `u`, and `u` satisfies no polynomial relation. -/
theorem exercise_III_4_45_3_even :
    Function.Injective (aeval (R := ZMod p) (cohomologyOf _ u : SemidirectRing φ)) ∧
      ∀ y : SemidirectRing φ, (∃ f : (ZMod p)[X], aeval (cohomologyOf _ u) f = y) ↔
        ∀ m, Odd m → y m = 0 := by
  have h := hu.isExteriorPolynomial hφ ht hs hp
  have hq : 0 < q := NeZero.pos q
  refine ⟨Function.LeftInverse.injective h.toPolynomial_aeval, fun y => ?_⟩
  refine mem_range_aeval_iff h (by omega) (by omega) (even_two_mul q) (fun k => ?_) y
  let := invertibleOfNonzero (card_ne_zero_of_injective φ hφ)
  rw [(hu.eq).1, (hu.eq).2]
  exact evenGen_pow_mul_ne_zero φ ht hs k

/-- **Exercise III(4.45).3**, second reading of `H^*(BG; 𝔽_p) = 𝔽_p[u]`: the quotient of
`H^*(BG; 𝔽_p)` by the nilpotent elements is the polynomial ring in the image of `u`. -/
theorem exercise_III_4_45_3_reduced :
    ∃ ρ : SemidirectRing φ →ₐ[ZMod p] (ZMod p)[X], Function.Surjective ρ ∧
      ρ (cohomologyOf _ u) = Polynomial.X ∧ ∀ x, ρ x = 0 ↔ IsNilpotent x :=
  have h := hu.isExteriorPolynomial hφ ht hs hp
  ⟨h.toPolynomial, h.surjective_toPolynomial, h.toPolynomial_U, fun x => (h.isNilpotent_iff x).symm⟩

theorem SemidirectGenerators.eta_eq (η : SemidirectRing φ →ₐ[ZMod p] ZMod p)
    (hη : η (cohomologyOf _ u) = 1) :
    η = (hu.isExteriorPolynomial hφ ht hs hp).evalOne := by
  have h := hu.isExteriorPolynomial hφ ht hs hp
  refine h.algHom_ext _ _ (hη.trans h.evalOne_U.symm) (Eq.trans ?_ h.evalOne_V.symm)
  have h1 := congrArg η h.mul_self
  rw [map_mul, map_zero] at h1
  exact mul_self_eq_zero.mp h1

/-- **Exercise III(4.45).3**, the homomorphism `η`: there is exactly one homomorphism of algebras
`H^*(BG; 𝔽_p) → 𝔽_p` with `u ↦ 1`. It is zero in the degrees not divisible by `2q`, so it is a
homomorphism of algebras graded by `ℤ/2q`, with `𝔽_p` in degree `0`. -/
theorem exercise_III_4_45_3_eta :
    ∃! η : SemidirectRing φ →ₐ[ZMod p] ZMod p, η (cohomologyOf _ u) = 1 ∧
      ∀ m x, ¬ 2 * q ∣ m → η (cohomologyOf m x) = 0 := by
  have h := hu.isExteriorPolynomial hφ ht hs hp
  refine ⟨h.evalOne, ⟨h.evalOne_U, fun m x hm => evalOne_eq_zero h ?_ hm⟩,
    fun η hη => hu.eta_eq hφ ht hs hp η hη.1⟩
  let := invertibleOfNonzero (card_ne_zero_of_injective φ hφ)
  have h1 := isMonomialClass_semidirect φ hφ ht hs m x
  rw [← (hu.eq).1, ← (hu.eq).2, card_cyclic] at h1
  have hq : 0 < q := NeZero.pos q
  rwa [show 2 * (q - 1) + 1 = 2 * q - 1 by omega] at h1

variable (η : SemidirectRing φ →ₐ[ZMod p] ZMod p) (hη : η (cohomologyOf _ u) = 1)
  (X : Type) [TopologicalSpace X] [MulAction (Cg p ⋊[φ] Cg q) X]
  [ContinuousConstSMul (Cg p ⋊[φ] Cg q) X]

include hη

omit hp in
/-- The value of the homomorphism of (4.34) on the classes of `BG`. -/
theorem exercise_III_4_45_3_base (hp : p ≠ 2) (b : SemidirectRing φ) :
    semidirectSpecialization φ ht hs X (semidirectBaseMap φ X b) =
      algebraMap (ZMod p) _ (η b) := by
  let := invertibleOfNonzero (card_ne_zero_of_injective φ hφ)
  rw [semidirectSpecialization_base φ hφ ht hs hp]
  congr 1
  have h1 : semidirectEta φ hφ ht hs hp (cohomologyOf _ u) = 1 := by
    rw [(hu.eq).1]
    exact IsExteriorPolynomial.evalOne_U _
  rw [hu.eta_eq hφ ht hs hp η hη, hu.eta_eq hφ ht hs hp _ h1]

variable [T2Space X]
  (htaut : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) (Restrict φ X)))
  (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
    (subMulActionCompl (fixedSetSubMulAction (Cg p) (Restrict φ X))))

include htaut hfin

/-- **Exercise III(4.45).3**, the analogue of (4.34) for `G = ℤ/p ⋊ ℤ/q`:
`H_G^*(X; 𝔽_p) ⊗_{H^*(BG; 𝔽_p)} (𝔽_p)_η ≅ H^*(X^{ℤ/p}; 𝔽_p)`. The isomorphism is induced by a
homomorphism of algebras `Θ`, namely restriction to `ℤ/p` and to `X^{ℤ/p}` followed by evaluation at
`t = 1`, `s = 0`: it is surjective, it is `η` on the classes of `BG`, and its kernel is spanned by
the elements `b x - η(b) x`. -/
theorem exercise_III_4_45_3 :
    Function.Surjective (semidirectSpecialization φ ht hs X) ∧
      (∀ b, semidirectSpecialization φ ht hs X (semidirectBaseMap φ X b) =
        algebraMap (ZMod p) _ (η b)) ∧
      ∀ x, semidirectSpecialization φ ht hs X x = 0 ↔
        x ∈ Submodule.span (ZMod p) {z | ∃ b y, z = semidirectBaseMap φ X b * y - η b • y} := by
  let := invertibleOfNonzero (card_ne_zero_of_injective φ hφ)
  refine ⟨surjective_semidirectSpecialization φ hφ ht hs hp X htaut hfin,
    exercise_III_4_45_3_base hφ hu ht hs η hη X hp, fun x => ?_⟩
  have h1 : semidirectEta φ hφ ht hs hp (cohomologyOf _ u) = 1 := by
    rw [(hu.eq).1]
    exact IsExteriorPolynomial.evalOne_U _
  rw [semidirectSpecialization_eq_zero_iff φ hφ ht hs hp X htaut hfin,
    hu.eta_eq hφ ht hs hp η hη, ← hu.eta_eq hφ ht hs hp _ h1]
  rfl

omit hη hu in
/-- **Exercise III(4.45).3**, the grading by `ℤ/2q`. Let `h ∈ ℤ/q` act on `ℤ/p` as multiplication by
`χ(h) ∈ 𝔽_p`. The classes of `H_G^*(X; 𝔽_p)` with components in the degrees `i ≡ m` modulo `2q` are
mapped by `Θ` onto the classes `y ∈ H^*(X^{ℤ/p}; 𝔽_p)` such that `y_j = 0` for `j ≢ m` modulo `2`
and `χ(h)ᵏ h^* y_j = y_j` for all `h` and all `k` with `j + 2k ≡ m` modulo `2q`. -/
theorem exercise_III_4_45_3_graded (m : ℕ)
    (y : CohomologyRing (ZMod p) (TopCat.of (NormalFixed φ X))) :
    (∃ x, (∀ i, ¬ i ≡ m [MOD 2 * q] → x i = 0) ∧ semidirectSpecialization φ ht hs X x = y) ↔
      ∀ j, (j % 2 ≠ m % 2 → y j = 0) ∧ ∀ h k, j + 2 * k ≡ m [MOD 2 * q] →
        scalar φ h ^ k • cohomologyMap (TopCat.ofHom (fixedTranslate φ X h)) j (y j) = y j := by
  let := invertibleOfNonzero (card_ne_zero_of_injective φ hφ)
  have h := (mem_gradedPart_iff_exists φ X ht hs hp hφ htaut hfin m y).symm.trans
    (mem_gradedPart_iff φ X m y)
  rw [card_cyclic] at h
  exact h

end Exercise3

end TomDieck
