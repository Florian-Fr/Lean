module

public import TopComb.TransformationGroups.EquivariantJoinMapsConjugation
public import TopComb.TransformationGroups.EquivariantJoinMapsSkeletonAction

@[expose] public section

/-!
# Corollary VI.10.4 and the first halves of Corollaries VI.11.4 and VI.11.5

Let `G` be a finite cyclic group with an injective character `χ`, and let `x` and `y` be two fixed
points of a smooth action of `G` on a manifold `M`. The virtual representation `Θ_x - Θ_y` is the
complexification of a virtual real representation, so its character is real and the corresponding
element of `ℤ[t]/(1 - tᵖ)` is invariant under `t ↦ t⁻¹`.

* `TopComb.KTheory.traceHom_cyclicRepEquiv`: the character of an element of `ℤ[t]/(1 - tᵖ)`;
* `TopComb.traceHom_complexRep`: the character of the complexification of a real representation;
* `TopComb.conj_tangentDifference`: the invariance of `Θ_x - Θ_y`;
* `TopComb.prime_pow_dvd_tangentDifference`: divisibility by `pʰ`, `h = [(n - 1)/(p - 1)]`, under
  the hypotheses of Theorem VI.10.3 (G. E. Bredon, *Introduction to Compact Transformation Groups*,
  Corollary VI.10.4 (p. 358));
* `TopComb.one_sub_pow_dvd_of_odd`: divisibility by `(1 - t)^{2[(k-1)/4]+2}` for odd `p` if
  `H^i(G; π_i(M)) = 0` for `1 ≤ i ≤ k - 1` (Corollary VI.11.4, first half (p. 362));
* `TopComb.prime_pow_dvd_of_odd`: divisibility by `pˡ`, `l = [(k-1)/(2p-2)]`, for an odd prime
  number `p` (Corollary VI.11.5, first half (p. 362)).
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff LaurentPolynomial

namespace TopComb

open LinearBundle KTheory EquivariantVectorBundle Algebra

/-! ### Characters -/

section Character

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The representation on the fibre of `complexRep V` is the complexification of `V`. -/
theorem pointFiberRep_complexRep (V : EquivariantVectorBundle.{0, 0, 0, 0} ℝ G PUnit) (g : G)
    (v : ComplexifiedSpace V.PointFiber) :
    (complexRep V).pointFiberRep g v = complexifiedMap (V.pointFiberRep g) v :=
  Bundle.TotalSpace.mk_injective (F := Unit) PUnit.unit
    ((mk_pointRep (complexRep V) g v).trans rfl)

/-- **The character of the complexification of a real representation** is the character of the real
representation. -/
theorem traceHom_complexRep (V : EquivariantVectorBundle.{0, 0, 0, 0} ℝ G PUnit) (g : G) :
    traceHom g (GrothendieckAddGroup.of (complexRep V).cls) =
      (LinearMap.trace ℝ V.PointFiber (V.pointFiberRep g) : ℂ) := by
  rw [traceHom_of]
  refine (pointTrace_eq g (complexRep V) (V := ComplexifiedSpace V.PointFiber) (.refl ℂ _)
    (complexifiedMap (V.pointFiberRep g)) (pointFiberRep_complexRep V g)).trans ?_
  exact LinearMap.trace_baseChange (V.pointFiberRep g) ℂ

/-- The character of an element of `ℤ[t]/(1 - tᵖ)` is the evaluation at the values of `χ`. -/
theorem KTheory.traceHom_cyclicRepEquiv [Finite G] (χ : G →ₜ* Circle) (hχ : Injective χ) (g : G)
    (hg : (χ g : ℂ) ^ Nat.card G = 1) (a : CyclicRepRing (Nat.card G)) :
    traceHom g (cyclicRepEquiv χ hχ a) = CyclicRepRing.charEval (χ g : ℂ) hg a := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [cyclicRepEquiv_mk, traceHom_laurentRep, LaurentPolynomial.eval₂_toLaurent]
  rfl

/-- An element of `ℤ[t]/(1 - tᵖ)` with a real character is invariant under `t ↦ t⁻¹`. -/
theorem KTheory.conj_eq_self_of_traceHom [Finite G] (χ : G →ₜ* Circle) (hχ : Injective χ)
    (a : CyclicRepRing (Nat.card G))
    (h : ∀ g : G, star (traceHom g (cyclicRepEquiv χ hχ a)) = traceHom g (cyclicRepEquiv χ hχ a)) :
    CyclicRepRing.conj a = a := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  refine CyclicRepRing.conj_eq_self fun z hz => ?_
  obtain ⟨g, rfl⟩ := exists_character_eq_of_pow_eq_one (χ := (χ : G →* Circle)) hχ hz
  have h1 := traceHom_cyclicRepEquiv χ hχ g hz a
  exact (congrArg star h1.symm).trans ((h g).trans h1)

end Character

/-! ### The corollaries -/

section Tangent

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G]
  {χ : G →ₜ* Circle}
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul J IM ∞ G M] {x y : M}
  (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y)

/-- The character of the virtual representation `Θ_x - Θ_y` is real. -/
theorem star_traceHom_tangentDifference (g : G) :
    star (traceHom g (tangentDifference J IM hx hy)) =
      traceHom g (tangentDifference J IM hx hy) := by
  rw [tangentDifference, map_sub, traceHom_complexRep, traceHom_complexRep, star_sub,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]

variable [Finite G]

/-- The element `Θ_x - Θ_y` of `R(G) = ℤ[t]/(1 - tᵖ)` is invariant under `t ↦ t⁻¹`. -/
theorem conj_tangentDifference (hχ : Injective χ) :
    CyclicRepRing.conj ((cyclicRepEquiv χ hχ).symm (tangentDifference J IM hx hy)) =
      (cyclicRepEquiv χ hχ).symm (tangentDifference J IM hx hy) :=
  conj_eq_self_of_traceHom χ hχ _ fun g => by
    rw [AddEquiv.apply_symm_apply, star_traceHom_tangentDifference]

variable [FiniteDimensional ℝ EG] [J.Boundaryless] [SimplyConnectedSpace M]
  [ContinuousConstSMul G M]

/-- **Corollary VI.10.4.** Let `χ` be an injective character of the group `G` of prime order `p`,
let `x` and `y` be fixed points of a smooth action on a simply connected manifold `M`, and let
`H^i(G; π_i(M)) = 0` for `2 ≤ i ≤ 2n - 2`. Then `Θ_x - Θ_y` is divisible by `pʰ` in
`R(G) = ℤ[t]/(1 - tᵖ)`, where `h = [(n - 1)/(p - 1)]` (G. E. Bredon, *Introduction to Compact
Transformation Groups*, Corollary VI.10.4 (p. 358)). -/
theorem prime_pow_dvd_tangentDifference (hp : (Nat.card G).Prime) (hχ : Injective χ) (n : ℕ)
    (hM : ∀ i, i + 2 ≤ 2 * n - 2 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    (Nat.card G : CyclicRepRing (Nat.card G)) ^ ((n - 1) / (Nat.card G - 1)) ∣
      (cyclicRepEquiv χ hχ).symm (tangentDifference J IM hx hy) :=
  have : Fact (Nat.card G).Prime := ⟨hp⟩
  prime_pow_dvd_of_one_sub_pow_dvd (CyclicRepRing.gen_pow _)
    (one_sub_pow_dvd_of_injective J IM hx hy hχ n hM)

/-- **Corollary VI.11.4, first half.** Let `χ` be an injective character of the finite group `G` of
odd order `p`, let `x` and `y` be fixed points of a smooth action on a simply connected manifold
`M`, and let `H^i(G; π_i(M)) = 0` for `2 ≤ i ≤ k - 1`. Then `(1 - t)^{μ(k-1)}` divides `Θ_x - Θ_y`
in `R(G) = ℤ[t]/(1 - tᵖ)`, where `μ(j) = 2[j/4] + 2` (G. E. Bredon, *Introduction to Compact
Transformation Groups*, Corollary VI.11.4 (p. 362)). -/
theorem one_sub_pow_dvd_of_odd (hp : Odd (Nat.card G)) (hχ : Injective χ) (k : ℕ)
    (hM : ∀ i, i + 2 ≤ k - 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    (1 - CyclicRepRing.gen (Nat.card G)) ^ (2 * ((k - 1) / 4) + 2) ∣
      (cyclicRepEquiv χ hχ).symm (tangentDifference J IM hx hy) := by
  have h := one_sub_pow_dvd_of_injective J IM hx hy hχ ((k - 1) / 2 + 1)
    fun i hi => hM i (by omega)
  rcases Nat.even_or_odd ((k - 1) / 2 + 1) with hn | hn
  · refine (pow_dvd_pow _ ?_).trans h
    obtain ⟨m, hm⟩ := hn
    omega
  · refine (pow_dvd_pow _ ?_).trans
      (CyclicRepRing.one_sub_pow_succ_dvd hp hn (conj_tangentDifference J IM hx hy hχ) h)
    omega

/-- **Corollary VI.11.5, first half.** Let `χ` be an injective character of the group `G` of odd
prime order `p`, let `x` and `y` be fixed points of a smooth action on a simply connected manifold
`M`, and let `H^i(G; π_i(M)) = 0` for `2 ≤ i ≤ k - 1`. Then `Θ_x - Θ_y` is divisible by `p^{λ(k-1)}`
in `R(G) = ℤ[t]/(1 - tᵖ)`, where `λ(j) = [j/(2p - 2)]` (G. E. Bredon, *Introduction to Compact
Transformation Groups*, Corollary VI.11.5 (p. 362)). -/
theorem prime_pow_dvd_of_odd (hp : (Nat.card G).Prime) (hp2 : Nat.card G ≠ 2) (hχ : Injective χ)
    (k : ℕ)
    (hM : ∀ i, i + 2 ≤ k - 1 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    (Nat.card G : CyclicRepRing (Nat.card G)) ^ ((k - 1) / (2 * Nat.card G - 2)) ∣
      (cyclicRepEquiv χ hχ).symm (tangentDifference J IM hx hy) := by
  have : Fact (Nat.card G).Prime := ⟨hp⟩
  have hodd := hp.odd_of_ne_two hp2
  refine (pow_dvd_pow _ ?_).trans (prime_pow_dvd_of_one_sub_pow_dvd
    (CyclicRepRing.gen_pow _) (one_sub_pow_dvd_of_odd J IM hx hy hodd hχ k hM))
  obtain ⟨m, hm⟩ := hodd
  have h2 := hp.two_le
  rw [hm, show 2 * (2 * m + 1) - 2 = 4 * m by omega, show 2 * m + 1 - 1 = 2 * m by omega,
    show 2 * ((k - 1) / 4) + 2 - 1 = 2 * ((k - 1) / 4) + 1 by omega, ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul]
  exact Nat.div_le_div_right (by omega)

end Tangent

end TopComb
