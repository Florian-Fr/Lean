module

public import TopComb.CechBorel.ProjectivePGroup
public import TopComb.TransformationGroups.BrieskornQuotients.TorsionRing

/-!
# Restriction to a subspace of the orbit space of a cohomology sphere

Let the circle act freely on the compact connected spaces `T` and `P`, let `f : P → T` be an
equivariant map, and let `i : F → T/S¹` be a map that corresponds to `P/S¹ → T/S¹` under a
homeomorphism `P/S¹ ≈ F`. Let `T` have the cohomology of `S^{4n-1}`.

* `TopComb.Cech.CircleQuotient.exists_restriction_degree`: if `xᵏ` is `d` times a basis of
  `Ȟ²ᵏ(P/S¹; R)`, then `i^* : Ȟ²ᵏ(T/S¹; R) → Ȟ²ᵏ(F; R)`, `k < 2n`, is multiplication by `d` on `R`;
* `TopComb.Cech.CircleQuotient.exists_algEquiv_of_restriction`: if `P` has the groups of
  `W_q^{4n-1}`, then `Ȟ^*(F) ≅ R[x, y]/(xⁿ - q y, y²)`, where `x` is the restriction of the
  generator of `Ȟ^*(T/S¹) = R[x]/(x²ⁿ)`;
* `TopComb.Cech.CircleQuotient.bijective_restriction`: if `P` has the cohomology of `S^{4n-1}` over
  `R` too, then `i^*` is an isomorphism (Bredon, *Introduction to Compact Transformation Groups*,
  p. 392).
-/

@[expose] public section

noncomputable section

open Set MulAction

namespace TopComb.Cech.CircleQuotient

variable {T P F : Type} [TopologicalSpace T] [MulAction Circle T] [ContinuousSMul Circle T]
  [T2Space T] [CompactSpace T] [ConnectedSpace T] [TopologicalSpace P] [MulAction Circle P]
  [ContinuousSMul Circle P] [T2Space P] [CompactSpace P] [ConnectedSpace P] [TopologicalSpace F]
  {R : Type} [CommRing R] (hT : ∀ (g : Circle) (x : T), g • x = x → g = 1)
  (hP : ∀ (g : Circle) (x : P), g • x = x → g = 1) {f : P → T} (hf : Continuous f)
  (hfe : ∀ (g : Circle) x, f (g • x) = g • f x) (E : orbitRel.Quotient Circle P ≃ₜ F)
  {i : F → orbitRel.Quotient Circle T} (hi : Continuous i)
  (hiE : ∀ b, i (E b) = circleQuotientMap hf hfe b)

omit [ConnectedSpace T] [ConnectedSpace P] in
/-- The powers of the Euler class are natural. -/
theorem groupMap_eulerPow (k : ℕ) :
    groupMap (circleQuotientMap hf hfe).continuous (2 * k) (eulerPow R hT k) = eulerPow R hP k := by
  induction k with
  | zero => exact groupMap_one _
  | succ k ih =>
    refine (groupMap_cup _ _ _ _).trans ?_
    rw [groupMap_euler R hT hf hfe hP, ih]
    rfl

omit [ConnectedSpace T] [ConnectedSpace P] [T2Space T] [T2Space P] [CompactSpace T]
  [CompactSpace P] [ContinuousSMul Circle T] [ContinuousSMul Circle P] in
include hiE in
theorem groupMap_restriction (m : ℕ) (x : CohomologyGroup R (orbitRel.Quotient Circle T) m) :
    groupMap E.continuous m (groupMap hi m x) =
      groupMap (circleQuotientMap hf hfe).continuous m x := by
  have h : i ∘ E = circleQuotientMap hf hfe := funext hiE
  have h' : ∀ {g : orbitRel.Quotient Circle P → orbitRel.Quotient Circle T} (hg : Continuous g),
      i ∘ E = g → groupMap E.continuous m (groupMap hi m x) = groupMap hg m x := by
    rintro _ hg rfl
    exact (groupMap_comp E.continuous hi hg x).symm
  exact h' _ h

variable {n : ℕ} (hn : 0 < n)
  (hTs : ∀ i, i ≠ 0 → i ≠ 4 * n - 1 → Subsingleton (CohomologyGroup R T i))

include hT hf hfe E hiE hTs hn in
omit [ConnectedSpace P] in
/-- **The degree of the restriction**: if `xᵏ = d z` for a basis `z` of `Ȟ²ᵏ(P/S¹; R)`, `k < 2n`,
then `i^* : Ȟ²ᵏ(T/S¹; R) → Ȟ²ᵏ(F; R)` is multiplication by `d` for suitable isomorphisms of both
groups with `R`. -/
theorem exists_restriction_degree {k : ℕ} (hk : k < 2 * n) {d : R}
    {z : CohomologyGroup R (orbitRel.Quotient Circle P) (2 * k)}
    (hz : eulerPow R hP k = d • z) (hz' : Function.Bijective fun r : R => r • z) :
    ∃ (α : CohomologyGroup R (orbitRel.Quotient Circle T) (2 * k) ≃ₗ[R] R)
      (β : CohomologyGroup R F (2 * k) ≃ₗ[R] R), ∀ x, β (groupMap hi (2 * k) x) = d * α x := by
  have h1 := bijective_eulerPow_of_lt R hT (m := 4 * n - 1) (fun i h0 h => hTs i h0 h.ne)
    (k := k) (by omega)
  let α := LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ (eulerPow R hT k)) h1
  let β := LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ z) hz'
  refine ⟨α.symm, (LinearEquiv.ofBijective _
    (bijective_groupMap_homeomorph (R := R) E (2 * k))).trans β.symm, fun x => ?_⟩
  obtain ⟨r, rfl⟩ := α.surjective x
  rw [α.symm_apply_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  change groupMap E.continuous _ (groupMap hi _ (r • eulerPow R hT k)) = (d * r) • z
  rw [mul_comm d r, groupMap_restriction hf hfe E hi hiE, map_smul, groupMap_eulerPow hT hP, hz,
    smul_smul]

include hT hP hf hfe E hiE hTs hn in
/-- **The restriction to `F` is an isomorphism** in all degrees if `P` has the cohomology of
`S^{4n-1}` over `R` too. -/
theorem bijective_restriction
    (hPs : ∀ i, i ≠ 0 → i ≠ 4 * n - 1 → Subsingleton (CohomologyGroup R P i)) (m : ℕ) :
    Function.Bijective (groupMap (R := R) hi m) := by
  have h1 : ∀ {Q : Type} [TopologicalSpace Q],
      (∀ i, i ≠ 0 → i ≠ 4 * n - 1 → Subsingleton (CohomologyGroup R Q i)) →
        ∀ i, i ≠ 0 → i ≠ 2 * (2 * n - 1) + 1 → Subsingleton (CohomologyGroup R Q i) :=
    fun h i h0 h' => h i h0 (by omega)
  refine (Function.Bijective.of_comp_iff' (bijective_groupMap_homeomorph (R := R) E m) _).1 ?_
  rw [show ⇑(groupMap (R := R) E.continuous m) ∘ ⇑(groupMap (R := R) hi m) =
    groupMap (circleQuotientMap hf hfe).continuous m from
      funext (groupMap_restriction hf hfe E hi hiE m)]
  by_cases hm : ∃ k ≤ 2 * n - 1, m = 2 * k
  · obtain ⟨k, hk, rfl⟩ := hm
    refine (Function.Bijective.of_comp_iff _ (bijective_eulerPow R hT (h1 hTs) hk)).1 ?_
    refine (congrArg Function.Bijective (funext fun r => ?_)).mp
      (bijective_eulerPow R hP (h1 hPs) hk)
    exact ((map_smul _ r _).trans (congrArg (r • ·) (groupMap_eulerPow hT hP hf hfe k))).symm
  · push Not at hm
    have := subsingleton_of_sphere R hT (h1 hTs) hm
    have := subsingleton_of_sphere R hP (h1 hPs) hm
    exact ⟨Function.injective_of_subsingleton _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

include hn hP hf hfe E hiE in
omit [ConnectedSpace T] in
/-- **The cohomology ring of `F`** (Bredon, *Introduction to Compact Transformation Groups*,
p. 392): if `Ȟⁱ(P; R) = 0` for `i ≠ 0, 2n, 4n - 1` and `xⁿ = q y` for a basis `y` of
`Ȟ²ⁿ(P/S¹; R)`, then `Ȟ^*(F; R) ≅ R[x, y]/(xⁿ - q y, y²)`, where `x` is the restriction of the
Euler class of `T/S¹` and `y` a basis of `Ȟ²ⁿ(F; R)`. -/
theorem exists_algEquiv_of_restriction {q : R}
    (hPs : ∀ i, i ≠ 0 → i ≠ 2 * n → i ≠ 4 * n - 1 → Subsingleton (CohomologyGroup R P i))
    {y : CohomologyGroup R (orbitRel.Quotient Circle P) (2 * n)}
    (hy : eulerPow R hP n = q • y) (hy' : Function.Bijective fun r : R => r • y) :
    ∃ (y' : CohomologyGroup R F (2 * n))
      (Φ : (MvPolynomial (Fin 2) R ⧸ brieskornIdeal R n q) ≃ₐ[R] CohomologyRing R F),
      Φ (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
        DirectSum.of (CohomologyGroup R F) 2 (groupMap hi 2 (euler R hT)) ∧
      Φ (Ideal.Quotient.mk _ (MvPolynomial.X 1)) =
        DirectSum.of (CohomologyGroup R F) (2 * n) y' := by
  obtain ⟨Φ, h1, h2⟩ := exists_algEquiv hP hn hPs hy hy'
  have hb : Function.Bijective (cohomologyRingMap (R := R) E.symm.continuous) :=
    ⟨fun a b h => DFinsupp.ext fun m => (bijective_groupMap_homeomorph (R := R) E.symm m).1 (by
      rw [← cohomologyRingMap_apply, ← cohomologyRingMap_apply, h]),
      surjective_cohomologyRingMap _ fun m => (bijective_groupMap_homeomorph E.symm m).2⟩
  refine ⟨groupMap E.symm.continuous _ y, Φ.trans (AlgEquiv.ofBijective _ hb), ?_, ?_⟩
  · change cohomologyRingMap _ (Φ _) = _
    rw [h1, cohomologyRingMap_of, ← groupMap_euler R hT hf hfe hP,
      ← groupMap_restriction hf hfe E hi hiE, groupMap_homeomorph_symm_apply]
  · change cohomologyRingMap _ (Φ _) = _
    rw [h2, cohomologyRingMap_of]

end TopComb.Cech.CircleQuotient
