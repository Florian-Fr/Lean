module

public import TopComb.TransformationGroups.BrieskornQuotients.OrbitRestriction
public import TopComb.TransformationGroups.BrieskornQuotients.OrbitSpace

/-!
# The cohomology of `X = (W - U)/S¹` and of `F = F(ℤ_p, X)`

Let `p ≠ q` be primes, `n ≥ 1`, `W = W_{p,q}^{4n+1}`, let `U` be an invariant tube of the fixed
circle of `W`, `X = (W - U)/S¹` and `F` the fixed set of `ℤ_p` on `X` (Bredon, *Introduction to
Compact Transformation Groups*, p. 392).

* `TopComb.RotVariety.exists_integral_rings`: `Ȟ^*(X; ℤ) = ℤ[x]/(x²ⁿ)`, `deg x = 2`, and
  `Ȟ^*(F; ℤ) ≅ ℤ[x, y]/(xⁿ - q y, y²)`, `deg y = 2n`, where `x` in the second ring is the
  restriction of the first `x`;
* `TopComb.RotVariety.exists_restriction_eq`, `TopComb.RotVariety.exists_restriction_eq_mul`:
  `Ȟ²ᵏ(X; ℤ) → Ȟ²ᵏ(F; ℤ)` is multiplication by `1` for `k < n` and by `q` for `n ≤ k < 2n`;
* `TopComb.RotVariety.restriction_eq_mul_or_neg`: it is multiplication by `±q`, `n ≤ k < 2n`, for
  all identifications of the two groups with `ℤ`;
* `TopComb.RotVariety.bijective_restriction_mod`,
  `TopComb.RotVariety.isCohomologyProjectiveSpace_mod`: the restriction is an isomorphism
  mod `p` and `F ∼_p CP^{2n-1} ∼_p X`.
-/

@[expose] public section

noncomputable section

open Set MulAction CategoryTheory TopComb.Cech

attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra
  instMulActionIntOfSubtractionMonoid

namespace TopComb

/-- **Vanishing mod `p`** by the coefficient sequence (Bredon, *Introduction to Compact
Transformation Groups*, p. 131): if every class of `Ȟⁱ(X; ℤ)` is divisible by `p` and
`Ȟⁱ⁺¹(X; ℤ)` has no `p`-torsion, then `Ȟⁱ(X; ℤ_p) = 0`. -/
theorem Cech.subsingleton_modCohomology_of_divisible {X : Type} [TopologicalSpace X] (p : ℕ)
    [Fact p.Prime] (i : ℕ) (h₀ : ∀ x : cohomology PUnit.{1} X ∅ intCoeff.{0} i, ∃ y, p • y = x)
    (h₁ : ∀ x : cohomology PUnit.{1} X ∅ intCoeff.{0} (i + 1), p • x = 0 → x = 0) :
    Subsingleton (Cech.CohomologyGroup (ZMod p) X i) := by
  have h : Subsingleton (cohomology PUnit.{1} X ∅ (modCoeff.{0} p) i) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    have h2 := (exact_bockstein_coefficientMap_mul (G := PUnit.{1}) p (k := .rel) (A := ∅) i
      ((bockstein (G := PUnit.{1}) p .rel ∅ i).hom x)).2 ⟨x, rfl⟩
    rw [coefficientMap_mul_apply] at h2
    obtain ⟨y, rfl⟩ := (exact_coefficientMap_reduction_bockstein (G := PUnit.{1}) p (k := .rel)
      (A := ∅) i x).1 (h₁ _ h2)
    obtain ⟨z, rfl⟩ := h₀ y
    rw [← coefficientMap_mul_apply]
    exact (exact_coefficientMap_mul_reduction (G := PUnit.{1}) p (k := .rel) (A := ∅) i _).2
      ⟨z, rfl⟩
  exact (modCohomologyIso p .rel (∅ : Set X) i).toLinearEquiv.toEquiv.subsingleton

namespace RotVariety

variable {p q n : ℕ}

/-- **`W_q^{4n-1}` is a mod `p` cohomology sphere** for a prime `p` that does not divide `q`:
`Ȟⁱ(W_q^{4n-1}; ℤ_p) = 0` for `i ≠ 0, 4n - 1`. -/
theorem subsingleton_mod [Fact p.Prime] (hpq : p.Coprime q) (hq : 1 ≤ q) (hn : 0 < n) {i : ℕ}
    (h0 : i ≠ 0) (hi : i ≠ 4 * n - 1) :
    Subsingleton (Cech.CohomologyGroup (ZMod p) (RotVariety (fun _ : Unit => q) n) i) := by
  obtain ⟨⟨e⟩, ⟨e'⟩, h⟩ := cohomology_groups (q := q) hq hn
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime p hpq
  have hu : ∀ x : ZMod q, p • x = u * x := fun x => by
    rw [nsmul_eq_mul, ZMod.coe_unitOfCoprime]
  refine Cech.subsingleton_modCohomology_of_divisible p i (fun x => ?_) fun x hx => ?_
  · by_cases h2 : i = 2 * n
    · subst h2
      refine ⟨e.symm (↑u⁻¹ * e x), e.injective ?_⟩
      refine (map_nsmul e p _).trans ?_
      rw [e.apply_symm_apply, hu, Units.mul_inv_cancel_left]
    · have := h i h0 h2 hi
      exact ⟨0, Subsingleton.elim _ _⟩
  · by_cases h2 : i + 1 = 2 * n
    · revert x
      rw [h2]
      intro x hx
      refine e.injective ((?_ : e x = 0).trans (map_zero e).symm)
      have h3 := (map_nsmul e p x).symm.trans ((congrArg e hx).trans (map_zero e))
      rw [hu] at h3
      exact (Units.mul_right_eq_zero u).1 h3
    by_cases h4 : i + 1 = 4 * n - 1
    · revert x
      rw [h4]
      intro x hx
      refine e'.injective ((?_ : e' x = 0).trans (map_zero e').symm)
      have h3 := (map_nsmul e' p x).symm.trans ((congrArg e' hx).trans (map_zero e'))
      exact (smul_eq_zero.1 h3).resolve_left (Fact.out : p.Prime).ne_zero
    · have := h (i + 1) (by omega) h2 h4
      exact Subsingleton.elim (α := Cech.CohomologyGroup ℤ _ (i + 1)) _ _

/-- **The relation `xⁿ = q y`** in `Ȟ²ⁿ(W_q^{4n-1}/S¹; ℤ)` for a generator `y`, where `x` is the
Euler class. -/
theorem exists_int_generator (hq : 1 ≤ q) (hn : 0 < n)
    (hfree : ∀ (c : Circle) (w : RotVariety (fun _ : Unit => q) n), c • w = w → c = 1) :
    ∃ y, CircleQuotient.eulerPow ℤ hfree n = (q : ℤ) • y ∧
      Function.Bijective fun r : ℤ => r • y := by
  obtain ⟨⟨e⟩, ⟨e'⟩, h⟩ := cohomology_groups (q := q) hq hn
  have := connectedSpace (q := q) hq hn
  let _ : Module ℤ (ZMod q) := (Int.castRingHom (ZMod q)).toModule
  have hs : ∀ r : ℤ, r • (1 : ZMod q) = r := fun r => mul_one (r : ZMod q)
  let L := intLinearEquiv e
  let L' := intLinearEquiv e'
  refine CircleQuotient.exists_generator hfree hn h ⟨L.symm 1, fun x => ?_, fun r => ?_⟩
    ⟨L'.symm 1, fun x => ⟨L' x, L'.injective ?_⟩⟩
  · obtain ⟨r, hr⟩ := ZMod.intCast_surjective (L x)
    refine ⟨r, L.injective ?_⟩
    rw [map_smul, L.apply_symm_apply, hs, hr]
  · rw [← map_smul, map_eq_zero_iff _ L.symm.injective, hs,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  · rw [map_smul, L'.apply_symm_apply, smul_eq_mul, mul_one]

/-- The circle acts freely on `W_q^{4n-1}`. -/
theorem free_unit (hq : q ≠ 0) (c : Circle) (w : RotVariety (fun _ : Unit => q) n)
    (h : c • w = w) : c = 1 := by
  by_contra hc
  have hz := (smul_eq_self_iff hc w).1 h
  have h1 := w.sum_add
  have h2 := w.norm_sq_add
  simp [hz, hq] at h1 h2
  simp [h1] at h2

section

variable [Fact p.Prime] [Fact q.Prime] {U : Set (RotVariety ![p, q] n)} (hU : IsInvariantTube U)
  (hpq : p ≠ q) (hn : 0 < n)

/-- The restriction `Ȟᵐ(X; R) → Ȟᵐ(F; R)`. -/
abbrev restriction (R : Type) [CommRing R] (m : ℕ) :
    Cech.CohomologyGroup R (OrbitSpace hU) m →ₗ[R] Cech.CohomologyGroup R (FixedSet hU) m :=
  groupMap continuous_subtype_val m

include hpq hn

theorem connectedSpace_compl : ConnectedSpace (Compl hU) := by
  have h := isIntCohomologySphere_compl hU Fact.out Fact.out hpq hn
  have := connectedSpace (q := q) (Fact.out : q.Prime).one_le hn
  have : Nonempty (Compl hU) := ‹ConnectedSpace (RotVariety _ n)›.toNonempty.map (Compl.incl hU)
  have := h.preconnectedSpace (by omega)
  exact ⟨‹_›⟩

/-- `Ȟ^*(X; ℤ) = ℤ[x]/(x²ⁿ)` for the Euler class `x` of `W - U → X`. -/
theorem isTruncatedGenerator_int : IsTruncatedGenerator ℤ (2 * n - 1)
    (DirectSum.of (Cech.CohomologyGroup ℤ (OrbitSpace hU)) 2
      (CircleQuotient.euler ℤ (Compl.free hU))) := by
  have h := isIntCohomologySphere_compl hU Fact.out Fact.out hpq hn
  have := connectedSpace_compl hU hpq hn
  exact CircleQuotient.isTruncatedGenerator_euler ℤ _ fun i h0 hi => h.subsingleton h0 (by omega)

/-- **The integral cohomology rings of `X` and `F`** (Bredon, *Introduction to Compact
Transformation Groups*, p. 392), for primes `p ≠ q` and `n ≥ 1`: `Ȟ^*(X; ℤ) = ℤ[x]/(x²ⁿ)` with
`deg x = 2`, and `Ȟ^*(F; ℤ) ≅ ℤ[x, y]/(xⁿ - q y, y²)`, where `x` is the restriction of the
generator of `Ȟ²(X; ℤ)` and `y ∈ Ȟ²ⁿ(F; ℤ)`. The sign of `y` is chosen such that `xⁿ = q y`. -/
theorem exists_integral_rings : ∃ x : Cech.CohomologyGroup ℤ (OrbitSpace hU) 2,
    IsTruncatedGenerator ℤ (2 * n - 1) (DirectSum.of (Cech.CohomologyGroup ℤ _) 2 x) ∧
    ∃ (y : Cech.CohomologyGroup ℤ (FixedSet hU) (2 * n))
      (Φ : (MvPolynomial (Fin 2) ℤ ⧸ brieskornIdeal ℤ n q) ≃ₐ[ℤ]
        Cech.CohomologyRing ℤ (FixedSet hU)),
      Φ (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
        DirectSum.of (Cech.CohomologyGroup ℤ (FixedSet hU)) 2 (restriction hU ℤ 2 x) ∧
      Φ (Ideal.Quotient.mk _ (MvPolynomial.X 1)) =
        DirectSum.of (Cech.CohomologyGroup ℤ (FixedSet hU)) (2 * n) y := by
  have hq := (Fact.out : q.Prime)
  have := connectedSpace (q := q) hq.one_le hn
  refine ⟨_, isTruncatedGenerator_int hU hpq hn, ?_⟩
  obtain ⟨y, hy, hy'⟩ := exists_int_generator hq.one_le hn (free_unit hq.ne_zero)
  exact CircleQuotient.exists_algEquiv_of_restriction (Compl.free hU) (free_unit hq.ne_zero)
    (Compl.continuous_incl hU) (Compl.incl_smul hU)
    (fixedHomeomorph hU (Fact.out : p.Prime).one_lt) continuous_subtype_val
    (coe_fixedHomeomorph hU _) hn (cohomology_groups hq.one_le hn).2.2 hy hy'

/-- **The restriction in the degrees `2k < 2n`** (Bredon, *Introduction to Compact Transformation
Groups*, p. 392): for suitable identifications of `Ȟ²ᵏ(X; ℤ)` and `Ȟ²ᵏ(F; ℤ)` with `ℤ` it is the
identity. -/
theorem exists_restriction_eq {k : ℕ} (hk : k < n) :
    ∃ (α : Cech.CohomologyGroup ℤ (OrbitSpace hU) (2 * k) ≃+ ℤ)
      (β : Cech.CohomologyGroup ℤ (FixedSet hU) (2 * k) ≃+ ℤ),
      ∀ x, β (restriction hU ℤ (2 * k) x) = α x := by
  have hq := (Fact.out : q.Prime)
  have h := isIntCohomologySphere_compl hU Fact.out hq hpq hn
  have := connectedSpace (q := q) hq.one_le hn
  have := connectedSpace_compl hU hpq hn
  obtain ⟨α, β, hαβ⟩ := CircleQuotient.exists_restriction_degree (R := ℤ) (Compl.free hU)
    (free_unit hq.ne_zero) (Compl.continuous_incl hU) (Compl.incl_smul hU)
    (fixedHomeomorph hU (Fact.out : p.Prime).one_lt) continuous_subtype_val
    (coe_fixedHomeomorph hU _) hn (fun i h0 hi => h.subsingleton h0 hi) (k := k) (by omega)
    (one_smul ℤ _).symm (CircleQuotient.bijective_eulerPow_of_lt ℤ (free_unit hq.ne_zero)
      (m := 2 * n) (fun i h0 hi => (cohomology_groups hq.one_le hn).2.2 i h0 hi.ne (by omega))
      (by omega))
  exact ⟨α.toAddEquiv, β.toAddEquiv, fun x => (hαβ x).trans (one_mul _)⟩

/-- **The restriction in the degrees `2k ≥ 2n`** (Bredon, *Introduction to Compact Transformation
Groups*, p. 392): for `n ≤ k < 2n` and suitable identifications of `Ȟ²ᵏ(X; ℤ)` and `Ȟ²ᵏ(F; ℤ)`
with `ℤ` it is multiplication by `q`. -/
theorem exists_restriction_eq_mul {k : ℕ} (hk : n ≤ k) (hk' : k < 2 * n) :
    ∃ (α : Cech.CohomologyGroup ℤ (OrbitSpace hU) (2 * k) ≃+ ℤ)
      (β : Cech.CohomologyGroup ℤ (FixedSet hU) (2 * k) ≃+ ℤ),
      ∀ x, β (restriction hU ℤ (2 * k) x) = q * α x := by
  have hq := (Fact.out : q.Prime)
  have h := isIntCohomologySphere_compl hU Fact.out hq hpq hn
  have := connectedSpace (q := q) hq.one_le hn
  have := connectedSpace_compl hU hpq hn
  obtain ⟨y, hy, hy'⟩ := exists_int_generator hq.one_le hn (free_unit hq.ne_zero)
  obtain ⟨z, hz, hz', -⟩ := CircleQuotient.exists_eulerPow_eq_smul (free_unit hq.ne_zero) hn
    (cohomology_groups hq.one_le hn).2.2 hy hy' hk hk'
  obtain ⟨α, β, hαβ⟩ := CircleQuotient.exists_restriction_degree (R := ℤ) (Compl.free hU)
    (free_unit hq.ne_zero) (Compl.continuous_incl hU) (Compl.incl_smul hU)
    (fixedHomeomorph hU (Fact.out : p.Prime).one_lt) continuous_subtype_val
    (coe_fixedHomeomorph hU _) hn (fun i h0 hi => h.subsingleton h0 hi) hk' hz hz'
  exact ⟨α.toAddEquiv, β.toAddEquiv, hαβ⟩

/-- **The degree `±q`** (Bredon, *Introduction to Compact Transformation Groups*, p. 392): for
`n ≤ k < 2n`, in particular for `2k = 4n - 2`, the restriction `ℤ ≅ Ȟ²ᵏ(X; ℤ) → Ȟ²ᵏ(F; ℤ) ≅ ℤ` is
multiplication by `±q` for all identifications of the two groups with `ℤ`. -/
theorem restriction_eq_mul_or_neg {k : ℕ} (hk : n ≤ k) (hk' : k < 2 * n)
    (α : Cech.CohomologyGroup ℤ (OrbitSpace hU) (2 * k) ≃+ ℤ)
    (β : Cech.CohomologyGroup ℤ (FixedSet hU) (2 * k) ≃+ ℤ) :
    (∀ x, β (restriction hU ℤ (2 * k) x) = q * α x) ∨
      ∀ x, β (restriction hU ℤ (2 * k) x) = -(q * α x) := by
  obtain ⟨α', β', h⟩ := exists_restriction_eq_mul hU hpq hn hk hk'
  have h1 : ∀ x, α' x = (α.symm.trans α') (α x) := fun x => by simp
  have h2 : ∀ y, β y = (β'.symm.trans β) (β' y) := fun y => by simp
  have h3 : ∀ (e : ℤ ≃+ ℤ) (r : ℤ), e r = r * e 1 := fun e r => by
    simpa using map_zsmul e r 1
  have h4 : ∀ e : ℤ ≃+ ℤ, e 1 = 1 ∨ e 1 = -1 := fun e => Int.isUnit_iff.1
    (IsUnit.of_mul_eq_one (e.symm 1) (by rw [mul_comm, ← h3, e.apply_symm_apply]))
  simp only [h2 (restriction hU ℤ (2 * k) _), h, h1, h3 (β'.symm.trans β) (_ * _),
    h3 (α.symm.trans α') (α _)]
  rcases h4 (α.symm.trans α') with ha | ha <;> rcases h4 (β'.symm.trans β) with hb | hb <;>
    simp [ha, hb]

/-- **The restriction is an isomorphism mod `p`**, `Ȟ^*(X; ℤ_p) ≅ Ȟ^*(F; ℤ_p)` (Bredon,
*Introduction to Compact Transformation Groups*, p. 392). -/
theorem bijective_restriction_mod (m : ℕ) : Function.Bijective (restriction hU (ZMod p) m) := by
  have hq := (Fact.out : q.Prime)
  have h := isIntCohomologySphere_compl hU Fact.out hq hpq hn
  have := connectedSpace (q := q) hq.one_le hn
  have := connectedSpace_compl hU hpq hn
  exact CircleQuotient.bijective_restriction (R := ZMod p) (Compl.free hU)
    (free_unit hq.ne_zero) (Compl.continuous_incl hU) (Compl.incl_smul hU)
    (fixedHomeomorph hU (Fact.out : p.Prime).one_lt) continuous_subtype_val
    (coe_fixedHomeomorph hU _) hn
    (fun i h0 hi => (h.isModCohomologySphere p).subsingleton_of_ne h0 hi)
    (fun i h0 hi => subsingleton_mod ((Nat.coprime_primes Fact.out hq).2 hpq) hq.one_le hn h0 hi) m

/-- **`F ∼_p CP^{2n-1} ∼_p X`** (Bredon, *Introduction to Compact Transformation Groups*, p. 392):
the cohomology rings of `X` and `F` with coefficients in `ℤ_p` are `ℤ_p[x]/(x²ⁿ)`, `deg x = 2`. -/
theorem isCohomologyProjectiveSpace_mod :
    IsCohomologyProjectiveSpace (ZMod p) (OrbitSpace hU) (2 * n - 1) 2 ∧
      IsCohomologyProjectiveSpace (ZMod p) (FixedSet hU) (2 * n - 1) 2 := by
  have hq := (Fact.out : q.Prime)
  have h := isIntCohomologySphere_compl hU Fact.out hq hpq hn
  have := connectedSpace (q := q) hq.one_le hn
  have := connectedSpace_compl hU hpq hn
  refine ⟨⟨_, CircleQuotient.isTruncatedGenerator_euler (ZMod p) (Compl.free hU) fun i h0 hi =>
    (h.isModCohomologySphere p).subsingleton_of_ne h0 (by omega)⟩, ?_⟩
  exact IsCohomologyProjectiveSpace.of_homeomorph ⟨_, CircleQuotient.isTruncatedGenerator_euler
    (ZMod p) (free_unit hq.ne_zero) fun i h0 hi =>
      subsingleton_mod ((Nat.coprime_primes Fact.out hq).2 hpq) hq.one_le hn h0 (by omega)⟩
    (fixedHomeomorph hU (Fact.out : p.Prime).one_lt).symm

end

end RotVariety

end TopComb
