module

public import TopComb.TransformationGroups.BrieskornManifolds.HomotopySphere
public import TopComb.TransformationGroups.BrieskornQuotients.FixedSetCohomology

/-!
# Chapter VII: the Brieskorn example of Section VII.4

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
pp. 391–392: for distinct primes `p`, `q` an action of `ℤ_p` on a space `X` with the integral
cohomology ring of `CP^{2n-1}` whose fixed set `F` has the ring `ℤ[x, y]/(xⁿ - q y, y²)`.

Encodings, with `n ≥ 1`.
* `W = W_{p,q}^{4n+1} = {u^p + v^q + z₁² + ⋯ + z_{2n}² = 0} ∩ S^{4n+3}` is
  `TopComb.RotVariety ![p, q] n`, the Brieskorn variety `TopComb.Brieskorn a` whose exponents `a`
  on the index type `Fin 2 ⊕ Fin n × Fin 2` are `p`, `q` and `2`; `w.base 0 = u`, `w.base 1 = v`,
  and `w.fib (k, 0)`, `w.fib (k, 1)` are the coordinates `z` in pairs.
* `W_q^{4n-1} = {v^q + z₁² + ⋯ + z_{2n}² = 0} ∩ S^{4n+1}` is `RotVariety (fun _ : Unit => q) n`,
  with the embedding `RotVariety.incl`, `(v, z) ↦ (0, v, z)`, into `W`.
* `S¹`, `Circle`, is the diagonal of `SO(2)ⁿ ⊂ SO(2n)`: it rotates each pair
  `(w.fib (k, 0), w.fib (k, 1))` and fixes `u` and `v`. `ℤ_p` is the group
  `RotVariety.Roots ![p, q] n 0` of the `p`-th roots of unity, which multiply `u`.
* The invariant open tubes `U` of the fixed circle `K` are the sets with
  `RotVariety.IsInvariantTube U`; `X = (W - U)/S¹` is `RotVariety.OrbitSpace hU` with the action
  `ζ · [w] = [ζ w]` of `ℤ_p`, and `F = F(ℤ_p, X)` is `RotVariety.FixedSet hU`.
* Cohomology is Čech cohomology. `brieskornIdeal ℤ n q` is the ideal `(xⁿ - q y, y²)` of
  `ℤ[x, y]`, and `Y ∼_p CPʰ` is `Cech.IsCohomologyProjectiveSpace (ZMod p) Y h 2`.
-/

@[expose] public section

noncomputable section

open MulAction Set TopComb TopComb.Cech TopComb.RotVariety

namespace CompactTransformationGroups

/-- The variety `W_{p,q}^{4n+1}` is homeomorphic to the sphere `S^{4n+1}`, for distinct primes `p`
and `q`. -/
theorem nonempty_homeomorph_sphere_rotVariety {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hn : 0 < n) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    haveI : NeZero q := ⟨hq.ne_zero⟩
    Nonempty (RotVariety ![p, q] n ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 * n + 1 + 1))) 1) := by
  let a : Fin 2 ⊕ Fin n × Fin 2 → ℕ := Sum.elim ![p, q] fun _ => 2
  have hc : Fintype.card (Fin 2 ⊕ Fin n × Fin 2) = (2 * n + 1) + 1 := by simp; ring
  have : Fact (2 * Fintype.card (Fin 2 ⊕ Fin n × Fin 2) = (4 * n + 1) + 3) := ⟨by omega⟩
  change Nonempty (Brieskorn a ≃ₜ USph (4 * n + 1))
  rcases hp.eq_two_or_odd' with rfl | hp'
  · refine Brieskorn.nonempty_homeomorph_sphere_of_odd (u := Sum.inl 1)
      (hq.odd_of_ne_two hpq.symm) ?_ hc (by simp) (by omega)
    rintro (j | j) hj
    · fin_cases j
      exacts [rfl, absurd rfl hj]
    · rfl
  rcases hq.eq_two_or_odd' with rfl | hq'
  · refine Brieskorn.nonempty_homeomorph_sphere_of_odd (u := Sum.inl 0) hp' ?_ hc (by simp)
      (by omega)
    rintro (j | j) hj
    · fin_cases j
      exacts [absurd rfl hj, rfl]
    · rfl
  · refine Brieskorn.nonempty_homeomorph_sphere (u := Sum.inl 0) (v := Sum.inl 1) (by simp) hp' hq'
      ((Nat.coprime_primes hp hq).2 hpq) ?_ (by omega)
    rintro (j | j) hj hj'
    · fin_cases j
      exacts [absurd rfl hj, absurd rfl hj']
    · rfl

/-- **The Brieskorn example of Section VII.4** (pp. 391–392). Let `p`, `q` be distinct primes and
`n ≥ 1`.

The variety `W = W_{p,q}^{4n+1}` is homeomorphic to `S^{4n+1}`. The circle acts semifreely on `W`,
with fixed set `K = {z = 0} ≈ S¹`. The group `ℤ_p` acts on `W`, commuting with
`S¹`, with fixed set `W_q^{4n-1} = {u = 0}`, which is disjoint from `K`. There are invariant open
tubes `U ≈ S¹ × ℝ⁴ⁿ` of `K` disjoint from `W_q^{4n-1}`, and for each of them the space
`X = (W - U)/S¹` and the fixed set `F` of `ℤ_p` on `X` satisfy:
* `F ≈ W_q^{4n-1}/S¹`, by the embedding `W_q^{4n-1} ⊂ W - U`;
* `Ȟ^*(X; ℤ) = ℤ[x]/(x²ⁿ)` with `deg x = 2`, the ring of `CP^{2n-1}`, and
  `Ȟ^*(F; ℤ) ≅ ℤ[x, y]/(xⁿ - q y, y²)`, where `x` is the restriction of the generator of `Ȟ²(X; ℤ)`
  and `y` has degree `2n`; the generator `y` is chosen with `xⁿ = q y`, so that it absorbs the sign;
* `ℤ ≅ Ȟ^{4n-2}(X; ℤ) → Ȟ^{4n-2}(F; ℤ) ≅ ℤ` is multiplication by `±q`, for all identifications
  with `ℤ`;
* `Ȟ^*(X; ℤ_p) → Ȟ^*(F; ℤ_p)` is an isomorphism, and `F ∼_p CP^{2n-1} ∼_p X`. -/
theorem example_VII_4_brieskorn {p q n : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hn : 0 < n) :
    Nonempty (RotVariety ![p, q] n ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 * n + 1 + 1))) 1) ∧
    (∀ (c : Circle) (w : RotVariety ![p, q] n), c ≠ 1 → (c • w = w ↔ ∀ k, w.fib k = 0)) ∧
    Nonempty ({w : RotVariety ![p, q] n | ∀ k, w.fib k = 0} ≃ₜ Circle) ∧
    (∀ (ζ : Roots ![p, q] n 0) (c : Circle) (w : RotVariety ![p, q] n),
      ζ • c • w = c • ζ • w) ∧
    fixedPoints (Roots ![p, q] n 0) (RotVariety ![p, q] n) = {w | w.base 0 = 0} ∧
    range (incl (n := n) (q := q) (NeZero.ne p)) = {w | w.base 0 = 0} ∧
    Topology.IsClosedEmbedding (incl (n := n) (q := q) (NeZero.ne p)) ∧
    Disjoint {w : RotVariety ![p, q] n | ∀ k, w.fib k = 0} {w | w.base 0 = 0} ∧
    (∃ U : Set (RotVariety ![p, q] n), IsInvariantTube U) ∧
    ∀ (U : Set (RotVariety ![p, q] n)) (hU : IsInvariantTube U),
      (∃ e : orbitRel.Quotient Circle (RotVariety (fun _ : Unit => q) n) ≃ₜ FixedSet hU,
        ∀ w, (e (Quotient.mk _ w) : OrbitSpace hU) = OrbitSpace.mk hU (Compl.incl hU w)) ∧
      (∃ x : Cech.CohomologyGroup ℤ (OrbitSpace hU) 2,
        IsTruncatedGenerator ℤ (2 * n - 1) (DirectSum.of (Cech.CohomologyGroup ℤ _) 2 x) ∧
        ∃ (y : Cech.CohomologyGroup ℤ (FixedSet hU) (2 * n))
          (Φ : (MvPolynomial (Fin 2) ℤ ⧸ brieskornIdeal ℤ n q) ≃ₐ[ℤ]
            Cech.CohomologyRing ℤ (FixedSet hU)),
          Φ (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
            DirectSum.of (Cech.CohomologyGroup ℤ (FixedSet hU)) 2 (restriction hU ℤ 2 x) ∧
          Φ (Ideal.Quotient.mk _ (MvPolynomial.X 1)) =
            DirectSum.of (Cech.CohomologyGroup ℤ (FixedSet hU)) (2 * n) y) ∧
      (Nonempty (Cech.CohomologyGroup ℤ (OrbitSpace hU) (2 * (2 * n - 1)) ≃+ ℤ) ∧
        Nonempty (Cech.CohomologyGroup ℤ (FixedSet hU) (2 * (2 * n - 1)) ≃+ ℤ) ∧
        ∀ (α : Cech.CohomologyGroup ℤ (OrbitSpace hU) (2 * (2 * n - 1)) ≃+ ℤ)
          (β : Cech.CohomologyGroup ℤ (FixedSet hU) (2 * (2 * n - 1)) ≃+ ℤ),
          (∀ x, β (restriction hU ℤ _ x) = q * α x) ∨
            ∀ x, β (restriction hU ℤ _ x) = -(q * α x)) ∧
      (∀ m, Function.Bijective (restriction hU (ZMod p) m)) ∧
      IsCohomologyProjectiveSpace (ZMod p) (FixedSet hU) (2 * n - 1) 2 ∧
      IsCohomologyProjectiveSpace (ZMod p) (OrbitSpace hU) (2 * n - 1) 2 := by
  have hp := (Fact.out : p.Prime)
  have hq := (Fact.out : q.Prime)
  have hc := (Nat.coprime_primes hp hq).2 hpq
  have hr : range (incl (n := n) (q := q) (NeZero.ne p)) = {w | w.base 0 = 0} :=
    Subset.antisymm (range_subset_iff.2 fun _ => rfl) fun _ h => exists_incl_eq (NeZero.ne p) h
  refine ⟨nonempty_homeomorph_sphere_rotVariety hp hq hpq hn, fun c w h => smul_eq_self_iff h w,
    nonempty_fixedCircle_homeomorph hp.ne_zero hq.ne_zero hc, fun ζ c w => smul_comm ζ c w,
    (fixedPoints_roots hp.one_lt).trans hr, hr,
    (continuous_incl _).isClosedEmbedding (incl_injective _),
    disjoint_left.2 fun w h => base_zero_ne_zero hp.ne_zero hq.ne_zero
      (mem_tube_of_fib_eq_zero hp.ne_zero hq.ne_zero h),
    exists_isInvariantTube hq.ne_zero hc, fun U hU =>
      ⟨⟨fixedHomeomorph hU hp.one_lt, fun _ => rfl⟩, exists_integral_rings hU hpq hn, ?_,
        bijective_restriction_mod hU hpq hn, (isCohomologyProjectiveSpace_mod hU hpq hn).2,
        (isCohomologyProjectiveSpace_mod hU hpq hn).1⟩⟩
  obtain ⟨α, β, -⟩ := exists_restriction_eq_mul hU hpq hn (k := 2 * n - 1) (by omega) (by omega)
  exact ⟨⟨α⟩, ⟨β⟩, restriction_eq_mul_or_neg hU hpq hn (by omega) (by omega)⟩

end CompactTransformationGroups
