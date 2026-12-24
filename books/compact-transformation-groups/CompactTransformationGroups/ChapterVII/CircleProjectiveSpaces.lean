module

public import TopComb.BorelCech.CircleProjectiveGenerators
public import TopComb.Cech.ManifoldCells

/-!
# Chapter VII, Section 5: circle actions on projective spaces

Bredon, *Introduction to Compact Transformation Groups*, Propositions VII.5.3 (p. 395), VII.5.4
(p. 396), Theorem VII.5.5 (p. 397) and Proposition VII.5.6 (p. 399). The circle `S¹` (Mathlib's
`Circle`) acts continuously on a space `X ∼_ℤ Pʰ(n)`, where `n = 2k ≥ 2` is even. For Theorem
VII.5.1 see `CompactTransformationGroups.ChapterVII.ProjectiveSpaces`.

* `X ∼_ℤ Pʰ(n)` is `IsCohomologyProjectiveSpace ℤ X h n`, and `X ∼_ℤ CPʰ` is the case `n = 2`.
* `F` is the fixed set `fixedPoints Circle X`. A component of `F` is an element `C` of
  `ConnectedComponents F`, `componentSet C` is the set of its points, and `ConnectedComponents.mk x`
  is the component of `x ∈ F`. The subgroup `ℤ_p ⊂ S¹` is `circleRoots p`, the group of the `p`-th
  roots of unity.
* `Ȟⁿ(X_{S¹}; ℤ)` is `CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X) n`, the Čech
  cohomology of the space `EG ×_G X` for Milnor's join `EG`, and `EquivariantRing ℤ Circle X` is the
  graded ring `Ȟ^*(X_{S¹}; ℤ)`. The map `of _ n` is the inclusion of the classes of degree `n` in
  the graded ring. The map `j^*` is `fixedRingRestriction ℤ X`, the restriction to `F`.
* `a ∈ Ȟⁿ(X; ℤ)` is a generator: the subgroup `AddSubgroup.zmultiples a` of its multiples is the
  whole group. The class `α ∈ Ȟⁿ(X_{S¹}; ℤ)` restricts to `a`:
  `fibreRestriction ℤ Circle X α = a` in the graded ring `Ȟ^*(X; ℤ)`. Such an `α` exists and is
  unique up to the addition of an integral multiple of `t^{n/2}`
  (`TopComb.BorelCech.exists_lift_generator`). The statements hold for every choice of `α`.
* The integers `cᵢ` (p. 395): the restriction of `α` to a fixed point `x` is
  `coeffAt x α · t^{n/2}` with `coeffAt x α ∈ ℤ` (`TopComb.BorelCech.valueAt_of`). This integer is
  the same at all points of a component `C` of `F`, and `c C` is its value; Proposition VII.5.3
  contains the existence of the function `c`. Another choice of `α` changes all the `c C` by the
  same integer.
* The class `t ∈ Ȟ²(X_{S¹}; ℤ)` is `circleElement ℤ X`, the image of the generator of `Ȟ²(BS¹; ℤ)`.
* The normal representation at a fixed point `x` (p. 397) is `∑ η^{m_i}`, where the `m_i` are
  nonzero integers: `HasNormalRepresentation x m` says that `x` has an open invariant neighbourhood
  that is equivariantly homeomorphic to `ℂʳ × ℝˢ`, where `z ∈ S¹` acts by
  `(z₁, …, z_r, w) ↦ (z^{m₁} z₁, …, z^{m_r} z_r, w)`, and `x` corresponds to `0`. For a locally
  smooth action every fixed point has such a representation
  (`TopComb.BorelCech.exists_hasNormalRepresentation`).
* A closed manifold is a compact Hausdorff space with an atlas of charts in `ℝᵈ`, and locally smooth
  actions are those with `IsLocallySmooth Circle X`.

The results:

* Proposition VII.5.3: `proposition_VII_5_3`.
* Proposition VII.5.4: `proposition_VII_5_4`, the statement on `j^*`, and
  `proposition_VII_5_4_ring`, the ring isomorphism.
* Theorem VII.5.5: `theorem_VII_5_5`.
* Proposition VII.5.6: `proposition_VII_5_6`.
-/

@[expose] public section

noncomputable section

open Set MulAction DirectSum TopComb TopComb.Cech TopComb.BorelCech

namespace CompactTransformationGroups

section General

variable {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] {h k : ℕ}

/-- **Proposition VII.5.3** (p. 395). Let `X ∼_ℤ Pʰ(n)`, `n = 2k ≥ 2`, be finitistic, let the circle
act on `X`, and let `α ∈ Ȟⁿ(X_{S¹}; ℤ)` restrict to a generator `a` of `Ȟⁿ(X; ℤ)`. Then there are
integers `c_C`, one for each component `C` of `F(S¹, X)`, such that `α` restricts to `c_C t^{n/2}`
at the points of `C`. For every prime `p`, two components `C` and `C'` are contained in the same
component of `F(ℤ_p, X)` if and only if `c_C ≡ c_{C'}` (mod `p`).

The class `α`, and with it the family `c`, is determined up to the addition of an integral multiple
of `t^{n/2}`. The proof does not use that the number of orbit types is finite and that `X/S¹` is
finitistic, as in the situation of Theorem VII.5.1. -/
theorem proposition_VII_5_3 (hk : 1 ≤ k) (hP : IsCohomologyProjectiveSpace ℤ X h (2 * k))
    (hX : Finitistic X) {a : Cech.CohomologyGroup ℤ X (2 * k)}
    (ha : AddSubgroup.zmultiples a = ⊤)
    {α : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X) (2 * k)}
    (hα : fibreRestriction ℤ Circle X (of (Cech.CohomologyGroup ℤ _) (2 * k) α) =
      of (Cech.CohomologyGroup ℤ X) (2 * k) a) :
    ∃ c : ConnectedComponents (fixedPoints Circle X) → ℤ,
      (∀ x : fixedPoints Circle X, coeffAt (x : X) x.2 α = c (ConnectedComponents.mk x)) ∧
      ∀ p : ℕ, p.Prime → ∀ C C' : ConnectedComponents (fixedPoints Circle X),
        (∃ z : X,
          Subtype.val '' componentSet C ⊆
            connectedComponentIn (fixedPoints (Cech.circleRoots p) X) z ∧
          Subtype.val '' componentSet C' ⊆
            connectedComponentIn (fixedPoints (Cech.circleRoots p) X) z) ↔
        c C ≡ c C' [ZMOD p] := by
  have hb := bijective_powers_of_generator (by omega) hP ha
  obtain ⟨c, hc⟩ := exists_coeff hX hk hb hα
  refine ⟨c, hc, fun p hp C C' => ?_⟩
  have := Fact.mk hp
  exact subset_connectedComponentIn_iff hX hk hb hα p hc C C'

/-- **Proposition VII.5.4** (p. 396), the statement on `j^*`. Let the circle act with finitely many
orbit types on the finitistic space `X ∼_ℤ Pʰ(n)`, `n = 2k ≥ 2`. Then the restriction to the fixed
set `j^* : Ȟ^*(X_{S¹}; ℤ) → Ȟ^*(F_{S¹}; ℤ)` is a monomorphism.

The proof does not use that `X/S¹` is finitistic, as in the situation of Theorem VII.5.1. -/
theorem proposition_VII_5_4 (hk : 1 ≤ k) (hP : IsCohomologyProjectiveSpace ℤ X h (2 * k))
    (hfin : (Set.range fun x : X => stabilizer Circle x).Finite) (hX : Finitistic X) :
    Function.Injective (fixedRingRestriction ℤ X) :=
  injective_fixedRingRestriction_of_projective hk hP hfin hX

/-- **Proposition VII.5.4** (p. 396), the ring isomorphism. In the situation of Theorem VII.5.1, for
`X ∼_ℤ Pʰ(n)`, `n = 2k ≥ 2`, let `α ∈ Ȟⁿ(X_{S¹}; ℤ)` restrict to a generator `a` of `Ȟⁿ(X; ℤ)`, and
let `α` restrict to `c_C t^{n/2}` at the points of the component `C` of the fixed set `F`
(Proposition VII.5.3). Then `F` has finitely many components `C`, `C ∼_ℤ P^{h_C}(n_C)` with
`∑ (h_C + 1) = h + 1`, and there is an isomorphism of rings
`ℤ[t][Y]/(∏ (Y - c_C t^{n/2})^{h_C + 1}) ≅ Ȟ^*(X_{S¹}; ℤ)` that takes `t` to `t` and `Y` to `α`.

The book prints the factors as `(α - c_C t)^{h_C + 1}`. The class `α` has degree `n`, the class `t`
has degree `2`, and `c_C` is defined by the restriction `c_C t^{n/2}` (p. 395), so the factors are
read as `(α - c_C t^{n/2})^{h_C + 1}`. For `n = 2` this is the printed formula. -/
theorem proposition_VII_5_4_ring (hk : 1 ≤ k) (hP : IsCohomologyProjectiveSpace ℤ X h (2 * k))
    (hfin : (Set.range fun x : X => stabilizer Circle x).Finite) (hX : Finitistic X)
    (hB : Finitistic (orbitRel.Quotient Circle X)) {a : Cech.CohomologyGroup ℤ X (2 * k)}
    (ha : AddSubgroup.zmultiples a = ⊤)
    {α : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X) (2 * k)}
    (hα : fibreRestriction ℤ Circle X (of (Cech.CohomologyGroup ℤ _) (2 * k) α) =
      of (Cech.CohomologyGroup ℤ X) (2 * k) a)
    {c : ConnectedComponents (fixedPoints Circle X) → ℤ}
    (hc : ∀ x : fixedPoints Circle X, coeffAt (x : X) x.2 α = c (ConnectedComponents.mk x)) :
    Finite (ConnectedComponents (fixedPoints Circle X)) ∧
      ∃ h' n' : ConnectedComponents (fixedPoints Circle X) → ℕ,
        (∀ C, IsCohomologyProjectiveSpace ℤ (componentSet C) (h' C) (n' C)) ∧
        (∀ C, 1 ≤ n' C ∧ n' C ≤ 2 * k ∧ Even (n' C)) ∧ h + 1 = ∑ᶠ C, (h' C + 1) ∧
        ∃ e : (Polynomial (Polynomial ℤ) ⧸ Ideal.span {∏ᶠ C, (Polynomial.X -
            Polynomial.C (Polynomial.C (c C) * Polynomial.X ^ k)) ^ (h' C + 1)}) ≃+*
              EquivariantRing ℤ Circle X,
          e (Ideal.Quotient.mk _ (Polynomial.C Polynomial.X)) = circleElement ℤ X ∧
          e (Ideal.Quotient.mk _ Polynomial.X) = of (Cech.CohomologyGroup ℤ _) (2 * k) α := by
  obtain ⟨-, h₁, h₂, h', n', h₃, h₄, h₅, -⟩ :=
    TopComb.CechBorel.exists_circle_fixed_projective_components hfin hX hB (by omega)
      (even_two_mul k) hP
  obtain ⟨e, he, he'⟩ := exists_ringEquiv_quotient hX (exists_fixedPoints_circleRoots_eq hfin)
    (bijective_powers_of_generator (by omega) hP ha) hα h₂ h₃ (fun C => (h₅ C).1) h₄ c hc
  have hQ : ∏ᶠ C, (Polynomial.X - Polynomial.C (Polynomial.C (c C) * Polynomial.X ^ k)) ^
      (h' C + 1) = ∏ᶠ C, (Polynomial.X - Polynomial.C (Polynomial.monomial k (c C))) ^
        (h' C + 1) := by
    simp only [Polynomial.C_mul_X_pow_eq_monomial]
  refine ⟨h₁, h', n', h₃, h₅, h₄.symm, ?_⟩
  rw [hQ]
  exact ⟨e, (he _).trans (Polynomial.aeval_X _), he'⟩

end General

section Manifold

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] {h : ℕ}
  (hS : IsLocallySmooth Circle X) (hP : IsCohomologyProjectiveSpace ℤ X h 2)
  {a : Cech.CohomologyGroup ℤ X 2} (ha : AddSubgroup.zmultiples a = ⊤)
  {α : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X) 2}
  (hα : fibreRestriction ℤ Circle X (of (Cech.CohomologyGroup ℤ _) 2 α) =
    of (Cech.CohomologyGroup ℤ X) 2 a)
  {c : ConnectedComponents (fixedPoints Circle X) → ℤ}
  (hc : ∀ x : fixedPoints Circle X,
    coeffAt (k := 1) (x : X) x.2 α = c (ConnectedComponents.mk x))

include hS hP ha hα hc

/-- **Theorem VII.5.5** (p. 397). Let the circle act locally smoothly on the closed manifold
`X ∼_ℤ CPʰ`, let `α ∈ Ȟ²(X_{S¹}; ℤ)` restrict to a generator of `Ȟ²(X; ℤ)`, and let `α` restrict to
`c_C t` at the points of the component `C` of the fixed set `F`. Let `C ∼_ℤ CP^{h_C}` for all `C`
(Theorem VII.5.1). If `x ∈ F` lies in the component `C₀` and `∑ η^{m_i}` is the normal
representation at `x`, then `∏ m_i = ± ∏_{C ≠ C₀} (c_{C₀} - c_C)^{h_C + 1}`.

The proof compares the powers of the primes that divide the two sides, by means of Proposition
VII.5.3 and of the dimensions of the fixed sets of the finite subgroups of the circle. -/
theorem theorem_VII_5_5 {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    {h' : ConnectedComponents (fixedPoints Circle X) → ℕ}
    (hC : ∀ C, IsCohomologyProjectiveSpace ℤ (componentSet C) (h' C) 2)
    (x : fixedPoints Circle X) {r : ℕ} {m : Fin r → ℤ} (hm : HasNormalRepresentation (x : X) m) :
    ∏ i, m i = ∏ᶠ (C) (_ : C ≠ ConnectedComponents.mk x),
        (c (ConnectedComponents.mk x) - c C) ^ (h' C + 1) ∨
      ∏ i, m i = -∏ᶠ (C) (_ : C ≠ ConnectedComponents.mk x),
        (c (ConnectedComponents.mk x) - c C) ^ (h' C + 1) :=
  prod_weights_eq hS (isLocallyEuclidean_of_chartedSpace (n := d)) hP ha hα hc hC x hm

/-- **Proposition VII.5.6** (p. 399). Let the circle act locally smoothly on the closed manifold
`X ∼_ℤ CPʰ`, let `α ∈ Ȟ²(X_{S¹}; ℤ)` restrict to a generator of `Ȟ²(X; ℤ)`, and let `α` restrict to
`c_C t` at the points of the component `C` of the fixed set `F`. Let `C₀ = {x}` be an isolated fixed
point, and let `∑ η^{m_i}` be the tangential representation at `x`. Then each `m_i` divides
`c_C - c_{C₀}` for some component `C`, and `C` can be chosen different from `C₀`.

As in the book, the proof considers the component `N` of the fixed set of `ℤ_{m_i}` that contains
`x`, and Corollary IV.2.3 gives a second fixed point in `N`. The proof includes that `N` is
orientable. -/
theorem proposition_VII_5_6 {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    (x : fixedPoints Circle X)
    (hx : componentSet (ConnectedComponents.mk x) = {x}) {r : ℕ} {m : Fin r → ℤ}
    (hm : HasNormalRepresentation (x : X) m) (i : Fin r) :
    ∃ C, C ≠ ConnectedComponents.mk x ∧ m i ∣ c C - c (ConnectedComponents.mk x) :=
  exists_component_weight_dvd hS (isLocallyEuclidean_of_chartedSpace (n := d)) hP ha hα hc x hx
    hm i

end Manifold

end CompactTransformationGroups
