module

public import TopComb.BorelCech.CircleProjectiveInjective
public import TopComb.BorelCech.CircleProjectiveNilpotent

/-!
# The equivariant cohomology ring of a circle action on a cohomology projective space

Let the circle act with finitely many orbit types on the finitistic paracompact Hausdorff space
`X ∼_ℤ Pʰ(2k)`, `k ≥ 1`, with fixed set `F`. Let `α ∈ Ȟ²ᵏ_{S¹}(X; ℤ)` restrict to a generator of
`Ȟ²ᵏ(X; ℤ)`. The components `Fᵢ` of `F` are cohomology projective spaces `Fᵢ ∼_ℤ P^{hᵢ}(nᵢ)` with
`∑ (hᵢ + 1) = h + 1`, and `α` has the value `cᵢ tᵏ` at the points of `Fᵢ`.

* `BorelCech.prod_sub_pow_eq_zero`: `∏ (α - cᵢ tᵏ)^{hᵢ+1} = 0`.
* `BorelCech.exists_ringEquiv_quotient`: `Ȟ^*_{S¹}(X; ℤ) ≅ ℤ[t, α]/(∏ (α - cᵢ tᵏ)^{hᵢ+1})` as
  rings (compare Bredon, *Introduction to Compact Transformation Groups*, Proposition VII.5.4,
  p. 396; for `k = 1` this is the printed formula).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.CechBorel TopComb.JoinStages
  DirectSum

universe v

namespace TopComb.BorelCech

section Evaluation

variable {R : Type v} [CommRing R] {X : Type} [TopologicalSpace X] [MulAction Circle X]

/-- **The homomorphism** `R[t][Y] → Ȟ^*_{S¹}(X; R)` that takes `Y` to `α`. -/
def evalTwo (α : EquivariantRing R Circle X) :
    Polynomial (Polynomial R) →+* EquivariantRing R Circle X :=
  Polynomial.eval₂RingHom' (Polynomial.aeval (circleElement R X)).toRingHom α fun P =>
    aeval_circleElement_mul_comm P α

theorem evalTwo_C (α : EquivariantRing R Circle X) (P : Polynomial R) :
    evalTwo α (Polynomial.C P) = Polynomial.aeval (circleElement R X) P :=
  Polynomial.eval₂_C _ _

theorem evalTwo_X (α : EquivariantRing R Circle X) : evalTwo α Polynomial.X = α :=
  Polynomial.eval₂_X _ _

/-- The value of a polynomial of degree at most `h`. -/
theorem evalTwo_eq_sum (α : EquivariantRing R Circle X) {h : ℕ} {Q : Polynomial (Polynomial R)}
    (hQ : Q.natDegree < h + 1) : evalTwo α Q =
      ∑ j : Fin (h + 1), Polynomial.aeval (circleElement R X) (Q.coeff j) * α ^ (j : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range fun j =>
    Polynomial.aeval (circleElement R X) (Q.coeff j) * α ^ j]
  exact Polynomial.eval₂_eq_sum_range' _ hQ _

/-- The evaluation is natural. -/
theorem equivariantRingMap_evalTwo {Y : Type} [TopologicalSpace Y] [MulAction Circle Y]
    (f : C(X, Y))
    (hf : ∀ g x, f (g • x) = ContinuousMonoidHom.id Circle g • f x)
    (α : EquivariantRing R Circle Y) (Q : Polynomial (Polynomial R)) :
    equivariantRingMap R (ContinuousMonoidHom.id Circle) f hf (evalTwo α Q) =
      evalTwo (equivariantRingMap R (ContinuousMonoidHom.id Circle) f hf α) Q := by
  have h : ((equivariantRingMap R (ContinuousMonoidHom.id Circle) f hf).toRingHom.comp
      (evalTwo α)) = evalTwo (equivariantRingMap R (ContinuousMonoidHom.id Circle) f hf α) := by
    refine Polynomial.ringHom_ext (fun P => ?_) ?_
    · change equivariantRingMap R _ f hf (evalTwo α (Polynomial.C P)) = _
      rw [evalTwo_C, evalTwo_C, ← Polynomial.aeval_algHom_apply, equivariantRingMap_circleElement]
    · change equivariantRingMap R _ f hf (evalTwo α Polynomial.X) = _
      rw [evalTwo_X, evalTwo_X]
  exact RingHom.congr_fun h Q

theorem fixedRingRestriction_evalTwo (α : EquivariantRing R Circle X)
    (Q : Polynomial (Polynomial R)) : fixedRingRestriction R X (evalTwo α Q) =
      evalTwo (fixedRingRestriction R X α) Q :=
  equivariantRingMap_evalTwo ⟨Subtype.val, continuous_subtype_val⟩ (fun _ _ => rfl) α Q

theorem subRestriction_evalTwo (A : SubMulAction Circle X) (α : EquivariantRing R Circle X)
    (Q : Polynomial (Polynomial R)) : subRestriction R A (evalTwo α Q) =
      evalTwo (subRestriction R A α) Q :=
  equivariantRingMap_evalTwo ⟨Subtype.val, continuous_subtype_val⟩ (fun _ _ => rfl) α Q

/-- The value of the restriction to the fixed set. -/
theorem valueAt_fixedRingRestriction (x : fixedSub Circle X) (hx : ∀ g : Circle, g • x = x)
    (α : EquivariantRing R Circle X) :
    valueAt R x hx (fixedRingRestriction R X α) = valueAt R (x : X) x.2 α :=
  valueAt_equivariantRingMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ _ => rfl) x hx x.2 α

/-- The value of the restriction to an invariant subspace. -/
theorem valueAt_subRestriction {A : SubMulAction Circle X} (x : A) (hx : ∀ g : Circle, g • x = x)
    (hx' : ∀ g : Circle, g • (x : X) = x) (α : EquivariantRing R Circle X) :
    valueAt R x hx (subRestriction R A α) = valueAt R (x : X) hx' α :=
  valueAt_equivariantRingMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ _ => rfl) x hx hx' α

end Evaluation

/- The cohomology groups with integral coefficients carry the `ℤ`-module structure of
`ModuleCat ℤ`. -/
attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra

section Component

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] [MulAction Circle Y]
  [ContinuousSMul Circle Y]

/-- **The relation over a component of the fixed set** (Bredon, *Introduction to Compact
Transformation Groups*, p. 396): let the circle act trivially on `Y ∼_ℤ Pᵐ(n)`, `n ≥ 1`. A class
`α` of degree `2k` with the value `c tᵏ` at a point satisfies `(α - c tᵏ)ᵐ⁺¹ = 0`. -/
theorem evalTwo_sub_pow_eq_zero (hY : ∀ (g : Circle) (y : Y), g • y = y) {m n k : ℕ} (hn : 1 ≤ n)
    (hP : Cech.IsCohomologyProjectiveSpace ℤ Y m n) (y : Y) {c : ℤ}
    {α : EquivariantRing ℤ Circle Y} (hc : valueAt ℤ y (hY · y) α = Polynomial.monomial k c) :
    evalTwo α ((Polynomial.X - Polynomial.C (Polynomial.monomial k c)) ^ (m + 1)) = 0 := by
  obtain ⟨b, hb⟩ := (isTruncatedPolynomial_iff hn).1 hP
  have hbm : of (Cech.CohomologyGroup ℤ Y) n b ^ (m + 1) = 0 := by
    obtain ⟨z, hz⟩ := exists_of_eq_pow (R := ℤ) b (m + 1)
    have := subsingleton_of_bijective_powers hb (i := n * (m + 1)) fun j hj h => by
      rw [mul_comm] at h
      have := Nat.eq_of_mul_eq_mul_right hn h
      omega
    rw [hz, Subsingleton.elim z 0, map_zero]
  rw [map_pow, map_sub, evalTwo_X, evalTwo_C, ← hc]
  exact sub_aeval_valueAt_pow_eq_zero hY hn b hb.2 hbm y α

end Component

variable {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X]

/-- A component of the fixed set as an invariant subspace of the fixed set. -/
def componentSub (C : ConnectedComponents (fixedPoints Circle X)) :
    SubMulAction Circle (fixedSub Circle X) :=
  ⟨{x | ConnectedComponents.mk (⟨x.1, x.2⟩ : fixedPoints Circle X) = C}, fun g x hx =>
    (fixedSub_smul g x).symm ▸ hx⟩

/-- **The relation in the equivariant cohomology ring** (Bredon, *Introduction to Compact
Transformation Groups*, p. 397): `∏ (α - cᵢ tᵏ)^{hᵢ+1} = 0`. The components `Fᵢ` of the fixed set
are finitely many open and closed sets with `Fᵢ ∼_ℤ P^{hᵢ}(nᵢ)`, `nᵢ ≥ 1`, the class `α` of degree
`2k` has the value `cᵢ tᵏ` at the points of `Fᵢ`, and the restriction to the fixed set is injective.
-/
theorem prod_sub_pow_eq_zero (hj : Function.Injective (fixedRingRestriction ℤ X))
    [Finite (ConnectedComponents (fixedPoints Circle X))]
    (hcl : ∀ C : ConnectedComponents (fixedPoints Circle X), IsClopen (Cech.componentSet C))
    {h' n' : ConnectedComponents (fixedPoints Circle X) → ℕ}
    (hC : ∀ C, Cech.IsCohomologyProjectiveSpace ℤ (Cech.componentSet C) (h' C) (n' C))
    (hn' : ∀ C, 1 ≤ n' C) {k : ℕ}
    (α : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X) (2 * k))
    (c : ConnectedComponents (fixedPoints Circle X) → ℤ)
    (hc : ∀ x : fixedPoints Circle X, coeffAt (x : X) x.2 α = c (ConnectedComponents.mk x)) :
    evalTwo (of (Cech.CohomologyGroup ℤ _) (2 * k) α) (∏ᶠ C, (Polynomial.X -
      Polynomial.C (Polynomial.monomial k (c C))) ^ (h' C + 1)) = 0 := by
  classical
  have hFc : ParacompactSpace (fixedSub Circle X) :=
    (TauCeti.isClosed_fixedPoints_of_continuousConstSMul :
      IsClosed (fixedPoints Circle X)).isClosedEmbedding_subtypeVal.paracompactSpace
  have := Fintype.ofFinite (ConnectedComponents (fixedPoints Circle X))
  refine hj ((eq_zero_of_restrict_subMulAction (A := componentSub) (fun C => hcl C)
    (fun y => ⟨_, rfl⟩) fun C => ?_).trans (map_zero _).symm)
  have hAc : ParacompactSpace (componentSub C) :=
    (hcl C).isClosed.isClosedEmbedding_subtypeVal.paracompactSpace
  have hF₂ : T2Space (fixedSub Circle X) := IsEmbedding.subtypeVal.t2Space
  have hA₂ : T2Space (componentSub C) := IsEmbedding.subtypeVal.t2Space
  obtain ⟨y, hy⟩ := Cech.nonempty_componentSet C
  let y' : componentSub C := ⟨⟨y.1, y.2⟩, hy⟩
  have hP : Cech.IsCohomologyProjectiveSpace ℤ (componentSub C) (h' C) (n' C) := hC C
  have hA : ∀ (g : Circle) (z : componentSub C), g • z = z := fun g z =>
    Subtype.ext (fixedSub_smul g z.1)
  rw [fixedRingRestriction_evalTwo, subRestriction_evalTwo, finprod_eq_prod_of_fintype,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ C), map_mul,
    evalTwo_sub_pow_eq_zero hA (hn' C) hP y', zero_mul]
  rw [valueAt_subRestriction y' _ (fun g => fixedSub_smul g _), valueAt_fixedRingRestriction]
  exact (valueAt_of (y : X) y.2 α).trans (congrArg _ ((hc y).trans (congrArg c hy)))

/-- **The equivariant cohomology ring** (compare Bredon, *Introduction to Compact Transformation
Groups*, Proposition VII.5.4, p. 396). Let the circle act with finitely many orbit types on the
finitistic paracompact Hausdorff space `X`, let `1, a, …, aʰ` be a basis of `Ȟ^*(X; ℤ)`,
`deg a = 2k`, and let `α ∈ Ȟ²ᵏ_{S¹}(X; ℤ)` restrict to `a`. Let the components `Fᵢ` of the fixed set
be finitely many open and closed sets with `Fᵢ ∼_ℤ P^{hᵢ}(nᵢ)`, `nᵢ ≥ 1`, `∑ (hᵢ + 1) = h + 1`, and
let `α` have the value `cᵢ tᵏ` at the points of `Fᵢ`. Then there is an isomorphism of rings
`ℤ[t][Y]/(∏ (Y - cᵢ tᵏ)^{hᵢ+1}) ≅ Ȟ^*_{S¹}(X; ℤ)` that takes `t` to `t` and `Y` to `α`. For `X`
with `Ȟ^*(X; ℤ)` a truncated polynomial ring the data of the components exist by
`exists_circle_fixed_projective_components`. -/
theorem exists_ringEquiv_quotient (hX : Cech.Finitistic X)
    (hF : ∃ N, ∀ m, N < m → fixedPoints (Cech.circleRoots m) X = fixedPoints Circle X) {h k : ℕ}
    {a : Cech.CohomologyGroup ℤ X (2 * k)}
    (ha : Function.Bijective fun c : Fin (h + 1) → ℤ =>
      ∑ j, c j • of (Cech.CohomologyGroup ℤ X) (2 * k) a ^ (j : ℕ))
    {α : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X) (2 * k)}
    (hα : fibreRestriction ℤ Circle X (of (Cech.CohomologyGroup ℤ _) (2 * k) α) =
      of (Cech.CohomologyGroup ℤ X) (2 * k) a)
    [Finite (ConnectedComponents (fixedPoints Circle X))]
    (hcl : ∀ C : ConnectedComponents (fixedPoints Circle X), IsClopen (Cech.componentSet C))
    {h' n' : ConnectedComponents (fixedPoints Circle X) → ℕ}
    (hC : ∀ C, Cech.IsCohomologyProjectiveSpace ℤ (Cech.componentSet C) (h' C) (n' C))
    (hn' : ∀ C, 1 ≤ n' C) (hsum : ∑ᶠ C, (h' C + 1) = h + 1)
    (c : ConnectedComponents (fixedPoints Circle X) → ℤ)
    (hc : ∀ x : fixedPoints Circle X, coeffAt (x : X) x.2 α = c (ConnectedComponents.mk x)) :
    ∃ e : (Polynomial (Polynomial ℤ) ⧸ Ideal.span {∏ᶠ C, (Polynomial.X -
        Polynomial.C (Polynomial.monomial k (c C))) ^ (h' C + 1)}) ≃+* EquivariantRing ℤ Circle X,
      (∀ P : Polynomial ℤ, e (Ideal.Quotient.mk _ (Polynomial.C P)) =
        Polynomial.aeval (circleElement ℤ X) P) ∧
      e (Ideal.Quotient.mk _ Polynomial.X) = of (Cech.CohomologyGroup ℤ _) (2 * k) α := by
  classical
  have := Fintype.ofFinite (ConnectedComponents (fixedPoints Circle X))
  have hj := injective_fixedRingRestriction hX hF ha hα
  have h₀ := prod_sub_pow_eq_zero hj hcl hC hn' α c hc
  rw [finsum_eq_sum_of_fintype] at hsum
  set Q : Polynomial (Polynomial ℤ) := ∏ᶠ C, (Polynomial.X -
    Polynomial.C (Polynomial.monomial k (c C))) ^ (h' C + 1) with hQ
  rw [finprod_eq_prod_of_fintype] at hQ
  have hmon : Q.Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun C _ => (Polynomial.monic_X_sub_C _).pow _
  have hdeg : Q.natDegree = h + 1 := by
    rw [hQ, Polynomial.natDegree_prod_of_monic _ _ fun C _ => (Polynomial.monic_X_sub_C _).pow _,
      ← hsum]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  let φ := evalTwo (of (Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X)) (2 * k) α)
  have hφ : Function.Surjective φ := by
    intro z
    obtain ⟨P, rfl⟩ := exists_sum_aeval_mul_pow (h := h) α (by rw [hα]; exact ha.2) z
    refine ⟨∑ j, Polynomial.C (P j) * Polynomial.X ^ (j : ℕ), ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, evalTwo_C, evalTwo_X]
  have hker : RingHom.ker φ = Ideal.span {Q} := by
    refine le_antisymm (fun S hS => ?_) ((Ideal.span_singleton_le_iff_mem _).2 h₀)
    have h₁ : (S %ₘ Q).natDegree < h + 1 := by
      rw [← hdeg]
      exact Polynomial.natDegree_modByMonic_lt _ hmon fun h1 => by
        rw [h1, Polynomial.natDegree_one] at hdeg
        omega
    have h₂ : φ (S %ₘ Q) = 0 := by
      have h₃ := congrArg φ (Polynomial.modByMonic_add_div S Q)
      rw [map_add, map_mul, show φ Q = 0 from h₀, zero_mul, add_zero] at h₃
      exact h₃.trans hS
    have h₄ := evalTwo_eq_sum (of (Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X))
      (2 * k) α) h₁
    have h₅ := eq_zero_of_fixedRingRestriction_eq_zero hX hF ha hα _
      ((congrArg _ (h₄.symm.trans h₂)).trans (map_zero _))
    have h₆ : S %ₘ Q = 0 := by
      by_contra h₇
      refine Polynomial.leadingCoeff_ne_zero.2 h₇ ?_
      exact congrFun h₅ ⟨(S %ₘ Q).natDegree, h₁⟩
    rw [Ideal.mem_span_singleton]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hmon).1 h₆
  refine ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ),
    fun P => ?_, ?_⟩
  · exact evalTwo_C _ P
  · exact evalTwo_X _

end TopComb.BorelCech
