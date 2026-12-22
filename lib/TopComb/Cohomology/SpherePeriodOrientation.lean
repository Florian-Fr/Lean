module

public import TopComb.Cohomology.SpherePeriodTrace
public import TopComb.Cohomology.SpherePeriodAction

/-!
# The orientation character of a free sphere action

On a finite equivariant CW complex a free translation has trace zero
in every cellular chain group. For an integral homology `n`-sphere the
translation must therefore have degree `(-1)^(n+1)`. If the group has
more than two elements, all translations preserve the orientation.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set

namespace TopComb.SpherePeriod

variable {G X : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  (K : GCWComplex G (univ : Set X))
  (hfree : ∀ x : X, MulAction.stabilizer G x = ⊥)
  (hf : ∀ i, Finite (K.cell i))
  (hb : ∃ m : ℕ, ∀ i > m, IsEmpty (K.cell i))

include hfree hf in
/-- A nonidentity element permutes the ordinary cells without fixed points. -/
theorem cellular_trace (g : G) (hg : g ≠ 1) (i : ℕ) :
    tr ((K.cellularChains ℤ).X i) g = 0 := by
  classical
  have := hf i
  let := Fintype.ofFinite (K.OrdCell i)
  let b := K.cellularBasis ℤ i
  rw [tr, LinearMap.trace_eq_matrix_trace ℤ b, Matrix.trace]
  apply Finset.sum_eq_zero
  intro j _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, K.cellularChains_basis, Module.Basis.repr_self]
  apply Finsupp.single_eq_of_ne
  let e := K.ordCellEquivOfFree i (K.isotropy_eq_bot_of_free (fun x _ _ => hfree x) i)
  obtain ⟨⟨a, r⟩, rfl⟩ := e.surjective j
  intro he
  have hh : (⟨a, r⟩ : Σ _ : K.cell i, G) = ⟨a, g * r⟩ := e.injective he
  have hr := congrArg (fun z : Σ _ : K.cell i, G => z.2) hh
  exact hg (mul_right_cancel ((show g * r = r from hr.symm).trans (one_mul r).symm))

variable [PathConnectedSpace X] {n : ℕ}
  (hn : 0 < n) (e : (homologyRep G ℤ X n).V ≃ₗ[ℤ] ℤ)
  (hv : ∀ i, i ≠ 0 → i ≠ n → IsZero (homologyRep G ℤ X i))

include hfree hf hb hn e hv in
/-- The degree of a nonidentity element on an integral homology sphere. -/
theorem translation_degree (g : G) (hg : g ≠ 1) (x : (homologyRep G ℤ X n).V) :
    e ((homologyRep G ℤ X n).ρ g x) = (-1 : ℤ) ^ (n + 1) * e x := by
  have hu := ((underlying G).mapIso (equivariantComparison K n)).toLinearEquiv
  have ht : Module.Free ℤ ((K.cellularChains ℤ).homology n).V :=
    Module.Free.of_equiv (hu.trans e).symm
  have hp (i : ℕ) : Module.Free ℤ ((K.cellularChains ℤ).X i).V :=
    Module.Free.of_basis (K.cellularBasis ℤ i)
  have hq (i : ℕ) : Module.Finite ℤ ((K.cellularChains ℤ).X i).V := by
    have := hf i
    exact Module.Finite.of_basis (K.cellularBasis ℤ i)
  have h := top_trace _ hp hq g (cellular_trace K hfree hf g hg) hn (bounded_chains K hb)
    (equivariantComparison K 0 ≪≫ augmentation G X) ht
    (fun i hi hj => (hv i hi hj).of_iso (equivariantComparison K i))
  rw [action_eq_trace e, ← tr_iso (equivariantComparison K n), h]

include hfree hf hb hn e hv in
/-- Except for a possible group of order two, the orientation is preserved.
For odd sphere dimension the order-two exception is unnecessary. -/
theorem preserves_of_free (hcard : Nat.card G ≠ 2 ∨ Odd n)
    (g : G) (x : (homologyRep G ℤ X n).V) : (homologyRep G ℤ X n).ρ g x = x := by
  classical
  by_cases hg : g = 1
  · rw [hg, map_one]; rfl
  have hd := translation_degree K hfree hf hb hn e hv
  suffices (-1 : ℤ) ^ (n + 1) = 1 by
    apply e.injective
    rw [hd g hg, this, one_mul]
  rcases hcard with hc | hn'
  · have hex : ∃ k : G, k ≠ 1 ∧ k ≠ g := by
      by_contra! h
      have hu : (Finset.univ : Finset G) = {g, 1} := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact or_iff_not_imp_right.mpr (h k)
      exact hc (by rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hu, Finset.card_pair hg])
    obtain ⟨k, hk, hkg⟩ := hex
    have hkg' : k⁻¹ * g ≠ 1 := fun h => hkg (inv_mul_eq_one.mp h)
    let y := e.symm 1
    have he : (homologyRep G ℤ X n).ρ g y = (homologyRep G ℤ X n).ρ k y :=
      e.injective ((hd g hg y).trans (hd k hk y).symm)
    have hy : (homologyRep G ℤ X n).ρ (k⁻¹ * g) y = y := by
      rw [map_mul, mul_apply_eq_comp, he, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,
        map_one]
      rfl
    have h := hd _ hkg' y
    rw [hy, show e y = 1 from e.apply_symm_apply _, mul_one] at h
    exact h.symm
  · rw [pow_succ, hn'.neg_one_pow, neg_mul_neg, one_mul]

include hfree hf hb hn e hv in
/-- Thus a finite free integral homology sphere of even positive dimension
can only admit a nontrivial action of a group of order two. -/
theorem card_two_of_even [Nontrivial G] (hen : Even n) : Nat.card G = 2 := by
  by_contra h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h' := translation_degree K hfree hf hb hn e hv g hg (e.symm 1)
  rw [preserves_of_free K hfree hf hb hn e hv (.inl h), e.apply_symm_apply, pow_succ,
    hen.neg_one_pow] at h'
  norm_num at h'

end TopComb.SpherePeriod
