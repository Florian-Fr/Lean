module

public import TopComb.TransformationGroups.CircleDegrees.WeightBasis
import Mathlib.Data.Nat.Multiplicity
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Fixed point dimensions and the sign of the degree

Let `V` be a unitary representation of the circle `C` and let `k₁, …, kₙ` be the weights of `V_C`.
The space fixed by the cyclic subgroup of order `m` has dimension
`dim V^C + #{i | m ∣ kᵢ}`. So these dimensions determine the product `∏ |kᵢ|`, and for an
equivariant map `f : S(V) → S(W)` with `dim V^H = dim W^H` for all finite `H` one has
`d(f) = ± d(f^C)` (T. tom Dieck, *Transformation Groups*, II.5, p. 137).
-/

public section

noncomputable section

open Metric Module

namespace TopComb.UnitaryRep

/-! ### The product of integers with prescribed numbers of multiples -/

private theorem factorization_prod_eq {ι : Type*} [Fintype ι] {a : ι → ℕ} (ha : ∀ i, a i ≠ 0)
    {p B : ℕ} (hp : p.Prime) (hB : ∀ i, a i < p ^ B) :
    (∏ i, a i).factorization p = ∑ e ∈ Finset.Ico 1 B, Fintype.card {i // p ^ e ∣ a i} := by
  classical
  have h (i : ι) : (a i).factorization p = ∑ e ∈ Finset.Ico 1 B, if p ^ e ∣ a i then 1 else 0 := by
    rw [Nat.factorization_eq_card_pow_dvd_of_lt hp (Nat.pos_of_ne_zero (ha i)) (hB i),
      Finset.card_filter]
  rw [Nat.factorization_prod fun i _ ↦ ha i, Finsupp.finsetSum_apply]
  simp_rw [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [Fintype.card_subtype, Finset.card_filter]

/-- If two finite families of nonzero integers contain, for every prime power `q`, the same number
of multiples of `q`, then their products agree up to sign. -/
theorem natAbs_prod_eq_of_card_dvd {ι κ : Type*} [Fintype ι] [Fintype κ] {k : ι → ℤ} {l : κ → ℤ}
    (hk : ∀ i, k i ≠ 0) (hl : ∀ i, l i ≠ 0)
    (h : ∀ m : ℕ, IsPrimePow m →
      Fintype.card {i // (m : ℤ) ∣ k i} = Fintype.card {i // (m : ℤ) ∣ l i}) :
    (∏ i, k i).natAbs = (∏ i, l i).natAbs := by
  have hk' (i) : (k i).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (hk i)
  have hl' (i) : (l i).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (hl i)
  rw [Int.natAbs_prod, Int.natAbs_prod]
  refine Nat.eq_of_factorization_eq (Finset.prod_ne_zero_iff.2 fun i _ ↦ hk' i)
    (Finset.prod_ne_zero_iff.2 fun i _ ↦ hl' i) fun p ↦ ?_
  by_cases hp : p.Prime
  swap
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  let B := ∑ i, (k i).natAbs + ∑ i, (l i).natAbs
  have hlt (m : ℕ) (hm : m ≤ B) : m < p ^ B := hm.trans_lt (Nat.lt_pow_self hp.one_lt)
  rw [factorization_prod_eq hk' hp (B := B) fun i ↦ hlt _ <| (Finset.single_le_sum
      (f := fun i ↦ (k i).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
        (Nat.le_add_right _ _),
    factorization_prod_eq hl' hp (B := B) fun i ↦ hlt _ <| (Finset.single_le_sum
      (f := fun i ↦ (l i).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
        (Nat.le_add_left _ _)]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have h1 := h (p ^ e) (hp.isPrimePow.pow (by have := (Finset.mem_Ico.1 he).1; omega))
  simp only [Int.natCast_dvd] at h1
  exact h1

/-! ### Dimensions of fixed spaces -/

section Fixed

variable {G : Type*} [Group G] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)}

/-- If `V` has a basis of common eigenvectors with eigenvalues `χ i g`, then the dimension of `V^H`
is the number of indices `i` with `χ i g = 1` for all `g ∈ H`. -/
theorem finrank_fixed_of_basis {ι : Type*} [Fintype ι] (b : Basis ι ℂ V) {χ : ι → G → ℂ}
    (hb : ∀ g i, ρ g (b i) = χ i g • b i) (H : Subgroup G) :
    finrank ℂ (fixed ρ H) = Nat.card {i // ∀ g ∈ H, χ i g = 1} := by
  classical
  let S := {i // ∀ g ∈ H, χ i g = 1}
  have hspan : fixed ρ H = Submodule.span ℂ (Set.range (b ∘ ((↑) : S → ι))) := by
    refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.2 ?_)
    · rw [← b.sum_repr v]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi : ∀ g ∈ H, χ i g = 1
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      push Not at hi
      obtain ⟨g, hg, hne⟩ := hi
      have h1 : b.repr (ρ g v) i = χ i g * b.repr v i := by
        conv_lhs => rw [← b.sum_repr v]
        rw [map_sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
        · rw [map_smul, hb, smul_smul, map_smul, b.repr_self, Finsupp.smul_apply,
            Finsupp.single_eq_same, smul_eq_mul, mul_one, mul_comm]
        · intro j _ hj
          rw [map_smul, hb, smul_smul, map_smul, b.repr_self, Finsupp.smul_apply,
            Finsupp.single_eq_of_ne hj.symm, smul_zero]
        · exact fun h ↦ (h (Finset.mem_univ i)).elim
      rw [hv g hg] at h1
      have h2 : b.repr v i = 0 := by
        by_contra h0
        exact hne (mul_right_cancel₀ h0 (h1.symm.trans (one_mul _).symm))
      rw [h2, zero_smul]
      exact Submodule.zero_mem _
    · rintro _ ⟨i, rfl⟩ g hg
      change ρ g (b i) = b i
      rw [hb, i.2 g hg, one_smul]
  rw [hspan, finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective),
    Nat.card_eq_fintype_card]

/-- If `V_G` has a basis of common eigenvectors with eigenvalues `χ i g`, then
`dim V^H = dim V^G + #{i | χ i g = 1 for all g ∈ H}`. -/
theorem finrank_fixed_eq_add [FiniteDimensional ℂ V] {ι : Type*} [Fintype ι]
    (b : Basis ι ℂ (moved ρ)) {χ : ι → G → ℂ} (hb : ∀ g i, ρ g (b i) = χ i g • (b i : V))
    (H : Subgroup G) :
    finrank ℂ (fixed ρ H) = finrank ℂ (fixed ρ ⊤) + Nat.card {i // ∀ g ∈ H, χ i g = 1} := by
  let c := finBasis ℂ (fixed ρ ⊤)
  let B := (c.prod b).map ((fixed ρ ⊤).prodEquivOfIsCompl _ (fixed ρ ⊤).isCompl_orthogonal)
  have hB1 (j) : B (Sum.inl j) = c j := by simp [B]
  have hB2 (i) : B (Sum.inr i) = b i := by simp [B]
  rw [finrank_fixed_of_basis B (χ := Sum.elim (fun _ _ ↦ 1) χ) ?_ H]
  · rw [Nat.card_congr (Equiv.subtypeSum (p := fun i ↦ ∀ g ∈ H,
      Sum.elim (fun _ _ ↦ (1 : ℂ)) χ i g = 1)), Nat.card_sum]
    simp
  · rintro g (j | i)
    · rw [hB1, Sum.elim_inl, one_smul]
      exact (c j).2 g trivial
    · rw [hB2, Sum.elim_inr, hb]

end Fixed

/-! ### Finite subgroups of the circle -/

/-- The cyclic subgroup of order `m` of the circle, for `m ≠ 0`. -/
def cyclicSubgroup (m : ℕ) : Subgroup Circle := (powMonoidHom m).ker

/-- An element `z` of the circle lies in the cyclic subgroup of order `m` if `z ^ m = 1`. -/
theorem mem_cyclicSubgroup {m : ℕ} {z : Circle} : z ∈ cyclicSubgroup m ↔ z ^ m = 1 := Iff.rfl

/-- For `m ≠ 0` the group of `m`-th roots of unity is finite. -/
theorem finite_cyclicSubgroup {m : ℕ} (hm : m ≠ 0) : Finite (cyclicSubgroup m) := by
  have : NeZero m := ⟨hm⟩
  refine Finite.of_injective (β := Polynomial.nthRootsFinset m (1 : ℂ))
    (fun z ↦ ⟨((z : Circle) : ℂ), (Polynomial.mem_nthRootsFinset (NeZero.pos m) _).2 ?_⟩) ?_
  · rw [← Circle.coe_pow, mem_cyclicSubgroup.1 z.2, Circle.coe_one]
  · exact fun z w h ↦ Subtype.ext (Circle.ext (by simpa using h))

/-- The character `z ↦ z ^ k` is trivial on the cyclic subgroup of order `m` if and only if `m ∣
k`. -/
theorem zpow_eq_one_on_cyclicSubgroup_iff {m : ℕ} (hm : m ≠ 0) (k : ℤ) :
    (∀ z ∈ cyclicSubgroup m, z ^ k = 1) ↔ (m : ℤ) ∣ k := by
  constructor
  · intro h
    let w : Circle := Circle.exp (2 * Real.pi / m)
    have hw : IsPrimitiveRoot w m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := Circle.coeHom) ?_ Circle.coe_injective
      have h1 := Complex.isPrimitiveRoot_exp m hm
      convert h1 using 1
      change ((Circle.exp (2 * Real.pi / m) : Circle) : ℂ) = _
      rw [Circle.coe_exp]
      congr 1
      push_cast
      ring
    exact (hw.zpow_eq_one_iff_dvd k).1 (h w hw.pow_eq_one)
  · rintro ⟨j, rfl⟩ z hz
    rw [zpow_mul, zpow_natCast, mem_cyclicSubgroup.1 hz, one_zpow]

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : Circle →* (V ≃ₗᵢ[ℂ] V)} {σ : Circle →* (W ≃ₗᵢ[ℂ] W)} {ι : Type*} [Fintype ι]

/-- The space fixed by the cyclic subgroup of order `m` of the circle has dimension
`dim V^C + #{i | m ∣ kᵢ}`, where `kᵢ` are the weights of `V_C`. -/
theorem IsWeightBasis.finrank_fixed_cyclicSubgroup {b : OrthonormalBasis ι ℂ (moved ρ)}
    {k : ι → ℤ} (hb : IsWeightBasis ρ b k) {m : ℕ} (hm : m ≠ 0) :
    finrank ℂ (fixed ρ (cyclicSubgroup m)) =
      finrank ℂ (fixed ρ ⊤) + Fintype.card {i // (m : ℤ) ∣ k i} := by
  rw [finrank_fixed_eq_add b.toBasis (χ := fun i z ↦ ((z ^ k i : Circle) : ℂ))
    (fun z i ↦ by rw [b.coe_toBasis]; exact hb z i), ← Nat.card_eq_fintype_card]
  refine congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_))
  rw [← zpow_eq_one_on_cyclicSubgroup_iff hm]
  exact forall₂_congr fun z _ ↦ by rw [← Circle.coe_one, Circle.coe_inj]

/-- **Equal fixed point dimensions.** Let `f : S(V) → S(W)` be an equivariant map between the unit
spheres of continuous unitary representations of the circle `C`. If `dim V = dim W` and
`dim V^H = dim W^H` for `H = C` and for all cyclic subgroups `H` of prime power order, then
`d(f) = ± d(f^C)`. -/
theorem natAbs_degree_eq_of_finrank_eq (hρ : ∀ v, Continuous fun z ↦ ρ z v)
    (hσ : ∀ w, Continuous fun z ↦ σ z w) (hd : finrank ℂ V = finrank ℂ W)
    (hC : finrank ℂ (fixed ρ ⊤) = finrank ℂ (fixed σ ⊤))
    (h : ∀ m : ℕ, IsPrimePow m →
      finrank ℂ (fixed ρ (cyclicSubgroup m)) = finrank ℂ (fixed σ (cyclicSubgroup m)))
    (f : EquivariantMap Circle (Sphere ρ) (Sphere σ)) :
    (degree f).natAbs = (fixedDegree f ⊤).natAbs := by
  have h1 := (fixed ρ ⊤).finrank_add_finrank_orthogonal
  have h2 := (fixed σ ⊤).finrank_add_finrank_orthogonal
  obtain ⟨b, k, hb⟩ := exists_isWeightBasis hρ rfl
  obtain ⟨c, l, hc⟩ := exists_isWeightBasis hσ (n := finrank ℂ (moved ρ)) (by
    exact Nat.add_left_cancel (h2.trans (hd.symm.trans (h1.symm.trans (by rw [hC])))))
  have hp := natAbs_prod_eq_of_card_dvd hb.ne_zero hc.ne_zero fun m hm ↦ by
    have := h m hm
    rwa [hb.finrank_fixed_cyclicSubgroup hm.ne_zero, hc.finrank_fixed_cyclicSubgroup hm.ne_zero,
      hC, Nat.add_left_cancel_iff] at this
  have h3 := congrArg Int.natAbs (degree_mul_prod_weights hC hb hc f)
  rw [Int.natAbs_mul, Int.natAbs_mul, hp] at h3
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2
    (Finset.prod_ne_zero_iff.2 fun i _ ↦ hc.ne_zero i))) h3

end TopComb.UnitaryRep
