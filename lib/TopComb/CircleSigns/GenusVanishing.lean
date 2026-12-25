module

public import TopComb.CircleSigns.Expansion

@[expose] public section

/-!
# Vanishing of a sum of contributions

Let `R = ∑_F R_F` be the sum of the contributions of the components of the fixed set of a circle
action to the equivariant `Â`-genus, a rational function of `s`. Every `R_F` vanishes at `0` and at
`∞`, and its poles are roots of unity. If the expansions of `R` at all roots of unity have no
principal part, then `R = 0`; the constant term of the expansion at `s = 1`, which is the `Â`-genus,
vanishes then. This is the algebraic part of the theorem of Atiyah and Hirzebruch.

* `TopComb.CircleSigns.FixedComponent`: the data of a component of the fixed set;
* `FixedComponent.IsLocalFactor`: a decomposition `z^{m_i} = ε_i ν_i`;
* `FixedComponent.localCoeff ε ν j`: the coefficient of `u⁻ʲ` in the expansion of `R_F` at `z eᵘ`;
* `sum_genus_eq_zero`: the vanishing of `∑_F R_F`;
* `sum_localCoeff_one_eq_zero`: the vanishing of the constant term at `s = 1`.
-/

noncomputable section

open PowerSeries TensorProduct LaurentSeries

namespace TopComb.CircleSigns

universe u

/-- **The data of a component `F` of the fixed set of a circle action** that enter in its
contribution to the `Â`-genus: the even cohomology `A` with its grading, the evaluation on the
fundamental class, which vanishes outside the degree `e = dim F / 2`, the class `t = Â(F)`, and for
each normal weight `m_i ≠ 0` the Chern polynomial of the normal bundle of this weight. -/
structure FixedComponent (k : Type u) [Field k] where
  /-- The even cohomology of the component. -/
  Coh : Type u
  [commRing : CommRing Coh]
  [algebra : Algebra k Coh]
  /-- The grading; the classes of cohomological degree `2n` have degree `n`. -/
  grading : ℕ → Submodule k Coh
  [gradedAlgebra : GradedAlgebra grading]
  /-- Half the dimension of the component. -/
  halfDim : ℕ
  /-- The evaluation on the fundamental class. -/
  eval : Coh →ₗ[k] k
  eval_eq_zero : ∀ n ≠ halfDim, ∀ a ∈ grading n, eval a = 0
  /-- The `Â`-class of the component. -/
  tangentClass : Coh
  /-- The index set of the normal weights. -/
  Index : Type
  [fintype : Fintype Index]
  /-- The normal weights. -/
  weight : Index → ℤ
  weight_ne_zero : ∀ i, weight i ≠ 0
  /-- The Chern polynomials of the normal bundles. -/
  poly : Index → Polynomial Coh
  monic : ∀ i, (poly i).Monic
  lowerNilpotent : ∀ i, LowerNilpotent (poly i)
  homogeneous : ∀ i, HasHomogeneousCoeff grading (poly i)
  /-- There is a normal bundle of positive rank. -/
  exists_normal : ∃ i, (poly i).natDegree ≠ 0

namespace FixedComponent

attribute [instance] commRing algebra gradedAlgebra fintype

variable {k : Type u} [Field k] [CharZero k] (F : FixedComponent k)

/-- The contribution of the component to the `Â`-genus, as a rational function. -/
def genus : RatFunc k := ratContribution F.eval F.tangentClass F.weight F.poly

/-- A decomposition `z^{m_i} = ε_i ν_i` for the normal weights `m_i`, with `ε_i = ± 1`, and
`ν_i = 1` or `ν_i² ≠ 1`. -/
structure IsLocalFactor (z : kˣ) (ε : F.Index → k) (ν : F.Index → kˣ) : Prop where
  sq_eq_one : ∀ i, ε i * ε i = 1
  zpow_eq : ∀ i, ((z ^ F.weight i : kˣ) : k) = ε i * ν i
  eq_one_or : ∀ i, ν i = 1 ∨ ν i ^ 2 ≠ 1

/-- Half the dimension of the component `N` of the fixed set of `z²` that contains `F`: the sum of
`dim F / 2` and the ranks of the normal bundles with factor `1`. -/
def localDim (ν : F.Index → kˣ) : ℕ := F.halfDim + fixedRank ν F.poly

/-- **The coefficient of `u⁻ʲ` in the expansion of the contribution at `z eᵘ`**: it is
`∏ ε_i^{r_i} φ(E⁻¹ G_n)` with `n = localDim - j`, where `E` is the Euler class of the normal bundle
of `F` in `N` and `G_n` the part of degree `n` of the total class, both with `u` replaced by `1`. -/
def localCoeff (ε : F.Index → k) (ν : F.Index → kˣ) (j : ℕ) : k :=
  if j ≤ F.localDim ν then (∏ i, ε i ^ (F.poly i).natDegree) *
    F.eval (Ring.inverse (fixedEuler ν F.weight F.poly) *
      coeff (F.localDim ν - j) (totalClass F.grading F.tangentClass ν F.weight F.poly)) else 0

/-- The expansion of the contribution at `z eᵘ`, in degrees `≤ 0`. -/
theorem coeff_contribution {z : kˣ} {ε : F.Index → k} {ν : F.Index → kˣ}
    (h : F.IsLocalFactor z ε ν) (j : ℕ) :
    (contribution F.eval F.tangentClass F.weight F.poly (laurentExp z)).coeff (-(j : ℤ)) =
      F.localCoeff ε ν j := by
  have h1 := laurentX_pow_mul_contribution F.grading F.eval F.eval_eq_zero F.tangentClass
    F.weight_ne_zero F.monic F.lowerNilpotent F.homogeneous h.sq_eq_one h.zpow_eq h.eq_one_or
  have h2 := congrArg (fun x : k⸨X⸩ ↦ x.coeff ((F.localDim ν : ℤ) - j)) h1
  have h7 (n : ℕ) : laurentHom k X ^ n = HahnSeries.single (n : ℤ) (1 : k) := by
    rw [laurentHom_apply, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, one_pow]
    simp
  have h8 : ((F.localDim ν : ℕ) : ℤ) - j - ((F.halfDim + fixedRank ν F.poly : ℕ) : ℤ) = -j := by
    rw [localDim]; ring
  rw [h7, mul_comm, HahnSeries.coeff_mul_single, mul_one, h8] at h2
  rw [h2, localCoeff, laurentHom_apply, PowerSeries.coeff_coe]
  split_ifs with h3 h4 h4
  · omega
  · rfl
  · have h5 : ((F.localDim ν : ℤ) - j).natAbs = F.localDim ν - j := by omega
    rw [h5, coeff_C_mul, coeff_mk]
  · omega

end FixedComponent

section Sum

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- A Laurent series without principal part is a power series. -/
theorem mem_range_of_coeff_neg {x : k⸨X⸩} (h : ∀ j : ℕ, j ≠ 0 → x.coeff (-(j : ℤ)) = 0) :
    x ∈ (laurentHom k).range := by
  refine ⟨PowerSeries.mk fun n ↦ x.coeff n, ?_⟩
  change laurentHom k _ = x
  ext n
  rw [laurentHom_apply, PowerSeries.coeff_coe]
  split_ifs with hn
  · rw [← h n.natAbs (by omega)]
    congr 1
    omega
  · rw [coeff_mk, Int.natAbs_of_nonneg (not_lt.1 hn)]

theorem laurentExp_ne (z : kˣ) (c : k) : (laurentExp z : k⸨X⸩) ≠ algebraMap k _ c := by
  intro h
  have h1 : (C (z : k) * rescale 1 (exp k) : k⟦X⟧) = C c := laurentHom_injective h
  have h2 := congrArg (coeff 1) h1
  rw [coeff_C_mul, coeff_rescale, coeff_exp, coeff_C, ite_eq_right one_ne_zero] at h2
  simp at h2

variable [IsAlgClosed k] {κ : Type*} [Fintype κ] (F : κ → FixedComponent k)

/-- **The sum of the contributions vanishes** if its expansions at the roots of unity have no
principal part. For every root of unity `z` one needs decompositions `z^{m_i} = ε_i ν_i` for the
normal weights of every component, such that the coefficients of `u⁻ʲ`, `j > 0`, add up to zero. -/
theorem sum_genus_eq_zero
    (h : ∀ z : kˣ, IsOfFinOrder z → ∃ (ε : ∀ x, (F x).Index → k) (ν : ∀ x, (F x).Index → kˣ),
      (∀ x, (F x).IsLocalFactor z (ε x) (ν x)) ∧
        ∀ j ≠ 0, ∑ x, (F x).localCoeff (ε x) (ν x) j = 0) :
    ∑ x, (F x).genus = 0 := by
  have hev (s : k⸨X⸩ˣ) (hs : ∀ c : k, (s : k⸨X⸩) ≠ algebraMap k _ c) :
      laurentEval (s : k⸨X⸩) hs (∑ x, (F x).genus) =
        ∑ x, contribution (F x).eval (F x).tangentClass (F x).weight (F x).poly s := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ ↦ laurentEval_ratContribution _ _ (F x).monic
      (F x).lowerNilpotent (F x).weight_ne_zero s hs
  have hX (δ : ℤ) (hδ : δ ≠ 0) (c : k) : ((laurentX k ^ δ : k⸨X⸩ˣ) : k⸨X⸩) ≠ algebraMap k _ c := by
    have h1 : ((laurentX k ^ δ : k⸨X⸩ˣ) : k⸨X⸩) = HahnSeries.single δ (1 : k) := by
      rw [Units.val_zpow_eq_zpow_val, RatFunc.single_zpow]
      congr 1
      exact HahnSeries.ofPowerSeries_X
    rw [h1, algebraMap_laurent]
    intro h2
    have h3 := congrArg (fun x : k⸨X⸩ ↦ x.coeff δ) h2
    simp [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hδ] at h3
  have hreg (δ : ℤ) (hδ : δ ≠ 0) : ∃ g : k⟦X⟧, laurentEval _ (hX δ hδ) (∑ x, (F x).genus) =
      laurentHom k (X * g) := by
    choose g hg using fun x ↦ exists_contribution_laurentX (F x).eval (F x).tangentClass
      (F x).monic (F x).lowerNilpotent (F x).weight_ne_zero (F x).exists_normal.choose_spec hδ
    refine ⟨∑ x, g x, ?_⟩
    rw [hev, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun x _ ↦ hg x
  refine ratFunc_eq_zero _ (fun z ↦ ?_) ?_
  · rcases eq_or_ne z 0 with rfl | hz
    · obtain ⟨g, hg⟩ := hreg 1 one_ne_zero
      refine ⟨X, fun c ↦ ?_, constantCoeff_X, ⟨X * g, ?_⟩⟩
      · have h1 := hX 1 one_ne_zero c
        rwa [zpow_one] at h1
      · refine hg.symm.trans ?_
        congr 2
        rw [zpow_one]
        rfl
    · obtain ⟨z, rfl⟩ : ∃ w : kˣ, (w : k) = z := ⟨Units.mk0 z hz, rfl⟩
      refine ⟨C (z : k) * rescale 1 (exp k), laurentExp_ne z, ?_, ?_⟩
      · rw [map_mul, constantCoeff_C, constCoeff_rescale, constantCoeff_exp, mul_one]
      change laurentEval _ (laurentExp_ne z) _ ∈ _
      rw [hev]
      by_cases hfin : IsOfFinOrder z
      · obtain ⟨ε, ν, h1, h2⟩ := h z hfin
        refine mem_range_of_coeff_neg fun j hj ↦ ?_
        rw [HahnSeries.coeff_sum, ← h2 j hj]
        exact Finset.sum_congr rfl fun x _ ↦ (F x).coeff_contribution (h1 x) j
      · refine Subalgebra.sum_mem _ fun x _ ↦ contribution_mem_range _ _ (F x).monic
          (F x).lowerNilpotent _ fun i ↦ ?_
        have h3 : constantCoeff ((expUnit (z, Multiplicative.ofAdd 1) : k⟦X⟧ˣ) : k⟦X⟧) = z := by
          rw [expUnit_val, map_mul, constantCoeff_C, constCoeff_rescale, constantCoeff_exp,
            mul_one]
        rw [h3, ← Units.val_zpow_eq_zpow_val]
        intro h4
        exact hfin (isOfFinOrder_iff_zpow_eq_one.2 ⟨2 * (F x).weight i,
          mul_ne_zero two_ne_zero ((F x).weight_ne_zero i), Units.ext h4⟩)
  · refine ⟨((laurentX k ^ (-1 : ℤ) : k⸨X⸩ˣ) : k⸨X⸩), hX _ (by omega), ?_, hreg _ (by omega)⟩
    rw [zpow_neg_one]
    exact (laurentX k).inv_mul

/-- **The constant term at `s = 1` vanishes.** Under the hypothesis of `sum_genus_eq_zero` the
coefficients in degree `0` of the expansions at `s = eᵘ` add up to zero; by the localization formula
their sum is the `Â`-genus of the manifold. -/
theorem sum_localCoeff_one_eq_zero
    (h : ∀ z : kˣ, IsOfFinOrder z → ∃ (ε : ∀ x, (F x).Index → k) (ν : ∀ x, (F x).Index → kˣ),
      (∀ x, (F x).IsLocalFactor z (ε x) (ν x)) ∧
        ∀ j ≠ 0, ∑ x, (F x).localCoeff (ε x) (ν x) j = 0) :
    ∑ x, (F x).localCoeff 1 1 0 = 0 := by
  have h1 := congrArg (laurentEval _ (laurentExp_ne (1 : kˣ))) (sum_genus_eq_zero F h)
  rw [map_sum, map_zero] at h1
  have h2 := congrArg (fun x : k⸨X⸩ ↦ x.coeff (-((0 : ℕ) : ℤ))) h1
  rw [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [FixedComponent.genus, laurentEval_ratContribution _ _ (F x).monic
    (F x).lowerNilpotent (F x).weight_ne_zero]
  exact ((F x).coeff_contribution ⟨fun i ↦ by simp, fun i ↦ by simp, fun i ↦ Or.inl rfl⟩ 0).symm

end Sum

end TopComb.CircleSigns
