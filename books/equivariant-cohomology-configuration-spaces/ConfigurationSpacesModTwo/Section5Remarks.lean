module

public import ConfigurationSpacesModTwo.Basic
public import TopComb.ConfigurationBundle.FourPointClasses
public import TopComb.ConfigurationBundle.ProjectiveProducts

/-!
# Section 5.1: Remarks 5.8, 5.9 and 5.10

Remarks 5.8 and 5.9 concern `k = 4` points in `ℝ^3` and in `ℝ^6`. The map
`ρ_{d,4} : Pe(ℝ^d,4)/𝒮_4 → F(ℝ^d,4)/𝔖_4` is replaced by any map `g` along which the pullback of
`ξ_{ℝ^d,4}` is the bundle `bundle (d - 1) 2` over `WreathTower (d - 1) 2 = Pe(ℝ^d,4)/𝒮_4`; there is
such a map (`exists_map_5_8`). The map `π` is `reduction _ 2`: the projection of
`H*(Pe(ℝ^d,4)/𝒮_4; 𝔽₂) = 𝔽₂[V_{2,1},V_{2,2}]/(V_{2,1}^d,V_{2,2}^d) ⊕ I` to the first summand, where
the generators are written as `V_1`, of degree 1, and `V_2`, of degree 2; these are the variables
`X 0` and `X 1`.

* `remark_5_8`, `remark_5_8_degrees`: the case `d = 3`;
* `remark_5_9`, `remark_5_9_degrees`: the case `d = 6`;
* `remark_5_10`: the class `w̄_{(d-1)k/2}(ξ_{ℝ^d,k})`, `k = 2^m`, on a product of projective spaces.

The question at the end of Remark 5.9 asks for an improvement of Lemma 5.7: for even `d`, Lemma 5.11
(`lemma_5_11`) gives the larger degree `d k/2 - 1`, which is 11 for `d = 6` and `k = 4`.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Height TopComb.Configuration TopComb.ProjectionBundle TopComb.WreathTower
open TopComb.Geometry (UnorderedEuclidean)
open TopComb.Postnikov (pull)
open TopComb.Examples (RP)

/-- The variable `V_1`, of degree 1. -/
local notation "V₁" => (MvPolynomial.X 0 : MvPolynomial (Fin 2) F)

/-- The variable `V_2`, of degree 2. -/
local notation "V₂" => (MvPolynomial.X 1 : MvPolynomial (Fin 2) F)

namespace ConfigurationSpacesModTwo

/-- There is a map `g : Pe(ℝ^d,4)/𝒮_4 → F(ℝ^d,4)/𝔖_4`, `d = k + 1`, along which the pullback of
`ξ_{ℝ^d,4}` is `bundle k 2`. -/
theorem exists_map_5_8 (k : ℕ) : ∃ g : C(WreathTower k 2, UnorderedEuclidean (k + 1) 4),
    Nonempty (FiberMap g (bundle k 2) (configurationBundle (k + 1) 4)) :=
  exists_fiberMap_bundle k 2

/-- **The classes `π(D_{2,1}) = V_1^2 + V_2` and `π(D_{2,0}) = V_1 V_2`** in Remarks 5.8 and 5.9,
for `d = k + 1 ≥ 2`: the images of the Stiefel–Whitney classes of degrees 2 and 3. -/
theorem remark_5_8_classes {k : ℕ} (hk : 1 ≤ k) :
    reduction hk 2 (cls 2 ((hasRank_bundle k 2).sw 2)) =
        Ideal.Quotient.mk _ (V₁ ^ 2 + V₂) ∧
      reduction hk 2 (cls 3 ((hasRank_bundle k 2).sw 3)) =
        Ideal.Quotient.mk _ (V₁ * V₂) :=
  reduction_sw_four hk

/-- **The product formula in Remarks 5.8 and 5.9.** Let `d = k + 1 ≤ 2^a`. Then
`π(g^* w̄(ξ_{ℝ^d,4})) = ∏_{i < a} (1 + V_1^{2^{i+1}} + V_2^{2^i} + (V_1 V_2)^{2^i})`. The remarks
use this for `d = 3`, `a = 2` and for `d = 6`, `a = 3`. -/
theorem remark_5_8_product {k : ℕ} (hk : 1 ≤ k)
    {g : C(WreathTower k 2, UnorderedEuclidean (k + 1) 4)}
    (φ : FiberMap g (bundle k 2) (configurationBundle (k + 1) 4)) {a : ℕ} (ha : k + 1 ≤ 2 ^ a) :
    reduction hk 2 (dualTotal g) = Ideal.Quotient.mk _ (∏ i ∈ Finset.range a,
      (1 + V₁ ^ 2 ^ (i + 1) + V₂ ^ 2 ^ i +
        (V₁ * V₂) ^ 2 ^ i)) :=
  reduction_dualTotal_four hk φ ha

/-- **Remark 5.8.** For `d = 3` and `k = 4`,
`π(g^* w̄(ξ_{ℝ³,4})) = 1 + (V_1^2 + V_2) + V_1 V_2 + V_2^2` in `𝔽₂[V_1,V_2]/(V_1^3,V_2^3)`. -/
theorem remark_5_8 {g : C(WreathTower 2 2, UnorderedEuclidean 3 4)}
    (φ : FiberMap g (bundle 2 2) (configurationBundle 3 4)) :
    reduction one_le_two 2 (dualTotal g) = Ideal.Quotient.mk _
      (1 + (V₁ ^ 2 + V₂) + V₁ * V₂ +
        V₂ ^ 2) :=
  reduction_dualTotal_four_three φ

/-- **Remark 5.8, the degrees.** For `d = 3` and `k = 4`, `π(g^* w̄_4(ξ_{ℝ³,4})) = V_2^2 ≠ 0` and
`π(g^* w̄_i(ξ_{ℝ³,4})) = 0` for all `i > k (d - 1)/2 = 4`. -/
theorem remark_5_8_degrees {g : C(WreathTower 2 2, UnorderedEuclidean 3 4)}
    (φ : FiberMap g (bundle 2 2) (configurationBundle 3 4)) :
    reduction one_le_two 2 (cls 4 (pull g R 4 (dualXi 3 4 4))) =
        Ideal.Quotient.mk _ (V₂ ^ 2) ∧
      (Ideal.Quotient.mk _ (V₂ ^ 2) : TruncatedPolynomialRing F (Fin 2) 3) ≠ 0 ∧
      ∀ i, 4 < i → reduction one_le_two 2 (cls i (pull g R i (dualXi 3 4 i))) = 0 :=
  reduction_dualSW_four_three φ

/-- **Remark 5.9.** The displayed expansion of `π(g^* w̄(ξ_{ℝ⁶,4}))` in `𝔽₂[V_1,V_2]/(V_1^6,V_2^6)`,
for `d = 6` and `k = 4`. -/
theorem remark_5_9 {g : C(WreathTower 5 2, UnorderedEuclidean 6 4)}
    (φ : FiberMap g (bundle 5 2) (configurationBundle 6 4)) :
    reduction (by decide) 2 (dualTotal g) = Ideal.Quotient.mk _
      (1 + (V₁ ^ 2 + V₂) + V₁ * V₂ +
        (V₁ ^ 4 + V₂ ^ 2) +
        (V₁ ^ 4 * V₂ + V₂ ^ 3) +
        (V₁ * V₂ ^ 3 + V₁ ^ 5 * V₂) +
        (V₁ ^ 2 * V₂ ^ 3 + V₁ ^ 4 * V₂ ^ 2 + V₂ ^ 4) +
        V₁ ^ 3 * V₂ ^ 3 +
        (V₁ ^ 2 * V₂ ^ 4 + V₂ ^ 5) +
        V₁ * V₂ ^ 5) :=
  reduction_dualTotal_four_six φ

/-- **Remark 5.9, the degrees.** For `d = 6` and `k = 4`,
`π(g^* w̄_{10}(ξ_{ℝ⁶,4})) = V_1^2 V_2^4 + V_2^5 ≠ 0` and
`π(g^* w̄_{11}(ξ_{ℝ⁶,4})) = V_1 V_2^5 ≠ 0`; the images of the classes of larger degree are zero. -/
theorem remark_5_9_degrees {g : C(WreathTower 5 2, UnorderedEuclidean 6 4)}
    (φ : FiberMap g (bundle 5 2) (configurationBundle 6 4)) :
    (reduction (by decide) 2 (cls 10 (pull g R 10 (dualXi 6 4 10))) =
        Ideal.Quotient.mk _ (V₁ ^ 2 * V₂ ^ 4 + V₂ ^ 5) ∧
      (Ideal.Quotient.mk _ (V₁ ^ 2 * V₂ ^ 4 + V₂ ^ 5) :
        TruncatedPolynomialRing F (Fin 2) 6) ≠ 0) ∧
    (reduction (by decide) 2 (cls 11 (pull g R 11 (dualXi 6 4 11))) =
        Ideal.Quotient.mk _ (V₁ * V₂ ^ 5) ∧
      (Ideal.Quotient.mk _ (V₁ * V₂ ^ 5) :
        TruncatedPolynomialRing F (Fin 2) 6) ≠ 0) ∧
    ∀ i, 11 < i → reduction (by decide) 2 (cls i (pull g R i (dualXi 6 4 i))) = 0 :=
  reduction_dualSW_four_six φ

/-- **Remark 5.10, the first pullback.** There is a map `θ` from the product of `n` copies of
`F(ℝ^d,2)/𝔖_2` to `F(ℝ^d,2n)/𝔖_{2n}` along which the pullback of `ξ_{ℝ^d,2n}` is the product of `n`
copies of `ξ_{ℝ^d,2}`; `d = k + 1`. In the text `2n = 2^m`. -/
theorem remark_5_10_product (k n : ℕ) :
    ∃ θ : C(Fin n → UnorderedEuclidean (k + 1) 2, UnorderedEuclidean (k + 1) (n * 2)),
      Nonempty (FiberMap θ ((configurationBundle (k + 1) 2).piSum n)
        (configurationBundle (k + 1) (n * 2))) :=
  exists_fiberMap_piSum k 2 n rfl

/-- **Remark 5.10, the second pullback.** The pullback of `ξ_{ℝ^d,2}` along the map
`ℝP^{d-1} → F(ℝ^d,2)/𝔖_2`, `[x] ↦ {x,-x}`, is the sum of a trivial line bundle and the
tautological line bundle `γ`; `d = k + 1`. -/
theorem remark_5_10_line (k : ℕ) :
    (∀ x, antipodalPair k (TopComb.Examples.projection k x) =
      proj (k + 1) 2 (antipodalConf k x)) ∧
    Nonempty (FiberMap (antipodalPair k)
      ((ProjectionBundle.trivial (RP k) ℝ).sum (canonicalLine k))
      (configurationBundle (k + 1) 2)) :=
  ⟨antipodalPair_projection k, ⟨antipodalPairFiberMap k⟩⟩

/-- **Remark 5.10.** Let `d = k + 1` and `2^{m-1} = n`, where `m` is written as `m + 1`. Along the
composition `(ℝP^{d-1})^n → (F(ℝ^d,2)/𝔖_2)^n → F(ℝ^d,2^m)/𝔖_{2^m}` the pullback of `ξ_{ℝ^d,2^m}` is
the product of `n` copies of the sum of a trivial line bundle and `γ`, and the class
`w̄_{(d-1)2^{m-1}}(ξ_{ℝ^d,2^m})` is mapped to the product `∏ u_i^{d-1}`, where `u_i` is the class
`u ∈ H¹(ℝP^{d-1}; 𝔽₂)` of the factor with the number `i`, and this product is not zero. In the text
the product is printed as `u × ⋯ × u`; the factors are `u^{d-1}`, the classes of the top degree. -/
theorem remark_5_10 (k m : ℕ) :
    ∃ (θ : C(Fin (2 ^ m) → UnorderedEuclidean (k + 1) 2, UnorderedEuclidean (k + 1) (2 ^ (m + 1))))
      (g : C(Fin (2 ^ m) → RP k, UnorderedEuclidean (k + 1) (2 ^ (m + 1)))),
      Nonempty (FiberMap θ ((configurationBundle (k + 1) 2).piSum (2 ^ m))
        (configurationBundle (k + 1) (2 ^ (m + 1)))) ∧
      (∀ x, g x = θ fun i ↦ antipodalPair k (x i)) ∧
      Nonempty (FiberMap g ((trivialSumLine k).piSum (2 ^ m))
        (configurationBundle (k + 1) (2 ^ (m + 1)))) ∧
      pullRing g (cls (k * 2 ^ m) (dualXi (k + 1) (2 ^ (m + 1)) (k * 2 ^ m))) =
        ∏ i, factorClass k (2 ^ m) i ^ k ∧
      ∏ i, factorClass k (2 ^ m) i ^ k ≠ 0 := by
  obtain ⟨θ, h, g, h1, h', h2⟩ := exists_projective_product k (2 ^ m) (pow_succ 2 m)
  exact ⟨θ, g, h, h1, h', h2, prod_factorClass_pow_ne_zero k (2 ^ m)⟩

/-- **Remark 5.10, the conclusion**: a second proof of Lemma 5.7. If `k = 2^m`, `m ≥ 1`, then
`w̄_{(d-1)k/2}(ξ_{ℝ^d,k}) ≠ 0`. In the text `d ≥ 3` is not a power of two; here `d ≥ 1`. -/
theorem remark_5_10_ne_zero {d k m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hk : k = 2 ^ m) :
    dualXi d k ((d - 1) * k / 2) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  subst hk
  rw [Nat.pow_succ, ← mul_assoc, Nat.mul_div_cancel _ two_pos]
  exact dualSW_configurationBundle_ne_zero_of_projective d (2 ^ m) (pow_succ 2 m)

end ConfigurationSpacesModTwo
