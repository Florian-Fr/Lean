module

public import TopComb.InvariantTheory.DicksonModTwo
public import TopComb.InvariantTheory.RegularBundleAssociated

/-!
# The Dickson algebra (Section 7.2)

The polynomial ring `𝔽₂[x_1, …, x_m]` is `MvPolynomial (Fin m) (ZMod 2)`; the variable `x_{j+1}` is
`X j`. A matrix `g` acts by the linear substitution `x_j ↦ ∑_i g_{ij} x_i`, and `invariants G` is
the ring of invariants of a subgroup `G` of `GL_m(𝔽₂)`. The polynomial `h_{r+1}` is
`flagProduct m r`, the Dickson invariant `d_{m,i}` is `dicksonInvariant (Fin m) (ZMod 2) i`, the
change of variables `χ_m` is `reversal m`, and `k_{r+1} = χ_m(h_{r+1})` is `upperOrbit (ZMod 2) r`.

* Theorem 7.12 (Huỳnh Mùi), Theorem 7.13 (Dickson), Proposition 7.14 and the formulas (113), (114),
  (115);
* Theorem 7.15: the total Stiefel–Whitney class of the bundle of the regular representation of
  `E_m = (ℤ/2)^m`.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Height TopComb.InvariantTheory TopComb.InvariantTheory.ModTwo
open TopComb.ProjectionBundle
open MvPolynomial (aeval rename)
open Finset

namespace ConfigurationSpacesModTwo

/-- **Theorem 7.12.** The ring `H_m` of invariants of the group `L_m(𝔽₂)` of lower triangular
matrices with ones on the diagonal is the polynomial ring on `h_1, …, h_m`, where
`h_i = ∏_{v ∈ V_{i-1}} (x_{m-i+1} + v)` has degree `2^{i-1}` and `V_{i-1}` is the span of the last
`i - 1` variables. Here `r = i - 1`, and the variable `x_{m-i+1}` is `X r.rev`. -/
theorem theorem_7_12 (m : ℕ) :
    (∀ r : Fin m, flagProduct m r =
      ∏ c : {i // r.rev < i} → ZMod 2,
        (MvPolynomial.X r.rev + ∑ i, c i • MvPolynomial.X (i : Fin m))) ∧
    (∀ r : Fin m, (flagProduct m r).IsHomogeneous (2 ^ (r : ℕ))) ∧
    AlgebraicIndependent (ZMod 2) (flagProduct m) ∧
    invariants (lowerUnitriangular (Fin m) (ZMod 2)) =
      Algebra.adjoin (ZMod 2) (Set.range (flagProduct m)) :=
  ⟨flagProduct_eq_prod, isHomogeneous_flagProduct, algebraicIndependent_flagProduct m,
    invariants_lowerUnitriangular m⟩

/-- **Theorem 7.13.** Let `d_{m,0}, …, d_{m,m}` be the coefficients in
`∏_{v ∈ V} (T + v) = ∑_{i ≤ m} d_{m,i} T^{2^i}`. Then `deg d_{m,i} = 2^m - 2^i`, `d_{m,m} = 1`, and
the ring `D_m` of invariants of `GL_m(𝔽₂)` is the polynomial ring on `d_{m,0}, …, d_{m,m-1}`. -/
theorem theorem_7_13 (m : ℕ) :
    (∏ c : Fin m → ZMod 2, (Polynomial.X + Polynomial.C (linForm c)) = ∑ i ∈ range (m + 1),
      Polynomial.C (dicksonInvariant (Fin m) (ZMod 2) i) * Polynomial.X ^ 2 ^ i) ∧
    (∀ i ≤ m, (dicksonInvariant (Fin m) (ZMod 2) i).totalDegree = 2 ^ m - 2 ^ i) ∧
    dicksonInvariant (Fin m) (ZMod 2) m = 1 ∧
    AlgebraicIndependent (ZMod 2) (fun i : Fin m ↦ dicksonInvariant (Fin m) (ZMod 2) i) ∧
    invariants (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin m) (ZMod 2))) =
      Algebra.adjoin (ZMod 2) (Set.range fun i : Fin m ↦ dicksonInvariant (Fin m) (ZMod 2) i) :=
  ⟨prod_X_add_linForm m, fun _ hi ↦ totalDegree_dicksonInvariant hi, dicksonInvariant_self m,
    algebraicIndependent_dicksonInvariant m, invariants_top m⟩

/-- **Proposition 7.14.** `d_{m,i} = χ_m(d_{m-1,i}) h_m + χ_m(d_{m-1,i-1})²` for `0 ≤ i ≤ m - 1`,
with `d_{m-1,-1} = 0`; the number `m` is written as `m + 1`, and the case `i = 0` is stated
separately. The Dickson invariants in `m` variables are taken in the first `m` of the `m + 1`
variables. -/
theorem proposition_7_14 (m : ℕ) :
    dicksonInvariant (Fin (m + 1)) (ZMod 2) 0 =
      reversal (m + 1) (rename Fin.castSucc (dicksonInvariant (Fin m) (ZMod 2) 0)) *
        flagProduct (m + 1) (Fin.last m) ∧
    ∀ i, dicksonInvariant (Fin (m + 1)) (ZMod 2) (i + 1) =
      reversal (m + 1) (rename Fin.castSucc (dicksonInvariant (Fin m) (ZMod 2) (i + 1))) *
          flagProduct (m + 1) (Fin.last m) +
        reversal (m + 1) (rename Fin.castSucc (dicksonInvariant (Fin m) (ZMod 2) i)) ^ 2 :=
  ⟨dicksonInvariant_succ_zero, dicksonInvariant_succ⟩

/-- **The relation (113)**: `d_{m,i} = d_{m-1,i} k_m + d_{m-1,i-1}²`, written as in
`proposition_7_14`. -/
theorem equation_113 (m : ℕ) :
    dicksonInvariant (Fin (m + 1)) (ZMod 2) 0 =
      rename Fin.castSucc (dicksonInvariant (Fin m) (ZMod 2) 0) *
        upperOrbit (ZMod 2) (Fin.last m) ∧
    ∀ i, dicksonInvariant (Fin (m + 1)) (ZMod 2) (i + 1) =
      rename Fin.castSucc (dicksonInvariant (Fin m) (ZMod 2) (i + 1)) *
          upperOrbit (ZMod 2) (Fin.last m) +
        rename Fin.castSucc (dicksonInvariant (Fin m) (ZMod 2) i) ^ 2 :=
  ⟨dicksonInvariant_succ_upper_zero, dicksonInvariant_succ_upper⟩

/-- The polynomials `k_j = χ_m(h_j)` are algebraically independent, and they generate the ring of
invariants of the group `U_m(𝔽₂)` of upper triangular matrices with ones on the diagonal. -/
theorem invariants_upper (m : ℕ) :
    (∀ r, reversal m (flagProduct m r) = upperOrbit (ZMod 2) r) ∧
      AlgebraicIndependent (ZMod 2) (upperOrbit (ZMod 2) : Fin m → _) ∧
      invariants (TauCeti.upperUnitriangularGroup (Fin m) (ZMod 2)) =
        Algebra.adjoin (ZMod 2) (Set.range (upperOrbit (ZMod 2) : Fin m → _)) :=
  ⟨reversal_flagProduct, invariants_upperUnitriangular m⟩

/-- **The formula (114)**: `d_{m,r}` is the sum of the monomials `k[J] = (k_1 ⋯ k_{j_1-1})^{2^r}
(k_{j_1+1} ⋯ k_{j_2-1})^{2^{r-1}} ⋯ (k_{j_r+1} ⋯ k_m)^{2^0}` over the subsets `J = {j_1 < ⋯ < j_r}`
of `{1, …, m}`: the exponent of `k_j`, `j ∉ J`, is `2^n` for the number `n` of the elements of `J`
greater than `j`. -/
theorem equation_114 (m r : ℕ) :
    dicksonInvariant (Fin m) (ZMod 2) r =
      ∑ J ∈ powersetCard r (univ : Finset (Fin m)), ∏ j ∈ Jᶜ,
        upperOrbit (ZMod 2) j ^ 2 ^ #(J.filter (j < ·)) :=
  dicksonInvariant_eq_sum r

/-- **The formulas (115)**: `d_{m,0} = k_1 ⋯ k_m` and `d_{m,m-1} = k_1^{2^{m-1}} + ⋯ + k_m^{2^0}`,
the second one for `m + 1` variables. -/
theorem equation_115 (m : ℕ) :
    dicksonInvariant (Fin m) (ZMod 2) 0 = ∏ j, upperOrbit (ZMod 2) j ∧
    dicksonInvariant (Fin (m + 1)) (ZMod 2) m =
      ∑ j : Fin (m + 1), upperOrbit (ZMod 2) j ^ 2 ^ (m - j : ℕ) :=
  ⟨dicksonInvariant_zero_eq_prod, dicksonInvariant_last_eq_sum⟩

/-! ### Theorem 7.15 -/

section RegularRepresentation

variable {X : Type} [TopologicalSpace X] {m : ℕ} (L : Fin m → LineCover X)

/-- **The bundle of the regular representation.** Let `L_1, …, L_m` be line bundles over `X`, and
let `P → X` be the fibre product of their double covers, on which `E_m = (ℤ/2)^m` acts. The total
space of `regularBundle L` is homeomorphic to `P ×_{E_m} ℝ[E_m]`, over `X` and linearly on the
fibres. In the text `P → X` is the bundle `EE_m → BE_m`. -/
theorem regularBundle_7_15 : ∃ Φ : AssociatedSpace (ProductCover L) (regularRep (Fin m → ℤˣ)) ≃ₜ
    (regularBundle L).E.TotalSpace, ∀ p (f : EuclideanSpace ℝ (Fin m → ℤˣ)),
      (Φ (associatedMk _ (p, f))).1 = (ProductCover.base L p,
        ∑ e, f e • regularVec L (ProductCover.coord L) (e⁻¹ • p)) :=
  ⟨homeomorphRegularBundle L, homeomorphRegularBundle_mk L⟩

/-- **Theorem 7.15** over a space `X` with line bundles `L_1, …, L_m`: with `y_j = w₁(L_j)` the
total Stiefel–Whitney class of the bundle of the regular representation of `E_m = (ℤ/2)^m` is
`1 + d_{m,m-1} + ⋯ + d_{m,0}`; the class of degree `2^m - 2^j` is `d_{m,j}`, and the classes of the
other degrees are zero. -/
theorem theorem_7_15 :
    (regularBundle L).hasRank.totalSW = 1 + ∑ j ∈ range m,
      aeval (fun i ↦ (L i).cl) (dicksonInvariant (Fin m) (ZMod 2) j) ∧
    (∀ j ≤ m, cls (2 ^ m - 2 ^ j) ((regularBundle L).hasRank.sw (2 ^ m - 2 ^ j)) =
      aeval (fun i ↦ (L i).cl) (dicksonInvariant (Fin m) (ZMod 2) j)) ∧
    ∀ n, (∀ j ≤ m, n ≠ 2 ^ m - 2 ^ j) → (regularBundle L).hasRank.sw n = 0 :=
  ⟨totalSW_regularBundle L, fun _ hj ↦ sw_regularBundle L hj,
    fun _ hn ↦ sw_regularBundle_eq_zero L hn⟩

/-- **Theorem 7.15** for `BE_m = (ℝP^∞)^m`: the class `1 + d_{m,m-1} + ⋯ + d_{m,0}` in the
generators of `H*(BE_m; 𝔽₂) = 𝔽₂[y_1, …, y_m]` is the only class of `(ℝP^∞)^m` whose image under the
classifying map of the canonical line bundles over `(ℝP^k)^m` is, for all `k`, the total
Stiefel–Whitney class of the bundle of the regular representation. -/
theorem theorem_7_15_universal (m : ℕ) (w : HRing (Fin m → InfiniteProjective)) :
    (∀ k, pullRing (classifyingMapPi (canonicalLineCovers m k)) w =
      (regularBundle (canonicalLineCovers m k)).hasRank.totalSW) ↔
    w = 1 + ∑ j ∈ range m, aeval infiniteProjectiveClass (dicksonInvariant (Fin m) (ZMod 2) j) :=
  ⟨fun h ↦ eq_regularClass h, fun h _ ↦ h ▸ pullRing_regularClass _⟩

end RegularRepresentation

end ConfigurationSpacesModTwo
