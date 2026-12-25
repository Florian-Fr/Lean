module

public import TopComb.TransformationGroups.BrieskornManifolds.CoordinatePages
public import TopComb.TransformationGroups.BrieskornManifolds.HomotopySphere
public import TopComb.TransformationGroups.BrieskornManifolds.Orientations
public import TopComb.TransformationGroups.HomotopySphereInvolutions.Group
public import TopComb.TransformationGroups.InvolutionOrder.SumsInvolutions

/-!
# The order of the involutions of Brieskorn spheres

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section VI.8
(pp. 340-343). Let `W_a` be a Brieskorn manifold that is homeomorphic to the sphere, `a_k = 2`, and
let `T` be the change of the sign of `z_k`. For the exponents `(3, 5, 2, …, 2)` and `(3, 2, …, 2)`
with `m + 2` entries, `m ≥ 2`, no iterated connected sum of `(W_a, T)` with itself is the end of a
smooth involution of `ℝ^{2m+2}` that is a cone outside of a compact set. Hence the class of
`(W_a, T)` in the group `Θ_{2m-1}^{2m+1}` has infinite order.

* `TopComb.Brieskorn.sphereInvolution`: the involution `T` of `W_a` with given orientations.
* `TopComb.Brieskorn.exists_not_isConeEnd`: iterated connected sums and page data.
* `TopComb.Brieskorn.addOrderOf_three_five`: the exponents `(3, 5, 2, …, 2)`.
* `TopComb.Brieskorn.addOrderOf_three`: the exponents `(3, 2, …, 2)`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module Function

open scoped Manifold ContDiff

namespace TopComb.Brieskorn

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} [ha : ∀ i, NeZero (a i)]

/-- **The involution of a Brieskorn sphere** (Bredon, *Introduction to Compact Transformation
Groups*, Section VI.8 (pp. 340-341)): the change of the sign of the coordinate `z_k`, `a_k = 2`, on
a Brieskorn manifold `W_a` that is homeomorphic to `Sⁿ`, with orientations of the manifold and of
the fixed set. -/
def sphereInvolution {n d : ℕ} [Fact (2 * Fintype.card ι = n + 3)] {k : ι} (hk : a k = 2)
    (hS : Nonempty (Brieskorn a ≃ₜ USph n)) (hF : ∃ z : Brieskorn a, signChange hk z = z)
    (o : FixedOrientation (𝓡 n) (id : Brieskorn a → Brieskorn a) n)
    (oF : FixedOrientation (𝓡 n) (signChange hk) d) : HomotopySphereInvolution n d where
  Carrier := Brieskorn a
  nonempty_homotopyEquiv := hS.map (·.toHomotopyEquiv)
  involution :=
    { toFun := signChange hk
      contMDiff := contMDiff_signChange hk
      involutive := signChange_signChange hk
      exists_apply_eq := hF
      orientation := o
      fixedOrientation := oF }

/-- **Ends of involutions of `ℝⁿ⁺¹`**: there are a diffeomorphism `h` of the manifold of `C` onto
the unit sphere and a smooth involution `J` of `ℝⁿ⁺¹` such that, for large `r`, the point `r h(x)`
is fixed by `J` if and only if `x` is fixed. -/
def IsConeEnd {n k : ℕ} (C : HomotopySphereInvolution n k) : Prop :=
  ∃ (h : C.Carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n) (J : Euc (n + 1) → Euc (n + 1)),
    ContDiff ℝ ∞ J ∧ Involutive J ∧ ∃ R : ℝ, ∀ x, ∀ r > R,
      (J (r • (h x : Euc (n + 1))) = r • (h x : Euc (n + 1)) ↔ C.involution x = x)

/-- An involution that represents zero in `Θ_kⁿ` is the end of an involution of `ℝⁿ⁺¹`. The group
structure is any one in which connected sums represent the sums of the classes. -/
theorem isConeEnd_of_mk_eq_zero {n k : ℕ} (h5 : 5 ≤ n) (hk0 : k ≠ 0) (hk : k < n)
    [AddCommGroup (HomotopySphereInvolution.Theta n k)]
    (hadd : ∀ A B C : HomotopySphereInvolution n k, A.IsConnectedSum B C →
      HomotopySphereInvolution.Theta.mk C =
        HomotopySphereInvolution.Theta.mk A + HomotopySphereInvolution.Theta.mk B)
    {C : HomotopySphereInvolution n k} (hC : HomotopySphereInvolution.Theta.mk C = 0) :
    IsConeEnd C := by
  have h0 : HomotopySphereInvolution.Theta.mk (HomotopySphereInvolution.linear hk0 hk.le) = 0 :=
    left_eq_add.1 (hadd _ _ _ (HomotopySphereInvolution.isConnectedSum_linear hk0 hk C))
  have hL := HomotopySphereInvolution.Theta.mk_eq_mk.1 (hC.trans h0.symm)
  obtain ⟨h, J, R, hJ, hi, hJR⟩ :=
    (HomotopySphereInvolution.Theta.mk_eq_zero_iff_exists_involution h5 hk0 hk).1
      ((HomotopySphereInvolution.Theta.mk_eq_zero_iff h5 hk0 hk).2 hL)
  refine ⟨h, J, hJ, hi, max R 0, fun x r hr => ?_⟩
  have hr0 : r ≠ 0 := ((le_max_right R 0).trans_lt hr).ne'
  rw [hJR x r ((le_max_left R 0).trans_lt hr), (smul_right_injective _ hr0).eq_iff,
    Subtype.coe_inj]
  exact h.injective.eq_iff

variable {l : ℕ} [hd : Fact (2 * Fintype.card ι = 2 * l + 1 + 2 + 3)] {u k : ι}

/-- **Iterated sums and page data.** Let the pages of `z_k/|z_k|` on `W_a` have page data with a
monodromy `θ` of finite order without invariant subspaces and a nonzero invariant form. If `Q r C`
holds for `r = 1` and `C = W_a`, and is passed on from `A` and `r` to each connected sum of `A` with
`W_a` and `r + 1`, then for each `r ≥ 1` there is `C` with `Q r C` that is not the end of an
involution of `ℝⁿ⁺¹`. -/
theorem exists_not_isConeEnd (hl : 1 ≤ l) (hk : a k = 2) (huk : u ≠ k)
    (hu : ∀ j, j ≠ u → j ≠ k → (a u).Coprime (a j))
    (hS : Nonempty (Brieskorn a ≃ₜ USph (2 * l + 1 + 2)))
    (hF : ∃ z : Brieskorn a, signChange hk z = z)
    (o : FixedOrientation (𝓡 (2 * l + 1 + 2)) (id : Brieskorn a → Brieskorn a) (2 * l + 1 + 2))
    (oF : FixedOrientation (𝓡 (2 * l + 1 + 2)) (signChange hk) (2 * l + 1))
    (hpage : ∀ P : PhasedSpace (Brieskorn a), P.IsGivenBy (coord k) →
      0 < finrank ℚ (FieldCohomology ℚ (l + 1) (P.sector {Circle.exp 0})) ∧
      ∃ (θ : FieldCohomology ℚ (l + 1) (P.sector {Circle.exp 0}) →ₗ[ℚ]
          FieldCohomology ℚ (l + 1) (P.sector {Circle.exp 0})) (N : ℕ), 0 < N ∧ θ ^ N = 1 ∧
        (∀ L : Submodule ℚ (FieldCohomology ℚ (l + 1) (P.sector {Circle.exp 0})),
          (∀ x ∈ L, θ x ∈ L) → L = ⊥ ∨ L = ⊤) ∧
        ∃ β : FieldCohomology ℚ (l + 1) (P.sector {Circle.exp 0}) →ₗ[ℚ]
            FieldCohomology ℚ (l + 1) (P.sector {Circle.exp 0}) →ₗ[ℚ] ℚ,
          (∀ x y, β (θ x) (θ y) = β x y) ∧ β ≠ 0 ∧ Nonempty (PageData P (l + 1) 0 θ β Unit))
    {Q : ℕ → HomotopySphereInvolution (2 * l + 1 + 2) (2 * l + 1) → Prop}
    (hQ : Q 1 (sphereInvolution hk hS hF o oF))
    (hQ' : ∀ r A C, Q r A → A.IsConnectedSum (sphereInvolution hk hS hF o oF) C → Q (r + 1) C)
    {r : ℕ} (hr : 1 ≤ r) : ∃ C, Q r C ∧ ¬ IsConeEnd C := by
  let W := sphereInvolution hk hS hF o oF
  let γ : C(Brieskorn a, ℂ) := ⟨coord k, (contMDiff_coord (n := 2 * l + 1 + 2) k).continuous⟩
  have hγ : IsDefiningFunction (n := 2 * l + 1 + 2) W.involution γ :=
    isDefiningFunction_coord hk huk hu (by have := hd.out; omega)
  obtain ⟨hV, θ, N, hN, hθ, hirr, β, hβ, hβ₀, ⟨D⟩⟩ := hpage _ (isGivenBy_phasedSpaceOf γ)
  obtain ⟨s, -, hs⟩ := exists_isAdaptedChart_coord hk huk hu o oF
  obtain ⟨x, hx⟩ := W.involution.exists_apply_eq
  obtain ⟨φ, h1, h3, -, -⟩ := hs x hx univ univ_mem
  have hφ : W.involution.IsPositiveChart φ := ⟨h1.1, h1.2, h1.3, h1.4, h1.5⟩
  obtain ⟨c, hc1, hc, hc0⟩ := exists_norm_eq_one_lastPlaneMap (k := 2 * l + 1) (by omega) s
  obtain ⟨ν, H⟩ := HasPageData.of_chart hγ D h3 hc0
  obtain ⟨C, hC, κ, _, ψ, hκ, -, HC⟩ := HomotopySphereInvolution.exists_iterated_hasPageData
    (by omega) (by omega) (by omega) (by omega) (surjective_lastPlaneMap s)
    (lastPlaneMap_reflectFirst (by omega) s) W (hφ.comp_ballParam (by omega) hc one_pos)
    (hφ.comp_ballParam (by omega) (by rw [map_neg, hc]) one_pos)
    (disjoint_range_ballParam hφ.injective hc1.ge).symm H hQ hQ' r hr
  refine ⟨C, hC, fun ⟨h, J, hJ, hi, hJT⟩ => ?_⟩
  have := FiniteDimensional.of_finrank_pos hV
  have h4 := HC.subsingleton_of_involution (by omega) (by omega) h hJ hi hJT hN hθ hirr hβ hβ₀
  have : Nonempty κ := Fintype.card_pos_iff.1 (by rw [hκ, Fintype.card_unit]; omega)
  have := Module.nontrivial_of_finrank_pos (R := ℚ) hV
  exact not_subsingleton _ h4

/-- **The exponents `(3, 5, 2, …, 2)`**, `a_u = 3`, `a_w = 5`, `a_k = 2`: for each `r ≥ 1` there is
an `r`-fold iterated connected sum of the involution of `W_a` that is not the end of an involution
of `ℝⁿ⁺¹`. -/
theorem exists_not_isConeEnd_three_five (hl : 1 ≤ l) {w : ι} (huw : u ≠ w) (hk : a k = 2)
    (huk : u ≠ k) (hwk : w ≠ k) (h3 : a u = 3) (h5 : a w = 5)
    (h2 : ∀ j, j ≠ u → j ≠ w → a j = 2) (hu : ∀ j, j ≠ u → j ≠ k → (a u).Coprime (a j))
    (hS : Nonempty (Brieskorn a ≃ₜ USph (2 * l + 1 + 2)))
    (hF : ∃ z : Brieskorn a, signChange hk z = z)
    (o : FixedOrientation (𝓡 (2 * l + 1 + 2)) (id : Brieskorn a → Brieskorn a) (2 * l + 1 + 2))
    (oF : FixedOrientation (𝓡 (2 * l + 1 + 2)) (signChange hk) (2 * l + 1))
    {Q : ℕ → HomotopySphereInvolution (2 * l + 1 + 2) (2 * l + 1) → Prop}
    (hQ : Q 1 (sphereInvolution hk hS hF o oF))
    (hQ' : ∀ r A C, Q r A → A.IsConnectedSum (sphereInvolution hk hS hF o oF) C → Q (r + 1) C)
    {r : ℕ} (hr : 1 ≤ r) : ∃ C, Q r C ∧ ¬ IsConeEnd C := by
  refine exists_not_isConeEnd hl hk huk hu hS hF o oF (fun P hP => ?_) hQ hQ' hr
  obtain ⟨hV, hθ, hirr, β, hβ⟩ := pageData_three_five (fun i => (ha i).pos) huw huk hwk h3 h5 h2
    (m := l + 1) (by omega) (by have := hd.out; omega) hP 0
  exact ⟨by rw [hV]; norm_num, _, 15, by norm_num, hθ, hirr, β, hβ⟩

/-- **The exponents `(3, 2, …, 2)`**, `a_u = 3`: for each `r ≥ 1` there is an `r`-fold iterated
connected sum of the involution of `W_a` that is not the end of an involution of `ℝⁿ⁺¹`. -/
theorem exists_not_isConeEnd_three (hl : 1 ≤ l) (hk : a k = 2) (huk : u ≠ k) (h3 : a u = 3)
    (h2 : ∀ j, j ≠ u → a j = 2) (hu : ∀ j, j ≠ u → j ≠ k → (a u).Coprime (a j))
    (hS : Nonempty (Brieskorn a ≃ₜ USph (2 * l + 1 + 2)))
    (hF : ∃ z : Brieskorn a, signChange hk z = z)
    (o : FixedOrientation (𝓡 (2 * l + 1 + 2)) (id : Brieskorn a → Brieskorn a) (2 * l + 1 + 2))
    (oF : FixedOrientation (𝓡 (2 * l + 1 + 2)) (signChange hk) (2 * l + 1))
    {Q : ℕ → HomotopySphereInvolution (2 * l + 1 + 2) (2 * l + 1) → Prop}
    (hQ : Q 1 (sphereInvolution hk hS hF o oF))
    (hQ' : ∀ r A C, Q r A → A.IsConnectedSum (sphereInvolution hk hS hF o oF) C → Q (r + 1) C)
    {r : ℕ} (hr : 1 ≤ r) : ∃ C, Q r C ∧ ¬ IsConeEnd C := by
  refine exists_not_isConeEnd hl hk huk hu hS hF o oF (fun P hP => ?_) hQ hQ' hr
  obtain ⟨hV, hθ, hirr, β, hβ⟩ := pageData_three (fun i => (ha i).pos) huk h3 h2
    (m := l + 1) (by omega) (by have := hd.out; omega) hP 0
  exact ⟨by rw [hV]; norm_num, _, 3, by norm_num, hθ, hirr, β, hβ⟩

/-- **Infinite order from iterated sums.** If for each `r ≥ 1` some `r`-fold iterated connected sum
of `B` is not the end of an involution of `ℝⁿ⁺¹`, then the class of `B` in `Θ_kⁿ` has infinite
order. -/
theorem addOrderOf_eq_zero_of_isConeEnd {n k : ℕ} (h5 : 5 ≤ n) (hk0 : k ≠ 0) (hk : k < n)
    [AddCommGroup (HomotopySphereInvolution.Theta n k)]
    (hadd : ∀ A B C : HomotopySphereInvolution n k, A.IsConnectedSum B C →
      HomotopySphereInvolution.Theta.mk C =
        HomotopySphereInvolution.Theta.mk A + HomotopySphereInvolution.Theta.mk B)
    {B : HomotopySphereInvolution n k}
    (h : ∀ Q : ℕ → HomotopySphereInvolution n k → Prop, Q 1 B →
      (∀ r A C, Q r A → A.IsConnectedSum B C → Q (r + 1) C) →
        ∀ r, 1 ≤ r → ∃ C, Q r C ∧ ¬ IsConeEnd C) :
    addOrderOf (HomotopySphereInvolution.Theta.mk B) = 0 := by
  rw [addOrderOf_eq_zero_iff']
  intro r hr hr0
  obtain ⟨C, hC, hC'⟩ := h (fun r C => HomotopySphereInvolution.Theta.mk C =
    r • HomotopySphereInvolution.Theta.mk B) (one_nsmul _).symm
    (fun r A C hA hs => by rw [hadd _ _ _ hs, hA, succ_nsmul]) r hr
  exact hC' (isConeEnd_of_mk_eq_zero h5 hk0 hk hadd (hC.trans hr0))

omit [Fintype ι] [ha : ∀ i, NeZero (a i)] in
theorem coprime_of_eq_two {p : ℕ} (hp : p.Coprime 5) (hp2 : p.Coprime 2) {u w : ι} (h3 : a u = p)
    (h5 : a w = 5) (h2 : ∀ j, j ≠ u → j ≠ w → a j = 2) (j : ι) (hj : j ≠ u) :
    (a u).Coprime (a j) := by
  by_cases hjw : j = w
  · rw [hjw, h3, h5]; exact hp
  · rw [h3, h2 j hj hjw]; exact hp2

/-- **The exponents `(3, 5, 2, …, 2)`** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem VI.8.4 (p. 341)): for `n = 2m + 1`, `m ≥ 2`, `a_u = 3`, `a_w = 5`, `a_k = 2`, and `a_j = 2`
for the other `j`, the class of `(W_a, T)` in `Θ_{n-2}ⁿ` has infinite order, for all orientations of
`W_a` and of the fixed set. -/
theorem addOrderOf_three_five {n d : ℕ} [hn : Fact (2 * Fintype.card ι = n + 3)] {m : ℕ}
    (hm : 2 ≤ m) (hnm : n = 2 * m + 1) (hdm : d = 2 * m - 1) {u w k : ι} (huw : u ≠ w)
    (hk : a k = 2) (h3 : a u = 3) (h5 : a w = 5) (h2 : ∀ j, j ≠ u → j ≠ w → a j = 2)
    (hS : Nonempty (Brieskorn a ≃ₜ USph n)) (hF : ∃ z : Brieskorn a, signChange hk z = z)
    (o : FixedOrientation (𝓡 n) (id : Brieskorn a → Brieskorn a) n)
    (oF : FixedOrientation (𝓡 n) (signChange hk) d)
    [AddCommGroup (HomotopySphereInvolution.Theta n d)]
    (hadd : ∀ A B C : HomotopySphereInvolution n d, A.IsConnectedSum B C →
      HomotopySphereInvolution.Theta.mk C =
        HomotopySphereInvolution.Theta.mk A + HomotopySphereInvolution.Theta.mk B) :
    addOrderOf (HomotopySphereInvolution.Theta.mk (sphereInvolution hk hS hF o oF)) = 0 := by
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  obtain rfl : n = 2 * l + 1 + 2 := by omega
  obtain rfl : d = 2 * l + 1 := by omega
  have huk : u ≠ k := fun h => by rw [h, hk] at h3; omega
  have hwk : w ≠ k := fun h => by rw [h, hk] at h5; omega
  exact addOrderOf_eq_zero_of_isConeEnd (by omega) (by omega) (by omega) hadd
    fun Q hQ hQ' r hr => exists_not_isConeEnd_three_five (by omega) huw hk huk hwk h3 h5 h2
      (fun j hj _ => coprime_of_eq_two (by norm_num) (by norm_num) h3 h5 h2 j hj) hS hF o oF
      hQ hQ' hr

/-- **The exponents `(3, 2, …, 2)`** (compare Bredon, *Introduction to Compact Transformation
Groups*, Theorem VI.8.3 (p. 340) for `n = k`, and p. 341): for `n = 2m + 1`, `m ≥ 2`, `a_u = 3`, and
`a_j = 2` for `j ≠ u`, the class of `(W_a, T)` in `Θ_{n-2}ⁿ` has infinite order if `W_a` is
homeomorphic to `Sⁿ`, for all orientations of `W_a` and of the fixed set. -/
theorem addOrderOf_three {n d : ℕ} [hn : Fact (2 * Fintype.card ι = n + 3)] {m : ℕ}
    (hm : 2 ≤ m) (hnm : n = 2 * m + 1) (hdm : d = 2 * m - 1) {u k : ι}
    (hk : a k = 2) (h3 : a u = 3) (h2 : ∀ j, j ≠ u → a j = 2)
    (hS : Nonempty (Brieskorn a ≃ₜ USph n)) (hF : ∃ z : Brieskorn a, signChange hk z = z)
    (o : FixedOrientation (𝓡 n) (id : Brieskorn a → Brieskorn a) n)
    (oF : FixedOrientation (𝓡 n) (signChange hk) d)
    [AddCommGroup (HomotopySphereInvolution.Theta n d)]
    (hadd : ∀ A B C : HomotopySphereInvolution n d, A.IsConnectedSum B C →
      HomotopySphereInvolution.Theta.mk C =
        HomotopySphereInvolution.Theta.mk A + HomotopySphereInvolution.Theta.mk B) :
    addOrderOf (HomotopySphereInvolution.Theta.mk (sphereInvolution hk hS hF o oF)) = 0 := by
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  obtain rfl : n = 2 * l + 1 + 2 := by omega
  obtain rfl : d = 2 * l + 1 := by omega
  have huk : u ≠ k := fun h => by rw [h, hk] at h3; omega
  exact addOrderOf_eq_zero_of_isConeEnd (by omega) (by omega) (by omega) hadd
    fun Q hQ hQ' r hr => exists_not_isConeEnd_three (by omega) hk huk h3 h2
      (fun j hj _ => by rw [h3, h2 j hj]; norm_num) hS hF o oF hQ hQ' hr

end TopComb.Brieskorn
