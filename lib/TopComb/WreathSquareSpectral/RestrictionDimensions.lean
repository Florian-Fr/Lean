module

public import TopComb.WreathSquareSpectral.RestrictionMaps
public import Mathlib.Data.Finset.NatAntidiagonal

/-!
# The last column over `ℝP^k`

Let `X` be a space, with coefficients in `𝔽₂`, let `τ` be the exchange of the factors of `X × X` and
let `E(k)` and `E(∞)` be the Serre spectral sequences of `(X × X) ×_{ℤ/2} S^k → ℝP^k` and
`(X × X) ×_{ℤ/2} S^∞ → ℝP^∞`. For all `k ≥ 0` and `s`

`E₂^{k,s}(k) ≅ E₂^{k,s}(∞) ⊕ (1 + τ^*) H^s(X × X)`

(`TopComb.WreathSquareSpectral.nonempty_topColumn_equiv_prod`). If the groups `Hⁱ(X)` have the
finite dimensions `hᵢ`, the dimension of `(1 + τ^*) H^s(X × X)` is
`TopComb.WreathSquareSpectral.excess X s`, the sum of the products `hᵢ hⱼ` over the pairs `i < j`
with `i + j = s`, and of `(h² - h) / 2` for `h = h_{s/2}` if `s` is even
(`TopComb.WreathSquareSpectral.finrank_normClasses`).

## References

* P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant cohomology of
  configuration spaces mod 2* (2021), arXiv:2004.12350, Section 3.3.
-/

@[expose] public section

noncomputable section

open CategoryTheory SSet TauCeti Module

namespace TopComb.WreathSquareSpectral

open Height (H)
open IsAssociatedBundle

local notation "𝔽" => ZMod 2

/-! ### Invariants, norms and dimensions -/

section Algebra

variable {M : Type} [AddCommGroup M] [Module 𝔽 M] {t : M →ₗ[𝔽] M}

/-- `M ≅ M^t ⊕ (1 + t) M`. -/
theorem nonempty_equiv_fixedPart_prod : Nonempty (M ≃ₗ[𝔽] fixedPart t × normPart t) := by
  refine nonempty_linearEquiv_of_rank_eq ?_
  rw [rank_prod', add_comm]
  exact (LinearMap.rank_range_add_rank_ker (LinearMap.id + t)).symm

/-- If `N` is the quotient of the invariant elements by the norms, `M^t ≅ N ⊕ (1 + t) M`. -/
theorem nonempty_fixedPart_equiv_prod (ht : ∀ m, t (t m) = m) {N : Type} [AddCommGroup N]
    [Module 𝔽 N] (φ : fixedPart t →ₗ[𝔽] N) (hφ : Function.Surjective φ)
    (hφ₀ : ∀ u, φ u = 0 ↔ ∃ m, u.1 = m + t m) :
    Nonempty (fixedPart t ≃ₗ[𝔽] N × normPart t) := by
  refine nonempty_linearEquiv_of_rank_eq ?_
  have hk : LinearMap.ker φ = (normPart t).submoduleOf (fixedPart t) :=
    Submodule.ext fun u ↦ (hφ₀ u).trans mem_normPart.symm
  have h := LinearMap.rank_range_add_rank_ker φ
  rw [hk, (Submodule.submoduleOfEquivOfLe (normPart_le_fixedPart ht)).rank_eq,
    LinearMap.range_eq_top.2 hφ, rank_top] at h
  rw [rank_prod', h]

end Algebra

/-! ### The column `k` -/

variable (X : Type) [TopologicalSpace X]

/-- The space `(1 + τ^*) H^s(X × X; 𝔽₂)` for the exchange `τ` of the two factors. -/
abbrev normClasses (s : ℕ) : Submodule 𝔽 (FibreCohomology (Square X) s) :=
  normPart (fibreInvolution (Square X) s)

/-- **The column `k`**: `E₂^{k,s}(k) ≅ E₂^{k,s}(∞) ⊕ (1 + τ^*) H^s(X × X; 𝔽₂)`, for every space `X`
and all `k ≥ 0`. -/
theorem nonempty_topColumn_equiv_prod (k s : ℕ) :
    Nonempty (SecondPage (WreathSquare.toProjective X k) k s ≃ₗ[𝔽]
      SecondPage (InfiniteWreathSquare.toProjective X) k s × normClasses X s) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨e⟩ := nonempty_zeroPageEquiv X s
    obtain ⟨e'⟩ := nonempty_equiv_fixedPart_prod (t := fibreInvolution (Square X) s)
    exact ⟨e ≪≫ₗ e' ≪≫ₗ ((isAssociatedBundle_infiniteWreathSquare X).columnZeroEquiv s).prodCongr
      (LinearEquiv.refl _ _)⟩
  · obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have := WreathSquare.pathConnectedSpace_sphere N
    obtain ⟨e⟩ := (isAssociatedBundle_wreathSquare X (N + 1)).nonempty_topColumnEquiv
      (isSphereCover_sphere N) s
    obtain ⟨e'⟩ := nonempty_fixedPart_equiv_prod (fibreInvolution_involutive s)
      ((isAssociatedBundle_infiniteWreathSquare X).powerClass (N + 1) s)
      ((isAssociatedBundle_infiniteWreathSquare X).surjective_powerClass
        fun i _ ↦ subsingleton_infiniteSphere i)
      ((isAssociatedBundle_infiniteWreathSquare X).powerClass_succ_eq_zero_iff
        fun i _ ↦ subsingleton_infiniteSphere i)
    exact ⟨e ≪≫ₗ e'⟩

/-! ### Dimensions -/

/-- The number `∑ hᵢ hⱼ`, over the pairs `i < j` with `i + j = s`, for odd `s`, and
`∑ hᵢ hⱼ + (h² - h) / 2` with `h = h_{s/2}` for even `s`, where `hᵢ = dim Hⁱ(X; 𝔽₂)`. -/
def excess (s : ℕ) : ℕ :=
  (∑ x ∈ Finset.antidiagonal s with x.1 < x.2, finrank 𝔽 (H X x.1) * finrank 𝔽 (H X x.2)) +
    if Even s then (finrank 𝔽 (H X (s / 2)) ^ 2 - finrank 𝔽 (H X (s / 2))) / 2 else 0

theorem excess_of_odd {s : ℕ} (hs : Odd s) : excess X s =
    ∑ x ∈ Finset.antidiagonal s with x.1 < x.2, finrank 𝔽 (H X x.1) * finrank 𝔽 (H X x.2) := by
  rw [excess, ite_eq_right (Nat.not_even_iff_odd.2 hs), add_zero]

theorem excess_of_even {s : ℕ} (hs : Even s) : excess X s =
    (∑ x ∈ Finset.antidiagonal s with x.1 < x.2, finrank 𝔽 (H X x.1) * finrank 𝔽 (H X x.2)) +
      (finrank 𝔽 (H X (s / 2)) ^ 2 - finrank 𝔽 (H X (s / 2))) / 2 := by
  rw [excess, ite_eq_left hs]

/-- A symmetric sum over the pairs `(i, j)` with `i + j = s`. -/
theorem sum_antidiagonal_eq_two_mul (h : ℕ → ℕ) (s : ℕ) :
    ∑ x ∈ Finset.antidiagonal s, h x.1 * h x.2 =
      2 * (∑ x ∈ Finset.antidiagonal s with x.1 < x.2, h x.1 * h x.2) +
        if Even s then h (s / 2) ^ 2 else 0 := by
  have h₁ : ∑ x ∈ Finset.antidiagonal s with x.2 < x.1, h x.1 * h x.2 =
      ∑ x ∈ Finset.antidiagonal s with x.1 < x.2, h x.1 * h x.2 :=
    Finset.sum_nbij' Prod.swap Prod.swap (by simp +contextual [add_comm])
      (by simp +contextual [add_comm]) (by simp) (by simp) fun _ _ ↦ mul_comm _ _
  have h₂ : ∑ x ∈ Finset.antidiagonal s with x.1 = x.2, h x.1 * h x.2 =
      if Even s then h (s / 2) ^ 2 else 0 := by
    split_ifs with hs
    · obtain ⟨j, rfl⟩ := even_iff_exists_two_mul.1 hs
      rw [Nat.mul_div_cancel_left j two_pos, Finset.sum_eq_single_of_mem (j, j), sq]
      · simp [two_mul]
      · rintro ⟨a, b⟩ hab hne
        simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hab
        exact absurd (Prod.ext (by simp only; omega) (by simp only; omega)) hne
    · refine Finset.sum_eq_zero fun x hx ↦ absurd ?_ hs
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx
      exact ⟨x.1, by omega⟩
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal s) (fun x ↦ x.1 = x.2), h₂,
    ← Finset.sum_filter_add_sum_filter_not (Finset.filter _ _) (fun x ↦ x.1 < x.2),
    Finset.filter_filter, Finset.filter_filter, two_mul, add_comm]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (Eq.trans ?_ h₁)) rfl
  · exact Finset.sum_congr (Finset.filter_congr fun x _ ↦ by omega) fun _ _ ↦ rfl
  · exact Finset.sum_congr (Finset.filter_congr fun x _ ↦ by omega) fun _ _ ↦ rfl

variable [hX : ∀ i, Module.Finite 𝔽 (H X i)]

instance finite_fibreCohomology_square (s : ℕ) : Module.Finite 𝔽 (FibreCohomology (Square X) s) :=
  Height.finite_prod hX hX s

/-- The dimension of the space of the invariant classes. -/
theorem finrank_fixedPart_square (s : ℕ) :
    finrank 𝔽 (fixedPart (fibreInvolution (Square X) s)) =
      finrank 𝔽 (normClasses X s) + if Even s then finrank 𝔽 (H X (s / 2)) else 0 := by
  split_ifs with hs
  · obtain ⟨j, rfl⟩ := even_iff_exists_two_mul.1 hs
    obtain ⟨e⟩ := nonempty_fixedPart_equiv_prod (fibreInvolution_involutive (2 * j))
      (diagonalMap X j) (surjective_diagonalMap j) (diagonalMap_eq_zero_iff j)
    rw [e.finrank_eq, finrank_prod, Nat.mul_div_cancel_left j two_pos, add_comm]
  · have h : fixedPart (fibreInvolution (Square X) s) = normClasses X s :=
      le_antisymm (fun u hu ↦ mem_normPart.2 (by
        simp_rw [fibreInvolution_square]
        exact exists_norm_of_odd (Nat.not_even_iff_odd.1 hs) (mem_fixedPart_square.1 hu)))
        (normPart_le_fixedPart (fibreInvolution_involutive s))
    rw [h, add_zero]

/-- **The dimension of `(1 + τ^*) H^s(X × X; 𝔽₂)`** is `excess X s`. -/
theorem finrank_normClasses (s : ℕ) : finrank 𝔽 (normClasses X s) = excess X s := by
  obtain ⟨e⟩ := nonempty_equiv_fixedPart_prod (t := fibreInvolution (Square X) s)
  have h₁ : finrank 𝔽 (FibreCohomology (Square X) s) =
      finrank 𝔽 (fixedPart (fibreInvolution (Square X) s)) + finrank 𝔽 (normClasses X s) :=
    e.finrank_eq.trans finrank_prod
  have h₂ : finrank 𝔽 (FibreCohomology (Square X) s) =
      ∑ x ∈ Finset.antidiagonal s, finrank 𝔽 (H X x.1) * finrank 𝔽 (H X x.2) :=
    Height.finrank_prod hX hX s
  rw [finrank_fixedPart_square, h₂,
    sum_antidiagonal_eq_two_mul (fun i ↦ finrank 𝔽 (H X i))] at h₁
  rw [excess]
  split_ifs at h₁ ⊢ with hs
  · have h₃ : finrank 𝔽 (H X (s / 2)) ≤ finrank 𝔽 (H X (s / 2)) ^ 2 := Nat.le_self_pow two_ne_zero _
    omega
  · omega

/-- **The column `k` for spaces of finite type**: `E₂^{k,s}(k) ≅ E₂^{k,s}(∞) ⊕ 𝔽₂^b` for
`b = excess X s`. For `k = d - 1` this is the formula in Section 3.3 of P. V. M. Blagojević,
F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant cohomology of configuration spaces
mod 2* (2021), arXiv:2004.12350. -/
theorem nonempty_topColumn_equiv_pi (k s : ℕ) :
    Nonempty (SecondPage (WreathSquare.toProjective X k) k s ≃ₗ[𝔽]
      SecondPage (InfiniteWreathSquare.toProjective X) k s × (Fin (excess X s) → 𝔽)) := by
  obtain ⟨e⟩ := nonempty_topColumn_equiv_prod X k s
  exact ⟨e ≪≫ₗ (LinearEquiv.refl _ _).prodCongr
    (LinearEquiv.ofFinrankEq _ _ ((finrank_normClasses X s).trans (finrank_fin_fun 𝔽).symm))⟩

/-- The terms `E₂^{r,s}(∞)` are finite dimensional. -/
instance finite_infinitePage (r s : ℕ) :
    Module.Finite 𝔽 (SecondPage (InfiniteWreathSquare.toProjective X) r s) :=
  Module.Finite.of_surjective _ ((isAssociatedBundle_infiniteWreathSquare X).surjective_powerClass
    (n := r) (s := s) fun i _ ↦ subsingleton_infiniteSphere i)

/-- **Dimensions in the column `k`**: `dim E₂^{k,s}(k) = dim E₂^{k,s}(∞) + excess X s`. -/
theorem finrank_topColumn (k s : ℕ) :
    finrank 𝔽 (SecondPage (WreathSquare.toProjective X k) k s) =
      finrank 𝔽 (SecondPage (InfiniteWreathSquare.toProjective X) k s) + excess X s := by
  obtain ⟨e⟩ := nonempty_topColumn_equiv_pi X k s
  rw [e.finrank_eq, finrank_prod, finrank_fin_fun]

/-- In the column `k` the homomorphism `E₂^{k,s}(∞) → E₂^{k,s}(k)` is an isomorphism if and only if
`excess X s = 0`. -/
theorem bijective_restrictionMap_top_iff (k s : ℕ) :
    Function.Bijective (restrictionPageMap X k k s) ↔ excess X s = 0 := by
  have h := finrank_topColumn X k s
  obtain ⟨e⟩ := nonempty_topColumn_equiv_pi X k s
  have := Module.Finite.equiv e.symm
  constructor
  · intro hb
    have := (LinearEquiv.ofBijective (restrictionPageMap X k k s).hom hb).finrank_eq
    omega
  · intro hs
    have hi := injective_restrictionMap X le_rfl (k := k) s
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (restrictionPageMap X k k s).hom) (by omega)).1 hi⟩

end TopComb.WreathSquareSpectral
