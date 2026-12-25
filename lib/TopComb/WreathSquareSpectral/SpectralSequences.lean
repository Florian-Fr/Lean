module

public import TopComb.WreathSquareSpectral.WreathSquares
public import TopComb.SerreGeneralGroups.Convergence

/-!
# The pages of the spectral sequences of `(X × X) ×_{ℤ/2} S^k` and `(X × X) ×_{ℤ/2} S^∞`

Let `X` be a space, with coefficients in `𝔽₂`, and let `H^s(X × X)^{ℤ/2}` be the space of the
classes that are invariant under the exchange of the two factors
(`TopComb.WreathSquareSpectral.symmetricClasses`).

* The second page over `ℝP^∞`: `E₂^{r,s} ≅ H^r(ℤ/2; H^s(X × X))`; this is `H^s(X × X)^{ℤ/2}` for
  `r = 0`, it is `H^{s/2}(X)` for `r > 0` and even `s`, and it is zero for `r > 0` and odd `s`.
* The second page over `ℝP^k`, `k ≥ 1`: `E₂^{r,s}` is `H^s(X × X)^{ℤ/2}` for `r = 0` and `r = k`, it
  is `H^{s/2}(X)` for `0 < r < k` and even `s`, and it is zero for `0 < r < k` and odd `s` and for
  `r > k`.
* In both cases `E₂^{r,s} ≅ E_{r'}^{r,s}` for all `r' ≥ 2`, and `E₂^{r,s} ≅ F^r H^{r+s}/F^{r+1}
  H^{r+s}` for the filtration of the cohomology of the total space.

## References

* P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant cohomology of
  configuration spaces mod 2* (2021), arXiv:2004.12350, Section 3.
-/

@[expose] public section

noncomputable section

open CategoryTheory SSet TauCeti Module

namespace TopComb.WreathSquareSpectral

open Height (H Sing)
open IsAssociatedBundle

local notation "𝔽" => ZMod 2

/-! ### Degenerate spectral sequences -/

section Degenerate

variable {k : Type} [CommRing k] {L : CochainComplex (ModuleCat.{0} k) ℕ} {T : RestrictionTower L}

/-- In a degenerate spectral sequence the terms of the page `r` and of the page `r + 1` are
isomorphic for `r ≥ 2`. -/
theorem nonempty_page_succ_equiv (hT : T.Degenerates) (r : ℤ) (hr : 2 ≤ r) (a : ℤ × ℤ) :
    Nonempty ((T.spectralSequence.page r (by lia)).X a ≃ₗ[k]
      (T.spectralSequence.page (r + 1) (by lia)).X a) := by
  let K := T.spectralSequence.page r (by lia)
  have h₁ : IsIso (K.iCycles a) :=
    K.isIso_iCycles a _ rfl (hT r hr _ _)
  have h₂ : IsIso (K.homologyπ a) :=
    K.isIso_homologyπ _ a rfl (hT r hr _ _)
  exact ⟨((asIso (K.iCycles a)).symm ≪≫ asIso (K.homologyπ a) ≪≫
    T.spectralSequence.iso r (r + 1) a rfl (by lia)).toLinearEquiv⟩

/-- **`E₂ ≅ E_∞`, first form**: in a degenerate spectral sequence the terms of the second page and
of every later page are isomorphic. -/
theorem nonempty_page_equiv (hT : T.Degenerates) (r : ℤ) (hr : 2 ≤ r) (a : ℤ × ℤ) :
    Nonempty ((T.spectralSequence.page 2).X a ≃ₗ[k]
      (T.spectralSequence.page r (by lia)).X a) := by
  induction r, hr using Int.leInduction with
  | base => exact ⟨LinearEquiv.refl _ _⟩
  | succ r hr ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e'⟩ := nonempty_page_succ_equiv hT r hr a
    exact ⟨e.trans e'⟩

/-- The graded piece `F^p Hⁿ(W; k) / F^{p+1} Hⁿ(W; k)` of the filtration of the cohomology of the
total space, for `n = p + q`. -/
abbrev GradedPiece {W B : Type} [TopologicalSpace W] [TopologicalSpace B] (k : Type) [CommRing k]
    (π : C(W, B)) (p q : ℕ) : Type :=
  skeletalFiltration k (singularProj π) p (p + q) ⧸
    (skeletalFiltration k (singularProj π) (p + 1) (p + q)).submoduleOf
      (skeletalFiltration k (singularProj π) p (p + q))

/-- **`E₂ ≅ E_∞`, second form**: in a degenerate Serre spectral sequence `E₂^{p,q}` is isomorphic
to the graded piece of the filtration of the cohomology of the total space. -/
theorem nonempty_page_equiv_gradedPiece {W B : Type} [TopologicalSpace W] [TopologicalSpace B]
    {π : C(W, B)} (hT : (serreTower k π).Degenerates) (p q : ℕ) :
    Nonempty (((serreTower k π).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      GradedPiece k π p q) := by
  obtain ⟨e⟩ := nonempty_page_equiv hT ((p + q + 2 : ℕ) : ℤ) (by lia) ((p : ℤ), (q : ℤ))
  obtain ⟨-, e', -⟩ := exists_pageEquiv_filtrationQuotient (k := k) (π := singularProj π)
    (rfl : p + q = p + q) le_rfl
  exact ⟨e.trans e'⟩

end Degenerate

/-! ### Invariant classes -/

variable (X : Type) [TopologicalSpace X]

/-- The classes of `X × X` that are invariant under the exchange of the two factors. -/
def symmetricClasses (s : ℕ) : Submodule 𝔽 (H (X × X) s) := fixedPart (swapPull X s).hom

variable {X} in
theorem mem_symmetricClasses {s : ℕ} {u : H (X × X) s} :
    u ∈ symmetricClasses X s ↔ swapPull X s u = u := mem_fixedPart

/-- The invariant classes for the operation of `ℤ/2` on the fibre `X × X`. -/
def symmetricEquiv (s : ℕ) :
    symmetricClasses X s ≃ₗ[𝔽] fixedPart (fibreInvolution (Square X) s) where
  toFun u := ⟨u.1, mem_fixedPart_square.2 (mem_symmetricClasses.1 u.2)⟩
  invFun u := ⟨u.1, mem_symmetricClasses.2 (mem_fixedPart_square.1 u.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### The second page over `ℝP^∞` -/

/-- **The second page as group cohomology**: `E₂^{r,s} ≅ H^r(ℤ/2; H^s(X × X; 𝔽₂))`, where `ℤ/2`
exchanges the two factors. -/
def infinitePageEquivGroupCohomology (r s : ℕ) :
    SecondPage (InfiniteWreathSquare.toProjective X) r s ≃ₗ[𝔽]
      groupCohomology (fibreRep 𝔽 ℤˣ (Square X) s) r :=
  (isAssociatedBundle_infiniteWreathSquare X).pageEquivGroupCohomology 𝔽 r s

/-- The column `0` over `ℝP^∞`: `E₂^{0,s} ≅ H^s(X × X; 𝔽₂)^{ℤ/2}`. -/
def infiniteColumnZeroEquiv (s : ℕ) :
    symmetricClasses X s ≃ₗ[𝔽] SecondPage (InfiniteWreathSquare.toProjective X) 0 s :=
  (symmetricEquiv X s).trans ((isAssociatedBundle_infiniteWreathSquare X).columnZeroEquiv s)

/-- The columns `r > 0` over `ℝP^∞`, even rows: `E₂^{r,2j} ≅ Hʲ(X; 𝔽₂)`. -/
theorem nonempty_infiniteEvenColumnEquiv {r : ℕ} (hr : r ≠ 0) (j : ℕ) :
    Nonempty (SecondPage (InfiniteWreathSquare.toProjective X) r (2 * j) ≃ₗ[𝔽] H X j) :=
  let ⟨e, _⟩ := exists_evenColumnEquiv (isAssociatedBundle_infiniteWreathSquare X) hr
    (fun i _ ↦ subsingleton_infiniteSphere i) j
  ⟨e⟩

/-- The columns `r > 0` over `ℝP^∞`, odd rows: `E₂^{r,s} = 0`. -/
theorem subsingleton_infiniteOddColumn {r : ℕ} (hr : r ≠ 0) {s : ℕ} (hs : Odd s) :
    Subsingleton (SecondPage (InfiniteWreathSquare.toProjective X) r s) :=
  subsingleton_oddColumn (isAssociatedBundle_infiniteWreathSquare X) hr
    (fun i _ ↦ subsingleton_infiniteSphere i) hs

/-! ### The second page over `ℝP^k` -/

/-- **The second page as cohomology with local coefficients**:
`E₂^{r,s} ≅ H^r(ℝP^k; ℋ^s(X × X; 𝔽₂))` for `k ≥ 1`. -/
def finitePageEquiv {k : ℕ} (hk : k ≠ 0) (r s : ℕ) :
    SecondPage (WreathSquare.toProjective X k) r s ≃ₗ[𝔽]
      ((isAssociatedBundle_wreathSquare X k).fibreSystem 𝔽 s).cohomology r :=
  have : PathConnectedSpace (Examples.Sphere k) := by
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    exact WreathSquare.pathConnectedSpace_sphere N
  (isAssociatedBundle_wreathSquare X k).pageEquiv 𝔽 r s

/-- The column `0` over `ℝP^k`, `k ≥ 1`: `E₂^{0,s} ≅ H^s(X × X; 𝔽₂)^{ℤ/2}`. -/
theorem nonempty_finiteColumnZeroEquiv {k : ℕ} (hk : k ≠ 0) (s : ℕ) : Nonempty
    (SecondPage (WreathSquare.toProjective X k) 0 s ≃ₗ[𝔽] symmetricClasses X s) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have := WreathSquare.pathConnectedSpace_sphere N
  exact ⟨((symmetricEquiv X s).trans
    ((isAssociatedBundle_wreathSquare X (N + 1)).columnZeroEquiv s)).symm⟩

/-- The column `k` over `ℝP^k`, `k ≥ 1`: `E₂^{k,s} ≅ H^s(X × X; 𝔽₂)^{ℤ/2}`. -/
theorem nonempty_finiteTopColumnEquiv {k : ℕ} (hk : k ≠ 0) (s : ℕ) : Nonempty
    (SecondPage (WreathSquare.toProjective X k) k s ≃ₗ[𝔽] symmetricClasses X s) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have := WreathSquare.pathConnectedSpace_sphere N
  obtain ⟨e⟩ := (isAssociatedBundle_wreathSquare X (N + 1)).nonempty_topColumnEquiv
    (isSphereCover_sphere N) s
  exact ⟨e.trans (symmetricEquiv X s).symm⟩

/-- The columns `0 < r < k` over `ℝP^k`, even rows: `E₂^{r,2j} ≅ Hʲ(X; 𝔽₂)`. -/
theorem nonempty_finiteEvenColumnEquiv {k r : ℕ} (hr : r ≠ 0) (hrk : r < k) (j : ℕ) :
    Nonempty (SecondPage (WreathSquare.toProjective X k) r (2 * j) ≃ₗ[𝔽] H X j) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have := WreathSquare.pathConnectedSpace_sphere N
  obtain ⟨e, -⟩ := exists_evenColumnEquiv (isAssociatedBundle_wreathSquare X (N + 1)) hr
    (fun i hi ↦ (isSphereCover_sphere N).low i (by omega)) j
  exact ⟨e⟩

/-- The columns `0 < r < k` over `ℝP^k`, odd rows: `E₂^{r,s} = 0`. -/
theorem subsingleton_finiteOddColumn {k r : ℕ} (hr : r ≠ 0) (hrk : r < k) {s : ℕ} (hs : Odd s) :
    Subsingleton (SecondPage (WreathSquare.toProjective X k) r s) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have := WreathSquare.pathConnectedSpace_sphere N
  exact subsingleton_oddColumn (isAssociatedBundle_wreathSquare X (N + 1)) hr
    (fun i hi ↦ (isSphereCover_sphere N).low i (by omega)) hs

/-- The columns `r > k` over `ℝP^k`, `k ≥ 1`, are zero. -/
theorem subsingleton_finiteHighColumn {k r : ℕ} (hk : k ≠ 0) (hrk : k < r) (s : ℕ) :
    Subsingleton (SecondPage (WreathSquare.toProjective X k) r s) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have := WreathSquare.pathConnectedSpace_sphere N
  exact (isAssociatedBundle_wreathSquare X (N + 1)).subsingleton_page (isSphereCover_sphere N) hrk

end TopComb.WreathSquareSpectral
