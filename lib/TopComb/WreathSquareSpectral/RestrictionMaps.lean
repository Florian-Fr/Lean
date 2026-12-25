module

public import TopComb.WreathSquareSpectral.BundleMaps
public import TopComb.WreathSquareSpectral.SpectralSequences

/-!
# From `(X × X) ×_{ℤ/2} S^∞` to `(X × X) ×_{ℤ/2} S^k` on the pages

Let `X` be a space, with coefficients in `𝔽₂`. The inclusion `S^k → S^∞` induces a map of bundles
from `(X × X) ×_{ℤ/2} S^k → ℝP^k` to `(X × X) ×_{ℤ/2} S^∞ → ℝP^∞`, and so a morphism from the Serre
spectral sequence `E(∞)` of the second bundle to the one `E(k)` of the first bundle
(`TopComb.WreathSquareSpectral.restrictionMap`). For all `k ≥ 0`, all `s` and for all spaces `X` the
homomorphism `E₂^{r,s}(∞) → E₂^{r,s}(k)`

* is an isomorphism for `r < k` (`TopComb.WreathSquareSpectral.bijective_restrictionMap`),
* is injective for `r = k` (`TopComb.WreathSquareSpectral.injective_restrictionMap`), and
  `E₂^{k,s}(k) ≅ E₂^{k,s}(∞) ⊕ (1 + τ^*) H^s(X × X)` for the exchange `τ` of the factors
  (`TopComb.WreathSquareSpectral.nonempty_topColumn_equiv_prod`),
* is zero for `r > k`, since `E₂^{r,s}(k) = 0`
  (`TopComb.WreathSquareSpectral.subsingleton_finitePage`).

The collapse of `E(k)` at the second page follows from the collapse of `E(∞)`
(`TopComb.WreathSquareSpectral.degenerates_of_restrictionMap`).

## References

* P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant cohomology of
  configuration spaces mod 2* (2021), arXiv:2004.12350, Section 3.3.
-/

@[expose] public section

noncomputable section

open CategoryTheory SSet TauCeti Module Topology

namespace TopComb.WreathSquareSpectral

open Height (H Sing)
open IsAssociatedBundle

local notation "𝔽" => ZMod 2

variable (X : Type) [TopologicalSpace X] (k : ℕ)

/-! ### The morphism -/

/-- The map `(X × X) ×_{ℤ/2} S^k → (X × X) ×_{ℤ/2} S^∞` is a map over `ℝP^k → ℝP^∞`. -/
theorem toProjective_ofFinite (w : WreathSquare X k) :
    InfiniteWreathSquare.toProjective X (InfiniteWreathSquare.ofFinite X k w) =
      InfiniteSphere.ofProjective k (WreathSquare.toProjective X k w) := by
  obtain ⟨x, y, s, rfl⟩ := WreathSquare.exists_mk w
  rw [InfiniteWreathSquare.ofFinite_mk, WreathSquare.toProjective_mk,
    InfiniteSphere.ofProjective_projection]
  exact InfiniteWreathSquare.toProjective_mk _

/-- **The morphism `E(∞) → E(k)` of the Serre spectral sequences** that is induced by the map from
`(X × X) ×_{ℤ/2} S^k → ℝP^k` to `(X × X) ×_{ℤ/2} S^∞ → ℝP^∞`. -/
def restrictionMap : (serreTower 𝔽 (InfiniteWreathSquare.toProjective X)).spectralSequence ⟶
    (serreTower 𝔽 (WreathSquare.toProjective X k)).spectralSequence :=
  bundleSequenceMap 𝔽 (InfiniteWreathSquare.ofFinite X k) (InfiniteSphere.ofProjective k)
    (toProjective_ofFinite X k)

/-- The homomorphism `E₂^{r,s}(∞) → E₂^{r,s}(k)`. -/
abbrev restrictionPageMap (r s : ℕ) : SecondPage (InfiniteWreathSquare.toProjective X) r s ⟶
    SecondPage (WreathSquare.toProjective X k) r s :=
  ((restrictionMap X k).hom 2 one_le_two).f ((r : ℤ), (s : ℤ))

theorem ofFinite_finiteTotal (e : Examples.Sphere k) (y : Square X) :
    InfiniteWreathSquare.ofFinite X k (finiteTotal X k (e, y)) =
      infiniteTotal X (InfiniteSphere.ofSphere k e, y) :=
  InfiniteWreathSquare.ofFinite_mk _ _ _

theorem ofSphere_neg_one_smul (e : Examples.Sphere k) : InfiniteSphere.ofSphere k ((-1 : ℤˣ) • e) =
    (-1 : ℤˣ) • InfiniteSphere.ofSphere k e := by
  rw [TauCeti.Sphere.neg_one_smul, InfiniteSphere.neg_one_smul]
  exact InfiniteSphere.ofSphere_neg e

/-! ### The case of a point as the base -/

/-- The space `(X × X) ×_{ℤ/2} S⁰` as the bundle with fibre `X × X` over the point `ℝP⁰`, for the
trivial group. -/
theorem isAssociatedBundle_zero (s : Examples.Sphere 0) :
    IsAssociatedBundle (⊥ : Subgroup ℤˣ) (E := Unit) (F := Square X)
      (Homeomorph.homeomorphOfUnique Unit (Examples.RP 0) : C(Unit, Examples.RP 0))
      ((WreathSquare.homeomorphZero X s : C(X × X, WreathSquare X 0)).comp
        (Homeomorph.uniqueProd Unit (Square X) : C(Unit × Square X, Square X)))
      (WreathSquare.toProjective X 0) where
  cover := isQuotientCoveringMap_of_subsingleton (Homeomorph.homeomorphOfUnique Unit _)
  total := isQuotientCoveringMap_of_subsingleton
    ((Homeomorph.uniqueProd Unit (Square X)).trans (WreathSquare.homeomorphZero X s))
  proj _ := Subsingleton.elim _ _

/-- **The columns `r > k` over `ℝP^k`** are zero, for every `k ≥ 0`. -/
theorem subsingleton_finitePage {r : ℕ} (hr : k < r) (s : ℕ) :
    Subsingleton (SecondPage (WreathSquare.toProjective X k) r s) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨e⟩ := TopComb.sphere_nonempty 0
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have := ModuleCat.subsingleton_of_isZero (isZero_groupCohomology_succ_of_subsingleton
      (fibreRep 𝔽 (⊥ : Subgroup ℤˣ) (Square X) s) r)
    exact ((isAssociatedBundle_zero X e).pageEquivGroupCohomology 𝔽 (r + 1) s).toEquiv.subsingleton
  · exact subsingleton_finiteHighColumn X hk.ne' hr s

/-- The column `0` over the point `ℝP⁰`: `E₂^{0,s} ≅ H^s(X × X; 𝔽₂)`. -/
theorem nonempty_zeroPageEquiv (s : ℕ) :
    Nonempty (SecondPage (WreathSquare.toProjective X 0) 0 s ≃ₗ[𝔽] H (X × X) s) := by
  obtain ⟨e⟩ := TopComb.sphere_nonempty 0
  obtain ⟨ε, -⟩ := ((isAssociatedBundle_zero X e).chartSystem 𝔽).exists_columnZeroEquiv
    (pointSimplex Unit ()) s
  have htop : ChartSystem.invariants (fibreAct (Γ := (⊥ : Subgroup ℤˣ)) (F := Square X)) 𝔽 s = ⊤ :=
    eq_top_iff.2 fun u _ (g : (⊥ : Subgroup ℤˣ)) ↦ (absoluteEquiv 𝔽 (Square X) s).injective <| by
      obtain rfl := Subsingleton.elim 1 g
      refine (absoluteEquiv_relPullback _ s u).trans ?_
      have h : TopCat.ofHom (⟨fun y ↦ (1 : (⊥ : Subgroup ℤˣ)) • y,
          continuous_const_smul (1 : (⊥ : Subgroup ℤˣ))⟩ : C(Square X, Square X)) = 𝟙 _ :=
        TopCat.ext fun y ↦ one_smul _ (show Square X from y)
      rw [h, TopCat.singularCohomologyMap_id]
      rfl
  exact ⟨ε ≪≫ₗ LinearEquiv.ofTop _ htop ≪≫ₗ absoluteEquiv 𝔽 (Square X) s⟩

/-! ### The columns -/

/-- For `k ≥ 1` the morphism maps `wʳ u` to `wʳ u`, for the classes `w` of the double covers and the
invariant classes `u` of `X × X`. -/
theorem restrictionPageMap_powerClass (N r s : ℕ) [PathConnectedSpace (Examples.Sphere (N + 1))]
    (u : fixedPart (fibreInvolution (Square X) s)) :
    restrictionPageMap X (N + 1) r s
        ((isAssociatedBundle_infiniteWreathSquare X).powerClass r s u) =
      (isAssociatedBundle_wreathSquare X (N + 1)).powerClass r s u :=
  (isAssociatedBundle_wreathSquare X (N + 1)).bundleSequenceMap_powerClass
    (isAssociatedBundle_infiniteWreathSquare X) (InfiniteSphere.ofSphere (N + 1))
    (ofSphere_neg_one_smul (N + 1)) _ _ _ (ofFinite_finiteTotal X (N + 1)) r s u

variable {k} in
/-- **The columns `r ≤ k`**: the homomorphism `E₂^{r,s}(∞) → E₂^{r,s}(k)` is injective. -/
theorem injective_restrictionMap {r : ℕ} (hr : r ≤ k) (s : ℕ) :
    Function.Injective (restrictionPageMap X k r s) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain rfl : r = 0 := by omega
    obtain ⟨e⟩ := TopComb.sphere_nonempty 0
    exact (isAssociatedBundle_zero X e).injective_bundleSequenceMap_zero
      (isAssociatedBundle_infiniteWreathSquare X) (.const _ (InfiniteSphere.ofSphere 0 e)) _ _ _
      (fun _ y ↦ ofFinite_finiteTotal X 0 e y) s
  · obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have := WreathSquare.pathConnectedSpace_sphere N
    exact (isAssociatedBundle_wreathSquare X (N + 1)).injective_secondPageMap
      (isAssociatedBundle_infiniteWreathSquare X) (InfiniteSphere.ofSphere (N + 1))
      (ofSphere_neg_one_smul (N + 1)) _ _ _ (ofFinite_finiteTotal X (N + 1))
      (fun i _ ↦ subsingleton_infiniteSphere i)
      (fun i hi ↦ (isSphereCover_sphere N).low i (by omega)) s

variable {k} in
/-- **The columns `r < k`**: the homomorphism `E₂^{r,s}(∞) → E₂^{r,s}(k)` is an isomorphism. -/
theorem bijective_restrictionMap {r : ℕ} (hr : r < k) (s : ℕ) :
    Function.Bijective (restrictionPageMap X k r s) := by
  refine ⟨injective_restrictionMap X hr.le s, ?_⟩
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have := WreathSquare.pathConnectedSpace_sphere N
  exact (isAssociatedBundle_wreathSquare X (N + 1)).surjective_secondPageMap
    (isAssociatedBundle_infiniteWreathSquare X) (InfiniteSphere.ofSphere (N + 1))
    (ofSphere_neg_one_smul (N + 1)) _ _ _ (ofFinite_finiteTotal X (N + 1))
    (fun i hi ↦ (isSphereCover_sphere N).low i (by omega)) s

variable {k} in
/-- For `r ≠ k` the homomorphism `E₂^{r,s}(∞) → E₂^{r,s}(k)` is surjective. -/
theorem surjective_restrictionMap {r : ℕ} (hr : r ≠ k) (s : ℕ) :
    Function.Surjective (restrictionPageMap X k r s) := by
  rcases lt_or_gt_of_ne hr with hr | hr
  · exact (bijective_restrictionMap X hr s).2
  · have := subsingleton_finitePage X k hr s
    exact fun v ↦ ⟨0, Subsingleton.elim _ _⟩

variable {k} in
/-- For `r > k` the homomorphism `E₂^{r,s}(∞) → E₂^{r,s}(k)` is injective only if its source is
zero. -/
theorem injective_restrictionMap_iff {r : ℕ} (hr : k < r) (s : ℕ) :
    Function.Injective (restrictionPageMap X k r s) ↔
      Subsingleton (SecondPage (InfiniteWreathSquare.toProjective X) r s) := by
  have := subsingleton_finitePage X k hr s
  exact ⟨fun h ↦ ⟨fun u v ↦ h (Subsingleton.elim _ _)⟩,
    fun _ ↦ Function.injective_of_subsingleton _⟩

variable {k} in
/-- For `r > k` and a nonempty space `X` the homomorphism `E₂^{r,0}(∞) → E₂^{r,0}(k)` is not
injective: its source is isomorphic to `H⁰(X; 𝔽₂)`, and its target is zero. -/
theorem not_injective_restrictionMap [Nonempty X] {r : ℕ} (hr : k < r) :
    ¬ Function.Injective (restrictionPageMap X k r 0) := by
  rw [injective_restrictionMap_iff X hr]
  intro h
  obtain ⟨e⟩ := nonempty_infiniteEvenColumnEquiv X (Nat.ne_zero_of_lt hr) 0
  have : Subsingleton (H X 0) := e.symm.toEquiv.subsingleton
  exact Height.one_ne_zero (X := X) (Subsingleton.elim _ _)

/-! ### Collapse -/

/-- **The collapse over `ℝP^k` as a consequence of the collapse over `ℝP^∞`**: the columns `r < k`
of `E₂(k)` are the images of the columns of `E₂(∞)`, and the differentials starting in the columns
`r ≥ k` have the target zero. -/
theorem degenerates_of_restrictionMap
    (h : (serreTower 𝔽 (InfiniteWreathSquare.toProjective X)).Degenerates) :
    (serreTower 𝔽 (WreathSquare.toProjective X k)).Degenerates :=
  degenerates_iff_columnDegenerates.2 fun r ↦ by
    rcases lt_or_ge r k with hr | hr
    · exact columnDegenerates_of_baseChange _ _
        (singularAbsoluteMap_comp_proj _ _ (toProjective_ofFinite X k)) (h.column r)
        fun s ↦ (bijective_restrictionMap X hr s).2
    · exact columnDegenerates_of_vanish _ r fun m hm s ↦ subsingleton_finitePage X k (by omega) s

end TopComb.WreathSquareSpectral
