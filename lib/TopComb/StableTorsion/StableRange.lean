module

public import TopComb.StableTorsion.Spheres
public import TopComb.StableTorsion.CellHomology
import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Basic
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

/-!
# Torsion homotopy groups in the stable range

Let `X` be a space with `πₖ(X, x) = 0` for all `k < N`, where `N ≥ 2`. If `N ≤ L ≤ 2 N - 2` and
`H_L(X; ℚ) = 0`, then `π_L(X, x)` is a torsion group
(`TopComb.StableTorsion.isAddTorsion_homotopyGroup`,
`TopComb.StableTorsion.exists_pow_eq_one_homotopyGroup`). This is the case `H_L(X; ℚ) = 0` of the
injectivity of the rational Hurewicz map in the stable range, which is what is used for Thom spaces.
There is no hypothesis on the homology of `X` in the other degrees, and none of finiteness or of a
CW structure.

**Proof**, by induction on `L - N`. For `L = N` this is the theorem of Hurewicz. For `L > N` one may
assume that `X` is a CW complex. Attach `(N + 1)`-cells to `X` along a maximal linearly independent
family of `π_N(X)`, with the result `Y`.

* `π_N(Y)` is a torsion group, since the family is maximal.
* `H_L(X) → H_L(Y)` is onto, since the family is independent
  (`TopComb.StableTorsion.surjective_singularHomologyMap_cellAttachmentIncl`); so
  `H_L(Y; ℚ) = 0`.
* The kernel of `π_L(X) → π_L(Y)` is a torsion group
  (`TopComb.StableTorsion.hasTorsionKernel_cellAttachmentIncl_of_lt`).

The `N`-connected cover of `Y` has the rational homology of `Y`, because `π_N(Y)` is a torsion
group, and the homotopy groups of `Y` above the degree `N`. By induction its `π_L` is a torsion
group. The bound `L ≤ 2 N - 2` is sharp: `π₂ₙ₋₁(Sⁿ)` has elements of infinite order for even `n`.

## References

* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. 58 (1953),
  258–294.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Princeton University Press, 1974,
  Section 18.
-/

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti
open scoped Topology.Homotopy

namespace TopComb.StableTorsion

section Attach

variable {X : TopCat.{0}} [T2Space X] {n : ℕ}

/-- **Attaching cells along a maximal independent family.** Let `X` be a Hausdorff space connected
below the degree `n + 2`. There is a family of loops `p i` whose classes in `πₙ₊₂(X, x)` are
linearly independent and such that attaching `(n + 3)`-cells along them makes `πₙ₊₂` a torsion
group. -/
theorem exists_isAddTorsion_homotopyGroup_cellAttachment (x : X) :
    ∃ (ι : Type) (p : ι → Ω^ (Fin (n + 2)) X x),
      (LinearIndependent ℤ fun i ↦
        (Additive.ofMul ⟦p i⟧ : Additive (HomotopyGroup (Fin (n + 2)) X x))) ∧
      IsAddTorsion (Additive (HomotopyGroup (Fin (n + 2))
        (cellAttachment fun i ↦ _root_.GenLoop.diskBoundaryMap (p i))
        (cellAttachmentIncl (fun i ↦ _root_.GenLoop.diskBoundaryMap (p i)) x))) := by
  let A := Additive (HomotopyGroup (Fin (n + 2)) X x)
  obtain ⟨s, hs, hmax⟩ := exists_maximal_linearIndepOn ℤ (id : A → A)
  let p (i : s) : Ω^ (Fin (n + 2)) X x := Quotient.out (Additive.toMul i.1)
  have hp (i : s) : (Additive.ofMul ⟦p i⟧ : A) = i.1 :=
    congrArg Additive.ofMul (Quotient.out_eq (Additive.toMul i.1))
  refine ⟨s, p, (funext hp : (fun i ↦ (Additive.ofMul ⟦p i⟧ : A)) = fun i ↦ i.1) ▸ hs, ?_⟩
  set φ : s → (TopCat.diskBoundary (n + 2 + 1) ⟶ X) :=
    fun i ↦ _root_.GenLoop.diskBoundaryMap (p i)
  let f : A →+ _ := (HomotopyGroup.mapHom (N := Fin (n + 2)) (x := x)
    (cellAttachmentIncl φ).hom rfl).toAdditive
  -- the span of the family lies in the kernel
  have hf : Submodule.span ℤ ((id : A → A) '' s) ≤ f.toIntLinearMap.ker := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    change f a = 0
    refine (congrArg f (hp ⟨a, ha⟩)).symm.trans ?_
    exact congrArg Additive.ofMul (map_cellAttachmentIncl_mk_eq_one φ (i := ⟨a, ha⟩) rfl)
  intro b
  obtain ⟨a, ha⟩ := surjective_homotopyGroupMap_cellAttachmentIncl φ (N := Fin (n + 2))
    (by simp) x (Additive.toMul b)
  have hfa : f (Additive.ofMul a) = b := congrArg Additive.ofMul ha
  obtain ⟨c, hc, hca⟩ : ∃ c : ℤ, c ≠ 0 ∧ c • (Additive.ofMul a : A) ∈
      Submodule.span ℤ ((id : A → A) '' s) := by
    by_cases has : (Additive.ofMul a : A) ∈ s
    · exact ⟨1, one_ne_zero, by
        rw [one_smul]
        exact Submodule.subset_span ⟨_, has, rfl⟩⟩
    · exact hmax _ has
  refine isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨c, hc, ?_⟩
  rw [← hfa, ← map_zsmul]
  exact hf hca

/-- Attaching `(n + 3)`-cells to a Hausdorff space connected below the degree `n + 2` gives a space
connected below the degree `n + 2`. -/
theorem ConnectedBelow.cellAttachment {ι : Type} (φ : ι → (TopCat.diskBoundary (n + 2 + 1) ⟶ X))
    (hX : ConnectedBelow (n + 2) X) : ConnectedBelow (n + 2) (cellAttachment φ) := by
  obtain ⟨x⟩ := hX.nonempty
  have h (k : ℕ) (hk : k < n + 2) :
      Subsingleton (HomotopyGroup (Fin k) (TauCeti.cellAttachment φ) (cellAttachmentIncl φ x)) := by
    have := hX.subsingleton k hk x
    exact (bijective_homotopyGroupMap_cellAttachmentIncl φ (N := Fin k)
      (by simpa using hk) x).surjective.subsingleton
  have := (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (cellAttachmentIncl φ x)).2
    (h 0 (by omega))
  exact .of_basepoint _ h

end Attach

/-- The induction on `d = L - N`, with `N = n + 2`. -/
private theorem isAddTorsion_homotopyGroup_of_add (d : ℕ) :
    ∀ (n l : ℕ) {Z : Type} [TopologicalSpace Z] (z : Z), ConnectedBelow (n + 2) Z →
      l + 1 = n + 2 + d → l + 1 ≤ 2 * (n + 2) - 2 →
      Subsingleton (((singularChains ℚ).obj (TopCat.of Z)).homology (l + 1)) →
        IsAddTorsion (Additive (HomotopyGroup (Fin (l + 1)) Z z)) := by
  induction d with
  | zero =>
    intro n l Z _ z hZ hl _ hH
    obtain rfl : l = n + 1 := by omega
    exact isAddTorsion_homotopyGroup_of_subsingleton_rat (fun k hk ↦ hZ.subsingleton k hk z) hH
  | succ d ih =>
    intro n l Z _ z hZ hl hl' hH
    have := hZ.pathConnectedSpace (by omega)
    -- replace `Z` by its CW approximation `X`, which is Hausdorff
    let X := cwApproximation (TopCat.of Z) z
    let f := (cwApproximationMap (TopCat.of Z) z).hom
    let x := cwApproximationBasepoint (TopCat.of Z) z
    have hfx : f x = z := cwApproximationMap_cwApproximationBasepoint (TopCat.of Z) z
    have hf : f.IsWeakHomotopyEquivalence :=
      isWeakHomotopyEquivalence_cwApproximationMap (TopCat.of Z) z
    have hX : ConnectedBelow (n + 2) X := ⟨⟨x⟩, fun k hk y ↦ by
      have := hZ.subsingleton k hk (f y)
      exact (hf.bijective k y).injective.subsingleton⟩
    have hXH : Subsingleton (((singularChains ℚ).obj X).homology (l + 1)) := by
      have := hf.isIso_singularHomologyMap (ModuleCat.of ℚ ℚ) (l + 1)
      exact (subsingleton_singularChains_homology_iff_of_isIso _
        (cwApproximationMap (TopCat.of Z) z) _).2 hH
    -- attach cells along a maximal independent family
    obtain ⟨ι, p, hp, hπ⟩ := exists_isAddTorsion_homotopyGroup_cellAttachment (n := n) x
    let φ : ι → (TopCat.diskBoundary (n + 2 + 1) ⟶ X) :=
      fun i ↦ _root_.GenLoop.diskBoundaryMap (p i)
    let Y := cellAttachment φ
    let y : Y := cellAttachmentIncl φ x
    have hY : ConnectedBelow (n + 2) Y := hX.cellAttachment φ
    have := hY.pathConnectedSpace (by omega)
    have hYH : Subsingleton (((singularChains ℚ).obj Y).homology (l + 1)) := by
      refine (isAddTorsion_singularHomology_int_iff Y (l + 1)).1 ?_
      exact IsAddTorsion.of_surjective (f := (((singularHomologyFunctor (ModuleCat.{0} ℤ)
        (l + 1)).obj (ModuleCat.of ℤ ℤ)).map (cellAttachmentIncl φ)).hom.toAddMonoidHom)
        (surjective_singularHomologyMap_cellAttachmentIncl
          (fun k hk ↦ hX.subsingleton k hk x) p hp (l + 1))
        ((isAddTorsion_singularHomology_int_iff X (l + 1)).2 hXH)
    -- the `(n + 2)`-connected cover of `Y`
    let C := nConnectedCover (n + 2) Y y
    let c := nConnectedCoverBasepoint (n + 2) Y y
    have hC : ConnectedBelow (n + 1 + 2) C := .of_basepoint c fun k hk ↦
      subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace (n + 2) Y y c (by omega)
    have hCH : Subsingleton (((singularChains ℚ).obj (TopCat.of C)).homology (l + 1)) := by
      have := isIso_singularHomologyMap_nConnectedCoverProj_rat Y y n
        (fun k _ hk ↦ hY.subsingleton k hk y) hπ (l + 1)
      exact (subsingleton_singularChains_homology_iff_of_isIso _
        (nConnectedCoverProj (n + 2) Y y) _).2 hYH
    have hCπ := ih (n + 1) l c hC (by omega) (by omega) hCH
    have hYπ (b : HomotopyGroup (Fin (l + 1)) Y y) : IsOfFinOrder b := by
      let e := nConnectedCoverHomotopyGroupMulEquiv (n + 2) Y y (l + 1) (by omega)
      have h := isOfFinAddOrder_ofMul_iff.1 (hCπ (Additive.ofMul (e.symm b)))
      exact (e.symm.injective.isOfFinOrder_iff (f := e.symm.toMonoidHom)).1 h
    -- the kernel of `π_L(X) → π_L(Y)` is a torsion group
    have hker := hasTorsionKernel_cellAttachmentIncl_of_lt (m := l) φ hX (by omega) hl'
    intro b
    obtain ⟨a, ha⟩ := ((HomotopyGroup.bijective_map_congr rfl rfl hfx).1
      (hf.bijective (l + 1) x)).surjective (Additive.toMul b)
    have h1 := (HomotopyGroup.mapHom f hfx).isOfFinOrder (hker.isOfFinOrder (x := x) (hYπ
      (HomotopyGroup.map (cellAttachmentIncl φ).hom rfl a)))
    exact (isOfFinAddOrder_ofMul_iff (x := Additive.toMul b)).2 (ha ▸ h1)

/-- **Torsion homotopy groups in the stable range.** Let `X` be a space and `N ≥ 2` with
`πₖ(X, x) = 0` for all `k < N`; for `k = 0` this says that `X` is path connected. If
`N ≤ l + 1 ≤ 2 N - 2` and `Hₗ₊₁(X; ℚ) = 0`, then `πₗ₊₁(X, x)` is a torsion group. -/
theorem isAddTorsion_homotopyGroup {X : Type} [TopologicalSpace X] (x : X) {N l : ℕ} (hN : 2 ≤ N)
    (hX : ∀ k < N, Subsingleton (HomotopyGroup (Fin k) X x)) (hNL : N ≤ l + 1)
    (hL : l + 1 ≤ 2 * N - 2)
    (hH : Subsingleton (((singularChains ℚ).obj (TopCat.of X)).homology (l + 1))) :
    IsAddTorsion (Additive (HomotopyGroup (Fin (l + 1)) X x)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have := (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).2 (hX 0 (by omega))
  exact isAddTorsion_homotopyGroup_of_add (l + 1 - (n + 2)) n l x (.of_basepoint x hX) (by omega)
    hL hH

/-- **Finite order in the stable range**: under the hypotheses `πₖ(X, x) = 0` for all `k < N`,
`2 ≤ N ≤ L ≤ 2 N - 2` and `H_L(X; ℚ) = 0`, a positive power of every element of `π_L(X, x)` is
trivial. -/
theorem exists_pow_eq_one_homotopyGroup {X : Type} [TopologicalSpace X] (x : X) {N L : ℕ}
    [Nonempty (Fin L)] (hN : 2 ≤ N) (hX : ∀ k < N, Subsingleton (HomotopyGroup (Fin k) X x))
    (hNL : N ≤ L) (hL : L ≤ 2 * N - 2)
    (hH : Subsingleton (((singularChains ℚ).obj (TopCat.of X)).homology L))
    (a : HomotopyGroup (Fin L) X x) : ∃ m : ℕ, a ^ (m + 1) = 1 := by
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
  obtain ⟨m, hm, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinAddOrder_ofMul_iff.1
    (isAddTorsion_homotopyGroup x hN hX hNL hL hH (Additive.ofMul a)))
  exact ⟨m - 1, by rwa [Nat.sub_add_cancel hm]⟩

end TopComb.StableTorsion
