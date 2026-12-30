module

public import TopComb.Index.Relations
public import TopComb.Homotopy.FiniteGeneration.SubmonoidTorsion
import TopComb.Homotopy.SphereDegreePower
import TopComb.Index.OddPowerMap

/-!
# A homological lower bound for the coindex

Let `X` be a simply connected `ℤ/2`-space whose integral homology groups are finitely generated in
degrees below `n`, for instance a space of finite CW type, and let `H_i(X; 𝔽₂) = 0` for `0 < i < n`.
Then there is an odd map `Sⁿ → X` (`TopComb.Z2.coindexGE_of_modTwo_homology`,
`TopComb.Z2.coindexGE_of_finiteCWType`). The involution of `X` may have fixed points. This is
Theorem C of arXiv:2612.10355.

The groups `π_j(X)`, `0 < j < n`, are finite of odd order
(`TopComb.finite_odd_homotopyGroup_of_modTwo_homology`). If `f : Sʲ → X` is an odd map, `2 ≤ j < n`,
and `α` is an odd self-map of `Sʲ` that fixes the north pole and has the order of `π_j(X)` as its
degree, then `f ∘ α` is odd and homotopic to a constant map, so it extends to an odd map
`Sʲ⁺¹ → X`.
-/

@[expose] public section

open TauCeti
open scoped Topology Topology.Homotopy

namespace TopComb.Z2

/-- **Extension after a self-map of odd degree.** Let `f : Sʲ⁺² → X` be an odd map to a `ℤ/2`-space
such that the group `π_{j+2}(X, f(N))` is finite of odd order, where `N` is the north pole. Then
there is an odd map `Sʲ⁺³ → X`. -/
theorem coindexGE_succ_of_odd_card {X : Type*} [TopologicalSpace X] [MulAction ℤˣ X]
    [ContinuousConstSMul ℤˣ X] {j : ℕ} (h : CoindexGE X (j + 2))
    (hπ : ∀ x : X, Odd (Nat.card (π_ (j + 2) X x))) : CoindexGE X (j + 3) := by
  obtain ⟨f, hf⟩ := h
  have ho := hπ (f (sphereNorthPole (j + 2)))
  obtain ⟨α, hα, hN, hd⟩ := exists_odd_sphereMap_sphereDegree_eq j
    ((Int.odd_natCast _).2 ho)
  have h₀ := nullhomotopic_comp_of_forall_zpow_eq_one f α hN fun g ↦ by
    rw [hd, zpow_natCast]
    exact pow_card_eq_one'
  exact ConnectedCover.next (τ := negOne) involutive_neg_one_smul (f.comp α)
    (fun x ↦ (congrArg f (hα x)).trans (hf (α x))) h₀

/-- **Theorem C of arXiv:2612.10355**, for finitely generated homology. Let `X` be a simply
connected `ℤ/2`-space, not necessarily free, whose integral homology groups are finitely generated
in degrees below `n`, and let `H_i(X; 𝔽₂) = 0` for `0 < i < n`. Then there is an odd map `Sⁿ → X`.
-/
theorem coindexGE_of_modTwo_homology {X : Type} [TopologicalSpace X] [MulAction ℤˣ X]
    [ContinuousConstSMul ℤˣ X] [SimplyConnectedSpace X] {n : ℕ}
    (hfin : ∀ i < n, Module.Finite ℤ (((singularChains ℤ).obj (TopCat.of X)).homology i))
    (h : ∀ i, 0 < i → i < n →
      Subsingleton (((singularChains (ZMod 2)).obj (TopCat.of X)).homology i)) :
    CoindexGE X n := by
  have h₂ : CoindexGE X 2 := ConnectedCover.coindex (τ := negOne) involutive_neg_one_smul
    ⟨inferInstance, fun k hk hk₂ x ↦ by
      obtain rfl : k = 1 := by omega
      exact HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton⟩
  obtain hn | hn := le_total n 2
  · exact h₂.mono hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  suffices ∀ j ≤ n, CoindexGE X (j + 2) from this n le_rfl
  intro j hj
  induction j with
  | zero => exact h₂
  | succ j ih =>
    refine coindexGE_succ_of_odd_card (ih (by omega)) fun x ↦ ?_
    exact (finite_odd_homotopyGroup_of_modTwo_homology (N := j + 2)
      (fun i hi ↦ hfin i (by omega)) (fun i hi ↦ h _ (Nat.succ_pos i) (by omega))
      x (j + 1) le_rfl).2

/-- **Theorem C of arXiv:2612.10355.** Let `X` be a simply connected `ℤ/2`-space, not necessarily
free, of the homotopy type of a finite CW complex, and let `H_i(X; 𝔽₂) = 0` for `0 < i < n`. Then
there is an odd map `Sⁿ → X`. -/
theorem coindexGE_of_finiteCWType {X : Type} [TopologicalSpace X] [MulAction ℤˣ X]
    [ContinuousConstSMul ℤˣ X] [SimplyConnectedSpace X] [FiniteCWType X] {n : ℕ}
    (h : ∀ i, 0 < i → i < n →
      Subsingleton (((singularChains (ZMod 2)).obj (TopCat.of X)).homology i)) :
    CoindexGE X n :=
  coindexGE_of_modTwo_homology (fun i _ ↦ finite_integral_homology_of_finiteCWType X i) h

end TopComb.Z2
