module

public import TopComb.ConfigurationCells.Attach

@[expose] public section

/-!
# Attaching a contractible open set that removes a class

Let `U` and `W` be open subsets of a space such that `W` is contractible and `U ∩ W` has the mod-2
cohomology groups of the sphere of dimension `i ≥ 1`. If some class of `Hⁱ(U; 𝔽₂)` has a nonzero
restriction to `U ∩ W`, then passing from `U` to `U ∪ W` lowers the dimension of `Hⁱ` by one and
leaves all other Betti numbers unchanged (`finrank_union_of_res_ne_zero`,
`CellBound.of_isLink_of_res_ne_zero`). A class on `U` that vanishes on `U ∩ W` extends to `U ∪ W`
(`exists_res_eq`).
-/

noncomputable section

namespace TopComb.ConfigurationCells

open Module Topology
open TopComb.Height (F R H)

variable {Z : Type} [TopologicalSpace Z] {U W : Set Z}

/-- A class on `U` that vanishes on `U ∩ W` is the restriction of a class on `U ∪ W`. -/
theorem exists_res_eq (hU : IsOpen U) (hW : IsOpen W) {i : ℕ} (x : H U i)
    (hx : res (Set.inter_subset_left (t := W)) i x = 0) :
    ∃ y : H ↥(U ∪ W) i, res Set.subset_union_left i y = x := by
  obtain ⟨δ, h₁, -⟩ := exists_mayerVietoris hU hW
  obtain ⟨y, hy⟩ := (h₁ i (x, 0)).mp (by simp [fromProd, hx])
  exact ⟨y, congrArg Prod.fst hy⟩

/-- If `U ∩ W` has the cohomology of the sphere of dimension `i ≥ 1` and a class of degree `i` on
`U` does not vanish on `U ∩ W`, then every class on `U ∩ W` is a difference of restrictions. -/
theorem fromProd_surjective_of_res_ne_zero {i : ℕ} (hi : 1 ≤ i) (hL : IsLink (i + 1) ↥(U ∩ W))
    {x : H U i} (hx : res (Set.inter_subset_left (t := W)) i x ≠ 0) (k : ℕ) :
    Function.Surjective (fromProd U W k) := by
  have hk := hL.finrank_eq k
  have := hL.finite k
  rcases eq_or_ne k 0 with rfl | hk₀
  · exact fromProd_zero_surjective (hk.trans (by simp [linkDim]; omega))
  rcases eq_or_ne k i with rfl | hki
  · intro y
    obtain ⟨t, ht⟩ := exists_smul_eq_of_finrank_eq_one
      (hk.trans (by simp [linkDim, hk₀])) hx y
    exact ⟨(t • x, 0), by simpa [fromProd] using ht⟩
  · have : Subsingleton (H ↥(U ∩ W) k) :=
      finrank_zero_iff.mp (hk.trans (by simp [linkDim, hk₀, hki]))
    exact fun y ↦ ⟨0, Subsingleton.elim _ _⟩

/-- Attaching `W` lowers the Betti number of degree `i` by one and changes no other one. -/
theorem finrank_union_of_res_ne_zero (hU : IsOpen U) (hW : IsOpen W) [ContractibleSpace W] {i : ℕ}
    (hi : 1 ≤ i) (hL : IsLink (i + 1) ↥(U ∩ W)) (hf : ∀ k, Module.Finite F (H U k)) {x : H U i}
    (hx : res (Set.inter_subset_left (t := W)) i x ≠ 0) (k : ℕ) :
    Module.Finite F (H ↥(U ∪ W) k) ∧
      finrank F (H ↥(U ∪ W) k) + (if k = i then 1 else 0) = finrank F (H U k) := by
  obtain ⟨δ, h₁, h₂, h₃, h₄⟩ := exists_mayerVietoris hU hW
  have hs := fromProd_surjective_of_res_ne_zero hi hL hx
  have hinj : Function.Injective (toProd U W k) := by
    cases k with
    | zero => exact h₄
    | succ k =>
      refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
      obtain ⟨y, rfl⟩ := (h₃ k z).mp hz
      obtain ⟨w, rfl⟩ := hs k y
      exact (h₂ k).apply_apply_eq_zero w
  have hWk := finrank_of_contractibleSpace (X := W) k
  have := hWk.1
  refine ⟨Module.Finite.of_injective _ hinj, ?_⟩
  have e₁ := (fromProd U W k).finrank_range_add_finrank_ker
  rw [(h₁ k).linearMap_ker_eq, LinearMap.finrank_range_of_inj hinj,
    LinearMap.range_eq_top.mpr (hs k), finrank_top, hL.finrank_eq, finrank_prod, hWk.2] at e₁
  simp only [linkDim] at e₁
  omega

/-- Attaching `W` has the effect of removing a cell of dimension `i`. -/
theorem CellBound.of_isLink_of_res_ne_zero (hU : IsOpen U) (hW : IsOpen W) [ContractibleSpace W]
    {i : ℕ} (hi : 1 ≤ i) (hL : IsLink (i + 1) ↥(U ∩ W)) {a b : ℕ → ℕ} (h : CellBound U a)
    {x : H U i} (hx : res (Set.inter_subset_left (t := W)) i x ≠ 0) (hab : a = addCell b i) :
    CellBound ↥(U ∪ W) b := by
  have key := finrank_union_of_res_ne_zero hU hW hi hL h.finite hx
  refine ⟨fun k ↦ (key k).1, fun k ↦ ?_, ?_⟩
  · have h₁ := (key k).2
    have h₂ := h.finrank_le k
    rw [hab, addCell] at h₂
    omega
  · obtain ⟨N, hN⟩ := h.euler
    refine ⟨N, fun M hM ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := hN M hM
    rw [hab, addCell] at h₁
    refine ⟨by omega, ?_⟩
    simp only [hab, addCell, ← (key _).2, Nat.cast_add, mul_add, Finset.sum_add_distrib] at h₂
    exact add_right_cancel h₂

end TopComb.ConfigurationCells
