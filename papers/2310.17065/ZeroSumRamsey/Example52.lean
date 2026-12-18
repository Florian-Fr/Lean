module

public import ZeroSumRamsey.Chessboard
public import TopComb.Simplicial.BierBistellar

/-!
# Example 5.2: `|Δ_{2,3}|` is a circle

The chessboard complex `Δ_{2,3}` is the deleted join `[3]^{*2}_Δ`: its faces are the singletons
and the pairs `{(1, i), (2, j)}` with `i ≠ j`. This is the Bier complex of the complex `K` of
the subsets of `[3]` with at most one element, whose Alexander dual is again `K`
(`mem_chessboard_iff_mem_bierComplex`), with the rows `1` and `2` as the two copies of `[3]`.
Bier spheres are spheres (`TopComb.Bier.nonempty_homeomorph_realization_bierComplex`), so
`|Δ_{2,3}| ≅ S^{3−2} = S¹` (`example_5_2_circle`).

* `realizationHomeomorph`: relabeling the vertices of a complex by a bijection gives a
  homeomorphism of geometric realizations.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace ZeroSumRamsey

section Relabel

variable {U U' : Type*} [Fintype U] [Fintype U']

theorem supp_comp_symm (e : U ≃ U') (p : U → ℝ) :
    supp (fun j => p (e.symm j)) = (supp p).map e.toEmbedding := by
  ext j
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Equiv.coe_toEmbedding]
  exact ⟨fun h => ⟨e.symm j, h, e.apply_symm_apply j⟩, fun ⟨i, hi, hij⟩ => hij ▸ by simpa using hi⟩

/-- Relabeling the vertices by a bijection `e` that maps the faces of `K` onto those of `K'` gives a
homeomorphism `|K| ≃ |K'|`, `p ↦ p ∘ e⁻¹`. -/
def realizationHomeomorph (e : U ≃ U') {K : Set (Finset U)} {K' : Set (Finset U')}
    (hK : ∀ σ, σ ∈ K ↔ σ.map e.toEmbedding ∈ K') : Realization K ≃ₜ Realization K' where
  toFun p := ⟨fun j => p.1 (e.symm j), fun j => p.2.1 _,
    by rw [← p.2.2.1]; exact Equiv.sum_comp e.symm _,
    by rw [supp_comp_symm]; exact (hK _).mp p.2.2.2⟩
  invFun q := ⟨fun i => q.1 (e i), fun i => q.2.1 _,
    by rw [← q.2.2.1]; exact Equiv.sum_comp e _,
    by
      rw [hK]
      have := supp_comp_symm e (fun i => q.1 (e i))
      simp only [Equiv.apply_symm_apply] at this
      rw [← this]
      exact q.2.2.2⟩
  left_inv p := Subtype.ext (funext fun i => by simp)
  right_inv q := Subtype.ext (funext fun j => by simp)
  continuous_toFun := continuous_induced_rng.mpr (continuous_pi fun j =>
    (continuous_apply (e.symm j)).comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr (continuous_pi fun i =>
    (continuous_apply (e i)).comp continuous_subtype_val)

end Relabel

/-- The rows `0` and `1` of the `2 × 3` board as the two copies of `[3]`. -/
def boardSumEquiv : Fin 2 × Fin 3 ≃ Fin 3 ⊕ Fin 3 where
  toFun x := if x.1 = 0 then Sum.inl x.2 else Sum.inr x.2
  invFun := Sum.elim (fun i => (0, i)) (fun i => (1, i))
  left_inv := by decide
  right_inv := by decide

/-- The complex of the subsets of `[3]` with at most one element. -/
def pointsCx : Set (Finset (Fin 3)) := {s | s.card ≤ 1}

theorem isLowerSet_pointsCx : IsLowerSet pointsCx :=
  fun _ _ hle h => (Finset.card_le_card hle).trans h

/-- The faces of `Δ_{2,3}` are those of the Bier complex of `pointsCx`. -/
theorem mem_chessboard_iff_mem_bierComplex (σ : Finset (Fin 2 × Fin 3)) :
    σ ∈ chessboard (Fin 2) (Fin 3) ↔
      σ.map boardSumEquiv.toEmbedding ∈ Bier.bierComplex pointsCx := by
  simp only [Bier.bierComplex, Bier.alexanderDual, pointsCx, Set.mem_ofPred_eq, not_le]
  revert σ
  decide +kernel

/-- **Example 5.2.** The geometric realization of `Δ_{2,3}` is homeomorphic to the circle
`S¹ ⊆ ℝ²`. -/
theorem example_5_2_circle :
    Nonempty (chessboardSpace (Fin 2) (Fin 3) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  obtain ⟨h⟩ := Bier.nonempty_homeomorph_realization_bierComplex (α := Fin 3) (by simp)
    isLowerSet_pointsCx (by simp [pointsCx]) (fun h => by
      have : (univ : Finset (Fin 3)) ∈ pointsCx := h ▸ Set.mem_univ _
      simp [pointsCx] at this)
  exact ⟨(realizationHomeomorph boardSumEquiv mem_chessboard_iff_mem_bierComplex).trans h⟩

end ZeroSumRamsey
