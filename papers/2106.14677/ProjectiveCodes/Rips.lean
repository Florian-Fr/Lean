module

public import TopComb.OddMaps.ProjCode
public import TopComb.Rips.Coindex

@[expose] public section

/-!
# Vietoris–Rips analogues of Theorems 2 and 3

Theorems 2 and 3 of arXiv:2106.14677 for Vietoris–Rips complexes. These results concern the
geometric realization of the Vietoris–Rips simplicial complex, not the Wasserstein metric
thickening used in the paper.
-/

noncomputable section
namespace ProjectiveCodes
open TopComb TopComb.Rips TopComb.OddMaps TopComb.Examples

/-- Theorem 2 of arXiv:2106.14677 for Vietoris–Rips complexes: if `δ ≥ π − p_{n+1}(ℝP^d)`, there
is a continuous odd map from `S^n` to the Vietoris–Rips complex of `S^d` at scale `δ`. A projective
code of size `n + 1` is a packing in `ℝP^d` of separation `π − δ`, so this is the packing bound
`TopComb.Rips.packing_coindex`. -/
theorem theorem_2_vr {d n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (h0 : 0 ≤ δ) (hδ : δ < Real.pi)
    (hcode : Real.pi - projCode d (n+1) ≤ δ) :
    CoindexGE (action (whole d) hδ h0) n := by
  have hpack : n + 1 ≤ packing d (Real.pi - δ) :=
    le_packing_of_le_projCode (by omega) (sub_pos.mpr hδ) (by linarith)
  exact (packing_coindex d hδ h0).of_le (by omega)

/-- Theorem 3 of arXiv:2106.14677 for Vietoris–Rips complexes, phrased as the index bound
supplied by an open projective cover. The target dimension is represented as the real number
`n - 1`. -/
theorem theorem_3_vr {d n : ℕ} {δ : ℝ} (h0 : 0 < δ) (hδ : δ < Real.pi / 2)
    (x : Fin n → RP d) (hx : ∀ y, ∃ j, pdist y (x j) < δ) :
    index (action (whole d) (r := Real.pi - 2 * δ) (by linarith) (by linarith)) ≤
      ↑((n : ℝ) - 1) := by
  classical
  let C : Finset (RP d) := Finset.univ.image x
  have hC : Covers δ C := by
    intro y
    obtain ⟨j, hj⟩ := hx y
    exact ⟨x j, Finset.mem_image_of_mem _ (Finset.mem_univ _), hj⟩
  have hc : covering d δ ≤ n := by
    have h₁ : covering d δ ≤ C.card := Nat.sInf_le ⟨C, hC, rfl⟩
    exact h₁.trans ((Finset.card_image_le).trans (by simp))
  have hbound := index_le_covering d (r := Real.pi - 2 * δ) (by linarith) (by linarith)
  have he : (Real.pi - (Real.pi - 2 * δ)) / 2 = δ := by ring
  rw [he] at hbound
  apply hbound.trans
  apply WithTop.coe_le_coe.mpr
  exact sub_le_sub_right (by exact_mod_cast hc) 1

end ProjectiveCodes
