module

public import GHSpheres.KatzTetra

@[expose] public section

/-!
# Aggregating a zero measure by the four colours

For Remark 5.7 of arXiv:2301.00246, suppose every tetrahedron in the support
spanning zero uses all four colours. The four partial sums of the weighted
vectors are affinely independent. Otherwise shifting the coefficients of an
affine dependence by their minimum would give a zero measure omitting a colour.
-/

noncomputable section
namespace GHSpheres.Katz

open Finset
open scoped RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {A : Finset E} {c : E → Fin 4} {w : E → ℝ}

private theorem positive_zero (hne : A.Nonempty) (hw : ∀ x ∈ A, 0 < w x)
    (hs : ∑ x ∈ A, w x • x = 0) : (0 : E) ∈ convexHull ℝ (A : Set E) := by
  have h := A.centerMass_mem_convexHull (fun x hx => (hw x hx).le) (sum_pos hw hne)
    (s := (A : Set E)) (z := id) (fun _ hx => hx)
  simpa [centerMass, hs] using h

variable (hc : ∀ T ⊆ A, T.card = 4 → (0 : E) ∈ convexHull ℝ (T : Set E) →
    ∀ i : Fin 4, ∃ x ∈ T, c x = i)
  (hu : ∀ x ∈ A, ‖x‖ = 1) (hp : ∀ x ∈ A, ∀ y ∈ A, -1 / 2 < ⟪x, y⟫)
  (hw : ∀ x ∈ A, 0 < w x) (hs : ∑ x ∈ A, w x • x = 0) (hne : A.Nonempty)

include hc hu hp hw hs hne

omit hw hs hne in
private theorem zero_all_colours {B : Finset E} (hb : B ⊆ A) (f : E → ℝ)
    (hf : ∀ x ∈ B, 0 < f x) (he : ∑ x ∈ B, f x • x = 0) (hn : B.Nonempty)
    (i : Fin 4) : ∃ x ∈ B, c x = i := by
  obtain ⟨T, ht, hk, hz⟩ := exists_tetra (fun x hx => hu x (hb hx))
    (fun x hx y hy => hp x (hb hx) y (hb hy)) (positive_zero hn hf he)
  obtain ⟨x, hx, hi⟩ := hc T (ht.trans hb) hk hz i
  exact ⟨x, ht hx, hi⟩

/-- Partial sums of positive weights over the four colours form a nondegenerate
tetrahedron if each tetrahedron spanning the origin uses all colours. -/
theorem centroid_independent :
    AffineIndependent ℝ (fun i : Fin 4 => ∑ x ∈ A, if c x = i then w x • x else 0) := by
  rw [affineIndependent_iff_of_fintype]
  intro l hl he
  rw [weightedVSub_eq_linear_combination _ hl] at he
  simp only [smul_sum, smul_ite, smul_zero] at he
  rw [sum_comm] at he
  simp only [sum_ite_eq, mem_univ, ite_true] at he
  obtain ⟨j, -, hj⟩ := exists_min_image univ l univ_nonempty
  have hconst (i : Fin 4) : l i = l j := by
    by_contra hi
    have hgt := lt_of_le_of_ne (hj i (mem_univ _)) (Ne.symm hi)
    let B := A.filter (fun x => l j < l (c x))
    have hB : B.Nonempty := by
      obtain ⟨x, hx, hxi⟩ := zero_all_colours hc hu hp (Subset.refl A) w hw hs hne i
      exact ⟨x, mem_filter.mpr ⟨hx, hxi.symm ▸ hgt⟩⟩
    let f (x : E) := (l (c x) - l j) * w x
    have hf (x : E) (hx : x ∈ B) : 0 < f x := by
      obtain ⟨ha, hlt⟩ := mem_filter.mp hx
      exact mul_pos (sub_pos.mpr hlt) (hw x ha)
    have hz : ∑ x ∈ B, f x • x = 0 := by
      have hsum : ∑ x ∈ B, f x • x = ∑ x ∈ A, f x • x := by
        apply sum_subset (filter_subset _ _)
        intro x hx hn
        have hk := le_antisymm (not_lt.mp fun h => hn (mem_filter.mpr ⟨hx, h⟩))
          (hj (c x) (mem_univ _))
        simp [f, hk]
      rw [hsum]
      simp only [f, mul_smul, sub_smul, sum_sub_distrib, he, ← smul_sum, hs, smul_zero, sub_self]
    obtain ⟨x, hx, heq⟩ := zero_all_colours hc hu hp (filter_subset _ _) f hf hz hB j
    exact (mem_filter.mp hx).2.ne (congrArg l heq.symm)
  simp only [hconst, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hl
  norm_num at hl
  intro i
  exact (hconst i).trans (by linarith)

end GHSpheres.Katz
