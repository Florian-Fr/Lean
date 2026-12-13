module

public import ColorfulKomiya.Barany
public import ColorfulKomiya.Theorem11

/-!
# Bárány's colorful Carathéodory theorem (Theorem 3.1) and Remark 3.2

`theorem_3_1` derives Bárány's colorful Carathéodory theorem from Theorem 1.1 (`theorem_1_1`) as
in the paper. If some `X i` contains `0` there is nothing to prove. Otherwise `P` is the polytope
of `Barany.exists_isBaranyPolytope`, in which two points of one proper face have positive inner
product (the stricter choice of Remark 3.2) and the cone of a proper face contains at most one
direction of `⋃ X i`. The points `y_σ^{(i)}` and sets `A_σ^{(i)}` are `Barany.baranyPoint` and
`Barany.baranySet`. For the common point `z` of the sets found by Theorem 1.1, every point
`y_{σ_i}^{(i)}` not in `X i` has positive inner product with `z` and the others nonnegative, so its
coefficient in the convex combination is `0`; no perturbation into general position is needed.

`remark_3_2` is Carathéodory's theorem as the case `X_i = X`; `remark_3_2_point` is its
translation to an arbitrary point of `conv X`.
-/

@[expose] public section

open Set Convex
open scoped RealInnerProductSpace Pointwise

namespace ColorfulKomiya

open Barany in
/-- **Theorem 3.1 (Bárány's colorful Carathéodory theorem)** of arXiv:1710.07722: if `0` lies in
the convex hull of each of the finite sets `X 0, …, X k ⊆ ℝ^k`, then there are points `x i ∈ X i`
with `0` in the convex hull of `x 0, …, x k`. Derived from Theorem 1.1. -/
theorem theorem_3_1 {k : ℕ} (X : Fin (k + 1) → Finset (E k))
    (hX : ∀ i, (0 : E k) ∈ convexHull ℝ (X i : Set (E k))) :
    ∃ x : Fin (k + 1) → E k, (∀ i, x i ∈ X i) ∧ (0 : E k) ∈ convexHull ℝ (Set.range x) := by
  classical
  have hXne : ∀ i, (X i).Nonempty := fun i => by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simpa [h] using hX i
  by_cases h0 : ∃ i, (0 : E k) ∈ X i
  · obtain ⟨i₀, hi₀⟩ := h0
    exact exists_of_zero_mem X hXne hi₀
  push Not at h0
  set S := Finset.univ.biUnion X with hSdef
  have hXS : ∀ i, ∀ x ∈ X i, x ∈ S := fun i x hx =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩
  have hS : ∀ x ∈ S, x ≠ 0 := by
    intro x hx hx0
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hx
    exact h0 i (hx0 ▸ hi)
  obtain ⟨x₀, hx₀⟩ := hXne 0
  have : Nontrivial (E k) := ⟨⟨x₀, 0, hS x₀ (hXS 0 x₀ hx₀)⟩⟩
  obtain ⟨P, hB⟩ := exists_isBaranyPolytope S hS
  have hPcl : IsClosed P := (isCompactPolyhedron_iff_nonempty_and_isPolytope.2
    ⟨⟨0, hB.zero_mem⟩, hB.isPolytope⟩).isClosed
  obtain ⟨σ, hσP, hconv, z, hz⟩ := theorem_1_1 hB.isPolytope
    (by rw [hB.affineDim_eq, finrank_euclideanSpace_fin]) hB.zero_mem
    (fun j σ => baranyPoint X j σ.1) (fun j σ _ => baranyPoint_mem_cone σ.2.2)
    (fun j σ => baranySet X P j σ.1)
    (fun j σ => ⟨isClosed_baranySet hPcl σ.2.1, baranySet_subset σ.2.1⟩)
    (fun j σ h => by simp only [h, baranySet_self])
    (fun j σ p hp => by
      obtain ⟨τ, hτ, hτne, hτσ, hpτ⟩ :=
        exists_subset_mem_baranySet hB (hXS j) (h0 j) (hX j) σ.2.1 hp
      exact mem_iUnion₂.2 ⟨⟨τ, hτ, hτne⟩, hτσ, hpτ⟩)
  exact exists_of_mem_baranySet hB hXne (fun i => (σ i).1) (fun i => (σ i).2.1) hσP z
    (mem_iInter.1 hz) hconv

/-- Remark 3.2 of arXiv:1710.07722: Carathéodory's theorem (for the point `0`) as the case
`X_i = X` of Theorem 3.1. -/
theorem remark_3_2 {k : ℕ} (X : Finset (E k)) (hX : (0 : E k) ∈ convexHull ℝ (X : Set (E k))) :
    ∃ x : Fin (k + 1) → E k, (∀ i, x i ∈ X) ∧ (0 : E k) ∈ convexHull ℝ (Set.range x) :=
  theorem_3_1 (fun _ => X) fun _ => hX

/-- Carathéodory's theorem for an arbitrary point, from `remark_3_2` by translation. -/
theorem remark_3_2_point {k : ℕ} (X : Finset (E k)) {p : E k}
    (hp : p ∈ convexHull ℝ (X : Set (E k))) :
    ∃ x : Fin (k + 1) → E k, (∀ i, x i ∈ X) ∧ p ∈ convexHull ℝ (Set.range x) := by
  classical
  have hcoe : ((X.image (-p +ᵥ ·) : Finset (E k)) : Set (E k)) = -p +ᵥ (X : Set (E k)) := by
    rw [Finset.coe_image, Set.image_vadd]
  have h0 : (0 : E k) ∈ convexHull ℝ ((X.image (-p +ᵥ ·) : Finset (E k)) : Set (E k)) := by
    rw [hcoe, convexHull_vadd]
    exact ⟨p, hp, by simp [vadd_eq_add]⟩
  obtain ⟨x', hx', hx'0⟩ := remark_3_2 _ h0
  choose x hxX hxx' using fun i => Finset.mem_image.1 (hx' i)
  refine ⟨x, hxX, ?_⟩
  have hr : Set.range x' = -p +ᵥ Set.range x := by
    rw [← Set.image_vadd, ← Set.range_comp]
    exact congrArg Set.range (funext fun i => (hxx' i).symm)
  rw [hr, convexHull_vadd] at hx'0
  obtain ⟨a, ha, hpa⟩ := hx'0
  have : a = p := by
    simp only [vadd_eq_add] at hpa
    exact (neg_add_eq_zero.1 hpa).symm
  exact this ▸ ha

end ColorfulKomiya
