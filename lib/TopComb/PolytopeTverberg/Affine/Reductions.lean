module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TopComb.PolytopeTverberg.Affine.TestMaps

/-!
# From zeros on deleted joins to disjoint faces of a polytope

Let `N = (d + 1) (r - 1)`, let `P` be a polytope of dimension `N` and `φ` an affine map from `P` to
a space of dimension `d`. The affine Tverberg theorem for polytopes asserts that there are `r`
pairwise disjoint proper faces of `P` whose images under `φ` have a common point.

* `TopComb.PolytopeTverberg.exists_disjoint_proper_faces_of_zero_mem`: this follows if every affine
  map `Φ : P^{*r} → ℝ^N` with `Φ₁(x) + ⋯ + Φ_r(x) = 0` on `P` has a zero on the deleted join, for
  the image of `P` in a Euclidean space.

This is the deduction of Theorem 1.1 from Theorem 2.1 in the polytopal case of arXiv:2609.12483.

## References

* S. Avvakumov, R. Karasev, *The affine Tverberg theorem revisited*, arXiv:2609.12483, Section 2.
-/

@[expose] public section

open Set Convex Module TensorProduct TopComb.Polytopes

namespace TopComb.PolytopeTverberg

/-- If at least two faces of `P` are pairwise disjoint and not empty, none of them is `P`. -/
theorem ne_of_disjoint_faces {ι E : Type*} [Nontrivial ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {F : ι → Set E} (hF : ∀ i, IsFace P (F i)) (hne : ∀ i, (F i).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (F i) (F j)) (i : ι) : F i ≠ P := by
  obtain ⟨j, hj⟩ := exists_ne i
  intro h
  obtain ⟨x, hx⟩ := hne j
  exact disjoint_left.1 (hd i j hj.symm) (h ▸ (hF j).subset hx) hx

/-- **The deduction of the affine Tverberg theorem for polytopes from the existence of zeros on
deleted joins** (Theorem 1.1 from Theorem 2.1 in the polytopal case of arXiv:2609.12483). Let `P` be
a polytope of dimension `(d + 1) (r - 1)`, `r ≥ 2`, and `φ` an affine map to a space of dimension
`d`.

The assumption `H` is the statement of Theorem 2.1 for polytopes in the Euclidean space with the
dimension of the space of `P`: for every polytope `P'` of dimension `N = (d + 1) (r - 1)` every
affine map `Φ` from the join of `r` copies of `P'` to `ℝ^N` with `Φ₁(x) + ⋯ + Φ_r(x) = 0` on `P'`
has a zero on the deleted join. Then there are `r` pairwise disjoint faces of `P`, different from
`P`, whose images under `φ` have a common point. -/
theorem exists_disjoint_proper_faces_of_zero_mem {E W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {d r : ℕ} (hr : 2 ≤ r) (hW : finrank ℝ W = d)
    (H : ∀ P' : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))), IsPolytope P' →
      affineDim P' = (d + 1) * (r - 1) →
      ∀ Φ : JoinSpace (Fin r) (EuclideanSpace ℝ (Fin (finrank ℝ E))) →ᵃ[ℝ]
        EuclideanSpace ℝ (Fin ((d + 1) * (r - 1))),
        (∀ x ∈ P', ∑ i, Φ (joinIncl i x) = 0) → 0 ∈ Φ '' deletedJoin (Fin r) {F | IsFace P' F})
    {P : Set E} (hP : IsPolytope P) (hdim : affineDim P = (d + 1) * (r - 1)) (φ : E →ᵃ[ℝ] W) :
    ∃ F : Fin r → Set E, (∀ i, IsFace P (F i) ∧ F i ≠ P) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ ∃ y, ∀ i, y ∈ φ '' F i := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel] at *
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 hr
  let e : E ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    (toEuclidean (E := E)).toLinearEquiv.toAffineEquiv
  obtain ⟨u, hu, hu'⟩ := exists_tensorTestVectors n
  let φ' : EuclideanSpace ℝ (Fin (finrank ℝ E)) →ᵃ[ℝ] W := φ.comp e.symm.toAffineMap
  have hfin : finrank ℝ ((W × ℝ) ⊗[ℝ] (Fin n → ℝ)) =
      finrank ℝ (EuclideanSpace ℝ (Fin ((d + 1) * n))) := by
    rw [finrank_tensorProduct, finrank_prod, hW, finrank_self, finrank_fin_fun,
      finrank_euclideanSpace_fin]
  let T := LinearEquiv.ofFinrankEq _ _ hfin
  obtain ⟨z, hz, h0⟩ := H (e '' P) (hP.image_affineEquiv e)
    ((affineDim_image_affineEquiv e P).trans hdim)
    (T.toLinearMap ∘ₗ joinMap (tensorTestMap φ' u)).toAffineMap fun x _ => by
      change ∑ i, T (joinMap (tensorTestMap φ' u) (joinIncl i x)) = 0
      simp only [joinMap_joinIncl, ← map_sum, sum_tensorTestMap φ' hu, map_zero]
  have h1 : joinMap (tensorTestMap φ' u) z = 0 := T.injective (h0.trans (map_zero T).symm)
  obtain ⟨F, hF, hd, y, hy⟩ := exists_disjoint_faces_of_zero_mem (𝓕 := {F | IsFace (e '' P) F})
    (fun F (hF : IsFace _ F) => hF.convex (hP.image_affineEquiv e).convex) hu' ⟨z, hz, h1⟩
  have hF' : ∀ i, IsFace P (e.symm '' F i) := fun i => by
    have h2 := (hF i : IsFace (e '' P) (F i)).image_affineEquiv e.symm
    rwa [image_image, show (fun x => e.symm (e x)) = id from funext e.symm_apply_apply,
      image_id] at h2
  have hd' : ∀ i j, i ≠ j → Disjoint (e.symm '' F i) (e.symm '' F j) := fun i j hij =>
    (disjoint_image_iff e.symm.injective).2 (hd i j hij)
  refine ⟨fun i => e.symm '' F i, fun i => ⟨hF' i, ?_⟩, hd', y, fun i => ?_⟩
  · refine ne_of_disjoint_faces hF' (fun j => ?_) hd' i
    obtain ⟨x, hx, -⟩ := hy j
    exact ⟨_, mem_image_of_mem _ hx⟩
  · obtain ⟨x, hx, hxy⟩ := hy i
    exact ⟨e.symm x, mem_image_of_mem _ hx, hxy⟩

end TopComb.PolytopeTverberg
