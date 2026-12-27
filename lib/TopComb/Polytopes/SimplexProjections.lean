module

public import TopComb.Polytope.Simplex
public import TopComb.Polytope.Image
public import Mathlib.Analysis.Convex.Caratheodory

/-!
# Polytopes as projections of simplices and of their skeleta

* `TopComb.Polytopes.image_simplex`: an affine image of the simplex `Δ_N` is the convex hull of the
  images of its vertices.
* `TopComb.Polytopes.isPolytope_iff_image_simplex`: **the nonempty polytopes are the affine images
  of simplices**.
* `TopComb.Polytopes.image_skeleton_simplex`: **an affine image of `Δ_N` of dimension at most `k` is
  the image of the `k`-skeleton**, a form of Carathéodory's theorem.
* `TopComb.Polytopes.isPolytope_iff_image_skeleton`: the nonempty polytopes in a space of dimension
  `d` are the affine images of the `d`-skeleta of simplices.
* `TopComb.Polytopes.isPolytope_iff_iUnion_simplices`: a set is a polytope if and only if it is the
  union of the simplices with vertices in some finite set.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Theorem 2.15.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N k : ℕ} {P : Set E}

/-- An affine image of the simplex `Δ_N` is the convex hull of the images of its vertices. -/
theorem image_simplex (f : (Fin (N + 1) → ℝ) →ᵃ[ℝ] E) :
    f '' Simplex N = convexHull ℝ (range fun j => f (Pi.single j 1)) := by
  rw [simplex_eq_convexHull, AffineMap.image_convexHull, Finset.coe_image, Finset.coe_univ,
    image_univ, ← range_comp]
  rfl

/-- For given points `p j` there is an affine map that maps the vertices of `Δ_N` to these points.
-/
theorem exists_affineMap_simplex (p : Fin (N + 1) → E) :
    ∃ f : (Fin (N + 1) → ℝ) →ᵃ[ℝ] E, ∀ j, f (Pi.single j 1) = p j :=
  ⟨(Fintype.linearCombination ℝ p).toAffineMap, fun j => by
    change Fintype.linearCombination ℝ p (Pi.single j 1) = p j
    rw [Fintype.linearCombination_apply_single, one_smul]⟩

/-- Every nonempty polytope is an affine image of a simplex. -/
theorem exists_eq_image_simplex (hP : IsPolytope P) (hne : P.Nonempty) :
    ∃ (N : ℕ) (f : (Fin (N + 1) → ℝ) →ᵃ[ℝ] E), P = f '' Simplex N := by
  obtain ⟨S, rfl⟩ := hP
  have hS : S.Nonempty := Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 hne)
  have hcard : S.card = S.card - 1 + 1 := (Nat.sub_add_cancel hS.card_pos).symm
  obtain ⟨f, hf⟩ := exists_affineMap_simplex fun j => ((S.equivFinOfCardEq hcard).symm j : E)
  refine ⟨S.card - 1, f, ?_⟩
  rw [image_simplex]
  congr 1
  simp only [hf]
  ext x
  exact ⟨fun hx => ⟨S.equivFinOfCardEq hcard ⟨x, hx⟩, by simp⟩, fun ⟨j, hj⟩ => hj ▸ Subtype.prop _⟩

/-- **The nonempty polytopes are the affine images of simplices** (G. M. Ziegler, *Lectures on
Polytopes*, Theorem 2.15(1)). -/
theorem isPolytope_iff_image_simplex (hne : P.Nonempty) :
    IsPolytope P ↔ ∃ (N : ℕ) (f : (Fin (N + 1) → ℝ) →ᵃ[ℝ] E), P = f '' Simplex N := by
  refine ⟨fun hP => exists_eq_image_simplex hP hne, ?_⟩
  rintro ⟨N, f, rfl⟩
  exact isPolytope_image_affineMap (isPolytope_simplex N) f

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- **An affine image of a simplex of dimension at most `k` is the image of its `k`-skeleton**
(G. M. Ziegler, *Lectures on Polytopes*, Theorem 2.15(5)). -/
theorem image_skeleton_simplex (f : (Fin (N + 1) → ℝ) →ᵃ[ℝ] E)
    (hk : affineDim (f '' Simplex N) ≤ k) : f '' skeleton (Simplex N) k = f '' Simplex N := by
  classical
  refine (image_mono (skeleton_subset _ _)).antisymm fun x hx => ?_
  have hx' := hx
  rw [image_simplex, convexHull_eq_union] at hx'
  simp only [mem_iUnion, exists_prop] at hx'
  obtain ⟨t, ht, hti, hxt⟩ := hx'
  choose g hg using fun y : t => ht y.2
  dsimp only at hg
  let T : Finset (Fin (N + 1)) := Finset.univ.image g
  have hT : T.card ≤ k + 1 := by
    have h1 : t.card ≤ Module.finrank ℝ (vectorSpan ℝ (t : Set E)) + 1 := by
      have h := hti.card_le_finrank_succ
      rwa [Fintype.card_coe, Subtype.range_coe_subtype] at h
    have h2 : affineDim (t : Set E) ≤ affineDim (f '' Simplex N) := by
      refine affineDim_mono ?_
      rw [image_simplex]
      exact ht.trans (subset_convexHull ℝ _)
    have h3 : T.card ≤ t.card := by
      have h : T.card ≤ (Finset.univ : Finset t).card := Finset.card_image_le
      rwa [Finset.card_univ, Fintype.card_coe] at h
    rw [affineDim] at h2
    omega
  have h1 : (t : Set E) ⊆ f '' ((T.image fun j => (Pi.single j 1 : Fin (N + 1) → ℝ)) : Set _) := by
    intro y hy
    refine ⟨Pi.single (g ⟨y, hy⟩) 1, ?_, hg ⟨y, hy⟩⟩
    exact Finset.mem_coe.2
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have h2 := convexHull_mono (𝕜 := ℝ) h1 hxt
  rw [← AffineMap.image_convexHull] at h2
  obtain ⟨z, hz, rfl⟩ := h2
  have hzS : z ∈ Simplex N := convexHull_image_single_subset T hz
  refine ⟨z, (mem_skeleton_simplex_iff hzS).2
    (le_trans (Finset.card_le_card fun i hi => ?_) hT), rfl⟩
  by_contra hiT
  have h3 : convexHull ℝ ((T.image fun j => (Pi.single j 1 : Fin (N + 1) → ℝ)) :
      Set (Fin (N + 1) → ℝ)) ⊆ {z | z i = 0} := by
    refine convexHull_min ?_ fun a ha b hb s t _ _ _ => ?_
    · intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact Pi.single_eq_of_ne (fun h => hiT (by rwa [h])) _
    · change s * a i + t * b i = 0
      rw [show a i = 0 from ha, show b i = 0 from hb, mul_zero, mul_zero, add_zero]
  have h4 : z i = 0 := h3 hz
  simp [supp, h4] at hi

/-- **The nonempty polytopes in a space of dimension `d` are the affine images of the `d`-skeleta of
simplices** (G. M. Ziegler, *Lectures on Polytopes*, Theorem 2.15(5)). -/
theorem isPolytope_iff_image_skeleton (hne : P.Nonempty) {d : ℕ} (hd : Module.finrank ℝ E = d) :
    IsPolytope P ↔ ∃ (N : ℕ) (f : (Fin (N + 1) → ℝ) →ᵃ[ℝ] E), P = f '' skeleton (Simplex N) d := by
  rw [isPolytope_iff_image_simplex hne]
  refine exists_congr fun N => exists_congr fun f => ?_
  rw [image_skeleton_simplex f (hd ▸ Submodule.finrank_le _)]

omit [FiniteDimensional ℝ E] in
/-- **A set is a polytope if and only if it is the union of the simplices with vertices in some
finite set** (G. M. Ziegler, *Lectures on Polytopes*, Theorem 2.15(4)). -/
theorem isPolytope_iff_iUnion_simplices : IsPolytope P ↔ ∃ V : Finset E,
    P = ⋃ (t : Finset E) (_ : t ⊆ V) (_ : AffineIndependent ℝ ((↑) : t → E)),
      convexHull ℝ (t : Set E) := by
  refine exists_congr fun V => ?_
  rw [convexHull_eq_union]
  simp only [Finset.coe_subset]
  exact eq_comm

end FiniteDimensional

end TopComb.Polytopes
