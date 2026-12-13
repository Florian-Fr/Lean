module

public import ColorfulKomiya.Defs

/-!
# Komiya's theorem and the polytopal Sperner–Shapley theorem (Section 2)

* `theorem_2_1` (Komiya's theorem) and `theorem_2_1_isOpen` (the remark after its proof: the same
  for sets open in `P`): the case of one color of the colorful polytopal KKMS theorem
  `TopComb.Polytope.colorful_komiya` (resp. `colorful_komiya_isOpen`) with target `y_P`.
* `theorem_2_2` (the polytopal Sperner–Shapley theorem):
  `TopComb.Polytope.exists_mem_convexHull_image` for the map `v ↦ y_{f(v)}`.
-/

@[expose] public section

open Set Geometry TopComb.Polytope

namespace ColorfulKomiya

variable {k : ℕ} {P : Set (E k)}

/-- The faces of one color: a family `σ` of faces indexed by colors, as a finite set of faces. -/
theorem image_range_eq {m : ℕ} (σ : Fin (m + 1) → Face P) (y : Face P → E k) :
    y '' ((Finset.univ.image σ : Finset (Face P)) : Set (Face P)) = range fun i => y (σ i) := by
  classical
  rw [Finset.coe_image, Finset.coe_univ, image_univ, ← range_comp]
  rfl

theorem nonempty_biInter_of_iInter {m : ℕ} (σ : Fin (m + 1) → Face P) (A : Face P → Set (E k))
    (h : (⋂ i, A (σ i)).Nonempty) :
    (⋂ τ ∈ (Finset.univ.image σ : Finset (Face P)), A τ).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := h
  refine ⟨x, mem_iInter₂.2 fun τ hτ => ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hτ
  exact mem_iInter.1 hx i

/-- **Theorem 2.1** of arXiv:1710.07722 (Komiya's theorem). Let `P` be a polytope; for every
nonempty face `σ` of `P` let `y σ ∈ σ` and let `A σ ⊆ P` be closed. If
`σ ⊆ ⋃_{τ ⊆ σ} A τ` for every face `σ`, then there are faces `σ₁, …, σₘ` (a finite set `S`)
with `y_P ∈ conv {y σ₁, …, y σₘ}` and `A σ₁ ∩ ⋯ ∩ A σₘ ≠ ∅`. -/
theorem theorem_2_1 (hP : Convex.IsPolytope P) (hne : P.Nonempty) (y : Face P → E k)
    (hy : ∀ σ, y σ ∈ σ.1) (A : Face P → Set (E k)) (hA : ∀ σ, IsClosed (A σ) ∧ A σ ⊆ P)
    (hcov : ∀ σ : Face P, σ.1 ⊆ ⋃ (τ : Face P) (_ : τ.1 ⊆ σ.1), A τ) :
    ∃ S : Finset (Face P), y (NonemptyFace.top hne) ∈ convexHull ℝ (y '' (S : Set (Face P))) ∧
      (⋂ σ ∈ S, A σ).Nonempty := by
  classical
  obtain ⟨σ, h1, h2⟩ := colorful_komiya hP le_rfl (fun _ => y) (fun _ => hy) (fun _ => A)
    (fun _ σ => (hA σ).1) (fun _ => hcov) (hy (NonemptyFace.top hne))
  exact ⟨Finset.univ.image σ, by rwa [image_range_eq], nonempty_biInter_of_iInter σ A h2⟩

/-- **Theorem 2.1** of arXiv:1710.07722 for open sets (the remark after its proof): the
statement of `theorem_2_1` for sets `A σ ⊆ P` that are open in `P`. -/
theorem theorem_2_1_isOpen (hP : Convex.IsPolytope P) (hne : P.Nonempty) (y : Face P → E k)
    (hy : ∀ σ, y σ ∈ σ.1) (A : Face P → Set (E k))
    (hA : ∀ σ, IsOpen (((↑) : P → E k) ⁻¹' A σ) ∧ A σ ⊆ P)
    (hcov : ∀ σ : Face P, σ.1 ⊆ ⋃ (τ : Face P) (_ : τ.1 ⊆ σ.1), A τ) :
    ∃ S : Finset (Face P), y (NonemptyFace.top hne) ∈ convexHull ℝ (y '' (S : Set (Face P))) ∧
      (⋂ σ ∈ S, A σ).Nonempty := by
  classical
  obtain ⟨σ, h1, h2⟩ := colorful_komiya_isOpen hP le_rfl (fun _ => y) (fun _ => hy) (fun _ => A)
    (fun _ σ => (hA σ).1) (fun _ => hcov) (hy (NonemptyFace.top hne))
  exact ⟨Finset.univ.image σ, by rwa [image_range_eq], nonempty_biInter_of_iInter σ A h2⟩

/-- **Theorem 2.2** of arXiv:1710.07722 (the polytopal Sperner–Shapley theorem). Let `T` be a
triangulation of a polytope `P ⊆ ℝ^k` and `f` a Sperner–Shapley labeling of `T`: it sends every
vertex `v` of `T` to a nonempty face of `P` contained in the minimal face `supp(v)` of `P`
containing `v`. For every nonempty face `σ` of `P` choose `y σ ∈ σ`. Then there is a face `τ` of
`T` with `y_P ∈ conv {y (f v) | v vertex of τ}`. -/
theorem theorem_2_2 (hP : Convex.IsPolytope P) (hne : P.Nonempty) {T : SimplicialComplex ℝ (E k)}
    (hT : TopComb.Triangulates T P) (f : E k → Face P)
    (hf : ∀ v ∈ T.vertices, (f v).1 ⊆ Convex.minimalFace P v) (y : Face P → E k)
    (hy : ∀ σ, y σ ∈ σ.1) :
    ∃ τ ∈ T.faces, y (NonemptyFace.top hne) ∈
      convexHull ℝ ((fun v => y (f v)) '' (τ : Set (E k))) :=
  exists_mem_convexHull_image hP hT (fun _ ht v hv => hf v (T.down_closed ht
    (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)) (hy (f v)))
    (hy (NonemptyFace.top hne))

end ColorfulKomiya
