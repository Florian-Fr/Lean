module

public import TopComb.Polytope.BoundaryCx
public import TopComb.Polytope.BoundaryComplex

/-!
# The two boundary complexes of a polytope

The library has two boundary complexes of a polytope: `boundaryCx p : Cx N`
(`Polytope/BoundaryCx.lean`, arXiv:1607.01003), whose faces are the nonempty sets of indices
`σ ⊆ [N + 1]` such that the points `p v`, `v ∈ σ`, maximize a nonzero continuous linear functional
on all points of `p`, and `boundaryComplex P` (`Polytope/BoundaryComplex.lean`, arXiv:1701.04955),
whose faces are the nonempty sets of vertices of the polytope `P` lying in a proper face of `P`.
For `P = hull p` with interior points they agree under `σ ↦ p '' σ`:

* `image_mem_boundaryComplex_iff`: `p '' σ` is a face of `boundaryComplex (hull p)` if and only
  if `σ` is a face of `boundaryCx p` all of whose points are vertices of `hull p`;
* `exists_image_eq_of_mem_boundaryComplex`: every face of `boundaryComplex (hull p)` is of the
  form `p '' σ`;
* `bijOn_image_boundaryCx`: if the points `p v` are distinct and all of them are vertices of
  `hull p` (points in convex position), `σ ↦ p '' σ` is a bijection from the faces of
  `boundaryCx p` onto the faces of `boundaryComplex (hull p)`.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb.Polytope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

/-- For a polytope `hull p` with interior points, the image `p '' σ` is a face of
`boundaryComplex (hull p)` if and only if `σ` is a face of `boundaryCx p` and the points `p v`,
`v ∈ σ`, are vertices of `hull p`. -/
theorem image_mem_boundaryComplex_iff [DecidableEq E] {p : Fin (N + 1) → E}
    (hint : (interior (hull p)).Nonempty) {σ : Finset (Fin (N + 1))} :
    σ.image p ∈ boundaryComplex (hull p) ↔
      σ ∈ (boundaryCx p).faces ∧ ∀ v ∈ σ, p v ∈ (hull p).extremePoints ℝ := by
  have hmem : ∀ v, p v ∈ hull p := fun v => subset_convexHull ℝ _ ⟨v, rfl⟩
  rw [mem_boundaryComplex, mem_boundaryCx, Finset.image_nonempty, Finset.coe_image]
  simp only [Set.image_subset_iff]
  constructor
  · rintro ⟨hne, hext, G, hG, hGP, hσG⟩
    refine ⟨⟨hne, ?_⟩, fun v hv => hext hv⟩
    obtain ⟨w₀, hw₀⟩ := hne
    obtain ⟨l, rfl⟩ := hG ⟨p w₀, hσG hw₀⟩
    refine ⟨l, ?_, fun v w hw => (hσG hw).2 (p v) (hmem v)⟩
    rintro rfl
    apply hGP
    ext x
    simp
  · rintro ⟨⟨hne, l, hl, h⟩, hext⟩
    refine ⟨hne, fun v hv => hext v hv, {x | x ∈ hull p ∧ ∀ y ∈ hull p, l y ≤ l x},
      fun _ => ⟨l, rfl⟩, ?_, fun w hw => ⟨hmem w, fun y hy => map_le_of_mem_hull
        (fun v => h v w hw) hy⟩⟩
    intro hGP
    obtain ⟨y, hy⟩ := hint
    have hyG : y ∈ {x | x ∈ hull p ∧ ∀ y ∈ hull p, l y ≤ l x} := by
      rw [hGP]
      exact interior_subset hy
    exact not_mem_interior_of_isMaxOn hl hyG.2 hy

/-- Every face of `boundaryComplex (hull p)` is the image of a set of indices. -/
theorem exists_image_eq_of_mem_boundaryComplex [DecidableEq E] {p : Fin (N + 1) → E}
    {τ : Finset E} (hτ : τ ∈ boundaryComplex (hull p)) :
    ∃ σ : Finset (Fin (N + 1)), σ.image p = τ := by
  classical
  refine ⟨Finset.univ.filter fun v => p v ∈ τ, ?_⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hv
  · intro hx
    obtain ⟨v, rfl⟩ := extremePoints_convexHull_subset ((mem_boundaryComplex.mp hτ).2.1 hx)
    exact ⟨v, hx, rfl⟩

/-- **The two boundary complexes agree**: if the points `p v` are distinct vertices of the
polytope `hull p` and `hull p` has interior points, then `σ ↦ p '' σ` maps the faces of
`boundaryCx p` bijectively onto the faces of `boundaryComplex (hull p)`. -/
theorem bijOn_image_boundaryCx [DecidableEq E] {p : Fin (N + 1) → E}
    (hp : Function.Injective p) (hext : ∀ v, p v ∈ (hull p).extremePoints ℝ)
    (hint : (interior (hull p)).Nonempty) :
    Set.BijOn (Finset.image p) (boundaryCx p).faces (boundaryComplex (hull p)).faces := by
  refine ⟨fun σ hσ => (image_mem_boundaryComplex_iff hint).mpr ⟨hσ, fun v _ => hext v⟩,
    fun σ _ σ' _ h => Finset.image_injective hp h, fun τ hτ => ?_⟩
  obtain ⟨σ, rfl⟩ := exists_image_eq_of_mem_boundaryComplex hτ
  exact ⟨σ, ((image_mem_boundaryComplex_iff hint).mp hτ).1, rfl⟩

end TopComb.Polytope
