module

public import TopComb.Polytope.Skeleton

@[expose] public section

/-!
# Products of polytopes

The product `P ×ˢ Q` of polytopes is a polytope (`isPolytope_prod`); products of faces are faces
(`isFace_prod`); the minimal face of `(x, y)` is the product of the minimal faces of `x` and `y`
(`minimalFace_prod`), and dimensions add (`affineDim_prod`). Hence `(x, y)` lies in the
`m`-skeleton of `P ×ˢ Q` if and only if the dimensions of the minimal faces of `x` and `y` add
up to at most `m` (`mem_skeleton_prod_iff`). Products `P × Δˢ` are used for the inhomogeneous
skeleta of M. G. Dobbins, F. Frick, *Barycenters of points in polytope skeleta*
(arXiv:1809.01613, Theorem 2.3).
-/

noncomputable section

open Set

namespace TopComb.Polytope

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] {P : Set E} {Q : Set E'}

/-- The product of two polytopes is a polytope. -/
theorem isPolytope_prod (hP : Convex.IsPolytope P) (hQ : Convex.IsPolytope Q) :
    Convex.IsPolytope (P ×ˢ Q) := by
  classical
  obtain ⟨S, rfl⟩ := hP
  obtain ⟨T, rfl⟩ := hQ
  exact ⟨S ×ˢ T, by rw [Finset.coe_product, convexHull_prod]⟩

/-- The product of faces is a face of the product, exposed by the sum of the exposing
functionals. -/
theorem isFace_prod {F : Set E} {G : Set E'} (hF : Convex.IsFace P F) (hG : Convex.IsFace Q G) :
    Convex.IsFace (P ×ˢ Q) (F ×ˢ G) := by
  rintro ⟨⟨x, y⟩, hx, hy⟩
  obtain ⟨l, rfl⟩ := hF ⟨x, hx⟩
  obtain ⟨l', rfl⟩ := hG ⟨y, hy⟩
  refine ⟨l.coprod l', ?_⟩
  ext ⟨a, b⟩
  simp only [mem_prod, mem_ofPred_eq, ContinuousLinearMap.coprod_apply, Prod.forall]
  constructor
  · rintro ⟨⟨ha, hla⟩, hb, hlb⟩
    exact ⟨⟨ha, hb⟩, fun u v huv => add_le_add (hla u huv.1) (hlb v huv.2)⟩
  · rintro ⟨⟨ha, hb⟩, h⟩
    exact ⟨⟨ha, fun u hu => by simpa using h u b ⟨hu, hb⟩⟩,
      ⟨hb, fun v hv => by simpa using h a v ⟨ha, hv⟩⟩⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- The dimension of a product of nonempty sets is the sum of the dimensions. -/
theorem affineDim_prod {F : Set E} {G : Set E'} (hF : F.Nonempty) (hG : G.Nonempty) :
    Convex.affineDim (F ×ˢ G) = Convex.affineDim F + Convex.affineDim G := by
  rw [Convex.affineDim_def, Convex.affineDim_def, Convex.affineDim_def,
    vectorSpan_prod_eq hF hG, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]

/-- The minimal face of `(x, y)` in `P ×ˢ Q` is the product of the minimal faces. -/
theorem minimalFace_prod (hP : Convex.IsPolytope P) (hQ : Convex.IsPolytope Q) {x : E} {y : E'}
    (hx : x ∈ P) (hy : y ∈ Q) :
    Convex.minimalFace (P ×ˢ Q : Set (E × E')) (x, y) =
      Convex.minimalFace P x ×ˢ Convex.minimalFace Q y := by
  have hPQ : Convex.IsPolytope (P ×ˢ Q : Set (E × E')) := isPolytope_prod hP hQ
  have hF := isFace_prod (Convex.isFace_minimalFace hP hx) (Convex.isFace_minimalFace hQ hy)
  have hxy : ((x, y) : E × E') ∈ P ×ˢ Q := mk_mem_prod hx hy
  refine ((Convex.eq_minimalFace_iff_mem_intrinsicInterior hPQ hF hxy).2 ?_).symm
  rw [intrinsicInterior_prod_eq]
  exact ⟨Convex.mem_intrinsicInterior_minimalFace hP hx,
    Convex.mem_intrinsicInterior_minimalFace hQ hy⟩

/-- A point of `P ×ˢ Q` lies in the `m`-skeleton if and only if the dimensions of the minimal faces
of its coordinates add up to at most `m`. -/
theorem mem_skeleton_prod_iff (hP : Convex.IsPolytope P) (hQ : Convex.IsPolytope Q) {x : E}
    {y : E'} (hx : x ∈ P) (hy : y ∈ Q) {m : ℕ} :
    ((x, y) : E × E') ∈ skeleton (P ×ˢ Q : Set (E × E')) m ↔
      Convex.affineDim (Convex.minimalFace P x) + Convex.affineDim (Convex.minimalFace Q y) ≤
        m := by
  have hPQ : Convex.IsPolytope (P ×ˢ Q : Set (E × E')) := isPolytope_prod hP hQ
  rw [mem_skeleton_iff (E := E × E') hPQ (mk_mem_prod hx hy), minimalFace_prod hP hQ hx hy,
    affineDim_prod (Convex.minimalFace_nonempty P x) (Convex.minimalFace_nonempty Q y)]

end TopComb.Polytope
