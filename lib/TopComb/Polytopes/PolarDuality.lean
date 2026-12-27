module

public import TopComb.Polytopes.PolarPairing

/-!
# Polar polytopes

The polar of a polytope `P` with `0` in its interior and its faces, in the two usual settings:

* in the dual space: `StrongDual.oneSidedPolar P = {f | f x ≤ 1 for all x ∈ P}`, with the dual faces
  `StrongDual.dualFace P G = {f ∈ P° | f x = 1 for all x ∈ G}`; points of the dual space are the row
  vectors of the literature;
* in the same Euclidean space: `InnerProductSpace.oneSidedPolar P = {y | ⟪x, y⟫ ≤ 1 for all x ∈ P}`,
  with the dual faces `Convex.dualFace P° G = {y ∈ P° | ⟪x, y⟫ = 1 for all x ∈ G}`.

The results are those of `TopComb.Polytopes.PolarPairing` for the pairing of `E` with its dual space
and for the inner product. The main ones, stated in both settings (`StrongDual.…` and
`InnerProductSpace.…`), are

* `isPolytope_oneSidedPolar`: the polar is a polytope; `0` is an interior point of it;
* `oneSidedPolar_setOf_forall_le_one`: the polar of `{x | a x ≤ 1 for all a ∈ A}` is `conv A`;
* `dualFace_eq_convexHull`: dual faces in terms of the inequalities;
* `isFace_dualFace`, `dualFace_dualFace`, `dualFace_subset_dualFace_iff`, `dualFaceOrderIso`:
  **the face lattice of the polar is the opposite of the face lattice of `P`**.

For a polytope with the centroid of the vertices at `0` the isomorphism is also
`Convex.dualFaceOrderIso`. Here `0` is any interior point.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 2.3: Theorems 2.11 and 2.12,
  Corollaries 2.13 and 2.14.
-/

@[expose] public section

open Set Convex TopComb.Polytopes
open scoped RealInnerProductSpace

/-! ### The polar in the dual space -/

namespace StrongDual

section Def

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The dual face of a set `G ⊆ P` in the dual space: the functionals `f` with `f x ≤ 1` for all
`x ∈ P` and `f x = 1` for all `x ∈ G` (G. M. Ziegler, *Lectures on Polytopes*, Section 2.3). -/
def dualFace (P G : Set E) : Set (StrongDual ℝ E) := {f | f ∈ oneSidedPolar P ∧ ∀ x ∈ G, f x = 1}

variable {P G G' : Set E}

theorem mem_dualFace {f : StrongDual ℝ E} :
    f ∈ dualFace P G ↔ (∀ x ∈ P, f x ≤ 1) ∧ ∀ x ∈ G, f x = 1 :=
  and_congr_left fun _ => mem_oneSidedPolar

theorem dualFace_antitone (h : G ⊆ G') : dualFace P G' ⊆ dualFace P G :=
  fun _ hf => ⟨hf.1, fun x hx => hf.2 x (h hx)⟩

@[simp] theorem dualFace_empty : dualFace P ∅ = oneSidedPolar P := by
  ext f
  simp [mem_dualFace]

end Def

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P G G' : Set E}

theorem dualFace_eq_polarFace : dualFace P G = polarFace (topDualPairing ℝ E).flip P G := by
  ext f
  rw [mem_dualFace, mem_polarFace]
  rfl

theorem flip_oneSidedPolar_eq (K : Set (StrongDual ℝ E)) :
    (topDualPairing ℝ E).flip.flip.oneSidedPolar K = {x | ∀ f ∈ K, f x ≤ 1} := by
  ext x
  rw [LinearMap.mem_oneSidedPolar]
  rfl

/-- The dual face of a convex hull is given by the points that span it: for `P = conv V` and
`G = conv V'` it is `{f | f v ≤ 1 for v ∈ V, f v = 1 for v ∈ V'}` (G. M. Ziegler, *Lectures on
Polytopes*, Theorem 2.12). -/
theorem dualFace_convexHull {V V' : Set E} :
    dualFace (convexHull ℝ V) (convexHull ℝ V') =
      {f | (∀ v ∈ V, f v ≤ 1) ∧ ∀ v ∈ V', f v = 1} := by
  rw [dualFace_eq_polarFace, polarFace_convexHull]
  rfl

variable [FiniteDimensional ℝ E]

instance isPerfPair_flip_topDualPairing : (topDualPairing ℝ E).flip.IsPerfPair := by
  refine LinearMap.IsPerfPair.of_injective' (fun x y h => ?_) fun f g h => ?_
  · by_contra hxy
    obtain ⟨f, hf⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hxy
    exact hf (LinearMap.congr_fun h f)
  · exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun h x

/-- **The polar of a polytope with `0` in its interior is a polytope** (G. M. Ziegler, *Lectures on
Polytopes*, Section 2.3). -/
theorem isPolytope_oneSidedPolar (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    IsPolytope (oneSidedPolar P) := by
  rw [oneSidedPolar_eq_flip_topDualPairing]
  exact isPolytope_polar (topDualPairing ℝ E).flip hP h0

/-- The polar of a bounded set has `0` in its interior. -/
theorem zero_mem_interior_oneSidedPolar (hP : Bornology.IsBounded P) :
    0 ∈ interior (oneSidedPolar P) := by
  rw [oneSidedPolar_eq_flip_topDualPairing]
  exact zero_mem_interior_polar (topDualPairing ℝ E).flip hP

theorem isBounded_oneSidedPolar (h0 : 0 ∈ interior P) : Bornology.IsBounded (oneSidedPolar P) := by
  rw [oneSidedPolar_eq_flip_topDualPairing]
  exact isBounded_polar (topDualPairing ℝ E).flip h0

omit [FiniteDimensional ℝ E] in
/-- **A polytope that contains `0` is its double polar** (G. M. Ziegler, *Lectures on Polytopes*,
Theorem 2.11(v)), with the double polar written in `E`. -/
theorem setOf_forall_oneSidedPolar_le_one (hP : IsPolytope P) (h0 : 0 ∈ P) :
    {x | ∀ f ∈ oneSidedPolar P, f x ≤ 1} = P := by
  rw [bipolar_oneSidedPolar, insert_eq_of_mem h0, hP.convex.convexHull_eq,
    hP.isCompact.isClosed.closure_eq]

/-- **The polar of a polytope given by inequalities** (G. M. Ziegler, *Lectures on Polytopes*,
Theorem 2.11(vii)): if `{x | a x ≤ 1 for all a ∈ A}` is bounded, for a finite nonempty set `A` of
linear functionals, then its polar is the convex hull of `A`. -/
theorem oneSidedPolar_setOf_forall_le_one {A : Set (StrongDual ℝ E)} (hA : A.Finite)
    (hne : A.Nonempty) (hb : Bornology.IsBounded {x : E | ∀ a ∈ A, a x ≤ 1}) :
    oneSidedPolar {x : E | ∀ a ∈ A, a x ≤ 1} = convexHull ℝ A := by
  rw [oneSidedPolar_eq_flip_topDualPairing]
  exact polar_setOf_forall_le_one (topDualPairing ℝ E).flip hA hne hb

/-- `0` is an interior point of a polytope `P` if and only if `P` is given by finitely many
inequalities `a x ≤ 1` (G. M. Ziegler, *Lectures on Polytopes*, Section 2.3). -/
theorem zero_mem_interior_iff (hP : IsPolytope P) :
    0 ∈ interior P ↔
      ∃ A : Finset (StrongDual ℝ E), A.Nonempty ∧ P = {x | ∀ a ∈ A, a x ≤ 1} :=
  zero_mem_interior_iff_exists_finset (topDualPairing ℝ E).flip hP

/-- **The dual face is a face of the polar** (G. M. Ziegler, *Lectures on Polytopes*,
Corollary 2.13(i)). -/
theorem isFace_dualFace (hP : IsPolytope P) (h0 : 0 ∈ interior P) (hG : G ⊆ P) :
    IsFace (oneSidedPolar P) (dualFace P G) := by
  rw [dualFace_eq_polarFace, oneSidedPolar_eq_flip_topDualPairing]
  exact isFace_polarFace hP h0 hG

/-- **The dual face of the dual face is the given face** (G. M. Ziegler, *Lectures on Polytopes*,
Corollary 2.13(ii)), written in `E`. -/
theorem setOf_dualFace_eq_one (hP : IsPolytope P) (h0 : 0 ∈ interior P) (hG : IsFace P G) :
    {x ∈ P | ∀ f ∈ dualFace P G, f x = 1} = G := by
  have h := polarFace_polarFace (B := (topDualPairing ℝ E).flip) hP h0 hG
  rw [polarFace, polar_polar (topDualPairing ℝ E).flip hP (interior_subset h0),
    ← dualFace_eq_polarFace] at h
  exact h

/-- **Duality reverses inclusion** (G. M. Ziegler, *Lectures on Polytopes*, Corollary 2.13(iii)). -/
theorem dualFace_subset_dualFace_iff (hP : IsPolytope P) (h0 : 0 ∈ interior P) (hG : IsFace P G)
    (hG' : IsFace P G') : dualFace P G' ⊆ dualFace P G ↔ G ⊆ G' := by
  rw [dualFace_eq_polarFace, dualFace_eq_polarFace]
  exact polarFace_subset_polarFace_iff (B := (topDualPairing ℝ E).flip) hP h0 hG hG'

/-- **The face lattice of the polar polytope is the opposite of the face lattice of the polytope**
(G. M. Ziegler, *Lectures on Polytopes*, Corollary 2.14). The isomorphism maps a face to its dual
face, and its inverse maps `K` to `{x ∈ P | f x = 1 for all f ∈ K}`. -/
noncomputable def dualFaceOrderIso (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    FaceLattice P ≃o (FaceLattice (oneSidedPolar P))ᵒᵈ :=
  (polarFaceOrderIso (topDualPairing ℝ E).flip hP h0).trans
    (FaceLattice.congr (oneSidedPolar_eq_flip_topDualPairing P).symm).dual

@[simp] theorem coe_dualFaceOrderIso (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (G : FaceLattice P) :
    (OrderDual.ofDual (dualFaceOrderIso hP h0 G)).1 = dualFace P G.1 :=
  dualFace_eq_polarFace.symm

theorem coe_dualFaceOrderIso_symm (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (K : (FaceLattice (oneSidedPolar P))ᵒᵈ) :
    ((dualFaceOrderIso hP h0).symm K).1 = {x ∈ P | ∀ f ∈ (OrderDual.ofDual K).1, f x = 1} := by
  have h : ((dualFaceOrderIso hP h0).symm K).1 = polarFace (topDualPairing ℝ E).flip.flip
      ((topDualPairing ℝ E).flip.oneSidedPolar P) (OrderDual.ofDual K).1 := rfl
  rw [h, polarFace, polar_polar (topDualPairing ℝ E).flip hP (interior_subset h0)]
  rfl

/-- **The dual face in terms of the inequalities** (G. M. Ziegler, *Lectures on Polytopes*, Theorem
2.12): if `P = {x | a x ≤ 1 for all a ∈ A}` is bounded, with a finite nonempty set `A`, then the
dual face of a set `G ⊆ P` is the convex hull of the `a ∈ A` that are equal to one on `G`. -/
theorem dualFace_eq_convexHull {A : Set (StrongDual ℝ E)} (hA : A.Finite) (hne : A.Nonempty)
    (hb : Bornology.IsBounded {x : E | ∀ a ∈ A, a x ≤ 1}) (hG : G ⊆ {x : E | ∀ a ∈ A, a x ≤ 1}) :
    dualFace {x : E | ∀ a ∈ A, a x ≤ 1} G = convexHull ℝ {a ∈ A | ∀ x ∈ G, a x = 1} := by
  rw [dualFace_eq_polarFace]
  exact polarFace_eq_convexHull (B := (topDualPairing ℝ E).flip) hA hne hb hG

/-- The ranks of a face and of its dual face add up to `dim E + 1`. -/
theorem faceRank_add_faceRank_dualFace (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (hG : IsFace P G) : faceRank G + faceRank (dualFace P G) = Module.finrank ℝ E + 1 := by
  rw [dualFace_eq_polarFace]
  exact faceRank_add_faceRank_polarFace (B := (topDualPairing ℝ E).flip) hP h0 hG

/-- The dimensions of a proper nonempty face and of its dual face add up to `dim E - 1`. -/
theorem affineDim_add_affineDim_dualFace (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (hG : IsFace P G) (hne : G.Nonempty) (hGP : G ≠ P) :
    affineDim G + affineDim (dualFace P G) + 1 = Module.finrank ℝ E := by
  rw [dualFace_eq_polarFace]
  exact affineDim_add_affineDim_polarFace (B := (topDualPairing ℝ E).flip) hP h0 hG hne hGP

/-- A face is a facet if and only if its dual face is a vertex of the polar. -/
theorem dualFace_eq_singleton_iff (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (hE : 1 ≤ Module.finrank ℝ E) (hG : IsFace P G) :
    (∃ f ∈ (oneSidedPolar P).extremePoints ℝ, dualFace P G = {f}) ↔ IsFacet P G := by
  rw [dualFace_eq_polarFace, oneSidedPolar_eq_flip_topDualPairing]
  exact polarFace_eq_singleton_iff (B := (topDualPairing ℝ E).flip) hP h0 hE hG

/-- The dual face of a face is a facet of the polar if and only if the face is a vertex. -/
theorem isFacet_dualFace_iff (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (hE : 1 ≤ Module.finrank ℝ E) (hG : IsFace P G) :
    IsFacet (oneSidedPolar P) (dualFace P G) ↔ ∃ v ∈ P.extremePoints ℝ, G = {v} := by
  rw [dualFace_eq_polarFace, oneSidedPolar_eq_flip_topDualPairing]
  exact isFacet_polarFace_iff (B := (topDualPairing ℝ E).flip) hP h0 hE hG

/-- `P` is the set of solutions of the inequalities given by the vertices of the polar. -/
theorem eq_setOf_extremePoints_oneSidedPolar (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    P = {x | ∀ a ∈ (oneSidedPolar P).extremePoints ℝ, a x ≤ 1} := by
  rw [oneSidedPolar_eq_flip_topDualPairing]
  exact eq_setOf_extremePoints_polar (B := (topDualPairing ℝ E).flip) hP h0

/-- A facet `H` of `P` has exactly one inequality `a x ≤ 1` that holds on `P`, with equality on `H`;
here `a` is a vertex of the polar, and `H = {x ∈ P | a x = 1}`. -/
theorem existsUnique_facet_functional (hP : IsPolytope P) (h0 : 0 ∈ interior P) {H : Set E}
    (hH : IsFacet P H) :
    ∃ a ∈ (oneSidedPolar P).extremePoints ℝ, H = {x ∈ P | a x = 1} ∧
      ∀ b : StrongDual ℝ E, (∀ x ∈ P, b x ≤ 1) → (∀ x ∈ H, b x = 1) → b = a := by
  rw [oneSidedPolar_eq_flip_topDualPairing]
  exact existsUnique_facet_normal (B := (topDualPairing ℝ E).flip) hP h0 hH

end StrongDual

/-! ### The polar in a Euclidean space -/

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P G G' : Set E}

theorem dualFace_eq_polarFace :
    Convex.dualFace (oneSidedPolar P) G = polarFace (innerₗ E) P G := by
  rw [oneSidedPolar_eq_innerₗ]
  rfl

theorem flip_innerₗ : (innerₗ E).flip = innerₗ E := by
  ext x y
  exact real_inner_comm x y

variable [FiniteDimensional ℝ E]

instance isPerfPair_innerₗ : (innerₗ E).IsPerfPair := by
  have h : Function.Injective (innerₗ E) := fun x y h =>
    ext_inner_right ℝ fun z => LinearMap.congr_fun h z
  exact LinearMap.IsPerfPair.of_injective h (flip_innerₗ (E := E) ▸ h)

/-- **The polar of a polytope with `0` in its interior is a polytope**. For the centroid of the
vertices at `0` this is `Convex.isPolytope_oneSidedPolar`. -/
theorem isPolytope_oneSidedPolar (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    IsPolytope (oneSidedPolar P) := by
  rw [oneSidedPolar_eq_innerₗ]
  exact isPolytope_polar (innerₗ E) hP h0

/-- The polar of a bounded set has `0` in its interior. -/
theorem zero_mem_interior_oneSidedPolar (hP : Bornology.IsBounded P) :
    0 ∈ interior (oneSidedPolar P) := by
  rw [oneSidedPolar_eq_innerₗ]
  exact zero_mem_interior_polar (innerₗ E) hP

/-- **The polar of a polytope given by inequalities**: if `{x | ⟪x, a⟫ ≤ 1 for all a ∈ A}` is
bounded, for a finite nonempty set `A`, then its polar is the convex hull of `A`. -/
theorem oneSidedPolar_setOf_forall_le_one {A : Set E} (hA : A.Finite) (hne : A.Nonempty)
    (hb : Bornology.IsBounded {x : E | ∀ a ∈ A, ⟪x, a⟫ ≤ 1}) :
    oneSidedPolar {x : E | ∀ a ∈ A, ⟪x, a⟫ ≤ 1} = convexHull ℝ A := by
  rw [oneSidedPolar_eq_innerₗ]
  exact polar_setOf_forall_le_one (innerₗ E) hA hne hb

/-- `0` is an interior point of a polytope `P` if and only if `P` is given by finitely many
inequalities `⟪x, a⟫ ≤ 1`. -/
theorem zero_mem_interior_iff (hP : IsPolytope P) :
    0 ∈ interior P ↔ ∃ A : Finset E, A.Nonempty ∧ P = {x | ∀ a ∈ A, ⟪x, a⟫ ≤ 1} :=
  zero_mem_interior_iff_exists_finset (innerₗ E) hP

/-- The dual face is a face of the polar. -/
theorem isFace_dualFace (hP : IsPolytope P) (h0 : 0 ∈ interior P) (hG : G ⊆ P) :
    IsFace (oneSidedPolar P) (Convex.dualFace (oneSidedPolar P) G) := by
  rw [dualFace_eq_polarFace, oneSidedPolar_eq_innerₗ]
  exact isFace_polarFace (B := innerₗ E) hP h0 hG

/-- The dual face of the dual face is the given face. -/
theorem dualFace_dualFace (hP : IsPolytope P) (h0 : 0 ∈ interior P) (hG : IsFace P G) :
    Convex.dualFace P (Convex.dualFace (oneSidedPolar P) G) = G := by
  have h := polarFace_polarFace (B := innerₗ E) hP h0 hG
  rw [polarFace, polar_polar (innerₗ E) hP (interior_subset h0), flip_innerₗ,
    ← dualFace_eq_polarFace] at h
  exact h

/-- Duality reverses inclusion. -/
theorem dualFace_subset_dualFace_iff (hP : IsPolytope P) (h0 : 0 ∈ interior P) (hG : IsFace P G)
    (hG' : IsFace P G') :
    Convex.dualFace (oneSidedPolar P) G' ⊆ Convex.dualFace (oneSidedPolar P) G ↔ G ⊆ G' := by
  rw [dualFace_eq_polarFace, dualFace_eq_polarFace]
  exact polarFace_subset_polarFace_iff (B := innerₗ E) hP h0 hG hG'

/-- **The face lattice of the polar polytope is the opposite of the face lattice of the polytope**,
for a polytope in a Euclidean space with `0` in its interior. If the centroid of the vertices is
`0`, this is `Convex.dualFaceOrderIso`. -/
noncomputable def dualFaceOrderIso (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    FaceLattice P ≃o (FaceLattice (oneSidedPolar P))ᵒᵈ :=
  (polarFaceOrderIso (innerₗ E) hP h0).trans
    (FaceLattice.congr (oneSidedPolar_eq_innerₗ P).symm).dual

@[simp] theorem coe_dualFaceOrderIso (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (G : FaceLattice P) :
    (OrderDual.ofDual (dualFaceOrderIso hP h0 G)).1 = Convex.dualFace (oneSidedPolar P) G.1 := by
  rw [dualFace_eq_polarFace]
  rfl

theorem coe_dualFaceOrderIso_symm (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (K : (FaceLattice (oneSidedPolar P))ᵒᵈ) :
    ((dualFaceOrderIso hP h0).symm K).1 = Convex.dualFace P (OrderDual.ofDual K).1 := by
  have h : ((dualFaceOrderIso hP h0).symm K).1 = polarFace (innerₗ E).flip
      ((innerₗ E).oneSidedPolar P) (OrderDual.ofDual K).1 := rfl
  rw [h, polarFace, polar_polar (innerₗ E) hP (interior_subset h0), flip_innerₗ]
  rfl

/-- **The dual face in terms of the inequalities**: if `P = {x | ⟪x, a⟫ ≤ 1 for all a ∈ A}` is
bounded, with a finite nonempty set `A`, then the dual face of a set `G ⊆ P` is the convex hull of
the `a ∈ A` with `⟪x, a⟫ = 1` for all `x ∈ G`. -/
theorem dualFace_eq_convexHull {A : Set E} (hA : A.Finite) (hne : A.Nonempty)
    (hb : Bornology.IsBounded {x : E | ∀ a ∈ A, ⟪x, a⟫ ≤ 1})
    (hG : G ⊆ {x : E | ∀ a ∈ A, ⟪x, a⟫ ≤ 1}) :
    Convex.dualFace (oneSidedPolar {x : E | ∀ a ∈ A, ⟪x, a⟫ ≤ 1}) G =
      convexHull ℝ {a ∈ A | ∀ x ∈ G, ⟪x, a⟫ = 1} := by
  rw [dualFace_eq_polarFace]
  exact polarFace_eq_convexHull (B := innerₗ E) hA hne hb hG

/-- The ranks of a face and of its dual face add up to `dim E + 1`. -/
theorem faceRank_add_faceRank_dualFace (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (hG : IsFace P G) :
    faceRank G + faceRank (Convex.dualFace (oneSidedPolar P) G) = Module.finrank ℝ E + 1 := by
  rw [dualFace_eq_polarFace]
  exact faceRank_add_faceRank_polarFace (B := innerₗ E) hP h0 hG

/-- A face is a facet if and only if its dual face is a vertex of the polar. -/
theorem dualFace_eq_singleton_iff (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (hE : 1 ≤ Module.finrank ℝ E) (hG : IsFace P G) :
    (∃ y ∈ (oneSidedPolar P).extremePoints ℝ, Convex.dualFace (oneSidedPolar P) G = {y}) ↔
      IsFacet P G := by
  rw [dualFace_eq_polarFace, oneSidedPolar_eq_innerₗ]
  exact polarFace_eq_singleton_iff (B := innerₗ E) hP h0 hE hG

/-- The dual face of a face is a facet of the polar if and only if the face is a vertex. -/
theorem isFacet_dualFace_iff (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (hE : 1 ≤ Module.finrank ℝ E) (hG : IsFace P G) :
    IsFacet (oneSidedPolar P) (Convex.dualFace (oneSidedPolar P) G) ↔
      ∃ v ∈ P.extremePoints ℝ, G = {v} := by
  rw [dualFace_eq_polarFace, oneSidedPolar_eq_innerₗ]
  exact isFacet_polarFace_iff (B := innerₗ E) hP h0 hE hG

end InnerProductSpace
