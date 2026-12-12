module

public import PaperLib.Analysis.PolyhedralBanach.FacePoly
public import TauCeti.Analysis.Convex.Polyhedron.Pi.Basic
public import TauCeti.Analysis.Convex.Exposed
public import TopComb.PLMfd.Polyhedron

@[expose] public section

/-!
# Skeleta of polytopes

A polytope is a convex hull of finitely many points (`Convex.IsPolytope`) in a real normed space
`E`; its faces are its exposed subsets (`Convex.IsFace`, which includes `∅` and the polytope
itself), and the dimension of a set is the dimension of its affine span (`Convex.affineDim`).
The face theory is the vendored part of PaperLib (`PaperLib.Analysis.PolyhedralBanach`).

* `skeleton P k`: the `k`-skeleton `P^{(k)}`, the union of the nonempty faces of `P` of
  dimension at most `k`;
* its basic properties: `skeleton_subset`, `skeleton_mono`, `skeleton_eq_self`,
  `isClosed_skeleton`; membership through the minimal face (`mem_skeleton_iff`); skeleta of faces
  (`skeleton_subset_of_isFace`); invariance under affine equivalences (`image_skeleton`);
* `intrinsicFrontier_eq_sUnion`: the relative frontier of a polytope is the union of its proper
  nonempty faces;
* convex polyhedra (finite intersections of closed half-spaces, `TauCeti.IsConvexPolyhedron`):
  tuples with all coordinates in a polyhedron (`isConvexPolyhedron_setOf_forall_mem`) and
  preimages of points under continuous linear maps (`isConvexPolyhedron_preimage_singleton`);
* `isConvexCell_and_nonempty_iff`: the nonempty cells `IsConvexCell` of `PLMfd/Polyhedron.lean`
  are the compact convex polyhedra `Convex.IsCompactPolyhedron`, which by Minkowski–Weyl
  (`Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope`) are the nonempty polytopes.
-/

noncomputable section

open Set

namespace TopComb.Polytope

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `k`-skeleton `P^{(k)}` of `P`: the union of its nonempty faces of dimension at most
`k`. -/
def skeleton (P : Set E) (k : ℕ) : Set E :=
  ⋃₀ {F | Convex.IsFace P F ∧ F.Nonempty ∧ Convex.affineDim F ≤ k}

theorem mem_skeleton {P : Set E} {k : ℕ} {x : E} :
    x ∈ skeleton P k ↔
      ∃ F, Convex.IsFace P F ∧ F.Nonempty ∧ Convex.affineDim F ≤ k ∧ x ∈ F := by
  simp only [skeleton, mem_sUnion, mem_ofPred_eq, and_assoc]

theorem skeleton_subset (P : Set E) (k : ℕ) : skeleton P k ⊆ P := by
  intro x hx
  obtain ⟨F, hF, -, -, hxF⟩ := mem_skeleton.1 hx
  exact hF.subset hxF

theorem skeleton_mono (P : Set E) {k l : ℕ} (h : k ≤ l) : skeleton P k ⊆ skeleton P l := by
  intro x hx
  obtain ⟨F, hF, hne, hdim, hxF⟩ := mem_skeleton.1 hx
  exact mem_skeleton.2 ⟨F, hF, hne, hdim.trans h, hxF⟩

/-- A nonempty face of dimension at most `k` lies in the `k`-skeleton. -/
theorem subset_skeleton {P F : Set E} {k : ℕ} (hF : Convex.IsFace P F) (hne : F.Nonempty)
    (hdim : Convex.affineDim F ≤ k) : F ⊆ skeleton P k :=
  fun _ hx => mem_skeleton.2 ⟨F, hF, hne, hdim, hx⟩

theorem skeleton_eq_self {P : Set E} {k : ℕ} (hne : P.Nonempty)
    (h : Convex.affineDim P ≤ k) : skeleton P k = P :=
  (skeleton_subset P k).antisymm (subset_skeleton (Convex.isFace_self P) hne h)

/-- The skeleta of the empty set are empty. -/
@[simp] theorem skeleton_empty (k : ℕ) : skeleton (∅ : Set E) k = ∅ :=
  subset_empty_iff.1 (skeleton_subset _ k)

theorem isClosed_skeleton {P : Set E} (hP : Convex.IsPolytope P) (k : ℕ) :
    IsClosed (skeleton P k) := by
  refine Finite.isClosed_sUnion (hP.finite_faces.subset fun F hF => hF.1) fun F hF => ?_
  exact (hF.1.isCompact hP.isCompact).isClosed

end Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Set E} {k : ℕ}

/-- A point of a polytope lies in the `k`-skeleton if and only if its minimal face has dimension
at most `k`. -/
theorem mem_skeleton_iff (hP : Convex.IsPolytope P) {x : E} (hx : x ∈ P) :
    x ∈ skeleton P k ↔ Convex.affineDim (Convex.minimalFace P x) ≤ k := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨F, hF, -, hdim, hxF⟩ := mem_skeleton.1 h
    exact (Convex.affineDim_mono (Convex.minimalFace_subset hF hxF)).trans hdim
  · exact mem_skeleton.2 ⟨_, Convex.isFace_minimalFace hP hx, Convex.minimalFace_nonempty P x,
      h, Convex.mem_minimalFace P x⟩

/-- The skeleta of a face lie in the skeleta of the polytope. -/
theorem skeleton_subset_of_isFace (hP : Convex.IsPolytope P) {F : Set E}
    (hF : Convex.IsFace P F) : skeleton F k ⊆ skeleton P k := by
  intro x hx
  obtain ⟨G, hG, hne, hdim, hxG⟩ := mem_skeleton.1 hx
  exact mem_skeleton.2 ⟨G, Convex.IsFace.trans hP hF hG, hne, hdim, hxG⟩

/-- Affine equivalences map skeleta to skeleta. -/
theorem image_skeleton {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] (e : E ≃ᵃ[ℝ] E') (P : Set E) (k : ℕ) :
    e '' skeleton P k = skeleton (e '' P) k := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨F, hF, hne, hdim, hxF⟩ := mem_skeleton.1 hx
    exact mem_skeleton.2 ⟨e '' F, hF.image_affineEquiv e, hne.image e,
      by rwa [Convex.affineDim_image_affineEquiv], mem_image_of_mem e hxF⟩
  · intro hy
    obtain ⟨G, hG, hne, hdim, hyG⟩ := mem_skeleton.1 hy
    have hG' := hG.image_affineEquiv e.symm
    rw [← image_comp, show (e.symm ∘ e : E → E) = id from funext e.symm_apply_apply,
      image_id] at hG'
    refine ⟨e.symm y, mem_skeleton.2 ⟨e.symm '' G, hG', hne.image _, ?_,
      mem_image_of_mem _ hyG⟩, e.apply_symm_apply y⟩
    rwa [Convex.affineDim_image_affineEquiv]

/-- The relative frontier of a polytope is the union of its proper nonempty faces. -/
theorem intrinsicFrontier_eq_sUnion (hP : Convex.IsPolytope P) :
    intrinsicFrontier ℝ P = ⋃₀ {F | Convex.IsFace P F ∧ F.Nonempty ∧ F ≠ P} := by
  rw [← closure_sdiff_intrinsicInterior, hP.isCompact.isClosed.closure_eq]
  ext x
  simp only [mem_sdiff, mem_sUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hxi⟩
    refine ⟨Convex.minimalFace P x, ⟨Convex.isFace_minimalFace hP hx,
      Convex.minimalFace_nonempty P x, fun h => hxi ?_⟩, Convex.mem_minimalFace P x⟩
    simpa [h] using Convex.mem_intrinsicInterior_minimalFace hP hx
  · rintro ⟨F, ⟨hF, -, hFP⟩, hxF⟩
    exact ⟨hF.subset hxF, fun hxi => hFP (IsExposed.eq_of_mem_intrinsicInterior hF hxF hxi)⟩

/-! ### Convex polyhedra -/

omit [FiniteDimensional ℝ E] in
/-- The tuples with all coordinates in a convex polyhedron form a convex polyhedron. -/
theorem isConvexPolyhedron_setOf_forall_mem {ι : Type*} [Finite ι] {S : Set E}
    (hS : TauCeti.IsConvexPolyhedron S) :
    TauCeti.IsConvexPolyhedron {x : ι → E | ∀ i, x i ∈ S} := by
  obtain ⟨r, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.1 hS
  convert TauCeti.isConvexPolyhedron_setOf_forall
    (fun q : ι × Fin r => (g q.2).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E) q.1).toContinuousAffineMap)
    using 1
  ext x
  simp [Prod.forall]

/-- The preimage of a point under a continuous linear map into a finite-dimensional space is a
convex polyhedron. -/
theorem isConvexPolyhedron_preimage_singleton {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (L : V →L[ℝ] E) (c : E) :
    TauCeti.IsConvexPolyhedron (L ⁻¹' {c}) := by
  let b := Module.finBasis ℝ E
  let e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    LinearMap.toContinuousLinearMap b.equivFun.toLinearMap
  have hbox := TauCeti.isConvexPolyhedron_pi_Icc (e c) (e c)
  have hc : (Set.pi univ fun i => Icc (e c i) (e c i)) = {e c} := by
    ext y
    simp [funext_iff]
  rw [hc] at hbox
  have h := hbox.preimage (e.comp L).toContinuousAffineMap
  convert h using 1
  ext v
  have hinj : Function.Injective e := b.equivFun.injective
  simp [hinj.eq_iff]

omit [FiniteDimensional ℝ E] in
/-- The nonempty cells of `PLMfd/Polyhedron.lean` are the compact convex polyhedra. -/
theorem isConvexCell_and_nonempty_iff :
    IsConvexCell P ∧ P.Nonempty ↔ Convex.IsCompactPolyhedron P :=
  ⟨fun ⟨⟨h, hc⟩, hne⟩ => ⟨hne, hc, h⟩, fun ⟨hne, hc, h⟩ => ⟨⟨h, hc⟩, hne⟩⟩

end TopComb.Polytope
