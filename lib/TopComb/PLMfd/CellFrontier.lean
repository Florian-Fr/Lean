module

public import TopComb.PLMfd.Sphere
public import TopComb.PLMfd.Collapse
public import TauCeti.Analysis.Convex.SimplicialComplex.Cone

@[expose] public section

/-!
# The intrinsic frontier of a cell; cells are collapsible

## Main results

* `TopComb.IsConvexCell.exists_chart`: an affine chart of a nonempty cell `P` of dimension `m`, onto a
  full-dimensional cell `Q ⊆ ℝ^m`. The chart carries `frontier Q` onto the intrinsic frontier
  of `P`.
* `TopComb.IsConvexCell.isPLSphere_intrinsicFrontier`: **the intrinsic frontier of an `(n+1)`-cell is a
  PL `n`-sphere.**
* `TopComb.IsConvexCell.isCompactPolyhedron_intrinsicFrontier`: it is a compact polyhedron.
* `TopComb.Collapsible.cone`: a geometric cone over a finite complex is collapsible.
* `TopComb.IsConvexCell.exists_collapsible_triangulation`: **every nonempty cell has a collapsible
  triangulation** (a cone over a triangulation of its intrinsic frontier), so cells are
  polyhedrally collapsible (`TopComb.IsConvexCell.polyCollapsible`).

## Main definitions

* `TopComb.PolyCollapses X Y`: polyhedral collapse `X ↘ Y`. Some triangulation of `X` collapses
  simplicially to a subcomplex triangulating `Y`.
* `TopComb.PolyCollapsible X`: `X ↘` a point.
-/

noncomputable section

open Set Geometry TauCeti TopComb

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Charts of cells -/

/-- An affine chart of a nonempty cell onto a full-dimensional cell of `ℝ^m`. The chart carries
the frontier of the model onto the intrinsic frontier of the cell. -/
theorem IsConvexCell.exists_chart {P : Set E} (hP : IsConvexCell P) (hne : P.Nonempty) {m : ℕ}
    (hm : Module.finrank ℝ (vectorSpan ℝ P) = m) :
    ∃ (ch : (Fin m → ℝ) →ᴬ[ℝ] E) (Q : Set (Fin m → ℝ)), IsConvexCell Q ∧ (interior Q).Nonempty ∧
      Function.Injective ch ∧ ch '' Q = P ∧ ch '' frontier Q = intrinsicFrontier ℝ P := by
  subst hm
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨ch, pr, hπι, hPι, hιspan⟩ := exists_affineChart hp₀
  set Q := ch ⁻¹' P
  have hQP : pr '' P = Q := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨s, rfl⟩ := hPι hx
      simpa [Q, hπι] using hx
    · intro ht
      exact ⟨ch t, ht, hπι t⟩
  have hQ : IsConvexCell Q := ⟨hP.1.preimage ch, hQP ▸ hP.2.image pr.continuous⟩
  have hint : (interior Q).Nonempty := by
    rw [hQ.1.convex.interior_nonempty_iff_affineSpan_eq_top]
    have hspan : affineSpan ℝ (pr '' P) = (affineSpan ℝ P).map pr.toAffineMap :=
      (AffineSubspace.map_span pr.toAffineMap P).symm
    rw [← hQP, eq_top_iff]
    intro t _
    have hmem : ch t ∈ affineSpan ℝ P := hιspan t
    have := AffineSubspace.mem_map.2 ⟨ch t, hmem, hπι t⟩
    rwa [← hspan] at this
  have hinj : Function.Injective ch := Function.LeftInverse.injective hπι
  -- the chart is a homeomorphism onto the affine span
  have hrange : ∀ y ∈ affineSpan ℝ P, ∃ t, ch t = y := by
    intro y hy
    have hle : affineSpan ℝ P ≤ (⊤ : AffineSubspace ℝ (Fin _ → ℝ)).map ch.toAffineMap := by
      refine affineSpan_le.2 fun x hx => ?_
      obtain ⟨t, rfl⟩ := hPι hx
      exact AffineSubspace.mem_map.2 ⟨t, AffineSubspace.mem_top _ _ _, rfl⟩
    obtain ⟨t, -, ht⟩ := AffineSubspace.mem_map.1 (hle hy)
    exact ⟨t, ht⟩
  let e : (Fin (Module.finrank ℝ (vectorSpan ℝ P)) → ℝ) ≃ₜ affineSpan ℝ P :=
    { toFun := fun t => ⟨ch t, hιspan t⟩
      invFun := fun y => pr y
      left_inv := fun t => hπι t
      right_inv := fun y => by
        obtain ⟨t, ht⟩ := hrange y y.2
        apply Subtype.ext
        change ch (pr y) = y
        rw [← ht, hπι]
      continuous_toFun := ch.continuous.subtype_mk _
      continuous_invFun := pr.continuous.comp continuous_subtype_val }
  refine ⟨ch, Q, hQ, hint, hinj, image_preimage_eq_of_subset hPι, ?_⟩
  have hfr : frontier (((↑) : affineSpan ℝ P → E) ⁻¹' P) = e '' frontier Q := by
    have h1 : (((↑) : affineSpan ℝ P → E) ⁻¹' P) = e '' Q := (e.image_preimage _).symm
    rw [h1, e.image_frontier]
  change _ = ((↑) : affineSpan ℝ P → E) '' frontier (((↑) : affineSpan ℝ P → E) ⁻¹' P)
  rw [hfr, image_image]
  rfl

/-- **The intrinsic frontier of an `(n+1)`-cell is a PL `n`-sphere.** -/
theorem IsConvexCell.isPLSphere_intrinsicFrontier {P : Set E} (hP : IsConvexCell P) {n : ℕ}
    (hn : Module.finrank ℝ (vectorSpan ℝ P) = n + 1) : IsPLSphere n (intrinsicFrontier ℝ P) := by
  have hne : P.Nonempty := by
    rcases P.eq_empty_or_nonempty with rfl | h
    · rw [vectorSpan_empty, finrank_bot] at hn
      exact absurd hn (Nat.succ_ne_zero n).symm
    · exact h
  obtain ⟨ch, Q, hQ, ⟨c, hc⟩, hinj, -, hfr⟩ := hP.exists_chart hne hn
  obtain ⟨e₁⟩ := isPLSphere_frontier_of_mem_interior hQ hc
  have hQf : IsCompactPolyhedron (frontier Q) :=
    e₁.isCompactPolyhedron (isCompactPolyhedron_frontier_unitCube _)
  exact ⟨e₁.trans (PLEquiv.ofInjOn' hQf (isPLOn_continuousAffineMap ch _) hinj.injOn hfr)⟩

/-- The intrinsic frontier of a cell is a compact polyhedron. -/
theorem IsConvexCell.isCompactPolyhedron_intrinsicFrontier {P : Set E} (hP : IsConvexCell P) :
    IsCompactPolyhedron (intrinsicFrontier ℝ P) := by
  rcases Nat.eq_zero_or_eq_succ_pred (Module.finrank ℝ (vectorSpan ℝ P)) with h0 | hn
  · rcases P.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [intrinsicFrontier_empty]
      exact isCompactPolyhedron_empty
    · have hP1 : P = {x} := by
        refine eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => ?_⟩
        have hle := Submodule.finrank_eq_zero.1 h0
        have hmem : y -ᵥ x ∈ vectorSpan ℝ P := vsub_mem_vectorSpan ℝ hy hx
        rw [hle, Submodule.mem_bot] at hmem
        exact (vsub_eq_zero_iff_eq.1 hmem)
      rw [hP1, intrinsicFrontier_singleton]
      exact isCompactPolyhedron_empty
  · obtain ⟨e⟩ := hP.isPLSphere_intrinsicFrontier hn
    exact e.isCompactPolyhedron (isCompactPolyhedron_frontier_unitCube _)

/-! ### Collapsible cones and cells -/

section Collapse

variable [DecidableEq E]

omit [FiniteDimensional ℝ E] in
/-- The vertex scheme of a geometric cone is a cone at its apex. -/
theorem isCone_cone_toPreAbstractSimplicialComplex {K : SimplicialComplex ℝ E} {p : E}
    (h : K.IsConeApex p) :
    ((K.cone p h).toPreAbstractSimplicialComplex).IsCone p where
  apex_mem := by
    change ({p} : Finset E) ∈ (K.cone p h).faces
    rw [SimplicialComplex.mem_cone_faces]
    exact ⟨Finset.singleton_nonempty _, .inl (Finset.erase_singleton p)⟩
  insert_mem := fun σ hσ => by
    change σ ∈ (K.cone p h).faces at hσ
    change insert p σ ∈ (K.cone p h).faces
    rw [SimplicialComplex.mem_cone_faces] at hσ ⊢
    exact ⟨Finset.insert_nonempty _ _, by rw [Finset.erase_insert_eq_erase]; exact hσ.2⟩

omit [FiniteDimensional ℝ E] in
/-- **A geometric cone over a finite complex is collapsible.** -/
theorem Collapsible.cone {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {p : E}
    (h : K.IsConeApex p) : Collapsible (K.cone p h) :=
  (isCone_cone_toPreAbstractSimplicialComplex h).collapsible
    ((SimplicialComplex.finite_faces_cone_iff h).2 hK)

/-- **Every nonempty cell has a finite collapsible triangulation**: the cone from a point of its
intrinsic interior over a triangulation of its intrinsic frontier. -/
theorem IsConvexCell.exists_collapsible_triangulation {P : Set E} (hP : IsConvexCell P) (hne : P.Nonempty) :
    ∃ K : SimplicialComplex ℝ E, Triangulates K P ∧ Collapsible K := by
  obtain ⟨L, hLfin, hL⟩ := hP.isCompactPolyhedron_intrinsicFrontier
  obtain ⟨p, hp⟩ := hne.intrinsicInterior hP.1.convex
  have hapex := SimplicialComplex.IsConeApex.of_space_eq_intrinsicFrontier hP.1.convex hL hp
  refine ⟨L.cone p hapex, ⟨(SimplicialComplex.finite_faces_cone_iff hapex).2 hLfin, ?_⟩,
    Collapsible.cone hLfin hapex⟩
  exact SimplicialComplex.space_cone_of_space_eq_intrinsicFrontier hP.2 hP.1.convex hL hp

end Collapse

/-! ### Polyhedral collapse -/

/-- **Polyhedral collapse** `X ↘ Y` (RS 3.?): some finite triangulation of `X` collapses
simplicially to a subcomplex triangulating `Y`. -/
def PolyCollapses (X Y : Set E) : Prop :=
  ∃ K L : SimplicialComplex ℝ E, Triangulates K X ∧ Triangulates L Y ∧ CollapsesTo K L

/-- `X` is **polyhedrally collapsible**: it collapses to a point. -/
def PolyCollapsible (X : Set E) : Prop :=
  ∃ K : SimplicialComplex ℝ E, Triangulates K X ∧ Collapsible K

omit [FiniteDimensional ℝ E] in
theorem PolyCollapses.subset {X Y : Set E} (h : PolyCollapses X Y) : Y ⊆ X := by
  obtain ⟨K, L, hK, hL, hKL⟩ := h
  rw [← hK.2, ← hL.2]
  exact SimplicialComplex.space_mono hKL.le

/-- **Cells are polyhedrally collapsible.** -/
theorem IsConvexCell.polyCollapsible {P : Set E} (hP : IsConvexCell P) (hne : P.Nonempty) :
    PolyCollapsible P := by
  classical
  exact hP.exists_collapsible_triangulation hne

end TopComb
