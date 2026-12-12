module

public import TopComb.Polytope.Skeleton
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Topology.CWComplex.Classical.Finite

@[expose] public section

/-!
# The CW structure of a polytope

A polytope `P` in a finite-dimensional real normed space is a finite CW complex whose `m`-cells
are its nonempty faces of dimension `m`; the open cells are the relative interiors of the faces.

* `exists_partialEquiv_ball`: a compact convex set `F` of dimension `m` is a closed `m`-cell. In
  affine coordinates on its affine span it becomes a convex body in `ℝ^m`, which the gauge
  homeomorphism (`exists_homeomorph_image_interior_closure_frontier_eq_unitBall`) sends onto the
  closed unit ball (for the sup norm), its interior onto the open ball. The resulting
  characteristic map sends the boundary sphere into the relative frontier of `F`.
* `Face P m`: the nonempty faces of `P` of dimension `m`; `cwComplex hP`: the CW structure
  (`Topology.RelCWComplex.mkFinite`, relative to `∅`). The relative frontier of a face is the
  union of its proper faces (`Convex.minimalFace`), which have smaller dimension
  (`Convex.affineDim_lt_of_isFace_ne`); distinct faces have disjoint relative interiors
  (`Convex.disjoint_intrinsicInterior_of_isFace_ne`).
* `finite_cwComplex`: the complex is finite; `skeletonLT_cwComplex`: its `k`-skeleton
  (`skeletonLT P (k + 1)`) is the `k`-skeleton `skeleton P k` of the polytope.

`cwComplex hP` is a definition, not an instance, because its cells depend on `hP`.
-/

noncomputable section

open Set Metric

namespace TopComb.Polytope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A compact convex set of dimension `m` is a closed `m`-cell.** There is a characteristic map
`ℝ^m → E`, defined on the open unit ball of the sup norm onto the relative interior, continuous,
with continuous inverse on the relative interior, mapping the closed ball onto the set and the
sphere into the relative frontier. -/
theorem exists_partialEquiv_ball {F : Set E} {m : ℕ} (hconv : Convex ℝ F) (hcomp : IsCompact F)
    (hne : F.Nonempty) (hdim : Convex.affineDim F = m) :
    ∃ f : PartialEquiv (Fin m → ℝ) E, f.source = ball 0 1 ∧
      f.target = intrinsicInterior ℝ F ∧ Continuous f ∧ ContinuousOn f.symm f.target ∧
      f '' closedBall 0 1 = F ∧ MapsTo f (sphere 0 1) (F \ intrinsicInterior ℝ F) := by
  classical
  set A := affineSpan ℝ F
  set V := A.direction
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀A : x₀ ∈ A := subset_affineSpan ℝ F hx₀
  have hV : Module.finrank ℝ V = m := by
    rw [← hdim, Convex.affineDim_eq_finrank_direction_affineSpan]
  -- Affine coordinates `ψ : ℝ^m → A` with a continuous left inverse `θ : E → ℝ^m`.
  let L : V ≃L[ℝ] (Fin m → ℝ) :=
    (Module.finBasisOfFinrankEq ℝ V hV).equivFun.toContinuousLinearEquiv
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective V.subtype V.ker_subtype
  have hrv : ∀ v : V, r v = v := fun v => LinearMap.congr_fun hr v
  let ψ : (Fin m → ℝ) → E := fun y => x₀ + (L.symm y : E)
  let θ : E → (Fin m → ℝ) := fun z => L (r (z - x₀))
  have hψc : Continuous ψ :=
    continuous_const.add (continuous_subtype_val.comp L.symm.continuous)
  have hθc : Continuous θ := L.continuous.comp
    ((LinearMap.continuous_of_finiteDimensional r).comp (continuous_id.sub continuous_const))
  have hθψ : ∀ y, θ (ψ y) = y := by
    intro y
    simp only [θ, ψ, add_sub_cancel_left]
    rw [show r (L.symm y : E) = L.symm y from hrv _, ContinuousLinearEquiv.apply_symm_apply]
  have hψA : ∀ y, ψ y ∈ A := fun y => by
    simpa [ψ, vadd_eq_add, add_comm] using
      AffineSubspace.vadd_mem_of_mem_direction (L.symm y).2 hx₀A
  have hψθ : ∀ z ∈ A, ψ (θ z) = z := by
    intro z hz
    have hv : z - x₀ ∈ V := AffineSubspace.vsub_mem_direction hz hx₀A
    have : r (z - x₀) = ⟨z - x₀, hv⟩ := hrv ⟨z - x₀, hv⟩
    simp only [ψ, θ, this, ContinuousLinearEquiv.symm_apply_apply]
    abel
  let h : (Fin m → ℝ) ≃ₜ A :=
    { toFun := fun y => ⟨ψ y, hψA y⟩
      invFun := fun z => θ z
      left_inv := hθψ
      right_inv := fun z => Subtype.ext (hψθ z z.2)
      continuous_toFun := hψc.subtype_mk _
      continuous_invFun := hθc.comp continuous_subtype_val }
  have hψh : ψ = Subtype.val ∘ h := rfl
  -- The set `F` in these coordinates.
  set F' := ψ ⁻¹' F with hF'
  have hint : ψ '' interior F' = intrinsicInterior ℝ F := by
    rw [hF', hψh, preimage_comp, ← h.preimage_interior, image_comp, h.image_preimage]
    rfl
  have hFA : F ⊆ range ψ := fun z hz => ⟨θ z, hψθ z (subset_affineSpan ℝ F hz)⟩
  have himage : ψ '' F' = F := image_preimage_eq_of_subset hFA
  have hF'θ : F' = θ '' F := by
    ext y
    refine ⟨fun hy => ⟨ψ y, hy, hθψ y⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    show ψ (θ z) ∈ F
    rwa [hψθ z (subset_affineSpan ℝ F hz)]
  have hF'conv : Convex ℝ F' :=
    (hconv.translate_preimage_right x₀).linear_preimage (V.subtype ∘ₗ L.symm.toLinearMap)
  have hF'comp : IsCompact F' := hF'θ ▸ hcomp.image hθc
  have hF'int : (interior F').Nonempty := by
    have := (Set.Nonempty.intrinsicInterior hconv ⟨x₀, hx₀⟩)
    rw [← hint] at this
    exact this.of_image
  -- The gauge homeomorphism onto the unit ball.
  obtain ⟨g, hg₁, hg₂, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hF'conv hF'int
      hF'comp.isBounded
  rw [hF'comp.isClosed.closure_eq] at hg₂
  have hgball : ∀ y ∈ ball (0 : Fin m → ℝ) 1, g.symm y ∈ interior F' := by
    intro y hy
    rw [← hg₁] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    rwa [g.symm_apply_apply]
  let f : PartialEquiv (Fin m → ℝ) E :=
    { toFun := ψ ∘ g.symm
      invFun := g ∘ θ
      source := ball 0 1
      target := intrinsicInterior ℝ F
      map_source' := fun y hy => hint ▸ mem_image_of_mem ψ (hgball y hy)
      map_target' := by
        intro z hz
        rw [← hint] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        rw [← hg₁]
        exact ⟨w, hw, by simp [hθψ]⟩
      left_inv' := fun y _ => by simp [hθψ]
      right_inv' := fun z hz => by
        simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
        exact hψθ z (subset_affineSpan ℝ F (intrinsicInterior_subset hz)) }
  have hfcl : f '' closedBall 0 1 = F := by
    change ψ ∘ g.symm '' _ = F
    rw [image_comp ψ g.symm, ← hg₂, g.image_symm, g.preimage_image, himage]
  refine ⟨f, rfl, rfl, hψc.comp g.symm.continuous, (g.continuous.comp hθc).continuousOn,
    hfcl, fun y hy => ⟨hfcl ▸ mem_image_of_mem f (sphere_subset_closedBall hy), fun hfy => ?_⟩⟩
  have h1 : f.symm (f y) = y := by
    change g (θ (ψ (g.symm y))) = y
    simp [hθψ]
  have h2 := f.map_target hfy
  rw [h1] at h2
  rw [mem_sphere_zero_iff_norm] at hy
  rw [mem_ball_zero_iff] at h2
  change ‖y‖ < 1 at h2
  linarith

/-! ### The cells of a polytope -/

/-- The nonempty faces of `P` of dimension `m`: the `m`-cells of `cwComplex`. -/
def Face (P : Set E) (m : ℕ) : Type _ :=
  {F : Set E // Convex.IsFace P F ∧ F.Nonempty ∧ Convex.affineDim F = m}

variable {P : Set E}

/-- The characteristic map of a face of a polytope (`exists_partialEquiv_ball`). -/
def cellMap (hP : Convex.IsPolytope P) {m : ℕ} (F : Face P m) : PartialEquiv (Fin m → ℝ) E :=
  Classical.choose (exists_partialEquiv_ball (F.2.1.convex hP.convex)
    (F.2.1.isCompact hP.isCompact) F.2.2.1 F.2.2.2)

theorem cellMap_spec (hP : Convex.IsPolytope P) {m : ℕ} (F : Face P m) :
    (cellMap hP F).source = ball 0 1 ∧ (cellMap hP F).target = intrinsicInterior ℝ F.1 ∧
      Continuous (cellMap hP F) ∧ ContinuousOn (cellMap hP F).symm (cellMap hP F).target ∧
      cellMap hP F '' closedBall 0 1 = F.1 ∧
      MapsTo (cellMap hP F) (sphere 0 1) (F.1 \ intrinsicInterior ℝ F.1) :=
  Classical.choose_spec (exists_partialEquiv_ball (F.2.1.convex hP.convex)
    (F.2.1.isCompact hP.isCompact) F.2.2.1 F.2.2.2)

theorem cellMap_image_closedBall (hP : Convex.IsPolytope P) {m : ℕ} (F : Face P m) :
    cellMap hP F '' closedBall 0 1 = F.1 :=
  (cellMap_spec hP F).2.2.2.2.1

theorem cellMap_image_ball (hP : Convex.IsPolytope P) {m : ℕ} (F : Face P m) :
    cellMap hP F '' ball 0 1 = intrinsicInterior ℝ F.1 := by
  rw [← (cellMap_spec hP F).1, (cellMap hP F).image_source_eq_target, (cellMap_spec hP F).2.1]

omit [FiniteDimensional ℝ E] in
theorem finite_face (hP : Convex.IsPolytope P) (m : ℕ) : Finite (Face P m) :=
  (hP.finite_faces.subset (t := {F | Convex.IsFace P F ∧ F.Nonempty ∧ Convex.affineDim F = m})
    fun _ hF => hF.1).to_subtype

theorem eventually_isEmpty_face (P : Set E) :
    ∀ᶠ m in Filter.atTop, IsEmpty (Face P m) := by
  refine Filter.eventually_atTop.2 ⟨Module.finrank ℝ E + 1, fun m hm => ⟨fun F => ?_⟩⟩
  have : Convex.affineDim F.1 ≤ Module.finrank ℝ E := Submodule.finrank_le _
  have := F.2.2.2
  omega

/-- A point of the relative frontier of a face `F` lies in a face of `P` of smaller dimension:
the minimal face of the point in `F`. -/
theorem exists_face_lt_of_mem_frontier (hP : Convex.IsPolytope P) {m : ℕ} (F : Face P m)
    {x : E} (hx : x ∈ F.1 \ intrinsicInterior ℝ F.1) :
    ∃ l < m, ∃ G : Face P l, x ∈ G.1 := by
  have hFP : Convex.IsPolytope F.1 := hP.of_isFace F.2.1
  set G := Convex.minimalFace F.1 x
  have hG : Convex.IsFace F.1 G := Convex.isFace_minimalFace hFP hx.1
  have hGF : G ≠ F.1 := fun h =>
    hx.2 (h ▸ Convex.mem_intrinsicInterior_minimalFace hFP hx.1)
  have hlt : Convex.affineDim G < m := F.2.2.2 ▸
    Convex.affineDim_lt_of_isFace_ne (F.2.1.convex hP.convex) hG
      (Convex.minimalFace_nonempty _ x) hGF
  exact ⟨_, hlt, ⟨G, Convex.IsFace.trans hP F.2.1 hG, Convex.minimalFace_nonempty _ x, rfl⟩,
    Convex.mem_minimalFace _ x⟩

/-- **A polytope as a finite CW complex** (relative to `∅`): the `m`-cells are its nonempty faces
of dimension `m`, the open cells their relative interiors. Not an instance, because the cells
depend on `hP`. -/
@[instance_reducible]
def cwComplex (hP : Convex.IsPolytope P) : Topology.RelCWComplex P ∅ :=
  Topology.RelCWComplex.mkFinite P ∅ (Face P) (fun _ F => cellMap hP F)
    (eventually_isEmpty_face P) (finite_face hP) (fun _ F => (cellMap_spec hP F).1)
    (fun _ F => (cellMap_spec hP F).2.2.1.continuousOn) (fun _ F => (cellMap_spec hP F).2.2.2.1)
    (by
      rintro ⟨m, F⟩ - ⟨l, G⟩ - hne
      simp only [Function.onFun, cellMap_image_ball]
      refine Convex.disjoint_intrinsicInterior_of_isFace_ne F.2.1 G.2.1 fun hFG => hne ?_
      obtain rfl : m = l := F.2.2.2.symm.trans (hFG ▸ G.2.2.2)
      rw [Subtype.ext hFG])
    (fun _ _ => disjoint_empty _)
    (by
      intro m F x hx
      obtain ⟨l, hl, G, hxG⟩ :=
        exists_face_lt_of_mem_frontier hP F ((cellMap_spec hP F).2.2.2.2.2 hx)
      refine Or.inr (mem_iUnion₂.2 ⟨l, hl, mem_iUnion.2 ⟨G, ?_⟩⟩)
      rwa [cellMap_image_closedBall])
    isClosed_empty
    (by
      rw [empty_union]
      refine (iUnion₂_subset fun m F => ?_).antisymm fun x hx => ?_
      · rw [cellMap_image_closedBall]
        exact F.2.1.subset
      · let F₀ : Face P (Convex.affineDim P) := ⟨P, Convex.isFace_self P, ⟨x, hx⟩, rfl⟩
        exact mem_iUnion₂.2 ⟨_, F₀, by rwa [cellMap_image_closedBall]⟩)

theorem finite_cwComplex (hP : Convex.IsPolytope P) :
    letI := cwComplex hP; Topology.RelCWComplex.Finite P :=
  Topology.RelCWComplex.finite_mkFinite _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The closed cells of `cwComplex hP` are the faces. -/
theorem closedCell_cwComplex (hP : Convex.IsPolytope P) {m : ℕ}
    (F : letI := cwComplex hP; Topology.RelCWComplex.cell P m) :
    letI := cwComplex hP
    Topology.RelCWComplex.closedCell (C := P) m F = (F : Face P m).1 :=
  cellMap_image_closedBall hP F

/-- **The skeleta of the CW structure** are the skeleta of the polytope: the union of the closed
cells of dimension `≤ k` is the union of the nonempty faces of dimension `≤ k`. -/
theorem skeletonLT_cwComplex (hP : Convex.IsPolytope P) (k : ℕ) :
    letI := cwComplex hP
    (Topology.RelCWComplex.skeletonLT P (k + 1) : Set E) = skeleton P k := by
  rw [Topology.RelCWComplex.coe_skeletonLT, empty_union]
  ext x
  simp only [mem_iUnion, exists_prop, mem_skeleton]
  constructor
  · rintro ⟨m, hm, F, hx⟩
    rw [closedCell_cwComplex] at hx
    have hm' : m < k + 1 := by exact_mod_cast hm
    replace hm' : m ≤ k := Nat.lt_succ_iff.1 hm'
    exact ⟨F.1, F.2.1, F.2.2.1, F.2.2.2.le.trans hm', hx⟩
  · rintro ⟨F, hF, hne, hdim, hx⟩
    refine ⟨_, ?_, (⟨F, hF, hne, rfl⟩ : Face P _), ?_⟩
    · exact_mod_cast Nat.lt_succ_of_le hdim
    · exact (Set.ext_iff.1 (closedCell_cwComplex hP _) x).2 hx

end TopComb.Polytope
