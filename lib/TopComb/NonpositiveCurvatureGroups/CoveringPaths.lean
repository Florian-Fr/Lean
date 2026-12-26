module

public import TopComb.MetricCoverings.UniversalCovers
public import TopComb.QuasiIsometries.LoopLength

/-!
# Paths and distances in the universal covering

A point of TauCeti's universal covering `UniversalCover x₀` is a point `x` with a homotopy class `u`
of paths from `x₀` to `x`, written `⟨x, u⟩`.

* `exists_path_map_proj_eq`, `mk_trans_map_proj`: the lift of a path `δ` that starts at `⟨x, u⟩`
  ends at `⟨y, u ⬝ [δ]⟩`.
* `edist_mk_trans`: in the universal covering of a length space, the distance of `⟨x, u⟩` and
  `⟨y, u ⬝ v⟩` is the infimum of the lengths of the paths in the class `v`.
* `loopLength_eq_edist`, `edist_smul_basepointLift`: the length of elements of the fundamental group
  defines the same distance on the fundamental group as the orbit of the base point of the universal
  covering (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 8.3.13).
-/

@[expose] public section

open Set TauCeti TopComb.LengthStructures TopComb.MetricCoverings TopComb.QuasiIsometries
open scoped ENNReal unitInterval

namespace TopComb.NonpositiveCurvatureGroups

/-! ### Lifts of paths -/

section Topology

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  [SemilocallySimplyConnectedSpace X] {x₀ : X}

/-- **Lifts of paths to the universal covering**: a path `δ` from the projection of `e` to `y` has a
lift that starts at `e`, and it ends at the point given by the class `e.path ⬝ [δ]`. -/
theorem exists_path_map_proj_eq (e : UniversalCover x₀) {y : X} (δ : Path e.proj y) :
    ∃ Γ : Path e ⟨y, e.path.trans (.mk δ)⟩, ∀ t, (Γ t).proj = δ t := by
  obtain ⟨x, u⟩ := e
  induction u using Path.Homotopic.Quotient.ind with | mk p => ?_
  have h0 : UniversalCover.ofBasedPath x₀ (BasedPath.ofPath p) = ⟨x, .mk p⟩ :=
    UniversalCover.ofBasedPath_ofPath p
  let δ' : Path (BasedPath.endpoint (BasedPath.ofPath p)) y :=
    δ.cast (BasedPath.endpoint_ofPath p) rfl
  have h1 := UniversalCover.liftPath_apply_one_eq_ofBasedPath_append δ'
  have h2 : UniversalCover.ofBasedPath x₀ (BasedPath.append (BasedPath.ofPath p) δ') =
      ⟨y, (Path.Homotopic.Quotient.mk p).trans (.mk δ)⟩ :=
    UniversalCover.ofBasedPath_ofPath (p.trans δ)
  exact ⟨⟨(UniversalCover.isCoveringMap x₀).liftPath δ' _ (by simp),
    ((UniversalCover.isCoveringMap x₀).liftPath_zero _ _ _).trans h0, h1.trans h2⟩, fun t =>
    congrFun ((UniversalCover.isCoveringMap x₀).liftPath_lifts δ' _ (by simp)) t⟩

/-- The end point of a path in the universal covering is given by the class of its projection. -/
theorem mk_trans_map_proj {e e' : UniversalCover x₀} (Γ : Path e e') :
    (⟨e'.proj, e.path.trans (.mk (Γ.map (UniversalCover.continuous_proj x₀)))⟩ :
      UniversalCover x₀) = e' := by
  obtain ⟨Γ', h⟩ := exists_path_map_proj_eq e (Γ.map (UniversalCover.continuous_proj x₀))
  have h1 : (Γ : I → UniversalCover x₀) = Γ' :=
    (UniversalCover.isCoveringMap x₀).eq_of_comp_eq Γ.continuous Γ'.continuous
      (funext fun t => (h t).symm) 0 (Γ.source.trans Γ'.source.symm)
  rw [← Γ'.target, ← h1, Γ.target]

omit [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] in
/-- Points over the same point of `X` are equal if and only if the classes are equal. -/
theorem mk_eq_mk_iff {y : X} {u v : Path.Homotopic.Quotient x₀ y} :
    (⟨y, u⟩ : UniversalCover x₀) = ⟨y, v⟩ ↔ u = v :=
  ⟨fun h => eq_of_heq ((UniversalCover.mk.injEq _ _ _ _).mp h).2, fun h => h ▸ rfl⟩

omit [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] in
theorem trans_left_cancel {x y z : X} {u : Path.Homotopic.Quotient x y}
    {v w : Path.Homotopic.Quotient y z} (h : u.trans v = u.trans w) : v = w := by
  have := congrArg u.symm.trans h
  simpa [← Path.Homotopic.Quotient.trans_assoc] using this

omit [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] in
theorem trans_right_cancel {x y z : X} {u v : Path.Homotopic.Quotient x y}
    {w : Path.Homotopic.Quotient y z} (h : u.trans w = v.trans w) : u = v := by
  have := congrArg (·.trans w.symm) h
  simpa [Path.Homotopic.Quotient.trans_assoc] using this

end Topology

/-! ### Distances -/

section Metric

variable {X : Type*} [MetricSpace X] [IsLengthSpace X] [SemilocallySimplyConnectedSpace X] {x₀ : X}

/-- A path in the universal covering has the same length as its projection. -/
theorem eVariationOn_path_proj {e e' : UniversalCover x₀} (Γ : Path e e') :
    eVariationOn (fun t => (Γ t).proj) univ = eVariationOn Γ univ := by
  have h := (isLocalIsometry_proj x₀).isArcwiseIsometry Γ.extend 0 1
    Γ.continuous_extend.continuousOn
  rw [Γ.eVariationOn_extend] at h
  rw [← h]
  exact (Γ.map (UniversalCover.continuous_proj x₀)).eVariationOn_extend.symm

/-- **Distances in the universal covering** of a length space: the distance of `e` and the end point
of the lifts of the paths in the class `v` is the infimum of the lengths of the paths in `v`. -/
theorem edist_mk_trans (e : UniversalCover x₀) {y : X} (v : Path.Homotopic.Quotient e.proj y) :
    edist e ⟨y, e.path.trans v⟩ =
      ⨅ (δ : Path e.proj y) (_ : Path.Homotopic.Quotient.mk δ = v), eVariationOn δ univ := by
  have : LocallyPathConnectedSpace X := locallyPathConnectedSpace_of_isLengthSpace
  refine le_antisymm (le_iInf₂ fun δ hδ => ?_) (le_of_forall_gt fun c hc => ?_)
  · subst hδ
    obtain ⟨Γ, hΓ⟩ := exists_path_map_proj_eq e δ
    have h1 := eVariationOn.edist_le Γ (mem_univ 0) (mem_univ 1)
    rw [Γ.source, Γ.target] at h1
    refine h1.trans_eq ?_
    rw [← eVariationOn_path_proj, funext hΓ]
  · obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt hc
    let Γ : Path e ⟨y, e.path.trans v⟩ := ⟨⟨fun t => γ t,
      hγ.continuousOn.comp_continuous continuous_subtype_val fun t => t.2⟩, hγ.source, hγ.target⟩
    have h1 : eVariationOn Γ univ ≤ eVariationOn γ (Icc 0 1) :=
      eVariationOn.comp_le_of_monotoneOn γ (Subtype.val : I → ℝ) (fun _ _ _ _ h => h) fun t _ => t.2
    refine (iInf₂_le (Γ.map (UniversalCover.continuous_proj x₀)) ?_).trans_lt
      ((eVariationOn_path_proj Γ).trans_le h1 |>.trans_lt hlen)
    exact trans_left_cancel (mk_eq_mk_iff.1 (mk_trans_map_proj Γ))

/-- The end point of the lift of a path is at most as far from the initial point as the path is
long. -/
theorem edist_mk_trans_le (e : UniversalCover x₀) {y : X} (δ : Path e.proj y) :
    edist e ⟨y, e.path.trans (.mk δ)⟩ ≤ eVariationOn δ univ :=
  (edist_mk_trans e _).trans_le (iInf₂_le (f := fun (δ' : Path e.proj y)
    (_ : Path.Homotopic.Quotient.mk δ' = .mk δ) => eVariationOn δ' univ) δ rfl)

/-- **The length of an element of the fundamental group** is its displacement of the base point of
the universal covering. -/
theorem loopLength_eq_edist (g : FundamentalGroup X x₀) :
    loopLength g = edist (UniversalCover.basepointLift x₀ : UniversalCover x₀)
      (g • (UniversalCover.basepointLift x₀ : UniversalCover x₀)) := by
  have h (g : FundamentalGroup X x₀) : g⁻¹ • (UniversalCover.basepointLift x₀ : UniversalCover x₀) =
      ⟨x₀, (Path.Homotopic.Quotient.refl x₀).trans g.toPath⟩ := by
    rw [UniversalCover.basepointLift_coe, UniversalCover.inv_smul_mk,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans]
  rw [← loopLength_inv, ← inv_inv g, h, inv_inv, UniversalCover.basepointLift_coe]
  refine (iInf_congr fun δ => ?_).trans (edist_mk_trans ⟨x₀, .refl x₀⟩ (g⁻¹).toPath).symm
  exact iInf_congr_Prop
    ⟨fun h => congrArg FundamentalGroup.toPath h, fun h => congrArg FundamentalGroup.fromPath h⟩
    fun _ => rfl

/-- **The distance of the fundamental group given by the length of loops is the distance of the
orbit in the universal covering** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Exercise 8.3.13). -/
theorem edist_smul_basepointLift (g h : FundamentalGroup X x₀) :
    edist (g • (UniversalCover.basepointLift x₀ : UniversalCover x₀))
      (h • (UniversalCover.basepointLift x₀ : UniversalCover x₀)) = loopLength (g⁻¹ * h) := by
  rw [loopLength_eq_edist, mul_smul, ← edist_smul_left g _ (g⁻¹ • _), smul_inv_smul]

end Metric

end TopComb.NonpositiveCurvatureGroups
