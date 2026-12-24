module

public import TopComb.GCW.HopfTheorem.GSuspension
public import TopComb.GCW.HopfTheorem.CohomologySum
public import TopComb.GCW.HopfTheorem.Conjugation
public import TopComb.EquivariantHomotopy.FixedHomotopy

/-!
# Degrees of sums of maps on a suspension

Let `ΣA` be the suspension of a pointed `G`-space such that the inclusion of its base point is a
`G`-cofibration, and let `f, f' : ΣA → Y` be pointed `G`-maps. Then the degrees on the fixed point
sets satisfy `d((f + f')^H) = d(f^H) + d(f'^H)` (`TopComb.GSuspension.mapDegree_add`) and
`d((-f)^H) = -d(f^H)` (`TopComb.GSuspension.mapDegree_neg`). T. tom Dieck, *Transformation Groups*,
pp. 129–130: the mapping degree is a homomorphism `[ΣA, Y]⁰_G → ℤ`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

variable {G : Type} [Group G]

/-- `G`-homotopic maps have the same degree on the fixed point sets. -/
theorem IsGHomotopic.mapDegree_fixed_eq {X Y : Type} [MulAction G X] [MulAction G Y]
    [TopologicalSpace X] [TopologicalSpace Y] {f f' : GMap G X Y} (h : IsGHomotopic G f.1 f'.1)
    (H : Subgroup G) {n : ℕ} (oX : CohomologyOrientation (MulAction.fixedPoints H X) n)
    (oY : CohomologyOrientation (MulAction.fixedPoints H Y) n) :
    mapDegree oX oY (f.fixed H) = mapDegree oX oY (f'.fixed H) :=
  mapDegree_eq_of_homotopic oX oY (h.fixed H)

namespace GSuspension

variable {A : Type} [MulAction G A] [TopologicalSpace A] {a₀ : A} (ha : ∀ g : G, g • a₀ = a₀)
  {Y : Type} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} [TopologicalSpace G]
  [ContinuousSMul G A] [LocallyCompactSpace G] {H : Subgroup G} {n : ℕ}

omit [TopologicalSpace G] [ContinuousSMul G A] [LocallyCompactSpace G] in
/-- The constant map has degree `0`. -/
theorem mapDegree_zero (hn : 0 < n) (hy : y₀ ∈ MulAction.fixedPoints G Y)
    (oX : CohomologyOrientation (MulAction.fixedPoints H (GSuspension ha)) n)
    (oY : CohomologyOrientation (MulAction.fixedPoints H Y) n) :
    mapDegree oX oY ((zero ha hy).toGMap.fixed H) = 0 := by
  have h := mapDegree_eq_add hn oX oY (E₁ := ∅) (E₂ := ∅) isClosed_empty isClosed_empty
    (disjoint_empty _) (f := (zero ha hy).toGMap.fixed H) (f₁ := (zero ha hy).toGMap.fixed H)
    (f₂ := (zero ha hy).toGMap.fixed H) (y := ⟨y₀, fun h ↦ hy h⟩) (fun _ _ ↦ ⟨rfl, rfl⟩)
    fun _ _ ↦ ⟨rfl, rfl⟩
  omega

/-- **The degree of a sum.** -/
theorem mapDegree_add (hcof : IsGCofibration G ({pt ha} : Set (GSuspension ha))) (hn : 0 < n)
    (hy : y₀ ∈ MulAction.fixedPoints G Y)
    (oX : CohomologyOrientation (MulAction.fixedPoints H (GSuspension ha)) n)
    (oY : CohomologyOrientation (MulAction.fixedPoints H Y) n) (f f' : PointedGMap G (pt ha) y₀) :
    mapDegree oX oY ((add ha f f').toGMap.fixed H) =
      mapDegree oX oY (f.toGMap.fixed H) + mapDegree oX oY (f'.toGMap.fixed H) := by
  -- make `f` and `f'` constant near the base point
  obtain ⟨c, hc, W, hW, hW₀, hcW⟩ := exists_collapsing_map hcof
  have hc₀ : c.1 (pt ha) = pt ha := hcW _ hW₀
  let u : PointedGMap G (pt ha) y₀ := (f.toGMap.comp c).toPointed ((congrArg f.1 hc₀).trans f.2.2)
  let u' : PointedGMap G (pt ha) y₀ :=
    (f'.toGMap.comp c).toPointed ((congrArg f'.1 hc₀).trans f'.2.2)
  have hu : IsPointedGHomotopic G (pt ha) y₀ f.1 u.1 := hc.comp_left f.toGMap f.2.2
  have hu' : IsPointedGHomotopic G (pt ha) y₀ f'.1 u'.1 := hc.comp_left f'.toGMap f'.2.2
  have huW {z : GSuspension ha} (hz : z ∈ W) : u.1 z = y₀ :=
    (congrArg f.1 (hcW z hz)).trans f.2.2
  have huW' {z : GSuspension ha} (hz : z ∈ W) : u'.1 z = y₀ :=
    (congrArg f'.1 (hcW z hz)).trans f'.2.2
  have hr₁ : rampUp 1 = 1 := rampUp_eq_one (by norm_num)
  have hr₂ : rampDown 0 = 0 := rampDown_eq_zero (by norm_num)
  let r₁ := reparam ha rampUp (.inl rampUp_zero) (.inr hr₁)
  let r₂ := reparam ha rampDown (.inl hr₂) (.inr rampDown_one)
  have h₁ : IsGHomotopic G f.1 (u.toGMap.comp r₁).1 := hu.isGHomotopic.trans
    ((isPointedGHomotopic_reparam ha rampUp rampUp_zero hr₁).comp_left u.toGMap u.2.2).isGHomotopic
  have h₂ : IsGHomotopic G f'.1 (u'.toGMap.comp r₂).1 := hu'.isGHomotopic.trans
    ((isPointedGHomotopic_reparam ha rampDown hr₂ rampDown_one).comp_left u'.toGMap
      u'.2.2).isGHomotopic
  rw [IsGHomotopic.mapDegree_fixed_eq (f := (add ha f f').toGMap) (f' := (add ha u u').toGMap)
      (isPointedGHomotopic_add ha hu hu').isGHomotopic H oX oY,
    h₁.mapDegree_fixed_eq (f := f.toGMap) H oX oY, h₂.mapDegree_fixed_eq (f := f'.toGMap) H oX oY]
  -- the two parts of the suspension
  refine mapDegree_eq_add hn oX oY (E₁ := {x | r₁.1 (x : GSuspension ha) ∉ W})
    (E₂ := {x | r₂.1 (x : GSuspension ha) ∉ W})
    (hW.isClosed_compl.preimage (r₁.1.continuous.comp continuous_subtype_val))
    (hW.isClosed_compl.preimage (r₂.1.continuous.comp continuous_subtype_val)) ?_
    (y := ⟨y₀, fun h ↦ hy h⟩) ?_ ?_
  · refine disjoint_left.2 ?_
    rintro ⟨z, hz⟩ h1 h2
    obtain ⟨t, a, rfl⟩ := exists_q ha z
    change q ha (rampUp t) a ∉ W at h1
    change q ha (rampDown t) a ∉ W at h2
    rcases le_total (t : ℝ) (1 / 2) with ht | ht
    · rw [rampDown_eq_zero (by linarith), q_zero] at h2
      exact h2 hW₀
    · rw [rampUp_eq_one (by linarith), q_one] at h1
      exact h1 hW₀
  · rintro ⟨z, hz⟩ h2
    obtain ⟨t, a, rfl⟩ := exists_q ha z
    replace h2 : q ha (rampDown t) a ∈ W := not_not.1 h2
    refine ⟨Subtype.ext ?_, Subtype.ext (huW' h2)⟩
    change (add ha u u').1 (q ha t a) = u.1 (q ha (rampUp t) a)
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · exact add_of_le ha u u' ht a
    · rw [add_of_not_le ha u u' ht a, huW' h2, rampUp_eq_one (by linarith), q_one, u.2.2]
  · rintro ⟨z, hz⟩ h1
    obtain ⟨t, a, rfl⟩ := exists_q ha z
    replace h1 : q ha (rampUp t) a ∈ W := not_not.1 h1
    refine ⟨Subtype.ext ?_, Subtype.ext (huW h1)⟩
    change (add ha u u').1 (q ha t a) = u'.1 (q ha (rampDown t) a)
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [add_of_le ha u u' ht a, huW h1, rampDown_eq_zero (by linarith), q_zero, u'.2.2]
    · exact add_of_not_le ha u u' ht a

/-- **The degree of the inverse.** -/
theorem mapDegree_neg (hcof : IsGCofibration G ({pt ha} : Set (GSuspension ha))) (hn : 0 < n)
    (hy : y₀ ∈ MulAction.fixedPoints G Y)
    (oX : CohomologyOrientation (MulAction.fixedPoints H (GSuspension ha)) n)
    (oY : CohomologyOrientation (MulAction.fixedPoints H Y) n) (f : PointedGMap G (pt ha) y₀) :
    mapDegree oX oY ((neg ha f).toGMap.fixed H) = -mapDegree oX oY (f.toGMap.fixed H) := by
  have h1 := mapDegree_add ha hcof hn hy oX oY f (neg ha f)
  have h2 := IsGHomotopic.mapDegree_fixed_eq (f := (zero ha hy).toGMap)
    (f' := (add ha f (neg ha f)).toGMap) (isPointedGHomotopic_add_neg ha hy f).isGHomotopic H oX oY
  rw [mapDegree_zero ha hn hy oX oY] at h2
  omega

end GSuspension

end TopComb
