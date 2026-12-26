module

public import TopComb.MetricCoverings.LocalIsometries
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# The length metric lifted by a local homeomorphism

Let `f : X → Y` be a local homeomorphism from a Hausdorff space `X` to a length space `Y`. There is
exactly one metric on `X` that induces the topology of `X`, is a length metric, and for which `f` is
a local isometry (`existsUnique_isLengthMetric_isLocalIsometry`). It is `liftEMetricSpace f hf`: the
distance of `x` and `x'` is the infimum of the lengths of `f ∘ γ` over the curves `γ` from `x` to
`x'`, that is, the distance of the length structure induced by `f`. Its values can be infinite if
`X` is not connected; for connected `X` the same metric is `liftMetricSpace f hf`.

The topology of `liftEMetricSpace f hf` is by definition the given topology of `X`, so that one can
write `letI := liftEMetricSpace f hf` and use topological results on `f`.

* `IsLengthMetric d`: the metric `d` on a topological space induces its topology and is a length
  metric.
* `IsArcwiseIsometry.isLocalIsometry`: an arcwise isometry that is a local homeomorphism is a local
  isometry.
* `isometry_of_comp_eq`: a homeomorphism over the base is an isometry. In particular deck
  transformations are isometries (`instIsIsometricSMulDeck`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 3.4.
-/

@[expose] public section

open Set Filter TauCeti Metric TopComb.LengthStructures
open scoped ENNReal NNReal Topology

namespace TopComb.MetricCoverings

/-! ### Curves over a small ball -/

section Topological

variable {X Y : Type*} [TopologicalSpace X] [EMetricSpace Y] {f : X → Y}

/-- A local homeomorphism `f` has a continuous local inverse `s` on a ball at `f x`; the images of
the smaller balls are neighbourhoods of `x`. -/
theorem _root_.IsLocalHomeomorph.exists_section_eball (hf : IsLocalHomeomorph f) (x : X) :
    ∃ R > 0, ∃ s : Y → X, ContinuousOn s (eball (f x) R) ∧ (∀ y ∈ eball (f x) R, f (s y) = y) ∧
      s (f x) = x ∧ (∀ r > 0, r ≤ R → s '' eball (f x) r ∈ 𝓝 x) := by
  obtain ⟨φ, hx, rfl⟩ := hf x
  obtain ⟨R, hR, hRφ⟩ := EMetric.mem_nhds_iff.1 (φ.open_target.mem_nhds (φ.map_source hx))
  refine ⟨R, hR, φ.symm, φ.symm.continuousOn.mono hRφ, fun y hy => φ.right_inv (hRφ hy),
    φ.left_inv hx, fun r hr hrR => ?_⟩
  refine (φ.symm.isOpen_image_of_subset_source isOpen_eball
    ((eball_subset_eball hrR).trans hRφ)).mem_nhds ⟨φ x, mem_eball_self hr, φ.left_inv hx⟩

variable [T2Space X]

/-- Let `s` be a continuous local inverse of `f` on the ball of radius `R` at `f x`. A curve `γ`
that starts at `x`, and whose image has length less than `R`, is the image of `f ∘ γ` under `s`. -/
theorem eqOn_section_of_eVariationOn_lt (hf : IsLocalHomeomorph f) {x : X} {R : ℝ≥0∞} {s : Y → X}
    (hs : ContinuousOn s (eball (f x) R)) (hfs : ∀ y ∈ eball (f x) R, f (s y) = y)
    (hsx : s (f x) = x) {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (ha : γ a = x) (hlen : eVariationOn (f ∘ γ) (Icc a b) < R) :
    MapsTo (f ∘ γ) (Icc a b) (eball (f x) R) ∧ EqOn γ (s ∘ f ∘ γ) (Icc a b) := by
  have hm : MapsTo (f ∘ γ) (Icc a b) (eball (f x) R) := fun t ht => by
    rw [mem_eball, ← ha]
    exact (eVariationOn.edist_le (f ∘ γ) ht (left_mem_Icc.2 hab)).trans_lt hlen
  refine ⟨hm, (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf.isLocallyInjective isPreconnected_Icc
    hγ (hs.comp (hf.continuous.comp_continuousOn hγ) hm) (fun t ht => (hfs _ (hm ht)).symm)
    (left_mem_Icc.2 hab) ?_⟩
  simp [ha, hsx]

/-- The length structure induced by a local homeomorphism of a Hausdorff space is compatible with
the topology. -/
theorem isCompatible_comap (hf : IsLocalHomeomorph f) : ((ofMetric Y).comap f).IsCompatible := by
  intro x U hU
  obtain ⟨R, hR, s, hs, hfs, hsx, -⟩ := hf.exists_section_eball x
  have h1 : s ⁻¹' U ∈ 𝓝 (f x) :=
    (hs.continuousAt (eball_mem_nhds _ hR)).preimage_mem_nhds (by rwa [hsx])
  obtain ⟨ε, hε, h2⟩ := EMetric.mem_nhds_iff.1 h1
  refine ⟨min ε R, lt_min hε hR, fun γ a b hγ ha hb => not_lt.1 fun hlt => hb ?_⟩
  obtain ⟨-, h4⟩ := eqOn_section_of_eVariationOn_lt hf hs hfs hsx hγ.2.1 hγ.1 ha
    (hlt.trans_le (min_le_right _ _))
  rw [h4 (right_mem_Icc.2 hγ.2.1)]
  refine h2 ?_
  rw [mem_eball, ← ha]
  exact (eVariationOn.edist_le (f ∘ γ) (right_mem_Icc.2 hγ.2.1) (left_mem_Icc.2 hγ.2.1)).trans_lt
    (hlt.trans_le (min_le_left _ _))

variable [IsLengthSpace Y]

omit [T2Space X] in
/-- For the length structure induced by a local homeomorphism `f` to a length space, near each point
the distance of two points is the distance of their images. -/
theorem exists_pathEDist_comap_eq (hf : IsLocalHomeomorph f) (x : X) :
    ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, ((ofMetric Y).comap f).pathEDist a b = edist (f a) (f b) := by
  obtain ⟨R, hR, s, hs, hfs, hsx, hn⟩ := hf.exists_section_eball x
  have hR4 : 0 < R / 4 := ENNReal.div_pos hR.ne' (by simp)
  have hle : R / 4 ≤ R := ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (by norm_num))
  refine ⟨_, hn (R / 4) hR4 hle, ?_⟩
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
  rw [hfs y (eball_subset_eball hle hy), hfs z (eball_subset_eball hle hz)]
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) ?_
  · have hyz : edist y z < R / 4 + R / 4 :=
      (edist_triangle_right y z (f x)).trans_lt (ENNReal.add_lt_add hy hz)
    obtain ⟨δ, hδ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt (lt_min hc hyz)
    have hm : MapsTo δ (Icc 0 1) (eball (f x) R) := fun t ht => by
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
      have h1 : edist (δ t) y < R / 4 + R / 4 := by
        rw [← hδ.source]
        exact (eVariationOn.edist_le δ ht h0).trans_lt (hlen.trans_le (min_le_right _ _))
      calc edist (δ t) (f x) ≤ edist (δ t) y + edist y (f x) := edist_triangle _ _ _
        _ < (R / 4 + R / 4) + R / 4 := ENNReal.add_lt_add h1 hy
        _ ≤ (R / 4 + R / 4) + (R / 4 + R / 4) := by gcongr; exact le_self_add
        _ = R := by
          rw [← two_mul, ← two_mul, ← mul_assoc, show (2 : ℝ≥0∞) * 2 = 4 by norm_num]
          exact ENNReal.mul_div_cancel (by simp) (by simp)
    have he : EqOn (f ∘ s ∘ δ) δ (Icc 0 1) := fun t ht => hfs _ (hm ht)
    refine LengthStructure.pathEDist_lt_iff.2 ⟨s ∘ δ, 0, 1,
      ⟨hs.comp hδ.continuousOn hm, zero_le_one, hδ.continuousOn.congr he⟩,
      congrArg s hδ.source, congrArg s hδ.target, ?_⟩
    rw [LengthStructure.comap_len, ofMetric_len, eVariationOn.eq_of_eqOn he]
    exact hlen.trans_le (min_le_left _ _)
  · have h := LengthStructure.pathEDist_le_pathEDist_comap (L := ofMetric Y) (f := f) (s y) (s z)
    rwa [pathEDist_ofMetric_eq_edist, hfs y (eball_subset_eball hle hy),
      hfs z (eball_subset_eball hle hz)] at h

/-- The topology of the metric given by the induced length structure is the topology of `X`. -/
theorem topology_comap_eq (hf : IsLocalHomeomorph f) :
    (inferInstance : TopologicalSpace X) =
      ((LengthStructure.emetricSpace (isCompatible_comap hf) :
        EMetricSpace X)).toUniformSpace.toTopologicalSpace := by
  set L := (ofMetric Y).comap f with hL
  let d : EMetricSpace X := (LengthStructure.emetricSpace (isCompatible_comap hf) : EMetricSpace X)
  refine TopologicalSpace.ext_nhds fun x => le_antisymm ?_ ?_
  · intro V hV
    obtain ⟨ε, hε, hεV⟩ := (EMetric.mem_nhds_iff (α := X) (x := x) (s := V)).1 hV
    obtain ⟨U, hU, h⟩ := exists_pathEDist_comap_eq hf x
    filter_upwards [hU, hf.continuous.continuousAt.preimage_mem_nhds (eball_mem_nhds (f x) hε)]
      with y hy hy'
    refine hεV ?_
    change L.pathEDist y x < ε
    rw [h y hy x (mem_of_mem_nhds hU)]
    exact hy'
  · intro V hV
    obtain ⟨ε, hε, h⟩ := (isCompatible_comap hf).exists_pathEDist_lt hV
    refine (EMetric.mem_nhds_iff (α := X) (x := x) (s := V)).2 ⟨ε, hε, fun y hy => h y ?_⟩
    rw [LengthStructure.pathEDist_comm]
    exact hy

/-! ### The lifted metric -/

variable (f) in
/-- **The lift of a length metric** by a local homeomorphism `f` from a Hausdorff space `X`: the
distance of two points is the infimum of the lengths of the images of the curves between them (D.
Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Example 3.4.4). The topology is
by definition the given topology of `X`. -/
@[reducible]
noncomputable def liftEMetricSpace (hf : IsLocalHomeomorph f) : EMetricSpace X :=
  .replaceTopology (LengthStructure.emetricSpace (isCompatible_comap hf) : EMetricSpace X)
    (topology_comap_eq hf)

/-- The distance of the lifted metric is the distance of the induced length structure. -/
theorem edist_liftEMetricSpace (hf : IsLocalHomeomorph f) (x y : X) :
    (liftEMetricSpace f hf).edist x y = ((ofMetric Y).comap f).pathEDist x y := rfl

theorem isLengthSpace_liftEMetricSpace (hf : IsLocalHomeomorph f) :
    letI := liftEMetricSpace f hf
    IsLengthSpace X :=
  letI := liftEMetricSpace f hf
  isLengthSpace_of_isometryEquiv (Y := ((ofMetric Y).comap f).Space)
    ⟨((ofMetric Y).comap f).toSpace, fun _ _ => rfl⟩

theorem isLocalIsometry_liftEMetricSpace (hf : IsLocalHomeomorph f) :
    letI := liftEMetricSpace f hf
    IsLocalIsometry f :=
  letI := liftEMetricSpace f hf
  hf.isLocalIsometry fun x => (exists_pathEDist_comap_eq hf x).imp fun _ h =>
    ⟨h.1, fun a ha b hb => (h.2 a ha b hb).symm⟩

end Topological

/-! ### Length metrics on a topological space -/

/-- An extended metric `d` on a topological space `X` is a **length metric on `X`** if it induces
the topology of `X` and is a length metric. -/
def IsLengthMetric {X : Type*} [T : TopologicalSpace X] (d : EMetricSpace X) : Prop :=
  d.toUniformSpace.toTopologicalSpace = T ∧ @IsLengthSpace X d.toPseudoEMetricSpace

/-- The metric of a length space is a length metric for its topology. -/
theorem isLengthMetric_self (X : Type*) [d : EMetricSpace X] [h : IsLengthSpace X] :
    IsLengthMetric d := ⟨rfl, h⟩

section Lift

variable {X Y : Type*} [EMetricSpace Y] [IsLengthSpace Y] {f : X → Y}

theorem isLengthMetric_liftEMetricSpace [TopologicalSpace X] [T2Space X]
    (hf : IsLocalHomeomorph f) : IsLengthMetric (liftEMetricSpace f hf) :=
  ⟨rfl, isLengthSpace_liftEMetricSpace hf⟩

/-- **Uniqueness of the lifted metric**: a length metric of `X` for which `f` preserves the length
of curves is the lifted metric. -/
theorem eq_liftEMetricSpace [d : EMetricSpace X] [IsLengthSpace X] (hf : IsLocalHomeomorph f)
    (h : IsArcwiseIsometry f) : d = liftEMetricSpace f hf := by
  refine EMetricSpace.ext ?_
  ext x y
  exact h.edist_eq_pathEDist_comap x y

/-- **Existence and uniqueness of the lifted metric** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Example 3.4.4 and Exercise 3.4.5). Let `f` be a local homeomorphism from a
Hausdorff space `X` to a length space `Y`. There is exactly one length metric on `X` that induces
the topology of `X` and for which `f` is a local isometry. -/
theorem existsUnique_isLengthMetric_isLocalIsometry [TopologicalSpace X] [T2Space X]
    (hf : IsLocalHomeomorph f) : ∃! d : EMetricSpace X, IsLengthMetric d ∧
      @IsLocalIsometry X Y d.toPseudoEMetricSpace _ f := by
  refine ⟨liftEMetricSpace f hf, ⟨isLengthMetric_liftEMetricSpace hf,
    isLocalIsometry_liftEMetricSpace hf⟩, ?_⟩
  rintro d ⟨⟨rfl, h1⟩, h2⟩
  exact eq_liftEMetricSpace hf h2.isArcwiseIsometry

/-- **An arcwise isometry that is a local homeomorphism is a local isometry** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 3.5.2). -/
theorem IsArcwiseIsometry.isLocalIsometry [EMetricSpace X] [IsLengthSpace X]
    (h : IsArcwiseIsometry f) (hf : IsLocalHomeomorph f) : IsLocalIsometry f := by
  have h1 := isLocalIsometry_liftEMetricSpace hf
  rwa [← eq_liftEMetricSpace hf h] at h1

variable (f) in
/-- The lift of a length metric to a connected space, as a metric with finite distances. -/
@[reducible]
noncomputable def liftMetricSpace [TopologicalSpace X] [T2Space X] [PreconnectedSpace X]
    (hf : IsLocalHomeomorph f) : MetricSpace X :=
  letI := liftEMetricSpace f hf
  metricSpaceOfPreconnectedSpace X

section Finite

variable [TopologicalSpace X] [T2Space X] [PreconnectedSpace X]

theorem liftMetricSpace_toEMetricSpace (hf : IsLocalHomeomorph f) :
    (liftMetricSpace f hf).toEMetricSpace = liftEMetricSpace f hf :=
  EMetricSpace.ext rfl

theorem isLengthSpace_liftMetricSpace (hf : IsLocalHomeomorph f) :
    letI := liftMetricSpace f hf
    IsLengthSpace X := isLengthSpace_liftEMetricSpace hf

theorem isLocalIsometry_liftMetricSpace (hf : IsLocalHomeomorph f) :
    letI := liftMetricSpace f hf
    IsLocalIsometry f := isLocalIsometry_liftEMetricSpace hf

end Finite

end Lift

/-! ### Maps over the base -/

section Deck

variable {X X' Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace X'] [PseudoEMetricSpace Y]
  [IsLengthSpace X] [IsLengthSpace X'] {f : X → Y} {f' : X' → Y}

/-- **Homeomorphisms over the base are isometries.** Let `f : X → Y` and `f' : X' → Y` preserve the
length of curves, for example two coverings that are local isometries. A homeomorphism `e : X ≃ₜ X'`
with `f' ∘ e = f` is an isometry. -/
theorem isometry_of_comp_eq (hf : IsArcwiseIsometry f) (hf' : IsArcwiseIsometry f') {e : X ≃ₜ X'}
    (h : f' ∘ e = f) : Isometry e :=
  (hf'.of_comp (h ▸ hf) e.continuous).isometry_homeomorph

/-- The **deck transformations** of an arcwise isometry of length spaces are isometries. -/
theorem isometry_of_mem_deck (hf : IsArcwiseIsometry f) {e : X ≃ₜ X} (h : e ∈ deck f) :
    Isometry e := isometry_of_comp_eq hf hf (deck.mem_iff.1 h)

/-- **The group of deck transformations acts by isometries** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Section 3.4.2). -/
theorem isIsometricSMul_deck (hf : IsArcwiseIsometry f) : IsIsometricSMul (deck f) X :=
  ⟨fun e => isometry_of_mem_deck hf e.2⟩

end Deck

end TopComb.MetricCoverings
