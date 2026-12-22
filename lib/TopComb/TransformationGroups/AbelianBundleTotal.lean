module

public import TopComb.TransformationGroups.AbelianBundlePoints

/-!
# Realization of coordinate descriptions

The underlying set is a product. Its topology is specified by transporting neighborhoods
in the local coordinates, which are compatible by the change-of-chart condition. The
cocycle gives a continuous action, and the resulting space is a principal bundle.
-/

@[expose] public section

noncomputable section

open Filter Topology Set

namespace TopComb.AbelianBundle.Data

variable {G X A : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]

/-- Underlying set with the origin of each torsor chosen by the representative. -/
@[ext] structure Total (d : Data G X A) where
  base : X
  label : A

namespace Total

variable (d : Data G X A)

/-- Coordinates in the chart at `x`. -/
def chart (x : X) (w : Total d) : A × X := (w.label * d.frame x w.base, w.base)

/-- Inverse coordinates in the chart at `x`. -/
def unchart (x : X) (w : A × X) : Total d := ⟨w.2, w.1 / d.frame x w.2⟩

@[simp] theorem chart_unchart (x : X) (w : A × X) :
    chart d x (unchart d x w) = w := by simp [chart, unchart]

@[simp] theorem unchart_chart (x : X) (w : Total d) :
    unchart d x (chart d x w) = w := by simp [chart, unchart]

private theorem transition (x y : X) (z : A × X)
    (h : ContinuousAt (fun t => d.frame x t / d.frame y t) z.2) :
    ContinuousAt (chart d x ∘ unchart d y) z := by
  have hc := continuous_fst.continuousAt.mul
    (h.comp (f := Prod.snd) (x := z) continuous_snd.continuousAt)
  refine (hc.prodMk continuous_snd.continuousAt).congr (Eventually.of_forall fun w => ?_)
  change (w.1 * (d.frame x w.2 / d.frame y w.2), w.2) =
    (w.1 / d.frame y w.2 * d.frame x w.2, w.2)
  rw [← mul_div_assoc, div_mul_eq_mul_div]

def neighborhoods (w : Total d) : Filter (Total d) :=
  Filter.map (unchart d w.base) (𝓝 (chart d w.base w))

instance : TopologicalSpace (Total d) := TopologicalSpace.mkOfNhds (neighborhoods d)

theorem nhds_eq (w : Total d) :
    𝓝 w = Filter.map (unchart d w.base) (𝓝 (chart d w.base w)) := by
  refine TopologicalSpace.nhds_mkOfNhds (neighborhoods d) w (fun t => ?_) ?_
  · unfold neighborhoods
    simpa using (Filter.map_mono (m := unchart d t.base) (pure_le_nhds (chart d t.base t)))
  · intro t U hU
    change ∀ᶠ z in 𝓝 (chart d t.base t), unchart d t.base z ∈ U at hU
    change ∀ᶠ z in 𝓝 (chart d t.base t), U ∈ neighborhoods d (unchart d t.base z)
    have ho : ∀ᶠ z in 𝓝 (chart d t.base t),
        ContinuousAt (fun u => d.frame t.base u / d.frame z.2 u) z.2 :=
      (continuous_snd.continuousAt (x := chart d t.base t)).eventually
        (p := fun y : X => ContinuousAt (fun z => d.frame t.base z / d.frame y z) y)
        (d.overlap t.base)
    filter_upwards [ho, hU.eventually_nhds] with z hz hu
    let b := unchart d t.base z
    have hc := transition d t.base b.base (chart d b.base b) hz
    have he : (chart d t.base ∘ unchart d b.base) (chart d b.base b) = z := by
      simp only [Function.comp_apply, unchart_chart]
      exact chart_unchart _ _ _
    rw [← he] at hu
    change ∀ᶠ a in 𝓝 (chart d b.base b), unchart d b.base a ∈ U
    simpa only [Function.comp_apply, unchart_chart] using hc.eventually hu

theorem chart_continuousAt (x : X) (w : Total d)
    (h : ContinuousAt (fun t => d.frame x t / d.frame w.base t) w.base) :
    ContinuousAt (chart d x) w := by
  unfold ContinuousAt
  rw [nhds_eq, tendsto_map'_iff]
  have hc := transition d x w.base (chart d w.base w) h
  unfold ContinuousAt at hc
  simpa only [Function.comp_apply, unchart_chart] using hc

theorem chart_center (w : Total d) : ContinuousAt (chart d w.base) w :=
  chart_continuousAt d _ _ (d.overlap w.base).self_of_nhds

theorem of_chart {Z : Type*} [TopologicalSpace Z] {f : Z → Total d} {z : Z}
    (h : ContinuousAt (chart d (f z).base ∘ f) z) : ContinuousAt f z := by
  unfold ContinuousAt
  rw [nhds_eq]
  have hh := Filter.map_mono (m := unchart d (f z).base) h
  rw [Filter.map_map] at hh
  have he : unchart d (f z).base ∘ chart d (f z).base ∘ f = f := by
    funext y
    simp
  rw [he] at hh
  exact hh

theorem unchart_continuousAt (x : X) (w : A × X)
    (h : ContinuousAt (fun t => d.frame x t / d.frame w.2 t) w.2) :
    ContinuousAt (unchart d x) w := by
  apply of_chart
  apply transition
  simpa only [Pi.inv_def, inv_div, unchart] using h.inv

theorem continuous_base : Continuous (base : Total d → X) :=
  continuous_iff_continuousAt.mpr fun w => (chart_center d w).snd

instance : MulAction A (Total d) where
  smul a w := ⟨w.base, a * w.label⟩
  one_smul w := Total.ext rfl (one_mul w.label)
  mul_smul a b w := Total.ext rfl (mul_assoc a b w.label)

instance : ContinuousSMul A (Total d) where
  continuous_smul := by
    refine continuous_iff_continuousAt.mpr fun w => of_chart d ?_
    have hc := (chart_center d w.2).comp (f := Prod.snd) (x := w) continuous_snd.continuousAt
    exact ((continuous_fst.continuousAt.mul hc.fst).prodMk hc.snd).congr
      (Eventually.of_forall fun z => Prod.ext (mul_assoc _ _ _).symm rfl)

/-- The action on the total space, defined by the given cocycle. -/
abbrev action : MulAction G (Total d) where
  smul g w := ⟨g • w.base, d.act (g, w.base) * w.label⟩
  one_smul w := Total.ext (one_smul G w.base)
    (show d.act (1, w.base) * w.label = w.label by simp)
  mul_smul g h w := Total.ext (mul_smul g h w.base)
    (show d.act (g*h, w.base) * w.label = d.act (g, h • w.base) * (d.act (h, w.base) * w.label)
      by rw [d.law, mul_assoc])

attribute [local instance] action

theorem continuous_action [ContinuousSMul G X] : ContinuousSMul G (Total d) where
  continuous_smul := by
    refine continuous_iff_continuousAt.mpr fun w => of_chart d ?_
    have hc := (chart_center d w.2).comp (f := Prod.snd) (x := w) continuous_snd.continuousAt
    have hp := continuous_fst.continuousAt.prodMk hc.snd
    have hu := (d.action _).comp hp
    refine ((hu.mul hc.fst).prodMk (hp.fst.smul hp.snd)).congr (Eventually.of_forall fun z => ?_)
    refine Prod.ext ?_ rfl
    change (d.frame (w.1 • w.2.base) (z.1 • z.2.base) * d.act (z.1, z.2.base) /
      d.frame w.2.base z.2.base) * (z.2.label * d.frame w.2.base z.2.base) =
      d.act (z.1, z.2.base) * z.2.label * d.frame (w.1 • w.2.base) (z.1 • z.2.base)
    rw [mul_comm z.2.label, ← mul_assoc, div_mul_cancel]
    ac_rfl

/-- The coordinate topology has the required principal bundle charts. -/
theorem principal : HasEquivariantCharts A (base : Total d → X) := by
  refine ⟨continuous_base d, fun x => ?_⟩
  let U := interior {y | ContinuousAt (fun z => d.frame x z / d.frame y z) y}
  have hx : x ∈ U := mem_interior_iff_mem_nhds.mpr (d.overlap x)
  let e : A × U ≃ₜ ↥((base : Total d → X) ⁻¹' U) := {
    toFun z := ⟨unchart d x (z.1, z.2.val), z.2.property⟩
    invFun w := ((chart d x w.val).1, ⟨w.val.base, w.property⟩)
    left_inv z := by
      apply Prod.ext
      · exact div_mul_cancel _ _
      · rfl
    right_inv w := Subtype.ext (unchart_chart d x w.val)
    continuous_toFun := by
      refine continuous_iff_continuousAt.mpr fun z => IsInducing.subtypeVal.continuousAt_iff.mpr ?_
      exact (unchart_continuousAt d x (z.1, z.2.val) (interior_subset z.2.property)).comp
        (f := fun y : A × U => (y.1, y.2.val)) (x := z)
        (continuous_fst.continuousAt.prodMk continuous_snd.subtype_val.continuousAt)
    continuous_invFun := by
      refine continuous_iff_continuousAt.mpr fun w => ?_
      have hc := (chart_continuousAt d x w.val (interior_subset w.property)).comp
        (continuousAt_subtype_val (x := w))
      exact hc.fst.prodMk (IsInducing.subtypeVal.continuousAt_iff.mpr hc.snd) }
  refine ⟨⟨U, isOpen_interior, e, fun _ => rfl⟩, fun a b y => ?_, hx⟩
  exact Total.ext rfl (mul_div_assoc _ _ _)

/-- Every coordinate description realizes a genuine equivariant principal bundle. -/
theorem bundle [ContinuousSMul G X] :
    IsTwistedBundle (1 : G →* MulAut A) (base : Total d → X) where
  continuous_aut := continuous_snd
  principal := principal d
  continuous_fiber := inferInstance
  continuous_total := continuous_action d
  continuous_base := inferInstance
  proj_smul _ _ := rfl
  twist _ _ _ := Total.ext rfl (mul_left_comm _ _ _)

/-- The original coordinates present the realized bundle. -/
theorem presents : Presents d (base : Total d → X) (fun x => ⟨x, 1⟩) where
  over _ := rfl
  move _ _ := rfl
  smooth x := by
    filter_upwards [d.overlap x] with y hy
    have hc := (unchart_continuousAt d x (1, y) hy).comp
      (f := fun z => (1, z)) (continuous_const.prodMk continuous_id).continuousAt
    refine hc.congr (Eventually.of_forall fun z => ?_)
    exact Total.ext rfl (by change 1 / d.frame x z = (d.frame x z)⁻¹ * 1; simp)

end Total

end TopComb.AbelianBundle.Data
