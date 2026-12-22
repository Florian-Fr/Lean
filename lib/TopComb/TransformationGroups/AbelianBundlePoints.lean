module

public import TopComb.TransformationGroups.AbelianBundleClasses

/-!
# Local coordinates for principal bundles

A choice of one point in each fibre can be corrected on a neighborhood of each base
point to give a continuous local section. This works for any topological group. For
abelian structure group it supplies the coordinates used in the group of bundle classes.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace TopComb.AbelianBundle

section Principal

variable {K E X Y : Type*} [Group K] [TopologicalSpace K] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace E] [MulAction K E] {p : E → X}

/-- The element comparing two continuous lifts of the same map is continuous. -/
theorem continuousAt_ratio [IsTopologicalGroup K] (h : HasEquivariantCharts K p)
    {u v : Y → E} {y : Y} (hu : ContinuousAt u y) (hv : ContinuousAt v y)
    (k : Y → K) (he : ∀ z, k z • v z = u z) : ContinuousAt k y := by
  let f : Y → translationDomain K E := fun z => ⟨(v z, u z), k z, he z⟩
  have hf : ContinuousAt f y :=
    IsInducing.subtypeVal.continuousAt_iff.mpr (hv.prodMk hu)
  refine (h.continuous_translationFunction.continuousAt.comp hf).congr
    (Eventually.of_forall fun z => ?_)
  exact translationFunction_eq (fun _ _ hg => h.eq_one_of_smul_eq hg) (he z)

omit [TopologicalSpace K] [TopologicalSpace E] in
/-- Uniqueness of the group element comparing two lifts. -/
theorem ratio_unique (hfree : ∀ (g : K) (x : E), g • x = x → g = 1)
    {g k : K} {z : E} (he : g • z = k • z) : g = k := by
  have h : (k⁻¹ * g) • z = z := by rw [mul_smul, he, inv_smul_smul]
  exact (inv_mul_eq_one.mp (hfree _ _ h)).symm

/-- A choice of points, with local corrections `k x` normalised at `x`. -/
structure Points (K : Type*) [Group K] [MulAction K E] (p : E → X) where
  point : X → E
  over : ∀ x, p (point x) = x
  k : X → X → K
  diag : ∀ x, k x x = 1
  smooth : ∀ x, ∀ᶠ y in 𝓝 x, ContinuousAt (fun z => k x z • point z) y

/-- Equivariant charts give local corrections of the chosen points. -/
def points (h : HasEquivariantCharts K p) : Points K p := by
  choose c hc hx using h.exists_chart
  let s (x : X) := c x (1, ⟨x, hx x⟩)
  have hs (x : X) : p (s x) = x := (c x).proj_apply _
  let k (x y : X) := ((c x).groupCoord (s y))⁻¹
  refine ⟨s, hs, k, fun x => ?_, fun x => ?_⟩
  · simp [k, s, BundleChart.groupCoord, BundleChart.proj_apply]
  · have he (y : (c x).base) : k x y • s y = c x (1, y) := by
      have hy : p (s y) ∈ (c x).base := by rw [hs]; exact y.2
      have h' : ((c x).inv (s y) hy).2 = y := Subtype.ext
        (((c x).coe_inv_snd _ hy).trans (hs y))
      have h'' := (hc x).groupCoord_smul hy
      rw [h'] at h''
      exact (inv_smul_eq_iff.mpr h''.symm)
    have ht : ContinuousOn (fun z => k x z • s z) (c x).base := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact ((c x).continuous_apply.comp (continuous_const.prodMk continuous_id)).congr
        fun y => (he y).symm
    filter_upwards [(c x).isOpen_base.eventually_mem (hx x)] with y hy
    exact (c x).isOpen_base.continuousOn_iff.mp ht hy

namespace Points

variable (s : Points K p)

omit [TopologicalSpace K] in
/-- In a corrected chart, the chosen lift agrees at its centre with the local section. -/
theorem continuousAt_center (x : X) :
    ContinuousAt (fun z => s.k x z • s.point z) x := (s.smooth x).self_of_nhds

theorem overlap [IsTopologicalGroup K] (h : HasEquivariantCharts K p) (x : X) :
    ∀ᶠ y in 𝓝 x, ContinuousAt (fun z => s.k x z / s.k y z) y := by
  filter_upwards [s.smooth x] with y hy
  refine continuousAt_ratio h hy (s.continuousAt_center y) _ (fun z => ?_)
  rw [← mul_smul, div_mul_cancel]

end Points

end Principal

variable {G A X E : Type*} [Group G] [TopologicalSpace G] [CommGroup A] [TopologicalSpace A]
  [IsTopologicalGroup A] [TopologicalSpace X] [TopologicalSpace E]
  [MulAction G X] [MulAction G E] [MulAction A E] {p : E → X}

/-- A coordinate description of a given equivariant principal bundle. The `act` function
records how the action moves the chosen points. Dividing them by the chart coordinates
recovers continuous sections on neighborhoods. -/
structure Presents (d : Data G X A) (p : E → X) (s : X → E) : Prop where
  over : ∀ x, p (s x) = x
  move : ∀ (g : G) x, d.act (g, x) • s (g • x) = g • s x
  smooth : ∀ x, ∀ᶠ y in 𝓝 x, ContinuousAt (fun z => (d.frame x z)⁻¹ • s z) y

/-- Every equivariant principal bundle with abelian structure group has a representative. -/
theorem exists_presentation (h : IsTwistedBundle (1 : G →* MulAut A) p) :
    ∃ (d : Data G X A) (s : X → E), Presents d p s := by
  let c := points h.principal
  let s := c.point
  have he (g : G) (x : X) : p (s (g • x)) = p (g • s x) := by
    rw [h.proj_smul, show p (s x) = x from c.over x]
    exact c.over _
  choose r hr using fun g x => h.principal.exists_smul_eq (he g x)
  let d : Raw G X A := (fun a => r a.1 a.2, fun x z => (c.k x z)⁻¹)
  have hf (a : A) (e : E) : a • e = e → a = 1 := fun ha => h.principal.eq_one_of_smul_eq ha
  have hd : Compatible d := by
    refine ⟨fun g k x => ?_, fun x => ?_, fun q => ?_⟩
    · change r (g * k) x = r g (k • x) * r k x
      apply ratio_unique hf (z := s ((g * k) • x))
      rw [hr, mul_comm, mul_smul g k _, mul_smul g k x, mul_smul, hr]
      rw [← hr k x, h.twist]
      rfl
    · filter_upwards [c.overlap h.principal x] with y hy
      refine hy.inv.congr (Eventually.of_forall fun z => ?_)
      simp [d, div_eq_mul_inv, mul_comm]
    · let := h.continuous_total
      let := h.continuous_base
      have hu := continuous_fst.continuousAt.smul
        ((c.continuousAt_center q.2).comp (continuous_snd.continuousAt (x := q)))
      have hv := (c.continuousAt_center (q.1 • q.2)).comp
        (f := fun z : G × X => z.1 • z.2) (x := q)
        (continuous_fst.smul continuous_snd).continuousAt
      refine continuousAt_ratio h.principal hu hv _ (fun z => ?_)
      change ((c.k _ _)⁻¹ * r z.1 z.2 / (c.k _ _)⁻¹) •
        (c.k _ _ • s (z.1 • z.2)) = z.1 • (c.k _ _ • s z.2)
      rw [← mul_smul, h.twist]
      change _ = c.k _ _ • (z.1 • s z.2)
      rw [← hr, ← mul_smul]
      congr 1
      simp [div_eq_mul_inv, mul_comm, mul_left_comm]
  refine ⟨⟨d, hd⟩, s, c.over, hr, fun x => ?_⟩
  simpa only [Data.frame, d, inv_inv] using c.smooth x

end TopComb.AbelianBundle
