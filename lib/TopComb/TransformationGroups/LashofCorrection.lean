module

public import TopComb.TransformationGroups.LashofGauge
public import TopComb.TransformationGroups.LashofAverage

/-!
# Removing dependence on the free parameter

Write `r(g,e,x) = u(e,x) / u(ge,gx)` for the action in coordinates on
`EG × X`. Its variation with respect to `e` has a continuous logarithm even
when the chosen points `u` are discontinuous. Haar averaging provides a
continuous multiplier for which the new action depends only on `g` and `x`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TopComb.Lashof

open AbelianBundle

variable {G E X A : Type*} [Group G] [MulAction G E] [MulAction G X] [CommGroup A]

/-- Action determined by a change of points in the fibres. -/
def ratio (u : E × X → A) (g : G) (e : E) (x : X) : A :=
  u (e, x) / u (g • e, g • x)

theorem ratio_mul (u : E × X → A) (g h : G) (e : E) (x : X) :
    ratio u (g * h) e x = ratio u g (h • e) (h • x) * ratio u h e x := by
  unfold ratio
  rw [mul_smul, mul_smul, mul_comm, div_mul_div_cancel]

/-- The ratio between the action at `e` and that at the chosen point. -/
def variation (o : E) (u : E × X → A) (z : E × G × X) : A :=
  ratio u z.2.1 z.1 z.2.2 / ratio u z.2.1 o z.2.2

theorem variation_mul (o : E) (u : E × X → A) (e : E) (g h : G) (x : X) :
    variation o u (e, g * h, x) =
      variation o u (h • e, g, h • x) / variation o u (h • o, g, h • x) *
        variation o u (e, h, x) := by
  unfold variation
  rw [ratio_mul, ratio_mul, div_div_div_cancel_right, div_mul_div_comm]

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [TopologicalSpace A] [IsTopologicalGroup A]

/-- A continuous correction making the action independent of the parameter. -/
theorem correct_ratio [TopologicalSpace E] [PreconnectedSpace E] [ContinuousSMul G E]
    [CompactSpace G] [CompactSpace A] (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)
    (o : E) (hE : (ContinuousMap.const E o).Homotopic (ContinuousMap.id E))
    (u : E × X → A) (hu : Continuous (variation (G := G) o u)) :
    ∃ M : C(E × X, A), ∀ (g : G) e x,
      ratio (u / ⇑M) g e x = ratio (u / ⇑M) g o x := by
  obtain ⟨M, hM⟩ := average_cocycle hA o hE ⟨_, hu⟩
    (fun _ _ => div_self' _) (variation_mul o u)
  have h0 (x : X) : M (o, x) = 1 := by
    have h := hM o 1 x
    simpa only [ContinuousMap.coe_mk, variation, div_self', one_mul] using h
  refine ⟨M, fun g e x => ?_⟩
  have hm : M (e, x) = M (g • e, g • x) / M (g • o, g • x) *
      (ratio u g e x / ratio u g o x) := hM e g x
  unfold ratio at hm ⊢
  simp only [Pi.div_apply, hm, h0, div_one]
  apply Additive.ofMul.injective
  simp only [ofMul_div, ofMul_mul]
  abel

variable [ContinuousSMul G X]

/-- Compatibility of a choice of points on `EG × X` with an ordinary bundle
on the orbit space and a prescribed system of local charts on `X`. -/
def InCharts (t : X → X → A) (b : Data Unit (Borel G X) A) (u : MilnorJoin G × X → A) : Prop :=
  ∀ w : MilnorJoin G × X, ContinuousAt (fun z => t w.2 z.2 /
    b.frame (orbitMap G X w) (orbitMap G X z) / u z) w

namespace InCharts

variable {t : X → X → A} {b : Data Unit (Borel G X) A} {u : MilnorJoin G × X → A}

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- A continuous change of points preserves compatibility with the local charts. -/
theorem div (h : InCharts t b u) (M : C(MilnorJoin G × X, A)) : InCharts t b (u / ⇑M) := by
  intro w
  refine ((h w).mul M.continuous.continuousAt).congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.div_apply, Pi.mul_apply, div_div_eq_mul_div, div_mul_eq_mul_div]

/-- In charts the action is jointly continuous, including in the auxiliary point. -/
theorem action (h : InCharts t b u) (p : MilnorJoin G × G × X) :
    ContinuousAt (fun z : MilnorJoin G × G × X =>
      t (p.2.1 • p.2.2) (z.2.1 • z.2.2) * ratio u z.2.1 z.1 z.2.2 / t p.2.2 z.2.2) p := by
  let w (z : MilnorJoin G × G × X) := (z.1, z.2.2)
  let v (z : MilnorJoin G × G × X) := z.2.1 • w z
  have hw : Continuous w := continuous_fst.prodMk continuous_snd.snd
  have hv : Continuous v := continuous_snd.fst.smul hw
  have h₁ := (h (v p)).comp (f := v) hv.continuousAt
  have h₂ := (h (w p)).comp (f := w) hw.continuousAt
  refine (h₁.div' h₂).congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.div_apply, Function.comp_apply, v, orbitMap_smul, w, Prod.smul_snd, ratio]
  rw [show z.2.1 • (z.1, z.2.2) = (z.2.1 • z.1, z.2.1 • z.2.2) from rfl]
  apply Additive.ofMul.injective
  simp only [ofMul_div, ofMul_mul]
  abel

/-- The base chart factors cancel after dividing by the action at a fixed parameter. -/
theorem continuous_variation (h : InCharts t b u) (o : MilnorJoin G) :
    Continuous (variation (G := G) o u) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hc := (h.action (o, p.2)).comp (f := fun z : MilnorJoin G × G × X => (o, z.2))
    (x := p) (continuous_const.prodMk continuous_snd).continuousAt
  refine ((h.action p).div' hc).congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.div_apply, Function.comp_apply, variation, div_div_div_cancel_right]
  apply Additive.ofMul.injective
  simp only [ofMul_div, ofMul_mul]
  abel

/-- Transport an ordinary bundle back to an equivariant bundle once a comparison
over the free parameter has been chosen. The prescribed underlying charts are retained. -/
theorem descend [CompactSpace G] [CompactSpace A]
    (hA : TopologicalGroup.IsFiniteDimRealLieGroup A) (h : InCharts t b u)
    (ht : ∀ x, ∀ᶠ y in 𝓝 x, ContinuousAt (fun z => t x z / t y z) y) :
    ∃ d : Data G X A, d.frame = t ∧ alpha G X A (classOf d) = classOf b := by
  have := contractible G
  let o := origin G
  obtain ⟨M, hM⟩ := correct_ratio hA o (contraction G) u (h.continuous_variation o)
  let v := u / ⇑M
  have hv := h.div M
  let d : Raw G X A := (fun z => ratio v z.1 o z.2, t)
  have hd : Compatible d := by
    refine ⟨fun g k x => ?_, ht, fun p => ?_⟩
    · change ratio v (g * k) o x = ratio v g o (k • x) * ratio v k o x
      rw [ratio_mul, show ratio v g (k • o) (k • x) = ratio v g o (k • x) from hM _ _ _]
    · exact (hv.action (o, p)).comp (f := fun z : G × X => (o, z))
        (continuous_const.prodMk continuous_id).continuousAt
  refine ⟨⟨d, hd⟩, rfl, (alpha_eq_iff _ _).mpr ⟨v, fun g z => ?_, hv⟩⟩
  exact (hM g z.1 z.2).symm

end InCharts

end TopComb.Lashof
