module

public import TopComb.TransformationGroups.LashofGauge
public import TopComb.TransformationGroups.LashofAverage

/-!
# Injectivity in the Lashof–May–Segal comparison

If a Borel bundle is trivial, its trivialization on `EG × X` need not be pulled
back from `X`. Divide the trivialization by its value at a fixed vertex to obtain
a continuous variation. Averaging the based logarithm of that variation gives
the correction that makes the trivialization descend to `X`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TopComb.Lashof

open AbelianBundle

variable {G A X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [CompactSpace G] [CompactSpace A]
  (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)

include hA in
/-- A trivialization of the Borel image yields an equivariant trivialization.
The source bundle need not be numerable. -/
theorem trivial_of_borel (d : Data G X A) (ht : alpha G X A (classOf d) = 1) :
    classOf d = 1 := by
  have := contractible G
  let o := origin G
  obtain ⟨u, hu, hc⟩ := (alpha_eq_iff d 1).mp (ht.trans (map_one classOf).symm)
  have hcu (w : MilnorJoin G × X) :
      ContinuousAt (fun z => d.frame w.2 z.2 / u z) w := by
    simpa only [show (1 : Data Unit (Borel G X) A).frame = fun _ _ => 1 from rfl,
      div_one] using hc w
  have hv (x : X) : ContinuousAt (fun z => d.frame x z / u (o, z)) x :=
    (hcu (o, x)).comp (f := fun z => (o, z)) (continuous_const.prodMk continuous_id).continuousAt
  let f : C(MilnorJoin G × X, A) := ⟨fun z => u z / u (o, z.2), by
    refine continuous_iff_continuousAt.mpr fun w => ?_
    have h := (hv w.2).comp (f := Prod.snd) (x := w) continuous_snd.continuousAt
    exact (h.div' (hcu w)).congr (Eventually.of_forall fun _ => div_div_div_cancel_left _ _ _)⟩
  have he (g : G) (e : MilnorJoin G) (x : X) :
      f (g • e, g • x) / f (g • o, g • x) = f (e, x) := by
    have h : u (e, x) / u (g • e, g • x) = u (o, x) / u (g • o, g • x) :=
      (hu g (e, x)).symm.trans (hu g (o, x))
    change u (g • e, g • x) / u (o, g • x) / (u (g • o, g • x) / u (o, g • x)) =
      u (e, x) / u (o, x)
    rw [div_div_div_cancel_right, div_eq_div_iff_mul_eq_mul, mul_comm]
    exact (div_eq_div_iff_mul_eq_mul.mp h).symm
  obtain ⟨M, hM⟩ := average_trivialization hA o (contraction G) f (fun _ => div_self' _) he
  apply (QuotientGroup.eq_one_iff (N := gauge G X A) d).mpr
  refine ⟨fun x => M x * u (o, x), fun g x => ?_, fun x => ?_⟩
  · change d.act (g, x) = M x * u (o, x) / (M (g • x) * u (o, g • x))
    rw [hu g (o, x), hM, mul_assoc]
    change u (o, x) / u (g • o, g • x) =
      M x * u (o, x) / (M x * (u (g • o, g • x) / u (o, g • x) * u (o, g • x)))
    rw [div_mul_cancel, div_eq_div_iff_mul_eq_mul]
    ac_rfl
  · refine ((hv x).div' M.continuous.continuousAt).congr (Eventually.of_forall fun z => ?_)
    exact (div_mul_eq_div_div_swap _ _ _).symm

variable (G X) in
include hA in
/-- **Injectivity** for all equivariant principal bundles and arbitrary bases.
Compactness of the acting group suffices. -/
theorem alpha_injective : Function.Injective (alpha G X A) := by
  apply (injective_iff_map_eq_one _).mpr
  intro c
  induction c using QuotientGroup.induction_on with
  | H d => exact trivial_of_borel hA d

end TopComb.Lashof
