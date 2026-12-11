module

public import TopComb.SphericalCodes.Covering
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import TopComb.Rips.Angular
public import TauCeti.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Volumes of cones

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/ConeVolume.lean`.
-/

noncomputable section
open MeasureTheory Set Metric
namespace TopComb.Rips

open scoped RealInnerProductSpace ENNReal
variable {d : ℕ}
abbrev Y (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Plane (d : ℕ) := Y d × ℝ
def coords (v : E d) : Plane d := (WithLp.toLp 2 (fun i => v i.succ),v 0)
theorem coords_mp : MeasurePreserving (coords (d := d)) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).comp
    (PiLp.volume_preserving_ofLp (Fin (d+1)))
  have h' := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (Fin d → ℝ)))).comp h
  have hh := ((PiLp.volume_preserving_toLp (Fin d)).prod (MeasurePreserving.id (volume : Measure ℝ))).comp h'
  convert hh using 1
  ext v i <;> simp [coords,MeasurableEquiv.piFinSuccAbove,Fin.tail]

theorem coords_sq (v : E d) : ‖(coords v).1‖^2 + (coords v).2^2 = ‖v‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,coords]
  rw [Fin.sum_univ_succ]; exact add_comm _ _

def axis (d : ℕ) : E d := EuclideanSpace.single 0 1
def rot (x : S d) := (ℝ ∙ (x.val - axis d))ᗮ.reflection
def chart (x : S d) (v : E d) := coords (rot x v)
theorem chart_mp (x : S d) : MeasurePreserving (chart x) := coords_mp.comp (rot x).measurePreserving
theorem chart_sq (x : S d) (v : E d) : ‖(chart x v).1‖^2 + (chart x v).2^2 = ‖v‖^2 := by
  simp [chart,coords_sq]
theorem chart_axis (x : S d) (v : E d) : (chart x v).2 = ⟪x.val,v⟫ := by
  rw [← (rot x).inner_map_map,show rot x x.val = axis d from Submodule.reflection_sub (by simp [axis])]
  simp [chart,coords,axis]

def round (d : ℕ) := {v : Plane d | ‖v.1‖^2 + v.2^2 ≤ 1}
def doubleCone (d : ℕ) (a : ℝ) := round d ∩ {v | a*‖v.1‖ < |v.2|}
theorem measurable_round : MeasurableSet (round d) := measurableSet_le (by fun_prop) (by fun_prop)
theorem measurable_cone (a : ℝ) : MeasurableSet (doubleCone d a) :=
  measurable_round.inter (measurableSet_lt (by fun_prop) (by fun_prop))
theorem chart_round (x : S d) : chart x ⁻¹' round d = closedBall 0 1 := by
  ext v; simp only [mem_preimage,round,mem_ofPred_eq,chart_sq,mem_closedBall_zero_iff]
  constructor <;> intro h <;> nlinarith [norm_nonneg v]

def shear (a b : ℝ) (p : Plane d) : Plane d := (b • p.1,p.2-a*‖p.1‖)
theorem shear_mp (a b : ℝ) (hb : 0 < b) : MeasurePreserving (shear (d := d) a b) volume
    (ENNReal.ofReal (b^d)⁻¹ • volume) := by
  let μ := (volume : Measure (Y d))
  have h : MeasurePreserving (fun y : Y d => b • y) μ (ENNReal.ofReal (b^d)⁻¹ • μ) :=
    ⟨by fun_prop,by simpa [μ,abs_of_pos hb] using Measure.map_addHaar_smul μ hb.ne'⟩
  have hh := h.skew_product (μc := (volume : Measure ℝ)) (μd := volume)
    (g := fun y t => t-a*‖y‖) (by fun_prop)
    (Filter.Eventually.of_forall (fun y => by simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ) (-(a*‖y‖))).map_eq))
  rw [Measure.prod_smul_left] at hh
  exact hh

/-- A shear in the axial direction followed by transverse dilation
puts the two truncated cones into disjoint halves of the ball. -/
theorem cone_volume (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (he : b^2 = 1+a^2) :
    volume (doubleCone d a) ≤ ENNReal.ofReal (b^d)⁻¹ * volume (round d) := by
  let P := round d ∩ {v | 0 < v.2}
  let N := round d ∩ {v | v.2 < 0}
  have mp : MeasurableSet P := measurable_round.inter (measurableSet_lt (by fun_prop) (by fun_prop))
  have mn : MeasurableSet N := measurable_round.inter (measurableSet_lt (by fun_prop) (by fun_prop))
  have hs : doubleCone d a ⊆ (shear a b ⁻¹' P) ∪ (shear (-a) b ⁻¹' N) := by
    rintro ⟨v,t⟩ ⟨hv,ht⟩
    change ‖v‖^2 + t^2 ≤ 1 at hv
    change a*‖v‖ < |t| at ht
    have hnn : 0 ≤ a*‖v‖ := by positivity
    have hsq : ‖b • v‖^2 = (1+a^2)*‖v‖^2 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb,mul_pow,he]
    rcases lt_abs.mp ht with h|h
    · left; change ‖b • v‖^2 + (t-a*‖v‖)^2 ≤ 1 ∧ 0 < t-a*‖v‖
      rw [hsq]; exact ⟨by nlinarith [mul_le_mul_of_nonneg_left h.le hnn],by linarith⟩
    right; change ‖b • v‖^2 + (t-(-a)*‖v‖)^2 ≤ 1 ∧ t-(-a)*‖v‖ < 0
    rw [hsq]; exact ⟨by nlinarith [mul_le_mul_of_nonneg_left h.le hnn],by linarith⟩
  have hd : Disjoint P N := Set.disjoint_left.mpr (fun v hp hn => (show 0 < v.2 from hp.2).not_gt hn.2)
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
  rw [(shear_mp _ _ hb).measure_preimage mp.nullMeasurableSet,
    (shear_mp _ _ hb).measure_preimage mn.nullMeasurableSet,smul_apply,smul_apply,
    smul_eq_mul,smul_eq_mul,← mul_add,← measure_union hd mn]
  exact mul_le_mul_of_nonneg_left (measure_mono (union_subset inter_subset_left inter_subset_left)) (by positivity)
end TopComb.Rips
