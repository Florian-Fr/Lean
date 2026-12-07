module

public import TopologicalFLM.Welch
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM

namespace Rips
open Examples
variable {d : ℕ} {r : ℝ}
theorem cosθ (x y : S d) : Real.cos (θ x y) = inner ℝ x.val y.val := by
  rw [angle_formula]
  have hh : |inner ℝ x.val y.val| ≤ 1 := by simpa using abs_real_inner_le_norm x.val y.val
  exact Real.cos_arccos (abs_le.mp hh).1 (abs_le.mp hh).2

/-- Equation (52). -/
theorem packing_welch (hr : r < Real.pi) (ha : ((d : ℝ)+1)*(-Real.cos r)^2 < 1) :
    (packing d (Real.pi-r) : ℝ) ≤ ((d : ℝ)+1)*(1-(-Real.cos r)^2)/(1-((d : ℝ)+1)*(-Real.cos r)^2) := by
  obtain ⟨T,hT,he⟩ := packing_attained d (sub_pos.mpr hr)
  have : Nonempty ↥T := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp (he.symm ▸ packing_pos d (sub_pos.mpr hr)))
  let x (i : ↥T) := rep i.val
  let v (i : ↥T) := WithLp.ofLp (x i).val
  have hv (i j) : dot (v i) (v j) = inner ℝ (x i).val (x j).val := by simp [dot,v,PiLp.inner_apply,mul_comm]
  have hu i : dot (v i) (v i) = 1 := by simp [hv]
  have aux (x y : S d) (h : Real.pi-r ≤ θ x y) : inner ℝ x.val y.val ≤ -Real.cos r := by
    rw [← cosθ,← Real.cos_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (InnerProductGeometry.angle_le_pi _ _) h
  have hb i j (hn : i ≠ j) : |dot (v i) (v j)| ≤ -Real.cos r := by
    have hh := hT i.val i.property j.val j.property (fun h => hn (Subtype.ext h))
    change Real.pi-r ≤ min (θ (x i) (x j)) (θ (x i) (-x j)) at hh
    rw [hv,abs_le]
    have he' := aux _ _ (hh.trans (min_le_right _ _))
    change inner ℝ (x i).val (-(x j).val) ≤ _ at he'
    rw [inner_neg_right] at he'
    exact ⟨by linarith,aux _ _ (hh.trans (min_le_left _ _))⟩
  simpa [he] using welch v hu hb (by simpa using ha)

theorem near_packing (hr : r < Real.pi) (hr' : Real.pi/2 ≤ r)
    (h : r ≤ Real.pi/2 + 1/(2*Real.sqrt ((d : ℝ)+1))) :
    (packing d (Real.pi-r) : ℝ) ≤ 4*((d : ℝ)+1)/3 := by
  let n := (d : ℝ)+1
  let a := -Real.cos r
  have hn : 0 < n := by unfold n; positivity
  have eq : a = Real.sin (r-Real.pi/2) := by simp [Real.sin_sub,a]
  have hpos : 0 ≤ a := by rw [eq]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have ha : a ≤ 1/(2*Real.sqrt n) := by rw [eq]; exact (Real.sin_le (by linarith)).trans (by linarith)
  have hs : n*a^2 ≤ 1/4 := by
    have hp := pow_le_pow_left₀ hpos ha 2
    rw [div_pow,one_pow,mul_pow,Real.sq_sqrt hn.le,le_div_iff₀ (by positivity)] at hp
    linarith
  have hb : n*a^2 < 1 := by linarith
  apply (packing_welch hr hb).trans
  change n*(1-a^2)/(1-n*a^2) ≤ 4*n/3
  rw [div_le_iff₀ (sub_pos.mpr hb)]
  nlinarith [mul_le_mul_of_nonneg_left hs hn.le,mul_nonneg hn.le (sq_nonneg a)]

/-- Equation (53). -/
theorem near_sample (T : Finset (S d)) (hT : ∀ x ∈ T, -x ∈ T) (hn : T.Nonempty)
    (hr : r < Real.pi) (h : Real.pi/2 ≤ r)
    (hb : r ≤ Real.pi/2 + 1/(2*Real.sqrt ((d : ℝ)+1))) :
    index (action (sample T hT) hr (by linarith [Real.pi_pos])) ≤
      ↑((16/3)*((d : ℝ)+1)*Real.log T.card^2 : ℝ) := by
  apply (antipodal_sample T hT hn hr _).trans
  rw [WithTop.coe_le_coe]
  nlinarith only [mul_le_mul_of_nonneg_right (near_packing hr h hb) (sq_nonneg (Real.log T.card))]
end Rips

end TopologicalFLM
